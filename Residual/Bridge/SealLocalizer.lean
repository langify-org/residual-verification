import Residual.Algebra.Tool
import Residual.Kernel.Boundary

/-!
  Residual/Bridge/SealLocalizer.lean
  =====================================
  Instantiates `Algebra.Localizer` from `Kernel.Boundary` for both Positive Seal forms:
    - `trySeal B p e`: checks only the guard predicate `p` (`denote p (v, ()) = true → P v`),
      eliminating the entire candidate expression `e` from syntactic review.
    - `wrap B e`: checks `e` under `EnvBoxValid B P γ` (in-scope `Box B` inputs satisfy `P`).

  Proves:
    1. `astSize_partition`: `shallowSize + totalCost gateCost (collectOwnerGates e) = e.astSize`
    2. `collectOwnerGates_non_owner_nil`: non-owner modules (`m ≠ owner`) emit `[]`.
    3. `sealLocalizer`: `.approx` `Localizer` backed by `Boundary.positive_seal_integrity`.

  Layer: `Bridge` (connects `Kernel.Boundary` to `Algebra.Tool`).
-/

namespace Residual

/-! ## 1. AST Cost Metrics & `collectOwnerGates` -/

def Term.astSize {pol : BoundaryPolicy} {m : Mod} : ∀ {Γ τ}, Term pol m Γ τ → Nat
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .var _ | _, _, .nil => 1
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .wrap _ _ e | _, _, .unwrap _ _ e => 1 + e.astSize
  | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂
  | _, _, .trySeal _ _ e₁ e₂ => 1 + e₁.astSize + e₂.astSize
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ => 1 + e₁.astSize + e₂.astSize + e₃.astSize

/-- Syntactic AST nodes eliminated from review by Positive Seal localization.
    Note: at an owner `wrap B e`, `shallowSize` stops with `0` because `1 + e.shallowSize` is
    charged to the outer `.wrapSite e` gate while any nested `wrap B` inside `e` is accounted
    for as its own separate `OwnerGate`, preventing double-counting in `astSize_partition`. -/
def Term.shallowSize {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod) :
    ∀ {Γ τ}, Term pol m Γ τ → Nat
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .var _ | _, _, .nil => 1
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => 1 + e.shallowSize B owner
  | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂ =>
      1 + e₁.shallowSize B owner + e₂.shallowSize B owner
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ =>
      1 + e₁.shallowSize B owner + e₂.shallowSize B owner + e₃.shallowSize B owner
  | _, _, .wrap tag _ e =>
      if m = owner ∧ tag = B then 0 else 1 + e.shallowSize B owner
  | _, _, .trySeal tag _ p e =>
      if m = owner ∧ tag = B then e.shallowSize B owner
      else 1 + p.shallowSize B owner + e.shallowSize B owner

/-- Gate sites inside `owner` that introduce `.box B`:
    either an unchecked `wrap` (assuming `EnvBoxValid`) or a `trySeal` guard predicate `pred`. -/
inductive OwnerGate (pol : BoundaryPolicy) (owner : Mod) where
  | wrapSite    {Γ : List RTy} {τ : RTy} (inner : Term pol owner Γ τ)
  | trySealPred {τ : RTy} (pred : Term pol owner [τ] .bool)

def OwnerGate.holds {pol : BoundaryPolicy} {owner : Mod} {ρ : String → Type}
    (B : Tag) (P : ∀ τ, SemTy ρ τ → Prop) : OwnerGate pol owner → Prop
  | .wrapSite (τ := τ) inner => ∀ γ, EnvBoxValid B P γ → P τ (denote (ρ := ρ) inner γ)
  | .trySealPred (τ := τ) p  => ∀ v, denote (ρ := ρ) p (v, ()) = true → P τ v

def OwnerGate.gateCost {pol : BoundaryPolicy} {owner : Mod} (B : Tag) :
    OwnerGate pol owner → Nat
  | .wrapSite inner => 1 + inner.shallowSize B owner
  | .trySealPred p  => 1 + p.shallowSize B owner

def collectOwnerGates {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod) :
    ∀ {Γ τ}, Term pol m Γ τ → List (OwnerGate pol owner)
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .var _ | _, _, .nil => []
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => collectOwnerGates B owner e
  | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂ =>
      collectOwnerGates B owner e₁ ++ collectOwnerGates B owner e₂
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ =>
      collectOwnerGates B owner e₁ ++ collectOwnerGates B owner e₂ ++ collectOwnerGates B owner e₃
  | _, .box _ _, .wrap tag _ e =>
      if h : m = owner then
        if tag = B then .wrapSite (h ▸ e) :: collectOwnerGates B owner e
        else collectOwnerGates B owner e
      else collectOwnerGates B owner e
  | _, .sum (.box _ _) .bool, .trySeal tag _ p e =>
      let rest := collectOwnerGates B owner p ++ collectOwnerGates B owner e
      if h : m = owner then
        if tag = B then .trySealPred (h ▸ p) :: rest else rest
      else rest

/-! ## 2. Non-Owner Zero-Obligation Theorem, AST-Mass Partition & Soundness -/

/-- Any module `m ≠ owner` produces ZERO gate obligations (`collectOwnerGates = []`). -/
theorem collectOwnerGates_non_owner_nil {pol : BoundaryPolicy} {m : Mod}
    (B : Tag) (owner : Mod) (hne : m ≠ owner) {Γ τ} (e : Term pol m Γ τ) :
    collectOwnerGates B owner e = [] := by
  induction e <;> simp_all [collectOwnerGates]

/-- Exact AST-Mass Partition: `eliminatedMass + residualGateMass = e.astSize`. -/
theorem astSize_partition {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod)
    {Γ τ} (e : Term pol m Γ τ) :
    e.shallowSize B owner +
    totalCost (OwnerGate.gateCost B) (collectOwnerGates B owner e) =
    e.astSize := by
  induction e with
  | wrap tag _ e' ih =>
    by_cases hm : m = owner
    · subst hm
      by_cases ht : tag = B
      · subst ht
        simp only [Term.shallowSize, collectOwnerGates, ↓reduceIte, ↓reduceDIte, and_self,
                   totalCost, List.map_cons, List.sum_cons, OwnerGate.gateCost, Term.astSize] at ih ⊢
        omega
      · simp only [Term.shallowSize, collectOwnerGates, ht, and_false, ↓reduceIte, ↓reduceDIte,
                   Term.astSize] at ih ⊢
        omega
    · simp only [Term.shallowSize, collectOwnerGates, hm, false_and, ↓reduceIte, ↓reduceDIte,
                 Term.astSize] at ih ⊢
      omega
  | trySeal tag _ p e' ihp ihe =>
    by_cases hm : m = owner
    · subst hm
      by_cases ht : tag = B
      · subst ht
        simp only [Term.shallowSize, collectOwnerGates, ↓reduceIte, ↓reduceDIte, and_self,
                   totalCost, List.map_cons, List.sum_cons, OwnerGate.gateCost, Term.astSize] at ihp ihe ⊢
        have happ := totalCost_append (OwnerGate.gateCost tag)
          (collectOwnerGates tag m p) (collectOwnerGates tag m e')
        simp only [totalCost] at happ
        omega
      · simp only [Term.shallowSize, collectOwnerGates, ht, and_false, ↓reduceIte, ↓reduceDIte,
                   totalCost_append, Term.astSize] at ihp ihe ⊢
        omega
    · simp only [Term.shallowSize, collectOwnerGates, hm, false_and, ↓reduceIte, ↓reduceDIte,
                 totalCost_append, Term.astSize] at ihp ihe ⊢
      omega
  | _ =>
    simp only [Term.shallowSize, collectOwnerGates, totalCost_append, Term.astSize] at *
    first | rfl | omega

theorem collectOwnerGates_sound {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ, SemTy ρ τ → Prop)
    {Γ τ} (e : Term pol m Γ τ)
    (h : AllHold (OwnerGate.holds (ρ := ρ) B P) (collectOwnerGates B owner e)) :
    OwnerGatesValid (ρ := ρ) B owner P e := by
  induction e with
  | litInt _ | litBool _ | var _ | nil => trivial
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | lam _ ih => exact ih h
  | unwrap _ _ _ ih => exact ⟨ih h, trivial⟩
  | addInt _ _ ih₁ ih₂ | eqInt _ _ ih₁ ih₂ | ltInt _ _ ih₁ ih₂
  | pair _ _ ih₁ ih₂   | cons _ _ ih₁ ih₂  | app _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (fun s hs => h s (List.mem_append_left _ hs)),
           ih₂ (fun s hs => h s (List.mem_append_right _ hs))⟩
  | caseSum _ _ _ ih₁ ih₂ ih₃ | foldr _ _ _ ih₁ ih₂ ih₃ | ite _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁ (fun s hs => h s (List.mem_append_left _ (List.mem_append_left _ hs))),
           ih₂ (fun s hs => h s (List.mem_append_left _ (List.mem_append_right _ hs))),
           ih₃ (fun s hs => h s (List.mem_append_right _ hs))⟩
  | wrap tag _ e' ih =>
    by_cases hm : m = owner
    · subst hm
      by_cases ht : tag = B
      · subst ht
        simp only [collectOwnerGates, ↓reduceDIte, ↓reduceIte] at h
        exact ⟨ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),
               fun _ _ => h (.wrapSite e') (List.mem_cons_self ..)⟩
      · simp only [collectOwnerGates, ↓reduceDIte, ht, ↓reduceIte] at h
        exact ⟨ih h, fun _ hbad => absurd hbad ht⟩
    · simp only [collectOwnerGates, hm, ↓reduceDIte] at h
      exact ⟨ih h, fun hbad => absurd hbad hm⟩
  | trySeal tag _ p e' ihp ihe =>
    by_cases hm : m = owner
    · subst hm
      by_cases ht : tag = B
      · subst ht
        simp only [collectOwnerGates, ↓reduceDIte, ↓reduceIte] at h
        have hrest : AllHold (OwnerGate.holds (ρ := ρ) tag P)
            (collectOwnerGates tag m p ++ collectOwnerGates tag m e') :=
          fun s hs => h s (List.mem_cons_of_mem _ hs)
        exact ⟨ihp (fun s hs => hrest s (List.mem_append_left _ hs)),
               ihe (fun s hs => hrest s (List.mem_append_right _ hs)),
               fun _ _ => h (.trySealPred p) (List.mem_cons_self ..)⟩
      · simp only [collectOwnerGates, ↓reduceDIte, ht, ↓reduceIte] at h
        exact ⟨ihp (fun s hs => h s (List.mem_append_left _ hs)),
               ihe (fun s hs => h s (List.mem_append_right _ hs)),
               fun _ hbad => absurd hbad ht⟩
    · simp only [collectOwnerGates, hm, ↓reduceDIte] at h
      exact ⟨ihp (fun s hs => h s (List.mem_append_left _ hs)),
             ihe (fun s hs => h s (List.mem_append_right _ hs)),
             fun hbad => absurd hbad hm⟩

theorem sealCertFromAST {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {τ : RTy} (e : Term pol m [] (.box B τ)) :
    Cert (OwnerGate.holds (ρ := ρ) B P)
         (collectOwnerGates B owner e)
         (P τ (denote (ρ := ρ) (τ := .box B τ) e ())) :=
  ⟨fun hGates => positive_seal_integrity hIntroOnlyOwner e (collectOwnerGates_sound B owner P e hGates)⟩

/-! ## 3. Approximate `Localizer` Instance (`sealLocalizer`) -/

inductive SealObl (pol : BoundaryPolicy) (B : Tag) (owner : Mod) where
  | wholeTerm {m : Mod} {τ : RTy} (e : Term pol m [] (.box B τ))
  | ownerGate (gate : OwnerGate pol owner)

def SealObl.holds {pol : BoundaryPolicy} {ρ : String → Type} {B : Tag} {owner : Mod}
    (P : ∀ τ, SemTy ρ τ → Prop) : SealObl pol B owner → Prop
  | .wholeTerm (τ := τ) e => P τ (denote (ρ := ρ) (τ := .box B τ) e ())
  | .ownerGate g          => g.holds (ρ := ρ) B P

def SealObl.astCost {pol : BoundaryPolicy} {B : Tag} {owner : Mod} :
    SealObl pol B owner → Nat
  | .wholeTerm e => e.astSize
  | .ownerGate g => g.gateCost B

def sealLocalizer {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner) :
    Localizer (SealObl.holds (pol := pol) (ρ := ρ) (B := B) (owner := owner) P)
              (SealObl.astCost (pol := pol) (B := B) (owner := owner)) where
  run
    | .wholeTerm e => .approx ((collectOwnerGates B owner e).map SealObl.ownerGate)
    | .ownerGate g => .exact [.ownerGate g]
  sound_exact a Δ hrun := by
    cases a with
    | wholeTerm _ => cases hrun
    | ownerGate g =>
      cases hrun
      exact ⟨fun hΔ => hΔ (.ownerGate g) (List.mem_cons_self ..),
             fun hg x hx => by have : x = .ownerGate g := List.mem_singleton.mp hx; simpa [this] using hg⟩
  sound_approx a Δ hrun hΔ := by
    cases a with
    | wholeTerm e =>
      cases hrun
      exact (sealCertFromAST hIntroOnlyOwner e).sound
        (fun g hg => hΔ (.ownerGate g) (List.mem_map.mpr ⟨g, hg, rfl⟩))
    | ownerGate _ => cases hrun
  sound_refute a hrun := by cases a <;> cases hrun
  cost_le a Δ hrun := by
    cases a with
    | wholeTerm e =>
      simp only [Verdict.residual?, Option.some.injEq] at hrun; subst hrun
      have hpart := astSize_partition B owner e
      have hmap : totalCost (SealObl.astCost (B := B) (owner := owner))
                    ((collectOwnerGates B owner e).map SealObl.ownerGate) =
                  totalCost (OwnerGate.gateCost B)
                    (collectOwnerGates B owner e) := by
        simp [totalCost, List.map_map, Function.comp_def, SealObl.astCost]
      dsimp [SealObl.astCost]; omega
    | ownerGate g =>
      simp only [Verdict.residual?, Option.some.injEq] at hrun; subst hrun
      simp [totalCost]

end Residual
