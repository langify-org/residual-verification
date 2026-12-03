import Residual.Algebra.Tool
import Residual.Kernel.Boundary

/-!
  Residual/Bridge/SealLocalizer.lean
  =====================================
  Instantiates `Algebra.Localizer` from `Kernel.Boundary` for both single-brand and multi-brand
  Positive Seal forms:
    - `trySeal B p e`: checks only the guard predicate `p` (with nested tracked boxes valid in
      the multi-brand family), eliminating the candidate expression `e` from syntactic review.
    - `wrap B e`: checks `e` under `EnvBoxValid` / `EnvBoxValidFamily`.

  Proves:
    1. Single-brand: `astSize_partition`, `collectOwnerGates_non_owner_nil`, `sealLocalizer`.
    2. Multi-brand: `MultiOwnerGate`, `collectMultiOwnerGates`, `collectMultiOwnerGates_non_owner_nil`,
       `astSize_partition_family`, `collectMultiOwnerGates_sound`,
       `collectMultiOwnerGates_wrapOnly_sound`, and `multiSealCertFromAST`.

  Layer: `Bridge` (connects `Kernel.Boundary` to `Algebra.Tool`).
-/

namespace Residual

/-! ## 1. AST Cost Metrics & `collectOwnerGates` -/

def Term.astSize {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ τ}, Term sig pol m Γ τ → Nat
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .lit _ | _, _, .var _ | _, _, .nil => 1
  | _, _, .prim1 _ e | _, _, .pred1 _ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .wrap _ _ e | _, _, .unwrap _ _ e => 1 + e.astSize
  | _, _, .prim2 _ e₁ e₂ | _, _, .pred2 _ e₁ e₂ | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂
  | _, _, .trySeal _ _ e₁ e₂ => 1 + e₁.astSize + e₂.astSize
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ => 1 + e₁.astSize + e₂.astSize + e₃.astSize

/-- Syntactic AST nodes eliminated from review by Positive Seal localization.
    Note: at an owner `wrap B e`, `shallowSize` stops with `0` because `1 + e.shallowSize` is
    charged to the outer `.wrapSite e` gate while any nested `wrap B` inside `e` is accounted
    for as its own separate `OwnerGate`, preventing double-counting in `astSize_partition`. -/
def Term.shallowSize {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod) :
    ∀ {Γ τ}, Term sig pol m Γ τ → Nat
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .lit _ | _, _, .var _ | _, _, .nil => 1
  | _, _, .prim1 _ e | _, _, .pred1 _ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => 1 + e.shallowSize B owner
  | _, _, .prim2 _ e₁ e₂ | _, _, .pred2 _ e₁ e₂ | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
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
inductive OwnerGate (sig : PrimSig) (pol : BoundaryPolicy) (owner : Mod) where
  | wrapSite    {Γ : List (RTy sig)} {τ : RTy sig} (inner : Term sig pol owner Γ τ)
  | trySealPred {τ : RTy sig} (pred : Term sig pol owner [τ] .bool)

def OwnerGate.holds {sig : PrimSig} {pol : BoundaryPolicy} {owner : Mod} {ρ : String → Type}
    (B : Tag) (P : ∀ τ : RTy sig, SemTy ρ τ → Prop) : OwnerGate sig pol owner → Prop
  | .wrapSite (τ := τ) inner => ∀ γ, EnvBoxValid B P γ → P τ (denote (ρ := ρ) inner γ)
  | .trySealPred (τ := τ) p  => ∀ v, denote (ρ := ρ) p (v, ()) = true → P τ v

def OwnerGate.gateCost {sig : PrimSig} {pol : BoundaryPolicy} {owner : Mod} (B : Tag) :
    OwnerGate sig pol owner → Nat
  | .wrapSite inner => 1 + inner.shallowSize B owner
  | .trySealPred p  => 1 + p.shallowSize B owner

def collectOwnerGates {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod) :
    ∀ {Γ τ}, Term sig pol m Γ τ → List (OwnerGate sig pol owner)
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .lit _ | _, _, .var _ | _, _, .nil => []
  | _, _, .prim1 _ e | _, _, .pred1 _ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => collectOwnerGates B owner e
  | _, _, .prim2 _ e₁ e₂ | _, _, .pred2 _ e₁ e₂ | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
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
theorem collectOwnerGates_non_owner_nil {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    (B : Tag) (owner : Mod) (hne : m ≠ owner) {Γ τ} (e : Term sig pol m Γ τ) :
    collectOwnerGates B owner e = [] := by
  induction e <;> simp_all [collectOwnerGates]

/-- Exact AST-Mass Partition: `eliminatedMass + residualGateMass = e.astSize`. -/
theorem astSize_partition {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} (B : Tag) (owner : Mod)
    {Γ τ} (e : Term sig pol m Γ τ) :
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

theorem collectOwnerGates_sound {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ : RTy sig, SemTy ρ τ → Prop)
    {Γ τ} (e : Term sig pol m Γ τ)
    (h : AllHold (OwnerGate.holds (ρ := ρ) B P) (collectOwnerGates B owner e)) :
    OwnerGatesValid (ρ := ρ) B owner P e := by
  induction e with
  | litInt _ | litBool _ | lit _ | var _ | nil => trivial
  | prim1 _ _ ih | pred1 _ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | lam _ ih => exact ih h
  | unwrap _ _ _ ih => exact ⟨ih h, trivial⟩
  | prim2 _ _ _ ih₁ ih₂ | pred2 _ _ _ ih₁ ih₂ | addInt _ _ ih₁ ih₂ | eqInt _ _ ih₁ ih₂ | ltInt _ _ ih₁ ih₂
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

theorem sealCertFromAST {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {τ : RTy sig} (e : Term sig pol m [] (.box B τ)) :
    Cert (OwnerGate.holds (ρ := ρ) B P)
         (collectOwnerGates B owner e)
         (P τ (denote (ρ := ρ) (τ := .box B τ) e ())) :=
  ⟨fun hGates => positive_seal_integrity hIntroOnlyOwner e (collectOwnerGates_sound B owner P e hGates)⟩

/-! ## 3. Multi-Brand Gate Collection, AST Partition & Soundness -/

def Term.shallowSizeFamily {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    (ownerOf : Tag → Option Mod) : ∀ {Γ τ}, Term sig pol m Γ τ → Nat
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .lit _ | _, _, .var _ | _, _, .nil => 1
  | _, _, .prim1 _ e | _, _, .pred1 _ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => 1 + e.shallowSizeFamily ownerOf
  | _, _, .prim2 _ e₁ e₂ | _, _, .pred2 _ e₁ e₂ | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂ =>
      1 + e₁.shallowSizeFamily ownerOf + e₂.shallowSizeFamily ownerOf
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ =>
      1 + e₁.shallowSizeFamily ownerOf + e₂.shallowSizeFamily ownerOf + e₃.shallowSizeFamily ownerOf
  | _, _, .wrap tag _ e =>
      if ownerOf tag = some m then 0 else 1 + e.shallowSizeFamily ownerOf
  | _, _, .trySeal tag _ p e =>
      if ownerOf tag = some m then e.shallowSizeFamily ownerOf
      else 1 + p.shallowSizeFamily ownerOf + e.shallowSizeFamily ownerOf

/-- Unified gate obligation across any module `m` and any tracked tag `tag` owned by `m`. -/
inductive MultiOwnerGate (sig : PrimSig) (pol : BoundaryPolicy) where
  | wrapSite    {m : Mod} {Γ : List (RTy sig)} {τ : RTy sig} (tag : Tag)
                (inner : Term sig pol m Γ τ)
  | trySealPred {m : Mod} {τ : RTy sig} (tag : Tag)
                (pred : Term sig pol m [τ] .bool)

def MultiOwnerGate.holds {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop) : MultiOwnerGate sig pol → Prop
  | .wrapSite (τ := τ) tag inner =>
      ∀ γ, EnvBoxValidFamily (trackedPreds ownerOf Ps) γ → Ps tag τ (denote (ρ := ρ) inner γ)
  | .trySealPred (τ := τ) tag p =>
      ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) τ v v →
        denote (ρ := ρ) p (v, ()) = true → Ps tag τ v

def MultiOwnerGate.isWrap {sig : PrimSig} {pol : BoundaryPolicy} : MultiOwnerGate sig pol → Bool
  | .wrapSite _ _    => true
  | .trySealPred _ _ => false

def MultiOwnerGate.gateCost {sig : PrimSig} {pol : BoundaryPolicy}
    (ownerOf : Tag → Option Mod) : MultiOwnerGate sig pol → Nat
  | .wrapSite _ inner => 1 + inner.shallowSizeFamily ownerOf
  | .trySealPred _ p  => 1 + p.shallowSizeFamily ownerOf

def collectMultiOwnerGates {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    (ownerOf : Tag → Option Mod) :
    ∀ {Γ τ}, Term sig pol m Γ τ → List (MultiOwnerGate sig pol)
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .lit _ | _, _, .var _ | _, _, .nil => []
  | _, _, .prim1 _ e | _, _, .pred1 _ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .lam e | _, _, .unwrap _ _ e => collectMultiOwnerGates ownerOf e
  | _, _, .prim2 _ e₁ e₂ | _, _, .pred2 _ e₁ e₂ | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂ =>
      collectMultiOwnerGates ownerOf e₁ ++ collectMultiOwnerGates ownerOf e₂
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃
  | _, _, .ite e₁ e₂ e₃ =>
      collectMultiOwnerGates ownerOf e₁ ++
      collectMultiOwnerGates ownerOf e₂ ++
      collectMultiOwnerGates ownerOf e₃
  | _, .box _ _, .wrap tag _ e =>
      if ownerOf tag = some m then .wrapSite tag e :: collectMultiOwnerGates ownerOf e
      else collectMultiOwnerGates ownerOf e
  | _, .sum (.box _ _) .bool, .trySeal tag _ p e =>
      let rest := collectMultiOwnerGates ownerOf p ++ collectMultiOwnerGates ownerOf e
      if ownerOf tag = some m then .trySealPred tag p :: rest else rest

/-- Any module that owns no tracked tags produces ZERO multi-brand gate obligations. -/
theorem collectMultiOwnerGates_non_owner_nil {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    (ownerOf : Tag → Option Mod) (hNoOwned : ∀ tag, ownerOf tag ≠ some m)
    {Γ τ} (e : Term sig pol m Γ τ) :
    collectMultiOwnerGates ownerOf e = [] := by
  induction e <;> simp_all [collectMultiOwnerGates]

/-- Exact multi-brand AST-Mass Partition: `shallowSizeFamily + totalCost gateCost = astSize`. -/
theorem astSize_partition_family {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    (ownerOf : Tag → Option Mod) {Γ τ} (e : Term sig pol m Γ τ) :
    e.shallowSizeFamily ownerOf +
    totalCost (MultiOwnerGate.gateCost ownerOf) (collectMultiOwnerGates ownerOf e) =
    e.astSize := by
  induction e with
  | wrap tag _ e' ih =>
    by_cases h : ownerOf tag = some m
    · simp only [Term.shallowSizeFamily, collectMultiOwnerGates, h, ↓reduceIte,
                 totalCost, List.map_cons, List.sum_cons, MultiOwnerGate.gateCost, Term.astSize] at ih ⊢
      omega
    · simp only [Term.shallowSizeFamily, collectMultiOwnerGates, h, ↓reduceIte, Term.astSize] at ih ⊢
      omega
  | trySeal tag _ p e' ihp ihe =>
    by_cases h : ownerOf tag = some m
    · simp only [Term.shallowSizeFamily, collectMultiOwnerGates, h, ↓reduceIte,
                 totalCost, List.map_cons, List.sum_cons, MultiOwnerGate.gateCost, Term.astSize] at ihp ihe ⊢
      have happ := totalCost_append (MultiOwnerGate.gateCost ownerOf)
        (collectMultiOwnerGates ownerOf p) (collectMultiOwnerGates ownerOf e')
      simp only [totalCost] at happ
      omega
    · simp only [Term.shallowSizeFamily, collectMultiOwnerGates, h, ↓reduceIte,
                 totalCost_append, Term.astSize] at ihp ihe ⊢
      omega
  | _ =>
    simp only [Term.shallowSizeFamily, collectMultiOwnerGates, totalCost_append, Term.astSize] at *
    first | rfl | omega

theorem collectMultiOwnerGates_sound {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    {Γ τ} (e : Term sig pol m Γ τ)
    (h : AllHold (MultiOwnerGate.holds (ρ := ρ) ownerOf Ps) (collectMultiOwnerGates ownerOf e)) :
    OwnerGatesValidFamily (ρ := ρ) ownerOf Ps e := by
  induction e with
  | litInt _ | litBool _ | lit _ | var _ | nil => trivial
  | prim1 _ _ ih | pred1 _ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | lam _ ih => exact ih h
  | unwrap _ _ _ ih => exact ⟨ih h, trivial⟩
  | prim2 _ _ _ ih₁ ih₂ | pred2 _ _ _ ih₁ ih₂ | addInt _ _ ih₁ ih₂ | eqInt _ _ ih₁ ih₂ | ltInt _ _ ih₁ ih₂
  | pair _ _ ih₁ ih₂   | cons _ _ ih₁ ih₂  | app _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (fun s hs => h s (List.mem_append_left _ hs)),
           ih₂ (fun s hs => h s (List.mem_append_right _ hs))⟩
  | caseSum _ _ _ ih₁ ih₂ ih₃ | foldr _ _ _ ih₁ ih₂ ih₃ | ite _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨ih₁ (fun s hs => h s (List.mem_append_left _ (List.mem_append_left _ hs))),
           ih₂ (fun s hs => h s (List.mem_append_left _ (List.mem_append_right _ hs))),
           ih₃ (fun s hs => h s (List.mem_append_right _ hs))⟩
  | wrap tag _ e' ih =>
    by_cases hown : ownerOf tag = some m
    · simp only [collectMultiOwnerGates, hown, ↓reduceIte] at h
      exact ⟨ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),
             fun _ => h (.wrapSite tag e') (List.mem_cons_self ..)⟩
    · simp only [collectMultiOwnerGates, hown, ↓reduceIte] at h
      exact ⟨ih h, fun hbad => absurd hbad hown⟩
  | trySeal tag _ p e' ihp ihe =>
    by_cases hown : ownerOf tag = some m
    · simp only [collectMultiOwnerGates, hown, ↓reduceIte] at h
      have hrest : AllHold (MultiOwnerGate.holds (ρ := ρ) ownerOf Ps)
          (collectMultiOwnerGates ownerOf p ++ collectMultiOwnerGates ownerOf e') :=
        fun s hs => h s (List.mem_cons_of_mem _ hs)
      exact ⟨ihp (fun s hs => hrest s (List.mem_append_left _ hs)),
             ihe (fun s hs => hrest s (List.mem_append_right _ hs)),
             fun _ => h (.trySealPred tag p) (List.mem_cons_self ..)⟩
    · simp only [collectMultiOwnerGates, hown, ↓reduceIte] at h
      exact ⟨ihp (fun s hs => h s (List.mem_append_left _ hs)),
             ihe (fun s hs => h s (List.mem_append_right _ hs)),
             fun hbad => absurd hbad hown⟩

theorem collectMultiOwnerGates_trySeal_mem {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop) :
    ∀ {Γ τ} (e : Term sig pol m Γ τ),
      AllGates
        (fun _ _ _ => True)
        (fun {a} tag _ p =>
          ownerOf tag = some m →
          ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) a v v →
            denote (ρ := ρ) p (v, ()) = true → Ps tag a v)
        (fun _ _ _ => True) e →
      ∀ {m' a} (tag : Tag) (p : Term sig pol m' [a] .bool),
        MultiOwnerGate.trySealPred tag p ∈ collectMultiOwnerGates ownerOf e →
        MultiOwnerGate.holds (ρ := ρ) ownerOf Ps (.trySealPred tag p)
  | _, _, .litInt _, _, _, _, _, _, hm | _, _, .litBool _, _, _, _, _, _, hm
  | _, _, .lit _, _, _, _, _, _, hm | _, _, .var _, _, _, _, _, _, hm
  | _, _, .nil, _, _, _, _, _, hm => by cases hm
  | _, _, .prim1 _ e, h, _, _, _, _, hm | _, _, .pred1 _ e, h, _, _, _, _, hm
  | _, _, .fst e, h, _, _, _, _, hm | _, _, .snd e, h, _, _, _, _, hm
  | _, _, .inl e, h, _, _, _, _, hm | _, _, .inr e, h, _, _, _, _, hm
  | _, _, .lam e, h, _, _, _, _, hm =>
      collectMultiOwnerGates_trySeal_mem ownerOf Ps e h _ _ hm
  | _, _, .unwrap _ _ e, h, _, _, _, _, hm =>
      collectMultiOwnerGates_trySeal_mem ownerOf Ps e h.1 _ _ hm
  | _, _, .prim2 _ e₁ e₂, h, _, _, _, _, hm | _, _, .pred2 _ e₁ e₂, h, _, _, _, _, hm
  | _, _, .addInt e₁ e₂, h, _, _, _, _, hm | _, _, .eqInt e₁ e₂, h, _, _, _, _, hm
  | _, _, .ltInt e₁ e₂, h, _, _, _, _, hm | _, _, .pair e₁ e₂, h, _, _, _, _, hm
  | _, _, .cons e₁ e₂, h, _, _, _, _, hm | _, _, .app e₁ e₂, h, _, _, _, _, hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e₁ h.1 _ _ h1
      · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e₂ h.2 _ _ h2
  | _, _, .caseSum e₁ e₂ e₃, h, _, _, _, _, hm | _, _, .foldr e₁ e₂ e₃, h, _, _, _, _, hm
  | _, _, .ite e₁ e₂ e₃, h, _, _, _, _, hm => by
      rcases List.mem_append.mp hm with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e₁ h.1 _ _ h1
        · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e₂ h.2.1 _ _ h2
      · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e₃ h.2.2 _ _ h3
  | _, _, .wrap tag _ e', h, _, _, _, _, hm => by
      dsimp [collectMultiOwnerGates] at hm
      by_cases hown : ownerOf tag = some m
      · simp only [hown, ↓reduceIte] at hm
        rcases List.mem_cons.mp hm with hEq | hTail
        · cases hEq
        · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e' h.1 _ _ hTail
      · simp only [hown, ↓reduceIte] at hm
        exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e' h.1 _ _ hm
  | _, _, .trySeal tag _ p' e', h, _, _, _, _, hm => by
      dsimp [collectMultiOwnerGates] at hm
      by_cases hown : ownerOf tag = some m
      · simp only [hown, ↓reduceIte] at hm
        rcases List.mem_cons.mp hm with hEq | hTail
        · cases hEq
          exact h.2.2 hown
        · rcases List.mem_append.mp hTail with hp | he
          · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps p' h.1 _ _ hp
          · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e' h.2.1 _ _ he
      · simp only [hown, ↓reduceIte] at hm
        rcases List.mem_append.mp hm with hp | he
        · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps p' h.1 _ _ hp
        · exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e' h.2.1 _ _ he

/-- Wrap-only soundness via `filter MultiOwnerGate.isWrap`: when every `trySeal` gate is
    discharged at elaboration time (`hTS`), checking only the filtered `.wrapSite` obligations
    establishes `OwnerGatesValidFamily` without a separate AST traversal. -/
theorem collectMultiOwnerGates_wrapOnly_sound {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    {Γ τ} (e : Term sig pol m Γ τ)
    (hTS : AllGates
      (fun _ _ _ => True)
      (fun {a} tag _ p =>
        ownerOf tag = some m →
        ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) a v v →
          denote (ρ := ρ) p (v, ()) = true → Ps tag a v)
      (fun _ _ _ => True) e)
    (hWraps : AllHold (MultiOwnerGate.holds (ρ := ρ) ownerOf Ps)
                ((collectMultiOwnerGates ownerOf e).filter MultiOwnerGate.isWrap)) :
    OwnerGatesValidFamily (ρ := ρ) ownerOf Ps e := by
  apply collectMultiOwnerGates_sound ownerOf Ps e
  intro g hg
  cases g with
  | wrapSite tag inner =>
    exact hWraps (.wrapSite tag inner) (List.mem_filter.mpr ⟨hg, rfl⟩)
  | trySealPred tag p =>
    exact collectMultiOwnerGates_trySeal_mem ownerOf Ps e hTS tag p hg

theorem multiSealCertFromAST {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {ownerOf : Tag → Option Mod}
    {Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {B : Tag} {owner : Mod} (hOwn : ownerOf B = some owner)
    {τ : RTy sig} (e : Term sig pol m [] (.box B τ)) :
    Cert (MultiOwnerGate.holds (ρ := ρ) ownerOf Ps)
         (collectMultiOwnerGates ownerOf e)
         (Ps B τ (denote (ρ := ρ) (τ := .box B τ) e ())) :=
  ⟨fun hGates =>
    positive_seal_family_integrity hIntroOwner hOwn e (collectMultiOwnerGates_sound ownerOf Ps e hGates)⟩

/-! ## 4. Approximate `Localizer` Instance (`sealLocalizer`) -/

inductive SealObl (sig : PrimSig) (pol : BoundaryPolicy) (B : Tag) (owner : Mod) where
  | wholeTerm {m : Mod} {τ : RTy sig} (e : Term sig pol m [] (.box B τ))
  | ownerGate (gate : OwnerGate sig pol owner)

def SealObl.holds {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {owner : Mod}
    (P : ∀ τ : RTy sig, SemTy ρ τ → Prop) : SealObl sig pol B owner → Prop
  | .wholeTerm (τ := τ) e => P τ (denote (ρ := ρ) (τ := .box B τ) e ())
  | .ownerGate g          => g.holds (ρ := ρ) B P

def SealObl.astCost {sig : PrimSig} {pol : BoundaryPolicy} {B : Tag} {owner : Mod} :
    SealObl sig pol B owner → Nat
  | .wholeTerm e => e.astSize
  | .ownerGate g => g.gateCost B

def sealLocalizer {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner) :
    Localizer (SealObl.holds (sig := sig) (pol := pol) (ρ := ρ) (B := B) (owner := owner) P)
              (SealObl.astCost (sig := sig) (pol := pol) (B := B) (owner := owner)) where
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
