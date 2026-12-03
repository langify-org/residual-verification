import Residual.Algebra.Cert
import Residual.Kernel.Boundary
import Residual.Kernel.Effect

/-!
  Residual/Bridge/EffectBridge.lean
  ===================================
  Cross-layer bridges connecting `Kernel.Boundary` and `Kernel.Effect` to `Algebra.Cert`:
    1. `Effect.effectExternalCert` / `effectExternalCert_dedup`: `declaredExts prog` forms
       a `Cert` checklist for runtime external calls, contracted via `dedup`.
    2. `parametric_capability_preservation` & `parametric_capability_external_cert`:
       when `"Eff"` is held abstract as `.tvar "Eff"` and `"Eff"` capabilities/combinators in
       `γ : SemEnv ρ Γ` satisfy the diagonal invariant `CapEnvPreserves` (`a = b ∧ P a`,
       allowing arbitrary first-order `"Eff"` observers alongside capabilities), any pure
       `Boundary.Term` dynamically assembling an `"Eff"` workflow preserves `P`—yielding a
       `Cert` over `allowedPool` for every runtime `Effect.Exec` trace without policy
       assumptions or AST scans of `build`.
    3. `parametric_capability_noninterference`: explicitly characterizes when varying `"Eff"`
       capabilities in `γ₁` vs. `γ₂` leaves concrete pure outputs unchanged.

  Layer: `Bridge` (connects `Kernel.{Boundary, Effect}` to `Algebra.Cert`).
-/

namespace Residual

/-! ## 1. `Effect` External Call Certificates -/

namespace Effect

theorem effectExternalCert {Ext Res : Type} (extValid : Ext → Prop)
    (prog : Eff Ext Res) :
    Cert extValid (declaredExts prog)
      (∀ out tr, Exec prog out tr → ∀ name, Event.ext name ∈ tr → extValid name) :=
  ⟨fun hDecl _ _ hexec name hmem => hDecl name (effect_external_containment hexec name hmem)⟩

theorem effectExternalCert_dedup {Ext Res : Type} [DecidableEq Ext] (extValid : Ext → Prop)
    (prog : Eff Ext Res) :
    Cert extValid (dedup (declaredExts prog))
      (∀ out tr, Exec prog out tr → ∀ name, Event.ext name ∈ tr → extValid name) :=
  (effectExternalCert extValid prog).dedup

end Effect

/-! ## 2. Parametric Capability-Bounded Effect Construction -/

@[reducible] def effTypeEnv (Ext Res : Type) (fallback : String → Type) : String → Type
  | "Eff" => Effect.Eff Ext Res
  | x     => fallback x

/-- Type-variable relation interpreting `"Eff"` by `R` and all other type variables by equality. -/
def effVarRel {Ext Res : Type} (fallback : String → Type)
    (R : Effect.Eff Ext Res → Effect.Eff Ext Res → Prop) :
    ∀ x, effTypeEnv Ext Res fallback x → effTypeEnv Ext Res fallback x → Prop :=
  fun x => if hx : x = "Eff" then hx ▸ R else fun a b => a = b

theorem effVarRel_eff {Ext Res : Type} (fallback : String → Type)
    (R : Effect.Eff Ext Res → Effect.Eff Ext Res → Prop)
    (a b : Effect.Eff Ext Res) :
    effVarRel fallback R "Eff" a b ↔ R a b := by
  simp [effVarRel]

/-- Diagonal capability-environment invariant: `"Eff"` capabilities and combinators in `γ`
    preserve `P`, while any first-order `"Eff"` observer (`Eff → σ` for concrete observable `σ`,
    see `capEnv_accepts_first_order_observer`) is automatically accepted via `a = b`. -/
abbrev CapEnvPreserves {sig : PrimSig} {Ext Res : Type} (fallback : String → Type)
    (P : Effect.Eff Ext Res → Prop) {Γ : List (RTy sig)}
    (γ : SemEnv (effTypeEnv Ext Res fallback) Γ) : Prop :=
  RelEnv (effVarRel fallback (fun a b => a = b ∧ P a)) (fun _ _ inner => inner) γ γ

/-- Parametric capability preservation: for any `pol`, `m`, and environment `γ` satisfying
    `CapEnvPreserves fallback P γ`, any workflow assembled by `build` satisfies `P`. -/
theorem parametric_capability_preservation
    {sig : PrimSig} {Ext Res : Type} {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (P : Effect.Eff Ext Res → Prop)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ : SemEnv (effTypeEnv Ext Res fallback) Γ)
    (hCap : CapEnvPreserves fallback P γ) :
    P (denote (ρ := effTypeEnv Ext Res fallback) build γ) := by
  let Rbox : BoxRel (sig := sig) (effTypeEnv Ext Res fallback) (effTypeEnv Ext Res fallback) :=
    fun _ _ inner => inner
  have hResp : RespectsRel (effVarRel fallback (fun a b => a = b ∧ P a)) Rbox build :=
    AllGates.mono (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ _ _ h => h)
      build (AllGates.trivial build)
  have hOut := fundamental_theorem (effVarRel fallback (fun a b => a = b ∧ P a)) Rbox
    build hResp γ γ hCap
  exact ((effVarRel_eff fallback (fun a b => a = b ∧ P a) _ _).mp hOut).2

/-- Certificate bridge from pure capability-bounded construction to `Effect.Exec`:
    if `"Eff"` capabilities in `γ` declare externals only within `allowedPool`, then
    verifying `extValid` on `allowedPool` guarantees that every runtime `.ext` event
    emitted when executing `denote build γ` satisfies `extValid`. -/
theorem parametric_capability_external_cert
    {sig : PrimSig} {Ext Res : Type}
    {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (allowedPool : List Ext)
    (extValid : Ext → Prop)
    (build : Term sig pol m Γ (.tvar "Eff"))
    (γ : SemEnv (effTypeEnv Ext Res fallback) Γ)
    (hCap : CapEnvPreserves fallback
      (fun p => ∀ name ∈ Effect.declaredExts p, name ∈ allowedPool) γ) :
    Cert extValid allowedPool
      (∀ out tr,
        Effect.Exec (denote (ρ := effTypeEnv Ext Res fallback) build γ) out tr →
        ∀ name, Effect.Event.ext name ∈ tr → extValid name) := by
  refine ⟨fun hPool out tr hExec name hMem => ?_⟩
  have hSub : ∀ e ∈ Effect.declaredExts (denote (ρ := effTypeEnv Ext Res fallback) build γ),
      e ∈ allowedPool :=
    parametric_capability_preservation fallback _ build γ hCap
  have hInDecl : name ∈ Effect.declaredExts (denote (ρ := effTypeEnv Ext Res fallback) build γ) :=
    Effect.effect_external_containment hExec name hMem
  exact hPool name (hSub name hInDecl)

/-! ## 3. Explicit Capability-Swap Non-Interference on Concrete Outputs -/

/-- Concrete first-order types containing no `.tvar`, `.arr`, or `.box`. -/
def RTy.concreteObservable {sig : PrimSig} : RTy sig → Bool
  | .int | .bool | .base _ => true
  | .pair a b | .sum a b => a.concreteObservable && b.concreteObservable
  | .list a => a.concreteObservable
  | .tvar _ | .arr _ _ | .box _ _ => false

private theorem rel_eq_of_concreteObservable {sig : PrimSig} {ρ : String → Type}
    {Rvar : ∀ x, ρ x → ρ x → Prop} {Rbox : BoxRel (sig := sig) ρ ρ} :
    ∀ {τ : RTy sig}, τ.concreteObservable = true →
      ∀ {v₁ v₂ : SemTy ρ τ}, Rel Rvar Rbox τ v₁ v₂ → v₁ = v₂
  | .int,      _,   _,  _,  h => h
  | .bool,     _,   _,  _,  h => h
  | .base _,   _,   _,  _,  h => h
  | .pair _ _, hco, _,  _,  h => by
      simp only [RTy.concreteObservable, Bool.and_eq_true] at hco
      exact Prod.ext (rel_eq_of_concreteObservable hco.1 h.1)
                     (rel_eq_of_concreteObservable hco.2 h.2)
  | .sum _ _,  hco, s₁, s₂, h => by
      simp only [RTy.concreteObservable, Bool.and_eq_true] at hco
      cases s₁ <;> cases s₂ <;> simp [Rel] at h
      · exact congrArg Sum.inl (rel_eq_of_concreteObservable hco.1 h)
      · exact congrArg Sum.inr (rel_eq_of_concreteObservable hco.2 h)
  | .list a,   hco, xs, ys, h => by
      have hsub : ∀ {l₁ l₂}, ListRel (Rel Rvar Rbox a) l₁ l₂ → l₁ = l₂ := by
        intro l₁ l₂ hl
        induction hl with
        | nil => rfl
        | cons ha _ ih => rw [rel_eq_of_concreteObservable (τ := a) hco ha, ih]
      exact hsub h
  | .tvar _,   hco, _,  _,  _ => by cases hco
  | .arr _ _,  hco, _,  _,  _ => by cases hco
  | .box _ _,  hco, _,  _,  _ => by cases hco

private theorem rel_refl_of_concreteObservable {sig : PrimSig} {ρ : String → Type}
    {Rvar : ∀ x, ρ x → ρ x → Prop} {Rbox : BoxRel (sig := sig) ρ ρ} :
    ∀ {τ : RTy sig}, τ.concreteObservable = true → ∀ (v : SemTy ρ τ), Rel Rvar Rbox τ v v
  | .int,      _,   _  => rfl
  | .bool,     _,   _  => rfl
  | .base _,   _,   _  => rfl
  | .pair _ _, hco, v  => by
      simp only [RTy.concreteObservable, Bool.and_eq_true] at hco
      exact ⟨rel_refl_of_concreteObservable hco.1 v.1, rel_refl_of_concreteObservable hco.2 v.2⟩
  | .sum _ _,  hco, s  => by
      simp only [RTy.concreteObservable, Bool.and_eq_true] at hco
      cases s
      · exact rel_refl_of_concreteObservable hco.1 _
      · exact rel_refl_of_concreteObservable hco.2 _
  | .list a,   hco, xs => by
      have hsub : ∀ (l : List (SemTy ρ a)), ListRel (Rel Rvar Rbox a) l l := by
        intro l
        induction l with
        | nil => exact .nil
        | cons x _ ih => exact .cons (rel_refl_of_concreteObservable (τ := a) hco x) ih
      exact hsub xs
  | .tvar _,   hco, _  => by cases hco
  | .arr _ _,  hco, _  => by cases hco
  | .box _ _,  hco, _  => by cases hco

/-- Every first-order observer `Eff → σ` (`σ.concreteObservable = true`) is automatically
    accepted by the diagonal `CapEnvPreserves` relation for arbitrary `P`. -/
theorem capEnv_accepts_first_order_observer
    {sig : PrimSig} {Ext Res : Type} (fallback : String → Type)
    (P : Effect.Eff Ext Res → Prop)
    {σ : RTy sig} (hσ : σ.concreteObservable = true)
    (obs : Effect.Eff Ext Res → SemTy (effTypeEnv Ext Res fallback) σ) :
    Rel (effVarRel fallback (fun a b => a = b ∧ P a)) (fun _ _ inner => inner)
      (.arr (.tvar "Eff") σ) obs obs := by
  intro a b hab
  have h := (effVarRel_eff fallback (fun a b => a = b ∧ P a) a b).mp hab
  rw [h.1]
  exact rel_refl_of_concreteObservable hσ (obs b)

/-- Explicit capability-swap non-interference: if environments `γ₁` and `γ₂` are related by
    `RelEnv (effVarRel fallback R) (fun _ _ inner => inner) γ₁ γ₂`—meaning pure inputs are equal,
    `"Eff"` capabilities/combinators vary within `R` (arbitrarily when `R := fun _ _ => True` and
    no `"Eff"` observer is in `Γ`, or preserving any observer `d : Eff → Int` via
    `R p₁ p₂ → d p₁ = d p₂`)—then any concrete observable output `σ` of `build` is unchanged. -/
theorem parametric_capability_noninterference
    {sig : PrimSig} {Ext Res : Type} {pol : BoundaryPolicy} {m : Mod} {Γ : List (RTy sig)}
    (fallback : String → Type)
    (R : Effect.Eff Ext Res → Effect.Eff Ext Res → Prop)
    {σ : RTy sig} (hObs : σ.concreteObservable = true)
    (build : Term sig pol m Γ σ)
    (γ₁ γ₂ : SemEnv (effTypeEnv Ext Res fallback) Γ)
    (hEnv : RelEnv (effVarRel fallback R) (fun _ _ inner => inner) γ₁ γ₂) :
    denote (ρ := effTypeEnv Ext Res fallback) build γ₁ =
    denote (ρ := effTypeEnv Ext Res fallback) build γ₂ := by
  let Rbox : BoxRel (sig := sig) (effTypeEnv Ext Res fallback) (effTypeEnv Ext Res fallback) :=
    fun _ _ inner => inner
  have hResp : RespectsRel (effVarRel fallback R) Rbox build :=
    AllGates.mono (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ _ _ h => h)
      build (AllGates.trivial build)
  exact rel_eq_of_concreteObservable hObs
    (fundamental_theorem (effVarRel fallback R) Rbox build hResp γ₁ γ₂ hEnv)

end Residual
