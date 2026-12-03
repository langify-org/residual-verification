import Residual.Kernel.RefTy
import Residual.Kernel.Boundary
import Residual.Kernel.Affine
import Residual.Kernel.Effect

/-!
  Residual/Audit/KernelCounterexamples.lean
  ============================================
  Machine-checked counterexamples for `Residual/Kernel/*`:
    1. `flat_collapse_erases_shape_unsound` (`RefTy`)
    2. `open_intro_allows_forgery` (`Boundary`)
    3. `negative_seal_cannot_be_erasable_refinement` (`RefTy × Boundary`)
    4. `array_isArray_breaks_list_naturality` (`Boundary`)
    5. `reusable_closure_capture_double_charges` (`Affine`)
    6. `interruptible_bracket_semantics_leaks` & `release_before_acquire_breaks_prefixSafe` (`Effect`)

  Layer: `Audit` (isolates counterexample witnesses and alternative broken semantics).
-/

namespace Residual.Audit

/-- Collapsing `(num, [range]) ⊓ (other, [])` to `(num, [range])` violates intersection soundness. -/
theorem flat_collapse_erases_shape_unsound :
    ∃ (V S R : Type) (SS : ShapeSystem V S) (RS : RefSystem V R)
      (v : V) (τ₁ τ₂ : RefTy S R),
      HasRefTy SS RS v τ₁ ∧ ¬ HasRefTy SS RS v τ₂ ∧ ¬ HasRefTy SS RS v (τ₁.meet SS τ₂) := by
  let SS : ShapeSystem Bool (Bool → Prop) :=
    { hasShape := fun v s => s v
      meet := fun s₁ s₂ v => s₁ v ∧ s₂ v
      hasShape_meet := fun _ _ _ => Iff.rfl }
  let RS : RefSystem Bool Unit := { satisfies := fun _ _ => True }
  let τ₁ : RefTy (Bool → Prop) Unit := ⟨fun b => b = true, [()]⟩
  let τ₂ : RefTy (Bool → Prop) Unit := ⟨fun b => b = false, []⟩
  refine ⟨Bool, Bool → Prop, Unit, SS, RS, true, τ₁, τ₂, ⟨rfl, fun _ _ => trivial⟩, ?_, ?_⟩
  · rintro ⟨h, _⟩; cases h
  · rintro ⟨⟨_, h2⟩, _⟩; cases h2

/-- Allowing unrestricted `canIntro` lets `"attacker"` mint `-1` violating `n > 0`. -/
theorem open_intro_allows_forgery :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ _ => true }
    let P : ∀ τ, SemTy (fun _ => Int) τ → Prop :=
      fun τ v => match τ, v with | .int, n => n > 0 | _, _ => True
    ∃ (e : Term pol "attacker" [] (.box "Positive" .int)),
      OwnerGatesValid "Positive" "owner" P e ∧
      ¬ P .int (denote (ρ := fun _ => Int) (τ := .box "Positive" .int) e ()) := by
  refine ⟨.wrap "Positive" rfl (.litInt (-1)), ?_, ?_⟩
  · dsimp [OwnerGatesValid, AllGates]
    exact ⟨trivial, fun h => absurd h (by decide)⟩
  · show ¬ ((-1 : Int) > 0); omega

/-- Placing a Negative Seal in erasable `RefTy.refs` instead of an opaque `.box` exposes the
    underlying shape via `eraseRef_sound`, letting `"app"` (`≠ "runner"`) distinguish `1 ≠ 2`. -/
theorem negative_seal_cannot_be_erasable_refinement :
    let SS : ShapeSystem Int (Int → Prop) :=
      { hasShape := fun v s => s v
        meet := fun s₁ s₂ v => s₁ v ∧ s₂ v
        hasShape_meet := fun _ _ _ => Iff.rfl }
    let RS : RefSystem Int Tag := { satisfies := fun _ _ => True }
    let badSecretTy : RefTy (Int → Prop) Tag := ⟨fun _ => True, ["Secret"]⟩
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }
    HasRefTy SS RS (1 : Int) badSecretTy ∧
    HasRefTy SS RS (2 : Int) badSecretTy ∧
    SS.hasShape (1 : Int) badSecretTy.shape ∧
    SS.hasShape (2 : Int) badSecretTy.shape ∧
    ("app" : Mod) ≠ "runner" ∧
    ∃ (f : Term pol "app" [] (.arr .int .int)),
      denote (ρ := fun _ => Int) f () 1 ≠ denote (ρ := fun _ => Int) f () 2 := by
  intro SS RS badSecretTy pol
  have h1 : HasRefTy SS RS (1 : Int) badSecretTy := ⟨trivial, fun _ _ => trivial⟩
  have h2 : HasRefTy SS RS (2 : Int) badSecretTy := ⟨trivial, fun _ _ => trivial⟩
  exact ⟨h1, h2, eraseRef_sound SS RS 1 badSecretTy h1, eraseRef_sound SS RS 2 badSecretTy h2,
         by decide, .lam (.var .here), by decide⟩

/-- Runtime `Array.isArray` inspection violates list naturality `(g xs).map h = g (xs.map h)`. -/
theorem array_isArray_breaks_list_naturality :
    ∃ (g_Int : List Int → List Int) (g_List : List (List Int) → List (List Int))
      (h : Int → List Int) (xs : List Int),
      (g_Int xs).map h ≠ g_List (xs.map h) :=
  ⟨fun l => l, fun _ => [], fun n => [n], [1], by decide⟩

/-- Capturing a `Once` token inside a reusable closure evaluates to `[42, 42]` (count = 2)
    and is rejected by `Affine.HasAType` under every type `τ`. -/
def doubleChargeBug : Affine.AExpr :=
  .letIn (.tok 42)
    (.letIn (.lam (.consume (.var 1)))
      (.pair (.app (.var 0) (.lit 0)) (.app (.var 0) (.lit 0))))

theorem reusable_closure_capture_double_charges :
    Affine.evalT 10 [] doubleChargeBug = some (.vPair (.vInt 1) (.vInt 1), [42, 42]) ∧
    ([42, 42] : List Affine.TokId).count 42 = 2 ∧
    ∀ τ, ¬ Affine.HasAType [] doubleChargeBug τ := by
  refine ⟨rfl, rfl, ?_⟩
  intro τ hTy
  cases hTy with
  | letIn hTok hRest _ =>
    cases hTok
    cases hRest with
    | letIn hLam _ _ =>
      cases hLam with
      | lam _ _ hCap _ =>
        have h0 := hCap 0 .once rfl rfl
        simp [Affine.maxUses] at h0

/-! ### Buggy Alternative Operational Semantics (`InterruptibleExec`) vs. `Effect.Exec` -/

/-- Alternative operational semantics identical to `Effect.Exec` except that cancellation
    inside `bracket` skips `.release r` (`bracket_cancel_skip_release`). -/
inductive InterruptibleExec {Ext Res : Type} :
    Effect.Eff Ext Res → Effect.Outcome → List (Effect.Event Ext Res) → Prop where
  | ext_cancel {name} : InterruptibleExec (.ext name) .cancelled [.ext name]
  | bracket_run {r u out tr_u} :
      InterruptibleExec u out tr_u →
      InterruptibleExec (.bracket r u) out ([.acquire r] ++ tr_u ++ [.release r])
  | bracket_cancel_skip_release {r u tr_u} :
      InterruptibleExec u .cancelled tr_u →
      InterruptibleExec (.bracket r u) .cancelled ([.acquire r] ++ tr_u)

/-- Side-by-side semantic comparison on `.bracket "dbConn" (.ext "stripe.charge")`:
    `InterruptibleExec` leaks `"dbConn"` on cancellation, whereas `Effect.Exec` preserves
    `Balanced ∧ PrefixSafe` on every execution. -/
theorem interruptible_bracket_semantics_leaks :
    let prog : Effect.Eff String String := .bracket "dbConn" (.ext "stripe.charge")
    (∃ tr, InterruptibleExec prog .cancelled tr ∧ ¬ Effect.Balanced tr) ∧
    (∀ out tr, Effect.Exec prog out tr → Effect.Balanced tr ∧ Effect.PrefixSafe tr) := by
  intro prog
  refine ⟨⟨[.acquire "dbConn", .ext "stripe.charge"],
           .bracket_cancel_skip_release .ext_cancel, ?_⟩,
          fun _ _ hexec => Effect.effect_resource_conservation hexec⟩
  intro hb
  have h := hb "dbConn"
  simp at h

/-- Releasing before acquiring satisfies `Balanced` (`1 = 1`) yet violates `PrefixSafe`. -/
theorem release_before_acquire_breaks_prefixSafe :
    Effect.Balanced (Ext := String) (Res := String) [.release "dbConn", .acquire "dbConn"] ∧
    ¬ Effect.PrefixSafe (Ext := String) (Res := String) [.release "dbConn", .acquire "dbConn"] := by
  refine ⟨fun r => ?_, ?_⟩
  · by_cases h : r = "dbConn"
    · subst h; simp
    · simp only [List.count_cons, List.count_nil]
      simp [show (Effect.Event.acquire (Ext := String) "dbConn" == Effect.Event.acquire r) = false by simp [Ne.symm h],
            show (Effect.Event.release (Ext := String) "dbConn" == Effect.Event.release r) = false by simp [Ne.symm h]]
  · intro hp
    have h := hp [.release "dbConn"] ⟨[.acquire "dbConn"], rfl⟩ "dbConn"
    simp at h

end Residual.Audit
