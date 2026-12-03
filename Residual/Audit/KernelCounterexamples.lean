import Residual.Kernel.RefTy
import Residual.Kernel.Boundary
import Residual.Kernel.Affine
import Residual.Kernel.Effect

/-!
  Residual/Audit/KernelCounterexamples.lean
  ============================================
  Machine-checked single-hypothesis-drop counterexamples for `Residual/Kernel/*`.

  Audited hypothesis mapping (each row drops/violates the stated condition while preserving
  the remaining hypotheses of the target theorem; only the rows listed here are claimed):

  | Target Theorem | Dropped / Violated Hypothesis | Counterexample Theorem |
  |---|---|---|
  | `hasRefTy_meet` | `flatCollapseMeet` dropping `SS.meet` on `shape` | `flat_collapse_erases_shape_unsound` |
  | `positive_seal_integrity` | Drop `hIntroOnlyOwner` (keep `OwnerGatesValid`) | `open_intro_allows_forgery` |
  | `positive_seal_integrity` | Drop `OwnerGatesValid` (keep `hIntroOnlyOwner`) | `unchecked_owner_gate_violates_seal` |
  | `positive_seal_family_integrity` | Drop `hIntroOwner` on dependency tag `"Actor"` (keep `"Task"` owner & `OwnerGatesValidFamily`) | `multi_brand_unowned_dep_breaks_dependent_seal` |
  | `secret_cannot_leak_to_int` | Drop `hElimOnlyRunner` (keep `m ≠ runner`) | `open_elim_leaks_secret` |
  | `secret_cannot_leak_to_int` | Drop `m ≠ runner` (keep `hElimOnlyRunner`) | `runner_module_can_observe_secret` |
  | `declassification_noninterference` | Drop `hElimOnlyRunner` (keep `m ≠ runner`, `hDeclass`, `hPub`) | `declass_open_elim_breaks_noninterference` |
  | `declassification_noninterference` | Drop `m ≠ runner` (keep `hElimOnlyRunner`, `hDeclass`, `hPub`) | `declass_runner_module_breaks_noninterference` |
  | `declassification_noninterference` | Drop `hDeclass` (keep `hElimOnlyRunner`, `m ≠ runner`, `hPub`) | `declass_unfaithful_declassifier_breaks` |
  | `declassification_noninterference` | Drop `hPub` (keep `hElimOnlyRunner`, `m ≠ runner`, `hDeclass`) | `declass_unrelated_secrets_break` |
  | `bisealed_adt_representation_independence` | Drop `hIntro` (keep `hElim`, `m ≠ owner`, `hOpRel`, `hxRel`) | `bisealed_open_intro_breaks_rep_indep` |
  | `bisealed_adt_representation_independence` | Drop `hElim` (keep `hIntro`, `m ≠ owner`, `hOpRel`, `hxRel`) | `bisealed_open_elim_breaks_rep_indep` |
  | `bisealed_adt_representation_independence` | Drop `m ≠ owner` (keep `hIntro`, `hElim`, `hOpRel`, `hxRel`) | `bisealed_owner_module_breaks_rep_indep` |
  | `free_theorem_list_naturality` | Add runtime `headIsArray` type reflection (`ReflectProg`) | `runtime_isList_breaks_list_naturality` |
  | `affine_no_double_consume` | Drop closure `Once`-capture check (`hCap`) | `reusable_closure_capture_double_charges` |
  | `effect_resource_conservation` | Drop uninterruptible `bracket` release (`[P]`) | `interruptible_bracket_semantics_leaks` |
  | `effect_resource_conservation` | Drop `PrefixSafe` from `Balanced ∧ PrefixSafe` | `release_before_acquire_breaks_prefixSafe` |

  Layer: `Audit` (isolates counterexample witnesses and alternative broken semantics).
-/

namespace Residual.Audit

/-! ### 1. `RefTy`: Intersection Soundness -/

/-- Buggy "flat collapse" intersection operator that keeps `τ₁.shape` instead of taking
    `SS.meet τ₁.shape τ₂.shape`. -/
def flatCollapseMeet {S R : Type} (τ₁ τ₂ : RefTy S R) : RefTy S R where
  shape := τ₁.shape
  refs  := τ₁.refs ++ τ₂.refs

/-- `flatCollapseMeet` accepts `v` even when `¬ HasRefTy SS RS v τ₂`, violating intersection
    soundness, whereas `RefTy.meet` rejects `v`. -/
theorem flat_collapse_erases_shape_unsound :
    ∃ (V S R : Type) (SS : ShapeSystem V S) (RS : RefSystem V R)
      (v : V) (τ₁ τ₂ : RefTy S R),
      HasRefTy SS RS v τ₁ ∧
      ¬ HasRefTy SS RS v τ₂ ∧
      HasRefTy SS RS v (flatCollapseMeet τ₁ τ₂) ∧
      ¬ HasRefTy SS RS v (τ₁.meet SS τ₂) := by
  let SS : ShapeSystem Bool (Bool → Prop) :=
    { hasShape := fun v s => s v
      meet := fun s₁ s₂ v => s₁ v ∧ s₂ v
      hasShape_meet := fun _ _ _ => Iff.rfl }
  let RS : RefSystem Bool Unit := { satisfies := fun _ _ => True }
  let τ₁ : RefTy (Bool → Prop) Unit := ⟨fun b => b = true, [()]⟩
  let τ₂ : RefTy (Bool → Prop) Unit := ⟨fun b => b = false, []⟩
  refine ⟨Bool, Bool → Prop, Unit, SS, RS, true, τ₁, τ₂,
          ⟨rfl, fun _ _ => trivial⟩, ?_, ⟨rfl, fun _ _ => trivial⟩, ?_⟩
  · rintro ⟨h, _⟩; cases h
  · rintro ⟨⟨_, h2⟩, _⟩; cases h2

/-! ### 2. `Boundary`: Positive Seal Hypotheses (`hIntroOnlyOwner`, `OwnerGatesValid`) -/

/-- Dropping `hIntroOnlyOwner` (while keeping `OwnerGatesValid`) lets `"attacker"` mint `-1`. -/
theorem open_intro_allows_forgery :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ _ => true }
    let P : ∀ τ : RTy PrimSig.empty, SemTy (fun _ => Int) τ → Prop :=
      fun τ v => match τ, v with | .int, n => n > 0 | _, _ => True
    ∃ (e : Term PrimSig.empty pol "attacker" [] (.box "Positive" .int)),
      OwnerGatesValid "Positive" "owner" P e ∧
      ¬ P .int (denote (ρ := fun _ => Int) (τ := .box "Positive" .int) e ()) := by
  refine ⟨.wrap "Positive" rfl (.litInt (-1)), ?_, ?_⟩
  · dsimp [OwnerGatesValid, AllGates]
    exact ⟨trivial, fun h => absurd h (by decide)⟩
  · show ¬ ((-1 : Int) > 0); omega

/-- Dropping `OwnerGatesValid` (while keeping `hIntroOnlyOwner`) lets `"owner"` mint `-1`. -/
theorem unchecked_owner_gate_violates_seal :
    let pol : BoundaryPolicy := { canIntro := fun _ m => m == "owner", canElim := fun _ _ => true }
    let P : ∀ τ : RTy PrimSig.empty, SemTy (fun _ => Int) τ → Prop :=
      fun τ v => match τ, v with | .int, n => n > 0 | _, _ => True
    (∀ mod, pol.canIntro "Positive" mod = true → mod = "owner") ∧
    ∃ (e : Term PrimSig.empty pol "owner" [] (.box "Positive" .int)),
      ¬ P .int (denote (ρ := fun _ => Int) (τ := .box "Positive" .int) e ()) := by
  refine ⟨fun mod h => by simpa using h, .wrap "Positive" rfl (.litInt (-1)), ?_⟩
  show ¬ ((-1 : Int) > 0); omega

/-- Dropping `hIntroOwner` on a dependency tag `"Actor"` (while keeping `hIntroOwner` on `"Task"`
    and valid `OwnerGatesValidFamily` on `"task"`'s dependent `wrap` gate) lets `"task"` mint
    an invalid `"Task"` from a forged `"Actor"` (`-1`), violating `positive_seal_family_integrity`. -/
theorem multi_brand_unowned_dep_breaks_dependent_seal :
    let pol : BoundaryPolicy :=
      { canIntro := fun tag m => if tag == "Task" then m == "task" else true
        canElim  := fun _ _ => true }
    let ownerOf : Tag → Option Mod :=
      fun tag => if tag == "Actor" then some "auth"
                 else if tag == "Task" then some "task"
                 else none
    let Ps : Tag → ∀ τ : RTy PrimSig.empty, SemTy (fun _ => Int) τ → Prop :=
      fun _ τ v => match τ, v with | .int, n => n > 0 | _, _ => True
    (∀ mod, pol.canIntro "Task" mod = true → mod = "task") ∧
    ∃ (e : Term PrimSig.empty pol "task" [] (.box "Task" .int)),
      OwnerGatesValidFamily (ρ := fun _ => Int) ownerOf Ps e ∧
      ¬ Ps "Task" .int (denote (ρ := fun _ => Int) (τ := .box "Task" .int) e ()) := by
  intro pol ownerOf Ps
  let forged : Term PrimSig.empty pol "task" [] (.box "Actor" .int) :=
    .wrap "Actor" (by decide) (.litInt (-1))
  let body : Term PrimSig.empty pol "task" [] (.box "Task" .int) :=
    .app (.lam (.wrap "Task" (by decide) (.unwrap "Actor" rfl (.var .here)))) forged
  refine ⟨fun mod h => by simpa [pol] using h, body, ?_, ?_⟩
  · dsimp [body, forged, OwnerGatesValidFamily, AllGates]
    refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, trivial, ?_⟩
    · intro _ γ hγ
      rcases γ with ⟨(n : Int), ⟨⟩⟩
      simpa [trackedPreds, ownerOf, Ps, denote, lookup] using hγ.1.2.1
    · intro hbad; simp [ownerOf] at hbad
  · show ¬ ((-1 : Int) > 0); omega

/-! ### 3. `Boundary`: Negative Seal Hypotheses (`hElimOnlyRunner`, `m ≠ runner`) -/

/-- Dropping `hElimOnlyRunner` (while keeping `"app" ≠ "runner"`) lets `"app"` unwrap a concrete
    `Box "Secret" .int` and distinguish `1 ≠ 2`. -/
theorem open_elim_leaks_secret :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ _ => true }
    ("app" : Mod) ≠ "runner" ∧
    ∃ (f : Term PrimSig.empty pol "app" [] (.arr (.box "Secret" .int) .int)),
      denote (ρ := fun _ => Int) f () 1 ≠ denote (ρ := fun _ => Int) f () 2 :=
  ⟨by decide, .lam (.unwrap "Secret" rfl (.var .here)), by decide⟩

/-- Dropping `m ≠ runner` (while keeping `hElimOnlyRunner`) lets `"runner"` unwrap
    `Box "Secret" .int` and distinguish `1 ≠ 2`. -/
theorem runner_module_can_observe_secret :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }
    (∀ mod, pol.canElim "Secret" mod = true → mod = "runner") ∧
    ∃ (f : Term PrimSig.empty pol "runner" [] (.arr (.box "Secret" .int) .int)),
      denote (ρ := fun _ => Int) f () 1 ≠ denote (ρ := fun _ => Int) f () 2 :=
  ⟨fun mod h => by simpa using h, .lam (.unwrap "Secret" rfl (.var .here)), by decide⟩

/-- Dropping `hElimOnlyRunner` in `declassification_noninterference` (while keeping `"app" ≠ "runner"`,
    `hDeclass`, and `hPub`) lets `"app"` bypass `d` and unwrap `Box "Secret" .int` directly. -/
theorem declass_open_elim_breaks_noninterference :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ _ => true }
    let PublicEq : Int → Int → Prop := fun _ _ => True
    let d : Int → Int := fun _ => 0
    ("app" : Mod) ≠ "runner" ∧
    (∀ x₁ x₂, PublicEq x₁ x₂ → d x₁ = d x₂) ∧
    PublicEq 1 2 ∧
    ∃ (client : Term PrimSig.empty pol "app" []
        (.arr (.arr (.box "Secret" .int) .int) (.arr (.box "Secret" .int) .int))),
      denote (ρ := fun _ => Int) client () d 1 ≠
      denote (ρ := fun _ => Int) client () d 2 :=
  ⟨by decide, fun _ _ _ => rfl, trivial,
   .lam (.lam (.unwrap "Secret" rfl (.var .here))), by decide⟩

/-- Dropping `m ≠ runner` in `declassification_noninterference` (while keeping `hElimOnlyRunner`,
    `hDeclass`, and `hPub`) lets `"runner"` bypass `d` and unwrap `Box "Secret" .int` directly. -/
theorem declass_runner_module_breaks_noninterference :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }
    let PublicEq : Int → Int → Prop := fun _ _ => True
    let d : Int → Int := fun _ => 0
    (∀ mod, pol.canElim "Secret" mod = true → mod = "runner") ∧
    (∀ x₁ x₂, PublicEq x₁ x₂ → d x₁ = d x₂) ∧
    PublicEq 1 2 ∧
    ∃ (client : Term PrimSig.empty pol "runner" []
        (.arr (.arr (.box "Secret" .int) .int) (.arr (.box "Secret" .int) .int))),
      denote (ρ := fun _ => Int) client () d 1 ≠
      denote (ρ := fun _ => Int) client () d 2 :=
  ⟨fun mod h => by simpa using h, fun _ _ _ => rfl, trivial,
   .lam (.lam (.unwrap "Secret" rfl (.var .here))), by decide⟩

/-- Dropping `hDeclass` in `declassification_noninterference` (while keeping `hElimOnlyRunner`,
    `"app" ≠ "runner"`, and `hPub`) lets `"app"` call an unfaithful `d := id` to distinguish `1 ≠ 2`. -/
theorem declass_unfaithful_declassifier_breaks :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }
    let PublicEq : Int → Int → Prop := fun _ _ => True
    let d : Int → Int := fun x => x
    (∀ mod, pol.canElim "Secret" mod = true → mod = "runner") ∧
    ("app" : Mod) ≠ "runner" ∧
    PublicEq 1 2 ∧
    ∃ (client : Term PrimSig.empty pol "app" []
        (.arr (.arr (.box "Secret" .int) .int) (.arr (.box "Secret" .int) .int))),
      denote (ρ := fun _ => Int) client () d 1 ≠
      denote (ρ := fun _ => Int) client () d 2 :=
  ⟨fun mod h => by simpa using h, by decide, trivial,
   .lam (.lam (.app (.var (.there .here)) (.var .here))), by decide⟩

/-- Dropping `hPub` in `declassification_noninterference` (while keeping `hElimOnlyRunner`,
    `"app" ≠ "runner"`, and `hDeclass`) distinguishes inputs `1` and `2` outside `PublicEq`. -/
theorem declass_unrelated_secrets_break :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }
    let PublicEq : Int → Int → Prop := fun a b => a = b
    let d : Int → Int := fun x => x
    (∀ mod, pol.canElim "Secret" mod = true → mod = "runner") ∧
    ("app" : Mod) ≠ "runner" ∧
    (∀ x₁ x₂, PublicEq x₁ x₂ → d x₁ = d x₂) ∧
    ¬ PublicEq 1 2 ∧
    ∃ (client : Term PrimSig.empty pol "app" []
        (.arr (.arr (.box "Secret" .int) .int) (.arr (.box "Secret" .int) .int))),
      denote (ρ := fun _ => Int) client () d 1 ≠
      denote (ρ := fun _ => Int) client () d 2 :=
  ⟨fun mod h => by simpa using h, by decide, fun _ _ h => h, by decide,
   .lam (.lam (.app (.var (.there .here)) (.var .here))), by decide⟩

/-! ### 4. `Boundary`: Bi-Sealed ADT Hypotheses (`hIntro`, `hElim`, `m ≠ owner`) -/

@[reducible] private def shiftedRel :
    ∀ τ' : RTy PrimSig.empty, SemTy (fun _ => Int) τ' → SemTy (fun _ => Int) τ' → Prop
  | .int, v₁, v₂ => v₁ = v₂ + 1000
  | _,    v₁, v₂ => v₁ = v₂

/-- Dropping `hIntro` (while keeping `hElim`, `"app" ≠ "owner"`, `hOpRel`, and `hxRel`) lets
    `"app"` forge an unshifted `wrap "Counter" 0`, breaking `bisealed_adt_representation_independence`. -/
theorem bisealed_open_intro_breaks_rep_indep :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => true, canElim := fun _ m => m == "owner" }
    let op₁ : Int → Int := fun a => a - 1000
    let op₂ : Int → Int := fun a => a
    (∀ mod, pol.canElim "Counter" mod = true → mod = "owner") ∧
    ("app" : Mod) ≠ "owner" ∧
    (∀ a₁ a₂, shiftedRel .int a₁ a₂ → op₁ a₁ = op₂ a₂) ∧
    shiftedRel .int 1000 0 ∧
    ∃ (client : Term PrimSig.empty pol "app" []
        (.arr (.arr (.box "Counter" .int) .int) (.arr (.box "Counter" .int) .int))),
      denote (ρ := fun _ => Int) client () op₁ 1000 ≠
      denote (ρ := fun _ => Int) client () op₂ 0 := by
  intro pol op₁ op₂
  refine ⟨fun mod h => by simpa [pol] using h, by decide,
          fun (a₁ : Int) (a₂ : Int) (h : a₁ = a₂ + 1000) => by dsimp [op₁, op₂]; omega,
          rfl,
          .lam (.lam (.app (.var (.there .here)) (.wrap "Counter" rfl (.litInt 0)))),
          by decide⟩

/-- Dropping `hElim` (while keeping `hIntro`, `"app" ≠ "owner"`, `hOpRel`, and `hxRel`) lets
    `"app"` unwrap `Box "Counter" .int` directly, breaking `bisealed_adt_representation_independence`. -/
theorem bisealed_open_elim_breaks_rep_indep :
    let pol : BoundaryPolicy := { canIntro := fun _ m => m == "owner", canElim := fun _ _ => true }
    let op₁ : Int → Int := fun a => a - 1000
    let op₂ : Int → Int := fun a => a
    (∀ mod, pol.canIntro "Counter" mod = true → mod = "owner") ∧
    ("app" : Mod) ≠ "owner" ∧
    (∀ a₁ a₂, shiftedRel .int a₁ a₂ → op₁ a₁ = op₂ a₂) ∧
    shiftedRel .int 1000 0 ∧
    ∃ (client : Term PrimSig.empty pol "app" []
        (.arr (.arr (.box "Counter" .int) .int) (.arr (.box "Counter" .int) .int))),
      denote (ρ := fun _ => Int) client () op₁ 1000 ≠
      denote (ρ := fun _ => Int) client () op₂ 0 := by
  intro pol op₁ op₂
  refine ⟨fun mod h => by simpa [pol] using h, by decide,
          fun (a₁ : Int) (a₂ : Int) (h : a₁ = a₂ + 1000) => by dsimp [op₁, op₂]; omega,
          rfl,
          .lam (.lam (.unwrap "Counter" rfl (.var .here))),
          by decide⟩

/-- Dropping `m ≠ owner` (while keeping `hIntro`, `hElim`, `hOpRel`, and `hxRel`) lets `"owner"`
    unwrap `Box "Counter" .int` directly, distinguishing `1000 ≠ 0`. -/
theorem bisealed_owner_module_breaks_rep_indep :
    let pol : BoundaryPolicy :=
      { canIntro := fun _ m => m == "owner", canElim := fun _ m => m == "owner" }
    let op₁ : Int → Int := fun a => a - 1000
    let op₂ : Int → Int := fun a => a
    (∀ mod, pol.canIntro "Counter" mod = true → mod = "owner") ∧
    (∀ mod, pol.canElim "Counter" mod = true → mod = "owner") ∧
    (∀ a₁ a₂, shiftedRel .int a₁ a₂ → op₁ a₁ = op₂ a₂) ∧
    shiftedRel .int 1000 0 ∧
    ∃ (client : Term PrimSig.empty pol "owner" []
        (.arr (.arr (.box "Counter" .int) .int) (.arr (.box "Counter" .int) .int))),
      denote (ρ := fun _ => Int) client () op₁ 1000 ≠
      denote (ρ := fun _ => Int) client () op₂ 0 := by
  intro pol op₁ op₂
  refine ⟨fun mod h => by simpa [pol] using h, fun mod h => by simpa [pol] using h,
          fun (a₁ : Int) (a₂ : Int) (h : a₁ = a₂ + 1000) => by dsimp [op₁, op₂]; omega,
          rfl,
          .lam (.lam (.unwrap "Counter" rfl (.var .here))),
          by decide⟩

/-! ### 5. `Boundary`: Runtime Type Inspection (`headIsArray`) Breaks List Naturality -/

inductive DynVal where
  | int  (n : Int)
  | list (xs : List DynVal)

def DynVal.isArray : DynVal → Bool
  | .int _  => false
  | .list _ => true

inductive ReflectCond where
  | headIsArray

/-- Minimal list calculus extending identity/empty lists with runtime `Array.isArray(xs[0])`. -/
inductive ReflectProg where
  | var
  | nil
  | ite (c : ReflectCond) (t f : ReflectProg)

def evalReflect : ReflectProg → List DynVal → List DynVal
  | .var, xs => xs
  | .nil, _  => []
  | .ite .headIsArray t f, xs =>
      match xs with
      | hd :: _ => if hd.isArray then evalReflect t xs else evalReflect f xs
      | []      => evalReflect f xs

/-- Evaluating the single program `xs.length > 0 && Array.isArray(xs[0]) ? [] : xs`
    at `[1]` vs. `[[1]]` breaks `(eval p xs).map h = eval p (xs.map h)`. -/
theorem runtime_isList_breaks_list_naturality :
    let badProg : ReflectProg := .ite .headIsArray .nil .var
    let h : DynVal → DynVal := fun v => .list [v]
    let xs : List DynVal := [.int 1]
    (evalReflect badProg xs).map h ≠ evalReflect badProg (xs.map h) := by
  intro badProg h xs heq; cases heq

/-! ### 6. `Affine`: Reusable Closure Capturing `Once` Double-Charges -/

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

/-! ### 7. `Effect`: `InterruptibleExec` vs. `Effect.Exec` & `PrefixSafe` -/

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
