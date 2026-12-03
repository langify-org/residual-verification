import Residual.Bridge.EffectBridge

/-!
  Residual/Audit/BridgeCounterexamples.lean
  ============================================
  Machine-checked single-hypothesis-drop counterexamples for `Residual/Bridge/*`.

  Audited hypothesis mapping (each row drops/violates the stated condition while preserving
  the remaining hypotheses of the target theorem; only the rows listed here are claimed):

  | Bridge Theorem | Dropped / Violated Hypothesis | Counterexample Theorem |
  |---|---|---|
  | `parametric_capability_external_cert` | Drop `CapEnvPreserves` (inject unguarded `.ext` capability) | `unguarded_capability_breaks_external_containment` |

  Layer: `Audit` (isolates counterexample witnesses for `Bridge/`).
-/

namespace Residual.Audit

/-! ### 1. `EffectBridge`: Dropping `CapEnvPreserves` Breaks External Containment -/

/-- Dropping `CapEnvPreserves` in `parametric_capability_external_cert` (by injecting an
    unguarded constructor `0 ↦ .ext "rm_rf"` outside `allowedPool := ["db.save"]`) allows
    `build` to emit an unauthorized runtime `.ext "rm_rf"` event even when `allowedPool`
    satisfies `extValid`. -/
theorem unguarded_capability_breaks_external_containment :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => false, canElim := fun _ _ => false }
    let ρ := effTypeEnv String String (fun _ => Int)
    let allowedPool : List String := ["db.save"]
    let extValid : String → Prop := fun s => s = "db.save"
    let rawCap : Int → Effect.Eff String String := fun _ => .ext "rm_rf"
    let γ : SemEnv ρ [.arr .int (.tvar "Eff")] := (rawCap, ())
    let build : Term pol "app" [.arr .int (.tvar "Eff")] (.tvar "Eff") :=
      .app (.var .here) (.litInt 0)
    AllHold extValid allowedPool ∧
    ¬ CapEnvPreserves (fun _ => Int)
        (fun p => ∀ name ∈ Effect.declaredExts p, name ∈ allowedPool) γ ∧
    ∃ out tr,
      Effect.Exec (denote (ρ := ρ) build γ) out tr ∧
      Effect.Event.ext "rm_rf" ∈ tr ∧
      ¬ extValid "rm_rf" := by
  intro pol ρ allowedPool extValid rawCap γ build
  refine ⟨?_, ?_, .ok, [.ext "rm_rf"], Effect.Exec.ext_run, List.mem_cons_self .., by decide⟩
  · intro a ha; exact List.mem_singleton.mp ha
  · intro hCap
    have h0 := hCap.1 (0 : Int) (0 : Int) rfl
    have hIn : "rm_rf" ∈ allowedPool :=
      ((effVarRel_eff (fun _ => Int) _ _ _).mp h0).2 "rm_rf" (List.mem_cons_self ..)
    simp [allowedPool] at hIn

end Residual.Audit
