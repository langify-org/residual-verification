import Residual.Bridge.EffectBridge
import Residual.Bridge.ModularBoundary

/-!
  Residual/Audit/BridgeCounterexamples.lean
  ============================================
  Machine-checked single-hypothesis-drop counterexamples and non-extension witnesses
  for `Residual/Bridge/*`.

  ### 1. Single-Hypothesis-Drop Counterexamples (Soundness Necessity)
  Each row drops or weakens the stated hypothesis while preserving all remaining hypotheses
  of the target theorem (only the rows listed here are claimed):

  | Bridge Theorem | Dropped / Weakened Hypothesis | Counterexample Theorem |
  |---|---|---|
  | `parametric_capability_external_cert` | Drop `CapEnvPreserves` (inject unguarded `.ext` capability) | `unguarded_capability_breaks_external_containment` |
  | `parametric_capability_noninterference` | Drop `hObs` (`σ = .tvar "Eff"`) | `eff_typed_output_breaks_capability_noninterference` |
  | `dag_negative_seal_noninterference` | Drop `hFO` (`σ = .box "Secret" .int` on 1-node `ModuleDAG`) | `dag_box_typed_output_breaks_noninterference` |
  | `dag_negative_seal_noninterference` | Weaken `hNoRunner` from `Reachable` to root-only (`runner ← app`) | `dag_runner_dependency_breaks_noninterference` |

  ### 2. Non-Extension Witness for `capEnv_accepts_first_order_observer`
  The lemma's statement fails when the observer's argument type `.tvar "Eff"` is replaced by
  `.arr (.tvar "Eff") (.tvar "Eff")` (keeping `σ = .int`) and the observer probes an effect
  outside `P`: `CapEnvPreserves` is then false, so `parametric_capability_external_cert`
  does not apply. Nothing further is claimed.

  | Lemma / Premise | Non-Extension Demonstrated | Witness Theorem |
  |---|---|---|
  | `capEnv_accepts_first_order_observer` / `CapEnvPreserves` | Argument `.tvar "Eff"` replaced by `.arr (.tvar "Eff") (.tvar "Eff")` probing outside `P` (`¬ Rel … g g ∧ ¬ CapEnvPreserves … γ`) | `capEnv_rejects_out_of_pool_second_order_observer` |

  Layer: `Audit` (isolates counterexample and non-extension witnesses for `Bridge/`).
-/

namespace Residual.Audit

/-! ## 1. Single-Hypothesis-Drop Counterexamples (Soundness Necessity) -/

/-! ### 1.1 `EffectBridge`: Capability Preservation & Non-Interference -/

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
    let γ : SemEnv (sig := PrimSig.empty) ρ [.arr .int (.tvar "Eff")] := (rawCap, ())
    let build : Term PrimSig.empty pol "app" [.arr .int (.tvar "Eff")] (.tvar "Eff") :=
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

/-- Dropping `hObs` (`σ.concreteObservable = true`) in `parametric_capability_noninterference`
    allows `build : Term pol "app" [.tvar "Eff"] (.tvar "Eff")` to return the swapped
    capability directly (`"db.save" ≠ "audit.log"`). -/
theorem eff_typed_output_breaks_capability_noninterference :
    let pol : BoundaryPolicy := { canIntro := fun _ _ => false, canElim := fun _ _ => false }
    let ρ := effTypeEnv String String (fun _ => Int)
    let R : Effect.Eff String String → Effect.Eff String String → Prop := fun _ _ => True
    let γ₁ : SemEnv (sig := PrimSig.empty) ρ [.tvar "Eff"] := ((Effect.Eff.ext "db.save" : Effect.Eff String String), ())
    let γ₂ : SemEnv (sig := PrimSig.empty) ρ [.tvar "Eff"] := ((Effect.Eff.ext "audit.log" : Effect.Eff String String), ())
    let build : Term PrimSig.empty pol "app" [.tvar "Eff"] (.tvar "Eff") := .var .here
    RelEnv (effVarRel (fun _ => Int) R) (fun _ _ inner => inner) γ₁ γ₂ ∧
    denote (ρ := ρ) build γ₁ ≠ denote (ρ := ρ) build γ₂ := by
  intro pol ρ R γ₁ γ₂ build
  refine ⟨⟨(effVarRel_eff (fun _ => Int) R _ _).mpr trivial, trivial⟩, ?_⟩
  intro h
  exact absurd (Effect.Eff.ext.inj h) (by decide)

/-! ### 1.2 `ModularBoundary`: Single-Hypothesis-Drop Counterexamples on `ModuleDAG` -/

private def secretPol : BoundaryPolicy :=
  { canIntro := fun _ _ => true, canElim := fun _ m => m == "runner" }

private theorem secretPol_only_runner (m : Mod) (h : secretPol.canElim "Secret" m = true) :
    m = "runner" := by simpa [secretPol] using h

private abbrev SecretIntTy : RTy PrimSig.empty := .box "Secret" .int

private theorem evalDAG_export_unique {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    {g : ModuleDAG n (BoundaryMod sig pol)} {i : Fin n} {τ : RTy sig} {v w : SemTy ρ τ}
    (hv : evalDAG (ρ := ρ) g i = some ⟨τ, v⟩) (hw : evalDAG (ρ := ρ) g i = some ⟨τ, w⟩) :
    v = w :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hv.symm.trans hw))).2

private def modEcho : BoundaryMod PrimSig.empty secretPol where
  modName := "app"
  impTys  := []
  expTy   := .arr SecretIntTy SecretIntTy
  body    := .lam (.var .here)

private def echoDAG : ModuleDAG 1 (BoundaryMod PrimSig.empty secretPol) where
  impl _ := modEcho
  deps _ := []
  acyclic _ _ hj := by cases hj

/-- Dropping `hFO` (`σ.firstOrderNoBox = true`) on the exported return type `σ` in
    `dag_negative_seal_noninterference` lets `"app"` (`≠ "runner"`) return `.box "Secret" .int`
    via identity, falsifying `∀ x₁ x₂, f x₁ = f x₂`. -/
theorem dag_box_typed_output_breaks_noninterference :
    (∀ mod, secretPol.canElim "Secret" mod = true → mod = "runner") ∧
    (∀ k, Reachable echoDAG ⟨0, by decide⟩ k → (echoDAG.impl k).modName ≠ "runner") ∧
    dagSig echoDAG ⟨0, by decide⟩ = some (.arr SecretIntTy SecretIntTy) ∧
    ¬ ∃ (f : SemTy (fun _ => Int) SecretIntTy → SemTy (fun _ => Int) SecretIntTy),
        evalDAG (ρ := fun _ => Int) echoDAG ⟨0, by decide⟩ =
          some ⟨.arr SecretIntTy SecretIntTy, f⟩ ∧
        ∀ (x₁ x₂ : Int), f x₁ = f x₂ := by
  refine ⟨secretPol_only_runner, fun _ _ => by show ("app" : Mod) ≠ "runner"; decide,
          by rw [dagSig_eq]; rfl, ?_⟩
  rintro ⟨f, hev, hconst⟩
  have hid : evalDAG (ρ := fun _ => Int) echoDAG ⟨0, by decide⟩ =
      some ⟨.arr SecretIntTy SecretIntTy, fun (x : Int) => x⟩ := by
    rw [evalDAG_eq]; rfl
  have hf := evalDAG_export_unique hev hid
  subst hf
  exact absurd (hconst 1 2) (by decide)

private def modDeclassRunner : BoundaryMod PrimSig.empty secretPol where
  modName := "runner"
  impTys  := []
  expTy   := .arr SecretIntTy .int
  body    := .lam (.unwrap "Secret" rfl (.var .here))

private def modReexport : BoundaryMod PrimSig.empty secretPol where
  modName := "app"
  impTys  := [modDeclassRunner.expTy]
  expTy   := .arr SecretIntTy .int
  body    := .var .here

private def runnerBelowDAG : ModuleDAG 2 (BoundaryMod PrimSig.empty secretPol) where
  impl
    | ⟨0, _⟩ => modDeclassRunner
    | ⟨1, _⟩ => modReexport
  deps
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [⟨0, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ => cases hj
    | ⟨1, _⟩ => simp at hj; subst hj; exact Nat.zero_lt_one

/-- Weakening `hNoRunner` in `dag_negative_seal_noninterference` from transitive `Reachable`
    to checking only the root module (`(g.impl root).modName ≠ "runner"`) fails when `"app"`
    imports `"runner"` (`runner ← app`). -/
theorem dag_runner_dependency_breaks_noninterference :
    (∀ mod, secretPol.canElim "Secret" mod = true → mod = "runner") ∧
    (runnerBelowDAG.impl ⟨1, by decide⟩).modName ≠ "runner" ∧
    RTy.firstOrderNoBox (sig := PrimSig.empty) .int = true ∧
    dagSig runnerBelowDAG ⟨1, by decide⟩ = some (.arr SecretIntTy .int) ∧
    ¬ ∃ (f : SemTy (fun _ => Int) SecretIntTy → Int),
        evalDAG (ρ := fun _ => Int) runnerBelowDAG ⟨1, by decide⟩ =
          some ⟨.arr SecretIntTy .int, f⟩ ∧
        ∀ (x₁ x₂ : Int), f x₁ = f x₂ := by
  have hSig0 : dagSig runnerBelowDAG ⟨0, by decide⟩ = some (.arr SecretIntTy .int) := by
    rw [dagSig_eq]; rfl
  have hEv0 : evalDAG (ρ := fun _ => Int) runnerBelowDAG ⟨0, by decide⟩ =
      some ⟨.arr SecretIntTy .int, fun (x : Int) => x⟩ := by
    rw [evalDAG_eq]; rfl
  refine ⟨secretPol_only_runner, by show ("app" : Mod) ≠ "runner"; decide, rfl, ?_, ?_⟩
  · rw [dagSig_eq]
    change extractModSig modReexport [dagSig runnerBelowDAG ⟨0, by decide⟩] = _
    rw [hSig0]; rfl
  · rintro ⟨f, hev, hconst⟩
    have hid : evalDAG (ρ := fun _ => Int) runnerBelowDAG ⟨1, by decide⟩ =
        some ⟨.arr SecretIntTy .int, fun (x : Int) => x⟩ := by
      rw [evalDAG_eq]
      change (buildSemEnv modReexport.impTys
        [evalDAG (ρ := fun _ => Int) runnerBelowDAG ⟨0, by decide⟩]).map _ = _
      rw [hEv0]; rfl
    have hf := evalDAG_export_unique hev hid
    subst hf
    exact absurd (hconst 1 2) (by decide)

/-! ## 2. Non-Extension Witness for `capEnv_accepts_first_order_observer` -/

private def extLen (p : Effect.Eff String String) : Int :=
  Int.ofNat (Effect.declaredExts p).length

/-- Non-extension witness for `capEnv_accepts_first_order_observer`: replacing the observer's
    argument type `.tvar "Eff"` with `.arr (.tvar "Eff") (.tvar "Eff")` (keeping `σ = .int`)
    and probing an effect `.ext "rm_rf"` outside `P` makes `g` non-self-related under
    `a = b ∧ P a`, and adjoining `g` to an in-pool capability environment `γ₀` falsifies
    `CapEnvPreserves` (so `parametric_capability_external_cert` does not apply to `γ`). -/
theorem capEnv_rejects_out_of_pool_second_order_observer :
    let P : Effect.Eff String String → Prop :=
      fun p => ∀ name ∈ Effect.declaredExts p, name ∈ ["db.save"]
    let g : (Effect.Eff String String → Effect.Eff String String) → Int :=
      fun f => extLen (f (.ext "rm_rf"))
    let γ₀ : SemEnv (sig := PrimSig.empty) (effTypeEnv String String (fun _ => Int)) [.tvar "Eff"] :=
      ((Effect.Eff.ext "db.save" : Effect.Eff String String), ())
    let γ : SemEnv (sig := PrimSig.empty) (effTypeEnv String String (fun _ => Int))
        [.arr (.arr (.tvar "Eff") (.tvar "Eff")) .int, .tvar "Eff"] :=
      (g, γ₀)
    CapEnvPreserves (fun _ => Int) P γ₀ ∧
    ¬ Rel (sig := PrimSig.empty)
        (effVarRel (Ext := String) (Res := String) (fun _ => Int) (fun a b => a = b ∧ P a))
        (fun _ _ inner => inner) (.arr (.arr (.tvar "Eff") (.tvar "Eff")) .int) g g ∧
    ¬ CapEnvPreserves (fun _ => Int) P γ := by
  intro P g γ₀ γ
  have hCapTail : CapEnvPreserves (fun _ => Int) P γ₀ :=
    ⟨(effVarRel_eff (fun _ => Int) (fun a b => a = b ∧ P a) _ _).mpr ⟨rfl, fun _ h => h⟩, trivial⟩
  have hNotRel :
      ¬ Rel (sig := PrimSig.empty)
          (effVarRel (Ext := String) (Res := String) (fun _ => Int) (fun a b => a = b ∧ P a))
          (fun _ _ inner => inner) (.arr (.arr (.tvar "Eff") (.tvar "Eff")) .int) g g := by
    intro hg
    let f₁ : Effect.Eff String String → Effect.Eff String String := fun p => p
    let f₂ : Effect.Eff String String → Effect.Eff String String := fun p =>
      if "rm_rf" ∈ Effect.declaredExts p then .seq p p else p
    have hf : Rel (sig := PrimSig.empty)
        (effVarRel (Ext := String) (Res := String) (fun _ => Int) (fun a b => a = b ∧ P a))
        (fun _ _ inner => inner) (.arr (.tvar "Eff") (.tvar "Eff")) f₁ f₂ := by
      intro a b hab
      have h := (effVarRel_eff (fun _ => Int) (fun a b => a = b ∧ P a) a b).mp hab
      refine (effVarRel_eff (fun _ => Int) (fun a b => a = b ∧ P a) (f₁ a) (f₂ b)).mpr ⟨?_, h.2⟩
      have hne : "rm_rf" ∉ Effect.declaredExts b := by
        intro hb
        have := h.2 "rm_rf" (by rw [h.1]; exact hb)
        simp at this
      show a = if "rm_rf" ∈ Effect.declaredExts b then .seq b b else b
      simp only [hne, ite_false]; exact h.1
    have hEq := hg f₁ f₂ hf
    revert hEq
    show ¬ (extLen (f₁ (.ext "rm_rf")) = extLen (f₂ (.ext "rm_rf")))
    decide
  exact ⟨hCapTail, hNotRel, fun hCap => hNotRel hCap.1⟩

end Residual.Audit
