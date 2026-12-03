import Residual.Algebra.Cert
import Residual.Kernel.RefTy
import Residual.Kernel.Boundary
import Residual.Kernel.Effect

/-!
  Residual/Bridge/TwoStageEffect.lean
  ======================================
  Cross-layer bridges connecting `Kernel.RefTy`, `Kernel.Boundary`, and `Kernel.Effect`
  to `Algebra.Cert`:
    1. `sealCert`: `RefTy.refs` forms a `Cert` checklist once `shape` is established.
    2. `Effect.effectExternalCert` / `effectExternalCert_dedup`: `declaredExts prog` forms
       a `Cert` checklist for runtime external calls.
    3. `two_stage_effect_safety`: pure `Boundary` code in any module `m ≠ runner` manipulates
       `.box S (.tvar "Eff")` values without observing payloads (zero AST scan!), while `runner`
       executes `Effect.Exec` with resource conservation and deduplicated `[E]` certification.

  Layer: `Bridge` (connects `Kernel.{RefTy, Boundary, Effect}` to `Algebra.Cert`).
-/

namespace Residual

/-- Once `SS.hasShape v τ.shape` holds, `τ.refs` is a sufficient checklist for `HasRefTy`. -/
theorem sealCert {V S R : Type} (SS : ShapeSystem V S) (RS : RefSystem V R)
    (v : V) (τ : RefTy S R) (hShape : SS.hasShape v τ.shape) :
    Cert (RS.satisfies v) τ.refs (HasRefTy SS RS v τ) :=
  ⟨fun hRefs => ⟨hShape, hRefs⟩⟩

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

@[reducible] def effTypeEnv (Ext Res : Type) (fallback : String → Type) : String → Type
  | "Eff" => Effect.Eff Ext Res
  | x     => fallback x

/-- Parametric two-stage composition of `Kernel.Boundary` (pure total stage, requiring only
    `m ≠ runner`) and `Kernel.Effect` (concurrent execution stage). -/
theorem two_stage_effect_safety
    {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    {pol : BoundaryPolicy} {S : Tag} {runner m : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    (hNotRunner : m ≠ runner)
    (fallback : String → Type)
    (obs : Term pol m [] (.arr (.box S (.tvar "Eff")) .int))
    (client : Term pol m []
      (.arr (.arr (.box S (.tvar "Eff")) .int) (.arr (.box S (.tvar "Eff")) .int)))
    (PublicEq : Effect.Eff Ext Res → Effect.Eff Ext Res → Prop)
    (d : Effect.Eff Ext Res → Int)
    (hDeclass : ∀ p₁ p₂, PublicEq p₁ p₂ → d p₁ = d p₂)
    (prog altProg : Effect.Eff Ext Res) (hPub : PublicEq prog altProg)
    (extValid : Ext → Prop)
    (hDeclChecked : AllHold extValid (dedup (Effect.declaredExts prog)))
    (out : Effect.Outcome) (tr : List (Effect.Event Ext Res))
    (hExec : Effect.Exec prog out tr) :
    let ρ := effTypeEnv Ext Res fallback
    denote (ρ := ρ) obs () prog = denote (ρ := ρ) obs () altProg ∧
    denote (ρ := ρ) client () d prog = denote (ρ := ρ) client () d altProg ∧
    Effect.Balanced tr ∧ Effect.PrefixSafe tr ∧
    (∀ name, Effect.Event.ext name ∈ tr → extValid name) := by
  intro ρ
  have hNonInt :=
    secret_cannot_leak_to_int (pol := pol) (ρ := ρ) (S := S) (runner := runner)
      hElimOnlyRunner hNotRunner obs prog altProg
  have hDec :=
    declassification_noninterference (pol := pol) (ρ := ρ) (S := S) (runner := runner)
      hElimOnlyRunner hNotRunner (τ := .tvar "Eff") rfl client
      PublicEq d hDeclass prog altProg hPub
  have hCons := Effect.effect_resource_conservation hExec
  have hExt := (Effect.effectExternalCert_dedup extValid prog).sound hDeclChecked out tr hExec
  exact ⟨hNonInt, hDec, hCons.1, hCons.2, hExt⟩

end Residual
