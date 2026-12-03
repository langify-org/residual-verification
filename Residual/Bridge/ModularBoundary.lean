import Residual.Algebra.SpecGraph
import Residual.Bridge.SealLocalizer

/-!
  Residual/Bridge/ModularBoundary.lean
  =======================================
  Concrete instantiation of `Algebra.SpecGraph.ModularExtractor` for `Kernel.Boundary`!

  Replaces inline `inMod` switching with proper module-level linking over `ModuleDAG`:
    1. `boundaryExtractor`: separate-checking `ModularExtractor` where each module `i`
       checks ONLY its import signature match and its own local `collectOwnerGates`
       (which is automatically `[]` whenever `modName ≠ owner`!).
    2. `dag_positive_seal_sound`: global `Cert` over `transitiveObls` guaranteeing both
       total DAG linking and Positive Seal invariant `P` on the root export.
    3. `dag_top_runner_noninterference`: placing `"runner"` solely at the top of the DAG
       (`n - 1`) derives Negative Seal non-interference for all lower modules (`i.val < n - 1`)
       purely from DAG topology!

  Layer: `Bridge` (connects `Kernel.Boundary` + `Bridge.SealLocalizer` to `Algebra.SpecGraph`).
-/

namespace Residual

/-! ## 1. Single-Module Package & Acyclic DAG Linker (`evalDAG`) -/

/-- A self-contained module with declared import types `impTys` (corresponding to `g.deps i`),
    an exported type `expTy`, and an intrinsically-typed body in `modName`. -/
structure BoundaryMod (pol : BoundaryPolicy) where
  modName : Mod
  impTys  : List RTy
  expTy   : RTy
  body    : Term pol modName impTys expTy

abbrev EvalExport (ρ : String → Type) := Σ (τ : RTy), SemTy ρ τ

def buildSemEnv {ρ : String → Type} :
    (impTys : List RTy) → List (Option (EvalExport ρ)) → Option (SemEnv ρ impTys)
  | [],       []               => some ()
  | τ :: tys, some ⟨τ', v⟩ :: vs =>
      if h : τ' = τ then
        (buildSemEnv tys vs).map (fun env => (h ▸ v, env))
      else none
  | _,        _                => none

/-- Link and evaluate module `i` in `ModuleDAG` by recursively evaluating `g.deps i`. -/
def evalDAG {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (BoundaryMod pol)) (i : Fin n) : Option (EvalExport ρ) :=
  let m := g.impl i
  let depVals := mapAttach (g.deps i) (fun j hj =>
    have : j.val < i.val := g.acyclic i j hj
    evalDAG g j)
  (buildSemEnv m.impTys depVals).map (fun env => ⟨m.expTy, denote (ρ := ρ) m.body env⟩)
termination_by i.val

theorem evalDAG_eq {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (BoundaryMod pol)) (i : Fin n) :
    evalDAG (ρ := ρ) g i =
      (buildSemEnv (g.impl i).impTys ((g.deps i).map (evalDAG (ρ := ρ) g))).map
        (fun env => ⟨(g.impl i).expTy, denote (ρ := ρ) (g.impl i).body env⟩) := by
  rw [evalDAG]
  simp only [mapAttach_eq_map]

/-! ## 2. Instantiating `Algebra.SpecGraph.ModularExtractor` -/

private theorem buildSemEnv_of_deps {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {P : ∀ τ, SemTy ρ τ → Prop} {n : Nat}
    (g : ModuleDAG n (BoundaryMod pol))
    (depSpecs : Fin n → Option RTy) :
    ∀ (deps : List (Fin n)) (impTys : List RTy),
      deps.map depSpecs = impTys.map some →
      (∀ j ∈ deps, ∀ τ, depSpecs j = some τ →
        ∃ (v : SemTy ρ τ), evalDAG (ρ := ρ) g j = some ⟨τ, v⟩ ∧
          Rel (fun _ x y => x = y) (PosBoxRel B P) τ v v) →
      ∃ (env : SemEnv ρ impTys),
        buildSemEnv impTys (deps.map (evalDAG (ρ := ρ) g)) = some env ∧
        EnvBoxValid B P env
  | [], [] => fun _ _ => ⟨(), rfl, trivial⟩
  | [], _ :: _ => fun h _ => by cases h
  | _ :: _, [] => fun h _ => by cases h
  | j :: js, τ :: tys => fun hmap hDeps => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hDeps j (List.mem_cons_self ..) τ hmap.1 with ⟨v, hev, hvRel⟩
      rcases buildSemEnv_of_deps g depSpecs js tys hmap.2
               (fun k hk => hDeps k (List.mem_cons_of_mem j hk)) with ⟨envRest, hRest, hValidRest⟩
      refine ⟨(v, envRest), ?_, ⟨hvRel, hValidRest⟩⟩
      simp [buildSemEnv, hev, hRest]

/-- Concrete `ModularExtractor` for `BoundaryMod`:
    - `Spec := Option RTy` (`some expTy` iff `depSpecs` matches `impTys`, `none` on link mismatch).
    - `localObls` extracts `collectOwnerGates B owner m.body` (empty whenever `m.modName ≠ owner`!). -/
def boundaryExtractor {pol : BoundaryPolicy} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ, SemTy ρ τ → Prop)
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner) :
    ModularExtractor (OwnerGate.holds (pol := pol) (owner := owner) (ρ := ρ) B P)
      (BoundaryMod pol) (Option RTy) where
  extractMod m depSpecs :=
    if depSpecs = m.impTys.map some then some m.expTy else none
  localObls m _ :=
    collectOwnerGates B owner m.body
  satisfies g i s :=
    ∀ τ, s = some τ →
      ∃ (v : SemTy ρ τ), evalDAG (ρ := ρ) g i = some ⟨τ, v⟩ ∧
        Rel (fun _ x y => x = y) (PosBoxRel B P) τ v v
  modSound g i depSpecs hDeps hLoc τ hs := by
    by_cases hmatch : (g.deps i).map depSpecs = (g.impl i).impTys.map some
    · simp only [hmatch, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      rcases buildSemEnv_of_deps (B := B) (P := P) g depSpecs
               (g.deps i) (g.impl i).impTys hmatch hDeps with ⟨env, hBuild, hEnvValid⟩
      have hGates := collectOwnerGates_sound B owner P (g.impl i).body hLoc
      have hOpen := positive_seal_open hIntroOnlyOwner (g.impl i).body hGates env hEnvValid
      refine ⟨denote (ρ := ρ) (g.impl i).body env, ?_, hOpen⟩
      rw [evalDAG_eq, hBuild]; rfl
    · simp only [hmatch, ↓reduceIte] at hs; cases hs

/-- Non-owner modules in a `ModuleDAG` contribute ZERO local obligations! -/
theorem boundaryExtractor_non_owner_localObls_nil {pol : BoundaryPolicy} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ, SemTy ρ τ → Prop)
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod pol)) (i : Fin n)
    (hne : (g.impl i).modName ≠ owner) :
    localOblsOf (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g i = [] :=
  collectOwnerGates_non_owner_nil B owner hne (g.impl i).body

/-- Compositional `Cert` over a multi-module `BoundaryMod` DAG:
    if `specOf` at `root` yields `some (.box B τ₀)`, checking `transitiveObls` guarantees
    both total DAG linking and `P τ₀ v` on the linked output! -/
theorem dag_positive_seal_cert {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod pol)) (root : Fin n) {τ₀ : RTy}
    (hSpec : specOf (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root =
             some (.box B τ₀)) :
    Cert (OwnerGate.holds (pol := pol) (owner := owner) (ρ := ρ) B P)
         (transitiveObls (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root)
         (∃ (v : SemTy ρ τ₀), evalDAG (ρ := ρ) g root = some ⟨.box B τ₀, v⟩ ∧ P τ₀ v) := by
  refine ⟨fun hAll => ?_⟩
  have hSat := (graph_cert (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root).sound hAll
  rcases hSat (.box B τ₀) hSpec with ⟨v, hev, hvRel⟩
  exact ⟨v, hev, (hvRel.2 rfl).1⟩

/-! ## 3. Topological Derivation of Negative Seal Non-Interference -/

/-- When `"runner"` is restricted to the top module (`n - 1`) of a `ModuleDAG` so no lower
    module (`i.val < n - 1`) is named `"runner"`, Negative Seal non-interference holds for
    every lower module directly from its DAG index — zero AST scan needed! -/
theorem dag_top_runner_noninterference
    {pol : BoundaryPolicy} {ρ : String → Type} {S : Tag} {runner : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod pol))
    (hRunnerTopOnly : ∀ (j : Fin n), j.val < n - 1 → (g.impl j).modName ≠ runner)
    (i : Fin n) (hi : i.val < n - 1)
    {τ : RTy} (f : Term pol (g.impl i).modName [] (.arr (.box S τ) .int))
    (x₁ x₂ : SemTy ρ τ) :
    denote (ρ := ρ) f () x₁ = denote (ρ := ρ) f () x₂ :=
  secret_cannot_leak_to_int hElimOnlyRunner (hRunnerTopOnly i hi) f x₁ x₂

end Residual
