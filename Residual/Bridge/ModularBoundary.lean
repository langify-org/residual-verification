import Residual.Algebra.SpecGraph
import Residual.Bridge.SealLocalizer

/-!
  Residual/Bridge/ModularBoundary.lean
  =======================================
  Relational separate compilation and `ModularExtractor` instantiation over `ModuleDAG`.

  Lifts `Kernel.Boundary`'s binary logical relation (`fundamental_theorem`) to acyclic module
  graphs (`evalDAG_rel`), deriving three multi-module corollaries from a single linking engine:
    1. **Positive Seal (`gateExtractor`, `multiBoundaryExtractor`, `boundaryExtractor`,
       `dag_gate_positive_seal_cert`, `dag_multi_positive_seal_cert`, `dag_positive_seal_cert`)**:
       generic and multi/single-brand separate checking where each module inspects only its import
       signature match and local obligations (which are `[]` for non-owners).
    2. **Negative Seal (`dag_negative_seal_noninterference`, `dag_top_runner_noninterference`)**:
       for any subgraph that cannot reach `runner` (in particular every lower module `i < n - 1`
       when `runner` sits at `n - 1`), the linked multi-module export `evalDAG g i` is
       non-interfering with respect to `Box S`.
    3. **Bi-Sealed ADT Refactoring (`dag_bisealed_refactor_eq`, `dag_bisealed_refactor_cert`)**:
       replacing `owner` module implementations across two DAGs `g₁` and `g₂` while leaving all
       client modules (`modName ≠ owner`) untouched preserves observable root outputs with zero
       obligations on client modules.

  Layer: `Bridge` (connects `Kernel.Boundary` + `Bridge.SealLocalizer` to `Algebra.SpecGraph`).
-/

namespace Residual

/-! ## 1. Single-Module Package, Interface Signatures & Acyclic Linker (`evalDAG`) -/

/-- A self-contained module with declared import types `impTys` (corresponding to `g.deps i`),
    an exported type `expTy`, and an intrinsically-typed body in `modName`.
    Authenticity of `modName` is enforced by the target-language elaborator (`[P]`). -/
structure BoundaryMod (sig : PrimSig) (pol : BoundaryPolicy) where
  modName : Mod
  impTys  : List (RTy sig)
  expTy   : RTy sig
  body    : Term sig pol modName impTys expTy

def extractModSig {sig : PrimSig} {pol : BoundaryPolicy} (m : BoundaryMod sig pol)
    (depSpecs : List (Option (RTy sig))) : Option (RTy sig) :=
  if depSpecs = m.impTys.map some then some m.expTy else none

/-- Interface-only type signature check across a `ModuleDAG`. -/
def dagSig {sig : PrimSig} {pol : BoundaryPolicy} {n : Nat}
    (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) : Option (RTy sig) :=
  extractModSig (g.impl i)
    (mapAttach (g.deps i) (fun j hj =>
      have : j.val < i.val := g.acyclic i j hj
      dagSig g j))
termination_by i.val

theorem dagSig_eq {sig : PrimSig} {pol : BoundaryPolicy} {n : Nat}
    (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) :
    dagSig g i = extractModSig (g.impl i) ((g.deps i).map (dagSig g)) := by
  rw [dagSig]; congr 1; exact mapAttach_eq_map (g.deps i) (dagSig g)

abbrev EvalExport {sig : PrimSig} (ρ : String → Type) := Σ (τ : RTy sig), SemTy ρ τ

def buildSemEnv {sig : PrimSig} {ρ : String → Type} :
    (impTys : List (RTy sig)) → List (Option (EvalExport (sig := sig) ρ)) → Option (SemEnv ρ impTys)
  | [],       []               => some ()
  | τ :: tys, some ⟨τ', v⟩ :: vs =>
      if h : τ' = τ then
        (buildSemEnv tys vs).map (fun env => (h ▸ v, env))
      else none
  | _,        _                => none

/-- Link and evaluate module `i` in `ModuleDAG` by recursively evaluating `g.deps i`. -/
def evalDAG {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) : Option (EvalExport (sig := sig) ρ) :=
  let m := g.impl i
  let depVals := mapAttach (g.deps i) (fun j hj =>
    have : j.val < i.val := g.acyclic i j hj
    evalDAG g j)
  (buildSemEnv m.impTys depVals).map (fun env => ⟨m.expTy, denote (ρ := ρ) m.body env⟩)
termination_by i.val

theorem evalDAG_eq {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) :
    evalDAG (ρ := ρ) g i =
      (buildSemEnv (g.impl i).impTys ((g.deps i).map (evalDAG (ρ := ρ) g))).map
        (fun env => ⟨(g.impl i).expTy, denote (ρ := ρ) (g.impl i).body env⟩) := by
  rw [evalDAG]
  simp only [mapAttach_eq_map]

/-! ## 2. Relational Separate Compilation Engine (`buildSemEnv_rel`, `evalDAG_rel`) -/

private theorem buildSemEnv_rel {sig : PrimSig} {pol : BoundaryPolicy} {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel (sig := sig) ρ₁ ρ₂} {n : Nat}
    (g₁ g₂ : ModuleDAG n (BoundaryMod sig pol))
    (depSpecs : Fin n → Option (RTy sig)) :
    ∀ (deps : List (Fin n)) (impTys : List (RTy sig)),
      deps.map depSpecs = impTys.map some →
      (∀ j ∈ deps, ∀ τ, depSpecs j = some τ →
        ∃ (v₁ : SemTy ρ₁ τ) (v₂ : SemTy ρ₂ τ),
          evalDAG (ρ := ρ₁) g₁ j = some ⟨τ, v₁⟩ ∧
          evalDAG (ρ := ρ₂) g₂ j = some ⟨τ, v₂⟩ ∧
          Rel Rvar Rbox τ v₁ v₂) →
      ∃ (env₁ : SemEnv ρ₁ impTys) (env₂ : SemEnv ρ₂ impTys),
        buildSemEnv impTys (deps.map (evalDAG (ρ := ρ₁) g₁)) = some env₁ ∧
        buildSemEnv impTys (deps.map (evalDAG (ρ := ρ₂) g₂)) = some env₂ ∧
        RelEnv Rvar Rbox env₁ env₂
  | [], [] => fun _ _ => ⟨(), (), rfl, rfl, trivial⟩
  | [], _ :: _ => fun h _ => by cases h
  | _ :: _, [] => fun h _ => by cases h
  | j :: js, τ :: tys => fun hmap hDeps => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hDeps j (List.mem_cons_self ..) τ hmap.1 with ⟨v₁, v₂, hev₁, hev₂, hvRel⟩
      rcases buildSemEnv_rel g₁ g₂ depSpecs js tys hmap.2
               (fun k hk => hDeps k (List.mem_cons_of_mem j hk))
        with ⟨envRest₁, envRest₂, hRest₁, hRest₂, hRelRest⟩
      refine ⟨(v₁, envRest₁), (v₂, envRest₂), ?_, ?_, ⟨hvRel, hRelRest⟩⟩
      · simp [buildSemEnv, hev₁, hRest₁]
      · simp [buildSemEnv, hev₂, hRest₂]

/-- Module-level relational step between corresponding nodes `m₁` and `m₂`:
    matching interface types `(impTys, expTy)` and related denoted exports under `RelEnv`. -/
structure ModStepRel {sig : PrimSig} {pol : BoundaryPolicy} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) (Rbox : BoxRel (sig := sig) ρ₁ ρ₂)
    (m₁ m₂ : BoundaryMod sig pol) : Prop where
  imp_eq : m₂.impTys = m₁.impTys
  exp_eq : m₂.expTy = m₁.expTy
  sim : ∀ (env₁ : SemEnv ρ₁ m₁.impTys) (env₂ : SemEnv ρ₂ m₁.impTys),
    RelEnv Rvar Rbox env₁ env₂ →
    Rel Rvar Rbox m₁.expTy
      (denote (ρ := ρ₁) m₁.body env₁)
      (exp_eq ▸ denote (ρ := ρ₂) m₂.body (imp_eq.symm ▸ env₂))

/-- Any unchanged module `m` satisfying `RespectsRel Rvar Rbox m.body` automatically satisfies
    `ModStepRel` via `fundamental_theorem`. -/
theorem ModStepRel.of_respects {sig : PrimSig} {pol : BoundaryPolicy} {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel (sig := sig) ρ₁ ρ₂}
    (m : BoundaryMod sig pol) (hResp : RespectsRel Rvar Rbox m.body) :
    ModStepRel Rvar Rbox m m :=
  ⟨rfl, rfl, fun env₁ env₂ hEnv => fundamental_theorem Rvar Rbox m.body hResp env₁ env₂ hEnv⟩

/-- Explicit simulation constructor for swapping a boundary-owning module's implementation
    while preserving its external interface `(impTys, expTy)`. -/
theorem ModStepRel.of_sim {sig : PrimSig} {pol : BoundaryPolicy} {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel (sig := sig) ρ₁ ρ₂}
    {mod₁ mod₂ : Mod} {impTys : List (RTy sig)} {expTy : RTy sig}
    (b₁ : Term sig pol mod₁ impTys expTy) (b₂ : Term sig pol mod₂ impTys expTy)
    (hSim : ∀ env₁ env₂, RelEnv Rvar Rbox env₁ env₂ →
      Rel Rvar Rbox expTy (denote (ρ := ρ₁) b₁ env₁) (denote (ρ := ρ₂) b₂ env₂)) :
    ModStepRel Rvar Rbox ⟨mod₁, impTys, expTy, b₁⟩ ⟨mod₂, impTys, expTy, b₂⟩ :=
  ⟨rfl, rfl, hSim⟩

/-- Relational Separate Compilation Theorem over `ModuleDAG`:
    if every module reachable from `i` shares dependency edges and satisfies `ModStepRel`,
    then interface linking `dagSig g₁ i = some τ` guarantees total evaluation of both DAGs
    to `Rel Rvar Rbox τ`-related exports. -/
theorem evalDAG_rel {sig : PrimSig} {pol : BoundaryPolicy} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) (Rbox : BoxRel (sig := sig) ρ₁ ρ₂)
    {n : Nat} (g₁ g₂ : ModuleDAG n (BoundaryMod sig pol))
    (i : Fin n)
    (hDeps : ∀ k, Reachable g₁ i k → g₂.deps k = g₁.deps k)
    (hStep : ∀ k, Reachable g₁ i k → ModStepRel Rvar Rbox (g₁.impl k) (g₂.impl k)) :
    ∀ τ, dagSig g₁ i = some τ →
      ∃ (v₁ : SemTy ρ₁ τ) (v₂ : SemTy ρ₂ τ),
        evalDAG (ρ := ρ₁) g₁ i = some ⟨τ, v₁⟩ ∧
        evalDAG (ρ := ρ₂) g₂ i = some ⟨τ, v₂⟩ ∧
        Rel Rvar Rbox τ v₁ v₂ := by
  intro τ hSig
  rw [dagSig_eq, extractModSig] at hSig
  rcases h1 : g₁.impl i with ⟨mod₁, imp₁, exp₁, b₁⟩
  rcases h2 : g₂.impl i with ⟨mod₂, imp₂, exp₂, b₂⟩
  rw [h1] at hSig
  dsimp at hSig
  by_cases hmatch : (g₁.deps i).map (dagSig g₁) = imp₁.map some
  · simp only [hmatch, ↓reduceIte, Option.some.injEq] at hSig
    subst hSig
    have hSub : ∀ j ∈ g₁.deps i, ∀ σ, dagSig g₁ j = some σ →
        ∃ (v₁ : SemTy ρ₁ σ) (v₂ : SemTy ρ₂ σ),
          evalDAG (ρ := ρ₁) g₁ j = some ⟨σ, v₁⟩ ∧
          evalDAG (ρ := ρ₂) g₂ j = some ⟨σ, v₂⟩ ∧
          Rel Rvar Rbox σ v₁ v₂ := by
      intro j hj σ hσ
      have : j.val < i.val := g₁.acyclic i j hj
      exact evalDAG_rel Rvar Rbox g₁ g₂ j
        (fun k hk => hDeps k (Reachable.step hj hk))
        (fun k hk => hStep k (Reachable.step hj hk))
        σ hσ
    rcases buildSemEnv_rel g₁ g₂ (dagSig g₁) (g₁.deps i) imp₁ hmatch hSub
      with ⟨env₁, env₂, hB₁, hB₂, hEnvRel⟩
    have hHere := hStep i (Reachable.refl i)
    have hDepsHere := hDeps i (Reachable.refl i)
    rw [h1, h2] at hHere
    rcases hHere with ⟨hImp, hExp, hSim⟩
    dsimp at hImp hExp
    subst hImp; subst hExp
    dsimp at hSim
    refine ⟨denote (ρ := ρ₁) b₁ env₁, denote (ρ := ρ₂) b₂ env₂, ?_, ?_, hSim env₁ env₂ hEnvRel⟩
    · rw [evalDAG_eq, h1]; dsimp; rw [hB₁]; rfl
    · rw [evalDAG_eq, h2, hDepsHere]; dsimp; rw [hB₂]; rfl
  · simp only [hmatch, ↓reduceIte] at hSig; cases hSig
termination_by i.val

/-! ## 3. Corollary A: Positive Seal `ModularExtractor` (`boundaryExtractor`) -/

/-- Concrete `ModularExtractor` for `BoundaryMod`:
    - `Spec := Option (RTy sig)` (`some expTy` iff `depSpecs` matches `impTys`, `none` on link mismatch).
    - `localObls` extracts `collectOwnerGates B owner m.body` (empty whenever `m.modName ≠ owner`). -/
def boundaryExtractor {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner) :
    ModularExtractor (OwnerGate.holds (sig := sig) (pol := pol) (owner := owner) (ρ := ρ) B P)
      (BoundaryMod sig pol) (Option (RTy sig)) where
  extractMod := extractModSig
  localObls m _ := collectOwnerGates B owner m.body
  satisfies g i s :=
    ∀ τ, s = some τ →
      ∃ (v : SemTy ρ τ), evalDAG (ρ := ρ) g i = some ⟨τ, v⟩ ∧
        Rel (fun _ x y => x = y) (PosBoxRel B P) τ v v
  modSound g i depSpecs hDeps hLoc τ hs := by
    dsimp [extractModSig] at hs
    by_cases hmatch : (g.deps i).map depSpecs = (g.impl i).impTys.map some
    · simp only [hmatch, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      have hSub : ∀ j ∈ g.deps i, ∀ σ, depSpecs j = some σ →
          ∃ (v₁ v₂ : SemTy ρ σ),
            evalDAG (ρ := ρ) g j = some ⟨σ, v₁⟩ ∧
            evalDAG (ρ := ρ) g j = some ⟨σ, v₂⟩ ∧
            Rel (fun _ x y => x = y) (PosBoxRel B P) σ v₁ v₂ := by
        intro j hj σ hσ
        rcases hDeps j hj σ hσ with ⟨v, hev, hvRel⟩
        exact ⟨v, v, hev, hev, hvRel⟩
      rcases buildSemEnv_rel g g depSpecs (g.deps i) (g.impl i).impTys hmatch hSub
        with ⟨env₁, env₂, hB₁, hB₂, hEnvRel⟩
      have hEqEnv : env₁ = env₂ := Option.some.inj (hB₁.symm.trans hB₂)
      subst hEqEnv
      have hGates := collectOwnerGates_sound B owner P (g.impl i).body hLoc
      have hOpen := positive_seal_open hIntroOnlyOwner (g.impl i).body hGates env₁ hEnvRel
      refine ⟨denote (ρ := ρ) (g.impl i).body env₁, ?_, hOpen⟩
      rw [evalDAG_eq, hB₁]; rfl
    · simp only [hmatch, ↓reduceIte] at hs; cases hs

theorem specOf_boundaryExtractor_eq_dagSig {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) :
    specOf (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g i = dagSig g i := by
  rw [specOf_eq, dagSig_eq]
  dsimp [boundaryExtractor]
  congr 1
  apply List.map_congr_left
  intro j hj
  have : j.val < i.val := g.acyclic i j hj
  exact specOf_boundaryExtractor_eq_dagSig B owner P hIntroOnlyOwner g j
termination_by i.val

/-- Non-owner modules in a `ModuleDAG` contribute zero local obligations. -/
theorem boundaryExtractor_non_owner_localObls_nil {sig : PrimSig} {pol : BoundaryPolicy}
    {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n)
    (hne : (g.impl i).modName ≠ owner) :
    localOblsOf (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g i = [] :=
  collectOwnerGates_non_owner_nil B owner hne (g.impl i).body

/-- Compositional `Cert` over a multi-module `BoundaryMod` DAG:
    if `specOf` at `root` yields `some (.box B τ₀)`, checking `transitiveObls` guarantees
    both total DAG linking and `P τ₀ v` on the linked output. -/
theorem dag_positive_seal_cert {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (root : Fin n) {τ₀ : RTy sig}
    (hSpec : specOf (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root =
             some (.box B τ₀)) :
    Cert (OwnerGate.holds (sig := sig) (pol := pol) (owner := owner) (ρ := ρ) B P)
         (transitiveObls (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root)
         (∃ (v : SemTy ρ τ₀), evalDAG (ρ := ρ) g root = some ⟨.box B τ₀, v⟩ ∧ P τ₀ v) := by
  refine ⟨fun hAll => ?_⟩
  have hSat := (graph_cert (boundaryExtractor (ρ := ρ) B owner P hIntroOnlyOwner) g root).sound hAll
  rcases hSat (.box B τ₀) hSpec with ⟨v, hev, hvRel⟩
  exact ⟨v, hev, hvRel.2.1 rfl⟩

/-! ### 3B. Generic & Multi-Brand Positive Seal `ModularExtractor` (`gateExtractor`, `multiBoundaryExtractor`) -/

/-- Lift a `ModuleDAG n Impl` to `ModuleDAG n (BoundaryMod sig pol)` via a projection `base`. -/
def ModuleDAG.mapImpl {Impl Impl' : Type} {n : Nat} (f : Impl → Impl')
    (g : ModuleDAG n Impl) : ModuleDAG n Impl' where
  impl    := fun k => f (g.impl k)
  deps    := g.deps
  acyclic := g.acyclic

/-- Generic multi-brand Positive Seal `ModularExtractor` parameterized by a module projection
    `base : Impl → BoundaryMod sig pol` and custom local obligation collector `obls : Impl → List A`
    (supporting both full `collectMultiOwnerGates` and proof-carrying wrap-only extractors without
    duplicating `buildSemEnv_rel` or `modSound`). -/
def gateExtractor {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {Impl A : Type} {holds : A → Prop}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (base : Impl → BoundaryMod sig pol)
    (obls : Impl → List A)
    (hObls : ∀ m, AllHold holds (obls m) →
      OwnerGatesValidFamily (ρ := ρ) ownerOf Ps (base m).body)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner) :
    ModularExtractor holds Impl (Option (RTy sig)) where
  extractMod m depSpecs := extractModSig (base m) depSpecs
  localObls m _ := obls m
  satisfies g i s :=
    ∀ τ, s = some τ →
      ∃ (v : SemTy ρ τ), evalDAG (ρ := ρ) (g.mapImpl base) i = some ⟨τ, v⟩ ∧
        Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) τ v v
  modSound g i depSpecs hDeps hLoc τ hs := by
    let gBase := g.mapImpl base
    dsimp [extractModSig] at hs
    by_cases hmatch : (g.deps i).map depSpecs = (base (g.impl i)).impTys.map some
    · simp only [hmatch, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      have hSub : ∀ j ∈ gBase.deps i, ∀ σ, depSpecs j = some σ →
          ∃ (v₁ v₂ : SemTy ρ σ),
            evalDAG (ρ := ρ) gBase j = some ⟨σ, v₁⟩ ∧
            evalDAG (ρ := ρ) gBase j = some ⟨σ, v₂⟩ ∧
            Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) σ v₁ v₂ := by
        intro j hj σ hσ
        rcases hDeps j hj σ hσ with ⟨v, hev, hvRel⟩
        exact ⟨v, v, hev, hev, hvRel⟩
      rcases buildSemEnv_rel gBase gBase depSpecs (gBase.deps i) (gBase.impl i).impTys hmatch hSub
        with ⟨env₁, env₂, hB₁, hB₂, hEnvRel⟩
      have hEqEnv : env₁ = env₂ := Option.some.inj (hB₁.symm.trans hB₂)
      subst hEqEnv
      have hGates := hObls (g.impl i) hLoc
      have hOpen := positive_seal_family_open hIntroOwner (gBase.impl i).body hGates env₁ hEnvRel
      refine ⟨denote (ρ := ρ) (gBase.impl i).body env₁, ?_, hOpen⟩
      rw [evalDAG_eq, hB₁]; rfl
    · simp only [hmatch, ↓reduceIte] at hs; cases hs

theorem specOf_gateExtractor_eq_dagSig {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {Impl A : Type} {holds : A → Prop}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (base : Impl → BoundaryMod sig pol)
    (obls : Impl → List A)
    (hObls : ∀ m, AllHold holds (obls m) →
      OwnerGatesValidFamily (ρ := ρ) ownerOf Ps (base m).body)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {n : Nat} (g : ModuleDAG n Impl) (i : Fin n) :
    specOf (gateExtractor (ρ := ρ) ownerOf Ps base obls hObls hIntroOwner) g i =
      dagSig (g.mapImpl base) i := by
  rw [specOf_eq, dagSig_eq]
  dsimp [gateExtractor, ModuleDAG.mapImpl]
  congr 1
  apply List.map_congr_left
  intro j hj
  have : j.val < i.val := g.acyclic i j hj
  exact specOf_gateExtractor_eq_dagSig ownerOf Ps base obls hObls hIntroOwner g j
termination_by i.val

/-- Compositional multi-brand `Cert` for any `gateExtractor`: if `specOf` at `root` yields
    `some (.box B τ₀)` for a tracked tag `B`, checking `transitiveObls` guarantees total DAG
    linking and `Rel ... (PosBoxRelFamily (trackedPreds ownerOf Ps)) (.box B τ₀) v v` (hence
    both `Ps B τ₀ v` and every nested tracked brand invariant inside `τ₀`). -/
theorem dag_gate_positive_seal_cert {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {Impl A : Type} {holds : A → Prop}
    {ownerOf : Tag → Option Mod}
    {Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (base : Impl → BoundaryMod sig pol)
    (obls : Impl → List A)
    (hObls : ∀ m, AllHold holds (obls m) →
      OwnerGatesValidFamily (ρ := ρ) ownerOf Ps (base m).body)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {n : Nat} (g : ModuleDAG n Impl) (root : Fin n)
    {B : Tag} {owner : Mod} (hOwn : ownerOf B = some owner) {τ₀ : RTy sig}
    (hSpec : specOf (gateExtractor (ρ := ρ) ownerOf Ps base obls hObls hIntroOwner) g root =
             some (.box B τ₀)) :
    Cert holds
         (transitiveObls (gateExtractor (ρ := ρ) ownerOf Ps base obls hObls hIntroOwner) g root)
         (∃ (v : SemTy ρ τ₀), evalDAG (ρ := ρ) (g.mapImpl base) root = some ⟨.box B τ₀, v⟩ ∧
            Ps B τ₀ v ∧
            Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) τ₀ v v) := by
  refine ⟨fun hAll => ?_⟩
  have hSat := (graph_cert (gateExtractor (ρ := ρ) ownerOf Ps base obls hObls hIntroOwner) g root).sound hAll
  rcases hSat (.box B τ₀) hSpec with ⟨v, hev, hvRel⟩
  exact ⟨v, hev, by simpa [trackedPreds, hOwn] using hvRel.2.1, hvRel.1⟩

/-- Multi-brand `ModularExtractor` for `BoundaryMod` (specialization of `gateExtractor` using
    `collectMultiOwnerGates`). -/
def multiBoundaryExtractor {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner) :
    ModularExtractor (MultiOwnerGate.holds (sig := sig) (pol := pol) (ρ := ρ) ownerOf Ps)
      (BoundaryMod sig pol) (Option (RTy sig)) :=
  gateExtractor ownerOf Ps id (fun m => collectMultiOwnerGates ownerOf m.body)
    (fun m h => collectMultiOwnerGates_sound ownerOf Ps m.body h) hIntroOwner

theorem specOf_multiBoundaryExtractor_eq_dagSig {sig : PrimSig} {pol : BoundaryPolicy}
    {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n) :
    specOf (multiBoundaryExtractor (ρ := ρ) ownerOf Ps hIntroOwner) g i = dagSig g i :=
  specOf_gateExtractor_eq_dagSig ownerOf Ps id
    (fun m => collectMultiOwnerGates ownerOf m.body)
    (fun m h => collectMultiOwnerGates_sound ownerOf Ps m.body h) hIntroOwner g i

/-- Any module owning no tracked brands produces zero local obligations in `multiBoundaryExtractor`. -/
theorem multiBoundaryExtractor_non_owner_localObls_nil {sig : PrimSig} {pol : BoundaryPolicy}
    {ρ : String → Type}
    (ownerOf : Tag → Option Mod)
    (Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop)
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n)
    (hNoOwned : ∀ tag, ownerOf tag ≠ some (g.impl i).modName) :
    localOblsOf (multiBoundaryExtractor (ρ := ρ) ownerOf Ps hIntroOwner) g i = [] :=
  collectMultiOwnerGates_non_owner_nil ownerOf hNoOwned (g.impl i).body

/-- Compositional multi-brand `Cert` for `multiBoundaryExtractor` (specialization of
    `dag_gate_positive_seal_cert`). -/
theorem dag_multi_positive_seal_cert {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    {ownerOf : Tag → Option Mod}
    {Ps : Tag → ∀ τ : RTy sig, SemTy ρ τ → Prop}
    (hIntroOwner : ∀ tag owner m', ownerOf tag = some owner → pol.canIntro tag m' = true → m' = owner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (root : Fin n)
    {B : Tag} {owner : Mod} (hOwn : ownerOf B = some owner) {τ₀ : RTy sig}
    (hSpec : specOf (multiBoundaryExtractor (ρ := ρ) ownerOf Ps hIntroOwner) g root =
             some (.box B τ₀)) :
    Cert (MultiOwnerGate.holds (sig := sig) (pol := pol) (ρ := ρ) ownerOf Ps)
         (transitiveObls (multiBoundaryExtractor (ρ := ρ) ownerOf Ps hIntroOwner) g root)
         (∃ (v : SemTy ρ τ₀), evalDAG (ρ := ρ) g root = some ⟨.box B τ₀, v⟩ ∧
            Ps B τ₀ v ∧
            Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds ownerOf Ps)) τ₀ v v) :=
  dag_gate_positive_seal_cert id (fun m => collectMultiOwnerGates ownerOf m.body)
    (fun m h => collectMultiOwnerGates_sound ownerOf Ps m.body h) hIntroOwner g root hOwn hSpec

/-! ## 4. Corollary B: Multi-Module Negative Seal Non-Interference over `evalDAG` -/

private theorem reachable_le {Impl : Type} {n : Nat} {g : ModuleDAG n Impl} {i k : Fin n}
    (h : Reachable g i k) : k.val ≤ i.val := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step a b _ hab _ ih =>
    have hlt : b.val < a.val := g.acyclic a b hab
    omega

/-- General multi-module Negative Seal non-interference over `evalDAG`:
    if no module reachable from `i` can eliminate any tag in `S`, then `evalDAG g i`
    preserves `NegBoxRelSet S` on the module's entire exported type `τ`. -/
theorem dag_negative_seal_set_rel
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (S : Tag → Prop)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n)
    (hNoElim : ∀ k, Reachable g i k → ∀ tag, S tag → pol.canElim tag (g.impl k).modName ≠ true)
    {τ : RTy sig} (hSig : dagSig g i = some τ) :
    ∃ (v : SemTy ρ τ),
      evalDAG (ρ := ρ) g i = some ⟨τ, v⟩ ∧
      Rel (fun _ a b => a = b) (NegBoxRelSet (ρ := ρ) S) τ v v := by
  have hStep : ∀ k, Reachable g i k →
      ModStepRel (fun x (a b : ρ x) => a = b) (NegBoxRelSet S) (g.impl k) (g.impl k) :=
    fun k hk => ModStepRel.of_respects (g.impl k)
      (respectsRel_negSet S (hNoElim k hk) (g.impl k).body)
  rcases evalDAG_rel (fun x (a b : ρ x) => a = b) (NegBoxRelSet S) g g i (fun _ _ => rfl) hStep
           τ hSig
    with ⟨v₁, v₂, hev₁, hev₂, hvRel⟩
  have hEq : v₁ = v₂ := by
    have hInj := Option.some.inj (hev₁.symm.trans hev₂)
    exact eq_of_heq (Sigma.mk.inj hInj).2
  subst hEq
  exact ⟨v₁, hev₁, hvRel⟩

/-- Multi-module Negative Seal non-interference: if no module reachable from `i` in `g` is
    `runner`, then linking all transitive imports via `evalDAG g i` yields an exported function
    `Box S τ → σ` whose first-order result cannot depend on the `Box S τ` payload. -/
theorem dag_negative_seal_noninterference
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {S : Tag} {runner : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol)) (i : Fin n)
    (hNoRunner : ∀ k, Reachable g i k → (g.impl k).modName ≠ runner)
    {τ σ : RTy sig} (hFO : σ.firstOrderNoBox = true)
    (hSig : dagSig g i = some (.arr (.box S τ) σ)) :
    ∃ (f : SemTy ρ (.box S τ) → SemTy ρ σ),
      evalDAG (ρ := ρ) g i = some ⟨.arr (.box S τ) σ, f⟩ ∧
      ∀ (x₁ x₂ : SemTy ρ τ), f x₁ = f x₂ := by
  rcases dag_negative_seal_set_rel (ρ := ρ) (· = S) g i
      (fun k hk _ htag hA => hNoRunner k hk (hElimOnlyRunner _ (htag ▸ hA))) hSig
    with ⟨f, hev, hfRel⟩
  exact ⟨f, hev, fun x₁ x₂ => rel_eq_of_firstOrder hFO (hfRel x₁ x₂ (Or.inl rfl))⟩

/-- Topological corollary: when `runner` may appear only at the top node `n - 1`, acyclicity
    (`g.acyclic`) prevents every lower module `i < n - 1` from transitively importing `runner`,
    so `evalDAG g i` is automatically non-interfering with respect to `Box S`. -/
theorem dag_top_runner_noninterference
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {S : Tag} {runner : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    {n : Nat} (g : ModuleDAG n (BoundaryMod sig pol))
    (hRunnerTopOnly : ∀ (j : Fin n), j.val < n - 1 → (g.impl j).modName ≠ runner)
    (i : Fin n) (hi : i.val < n - 1)
    {τ σ : RTy sig} (hFO : σ.firstOrderNoBox = true)
    (hSig : dagSig g i = some (.arr (.box S τ) σ)) :
    ∃ (f : SemTy ρ (.box S τ) → SemTy ρ σ),
      evalDAG (ρ := ρ) g i = some ⟨.arr (.box S τ) σ, f⟩ ∧
      ∀ (x₁ x₂ : SemTy ρ τ), f x₁ = f x₂ :=
  dag_negative_seal_noninterference hElimOnlyRunner g i
    (fun k hk => hRunnerTopOnly k (Nat.lt_of_le_of_lt (reachable_le hk) hi))
    hFO hSig

/-! ## 5. Corollary C: Multi-Module Bi-Sealed ADT Representation Refactoring -/

private def allFin : (n : Nat) → List (Fin n)
  | 0     => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

private theorem mem_allFin : ∀ {n : Nat} (k : Fin n), k ∈ allFin n
  | 0,     ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self ..
  | _ + 1, ⟨m + 1, h⟩ =>
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨m, Nat.lt_of_succ_lt_succ h⟩, mem_allFin _, rfl⟩)

/-- Indices of modules in `g` belonging to `owner` (the residual checklist for ADT refactoring). -/
def ownerNodes {sig : PrimSig} {pol : BoundaryPolicy} (owner : Mod) {n : Nat}
    (g : ModuleDAG n (BoundaryMod sig pol)) : List (Fin n) :=
  (allFin n).filter (fun k => (g.impl k).modName == owner)

theorem mem_ownerNodes {sig : PrimSig} {pol : BoundaryPolicy} {owner : Mod} {n : Nat}
    {g : ModuleDAG n (BoundaryMod sig pol)} {k : Fin n} :
    k ∈ ownerNodes owner g ↔ (g.impl k).modName = owner := by
  simp [ownerNodes, mem_allFin]

/-- Swapping `owner` module implementations of a Bi-Sealed ADT `T` across two `ModuleDAG`s
    `g₁` and `g₂` while leaving all non-owner modules (`modName ≠ owner`) untouched preserves
    any first-order root output `σ`, with zero proof obligations on client modules. -/
theorem dag_bisealed_refactor_eq
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {T : Tag} {owner : Mod}
    (hIntro : ∀ mod, pol.canIntro T mod = true → mod = owner)
    (hElim  : ∀ mod, pol.canElim  T mod = true → mod = owner)
    (R_ADT : ∀ τ' : RTy sig, SemTy ρ τ' → SemTy ρ τ' → Prop)
    {n : Nat} (g₁ g₂ : ModuleDAG n (BoundaryMod sig pol)) (root : Fin n)
    (hDeps : ∀ k, Reachable g₁ root k → g₂.deps k = g₁.deps k)
    (hClientsUnchanged : ∀ k, Reachable g₁ root k →
      (g₁.impl k).modName ≠ owner → g₂.impl k = g₁.impl k)
    (hOwnerSim : ∀ k, Reachable g₁ root k →
      (g₁.impl k).modName = owner →
      ModStepRel (fun x (a b : ρ x) => a = b) (ADTBoxRel T R_ADT) (g₁.impl k) (g₂.impl k))
    {σ : RTy sig} (hFO : σ.firstOrderNoBox = true)
    (hSig : dagSig g₁ root = some σ) :
    ∃ (v : SemTy ρ σ),
      evalDAG (ρ := ρ) g₁ root = some ⟨σ, v⟩ ∧
      evalDAG (ρ := ρ) g₂ root = some ⟨σ, v⟩ := by
  have hStep : ∀ k, Reachable g₁ root k →
      ModStepRel (fun x (a b : ρ x) => a = b) (ADTBoxRel T R_ADT) (g₁.impl k) (g₂.impl k) := by
    intro k hk
    by_cases hOwn : (g₁.impl k).modName = owner
    · exact hOwnerSim k hk hOwn
    · rw [hClientsUnchanged k hk hOwn]
      exact ModStepRel.of_respects (g₁.impl k)
        (respectsRel_adt_of_ne hIntro hElim hOwn (fun x (a b : ρ x) => a = b) R_ADT (g₁.impl k).body)
  rcases evalDAG_rel (fun x (a b : ρ x) => a = b) (ADTBoxRel T R_ADT) g₁ g₂ root hDeps hStep σ hSig
    with ⟨v₁, v₂, hev₁, hev₂, hvRel⟩
  have hEq : v₁ = v₂ := rel_eq_of_firstOrder hFO hvRel
  subst hEq
  exact ⟨v₁, hev₁, hev₂⟩

/-- Certificate packaging of `dag_bisealed_refactor_eq`: verifying `ModStepRel` solely on
    `ownerNodes owner g₁` suffices for observable equivalence of `g₁` and `g₂` at `root`. -/
theorem dag_bisealed_refactor_cert
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {T : Tag} {owner : Mod}
    (hIntro : ∀ mod, pol.canIntro T mod = true → mod = owner)
    (hElim  : ∀ mod, pol.canElim  T mod = true → mod = owner)
    (R_ADT : ∀ τ' : RTy sig, SemTy ρ τ' → SemTy ρ τ' → Prop)
    {n : Nat} (g₁ g₂ : ModuleDAG n (BoundaryMod sig pol)) (root : Fin n)
    (hDeps : ∀ k, Reachable g₁ root k → g₂.deps k = g₁.deps k)
    (hClientsUnchanged : ∀ k, Reachable g₁ root k →
      (g₁.impl k).modName ≠ owner → g₂.impl k = g₁.impl k)
    {σ : RTy sig} (hFO : σ.firstOrderNoBox = true)
    (hSig : dagSig g₁ root = some σ) :
    Cert (fun k => ModStepRel (fun x (a b : ρ x) => a = b) (ADTBoxRel T R_ADT) (g₁.impl k) (g₂.impl k))
         (ownerNodes owner g₁)
         (∃ (v : SemTy ρ σ),
           evalDAG (ρ := ρ) g₁ root = some ⟨σ, v⟩ ∧
           evalDAG (ρ := ρ) g₂ root = some ⟨σ, v⟩) :=
  ⟨fun hAll => dag_bisealed_refactor_eq hIntro hElim R_ADT g₁ g₂ root hDeps hClientsUnchanged
    (fun k _ hOwn => hAll k (mem_ownerNodes.mpr hOwn)) hFO hSig⟩

end Residual
