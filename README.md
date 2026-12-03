# Residual Verification

English | [日本語](README.ja.md)

**Formal Foundations of Residual Verification: Sound Localization of Review Obligations via Boundary Types and Conservation Laws**

Instead of requiring a 100% automated proof of an entire application—or falling back to unsound heuristics—**Residual Verification** mechanically subtracts what has been proved and isolates a finite, zero-blind-spot residual checklist `Γ` (`Cert holds Γ P`) that a human reviewer or downstream solver must inspect.

This repository provides a self-contained, language-independent Lean 4 formalization with **zero external Lean dependencies**, **zero `sorry`**, and **zero custom axioms**.

---

## Core Ideas

1. **Graded Evidence & CEGAR `SAVEPOINT` Algebra (`Residual/Algebra`)**
   - Unifies exact transformations (`.exact Δ`), static over-approximators (`.approx Δ`), and refuters (`.refuted`) under one `Tool` interface.
   - Sequential composition (`Tool.comp`) forms a strict monoid on exact tools while automatically rolling downstream refutations back across `.approx` boundaries (CEGAR), preventing false alarms without swallowing real counterexamples.
   - Compositional specification extraction over acyclic module graphs (`ModuleDAG`, `ModularExtractor`) guarantees that refactoring implementation bodies—or splitting modules—within the same `(Spec, Γ)` fiber requires **zero human re-review**.

2. **Two-Bit Boundary Calculus (`Residual/Kernel/Boundary.lean`)**
   - A single total polymorphic calculus parameterized by a per-tag, per-module 2-bit policy (`canIntro`, `canElim`) and one binary logical relation (`fundamental_theorem`) simultaneously derives:
     - Pair and list parametricity (`free_theorem_pair_identity`, `free_theorem_list_naturality`)
     - Positive seal invariant preservation (`positive_seal_open`, covering both dynamic guarded `trySeal` and context-aware `EnvBoxValid` `wrap`)
     - Negative seal higher-order non-interference and selective declassification (`secret_cannot_leak_to_int`, `declassification_noninterference`)
     - Bi-sealed ADT representation independence across distinct carrier types (`bisealed_adt_representation_independence`, `money_cross_type_rep_independence`)

3. **Arithmetic Conservation Laws (`Residual/Kernel/{Affine,Effect}.lean`, `Residual/Bridge/SealLocalizer.lean`)**
   - Replaces heavy substructural and separation logics with additive `Nat` potential laws discharged by `omega`:
     - **Token-Mass Conservation (`Affine`):** `Copy` values carry zero token mass (`copy_has_zero_mass`), allowing free duplication and closure capture while preventing double consumption of `Once` capabilities (`valToks + tr.count ≤ tokenMass`).
     - **Shuffle-Monoid Resource Conservation (`Effect`):** `bracket` and `par` preserve `Balanced` (`count(acquire) = count(release)`) and `PrefixSafe` under arbitrary concurrent interleaving, failure, and cancellation.
     - **AST-Mass Partition (`SealLocalizer`):** `shallowSize + residualGateCost = astSize`, turning Positive Seal localization into a cost-monotone `.approx` `Localizer`.

---

## Architecture & Directory Layout

Responsibilities are physically enforced by Lean's `import` graph:

```text
Residual.lean                     -- Root umbrella import
Residual/
├── Algebra/                      -- [1. Verification Contracts & Combinators] (language-independent)
│   ├── Cert.lean                 -- Cert, ExactCert, Stratum ([P]/[S]/[T]/[E]), totalCost, dedup
│   ├── Tool.lean                 -- Verdict (exact | approx | refuted), Tool.comp (CEGAR), Localizer
│   └── SpecGraph.lean            -- SoundExtractor, ModuleDAG, ModularExtractor, fiber refactoring
│
├── Kernel/                       -- [2. Orthogonal Micro-Calculi] (every file has ZERO internal imports)
│   ├── RefTy.lean                -- Shape × List Ref orthogonal refined type product
│   ├── Boundary.lean             -- Single-module total polymorphic core + 2-bit policy + trySeal + EnvBoxValid
│   ├── Affine.lean               -- Copy (mass 0) vs. Once (mass 1) token-mass conservation
│   └── Effect.lean               -- 5-primitive structured concurrency & shuffle-monoid conservation
│
├── Bridge/                       -- [3. Cross-Layer Instantiations] (connects Kernel models to Algebra)
│   ├── SealLocalizer.lean        -- Boundary → Algebra.Tool (astSize_partition + .approx sealLocalizer)
│   ├── ModularBoundary.lean      -- Boundary × Algebra.SpecGraph (DAG module linking + topological non-interference)
│   └── TwoStageEffect.lean       -- RefTy/Effect → Cert + two-stage Boundary × Effect composition
│
└── Audit/                        -- [4. Anti-Rot Counterexamples & Concrete Scenarios]
    ├── AlgebraCounterexamples.lean -- CEGAR false-alarm, SAVEPOINT split, local-only DAG break, diamond dedup
    ├── KernelCounterexamples.lean  -- Flat RefTy, open intro, erasable neg-seal, Array.isArray, Once capture, InterruptibleExec
    └── Scenarios.lean              -- End-to-end scenarios (trySeal, EnvBoxValid addPos, ModuleDAG, CEGAR, FSM)
```

### Strict Import Rules

1. **`Kernel/*` imports nothing in `Residual`.** Each semantic model is self-contained and readable from line 1 without cross-pillar coupling.
2. **`Algebra/*` imports only `Algebra/*`.** Defines abstract verification contracts without coupling to any object language.
3. **`Bridge/*` imports `Algebra/*` and `Kernel/*`.** Cross-layer instantiations live exclusively here.
4. **`Audit/*` isolates counterexample witnesses and concrete scenarios.** Every core hypothesis is paired with a machine-checked counterexample proving it cannot be dropped.

---

## Trust Strata & Explicit Non-Goals

| Stratum | Responsibility | Proved vs. Assumed |
|---|---|---|
| **`[P]` Platform (TCB)** | Lean 4 kernel, target-language elaborator, runtime primitives | Assumes target elaborators enforce the pure/total subset and target runtimes refine `Effect.Exec` (`bracket` uninterruptible release, `par` cleanup join). |
| **`[S]` Specification** | Alignment between extracted `Spec` and human intent `Goal` | Proves that any refactoring preserving `(Spec, Γ)` preserves `Goal` with zero re-review of implementation bodies. |
| **`[T]` Testing / Analysis** | Over-approximators, finite exhaustive checks, refuters | Proves `Tool.comp` propagates exact refutations while rolling back false alarms across `.approx` tools. |
| **`[E]` External** | External IO / FFI contracts | Proves every runtime `.ext` event appears in `declaredExts prog` (`effectExternalCert_dedup`). |

### Explicit Non-Goals

- **Not a monolithic unified calculus:** `Boundary`, `Affine`, and `Effect` are intentionally kept as orthogonal micro-calculi rather than merged into one large AST.
- **Pure, total, reflection-free core in `Kernel/Boundary.lean`:** Divergence, mutation, exceptions, and runtime type inspection (`typeof`, `Array.isArray`) are excluded by design; enforcing that pure code stays within this fragment belongs to a target-language elaborator.
- **Abstract vs. concrete extractors:** `Algebra/SpecGraph.lean` proves compositional consequences of `SoundExtractor` / `ModularExtractor`; `Bridge/ModularBoundary.lean` instantiates it for `BoundaryMod`, while target-compiler instantiations belong to downstream language implementations.

---

## Build

With Nix:

```bash
nix develop --command lake build
```

Or directly with Lean 4 / Lake:

```bash
lake build
```

## License

[MIT](LICENSE)
