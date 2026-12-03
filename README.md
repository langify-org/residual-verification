# Residual Verification

English | [日本語](README.ja.md)

**Formal Foundations of Residual Verification: Sound Localization of Review Obligations via Boundary Types and Conservation Laws**

Instead of requiring a 100% automated proof of an entire application—or falling back to unsound heuristics—**Residual Verification** mechanically subtracts what has been proved and isolates a finite, zero-blind-spot residual checklist `Γ` (`Cert holds Γ P`) that a human reviewer or downstream solver must inspect.

This repository provides a self-contained, language-independent Lean 4 formalization with **zero external Lean dependencies**, **zero `sorry`**, and **zero custom axioms**.

---

## Core Ideas

1. **Graded Evidence & `SAVEPOINT` Rollback Algebra (`Residual/Algebra`)**
   - Unifies exact transformations (`.exact Δ`), static over-approximators (`.approx Δ`), and refuters (`.refuted`) under one `Tool` interface.
   - Sequential composition (`Tool.comp`) forms a strict monoid on exact tools while automatically rolling downstream refutations back across `.approx` boundaries (`SAVEPOINT` semantics), preventing false refutations without swallowing real counterexamples.
   - Compositional specification extraction over acyclic module graphs (`ModuleDAG`, `ModularExtractor`) guarantees that refactoring implementation bodies—or splitting modules—within the same `(Spec, Γ)` fiber requires **zero human re-review**.

2. **Two-Bit Boundary Calculus & Relational Separate Compilation (`Residual/Kernel/Boundary.lean`, `Residual/Bridge/ModularBoundary.lean`)**
   - A single total polymorphic calculus parameterized by a language-agnostic primitive signature (`PrimSig`: base types, literals, unary/binary operations and predicates), a per-tag, per-module 2-bit policy (`canIntro`, `canElim`), and one binary logical relation (`fundamental_theorem`) simultaneously derives:
     - Pair, list, and abstract-type parametricity (`free_theorem_pair_identity`, `free_theorem_list_naturality`, `free_theorem_abstract_rep_independence`)
     - Positive seal invariant preservation—both multi-brand (`PosBoxRelFamily`, `positive_seal_family_open`) and single-brand (`positive_seal_open`)—covering dynamic guarded `trySeal` and context-aware `EnvBoxValidFamily` / `EnvBoxValid` `wrap`
     - Negative seal higher-order non-interference and selective declassification (`secret_cannot_leak_to_int`, `declassification_noninterference`)
     - Bi-sealed ADT representation independence over a shared carrier (`bisealed_adt_representation_independence`)
   - Lifted to acyclic module graphs via `evalDAG_rel`, this single relational engine yields compositional Positive Seal certificates (both multi-brand `dag_multi_positive_seal_cert` and single-brand `dag_positive_seal_cert`), multi-module Negative Seal non-interference over linked exports (`dag_negative_seal_noninterference`), and zero-client-rereview Bi-Sealed ADT module replacement (`dag_bisealed_refactor_cert`).

3. **Arithmetic Conservation Laws & Syntactic Cost Partition (`Residual/Kernel/{Affine,Effect}.lean`, `Residual/Bridge/SealLocalizer.lean`)**
   - Replaces heavy substructural and separation logics with additive `Nat` laws discharged by `omega`:
     - **Token-Mass Conservation (`Affine`):** `Copy` values carry zero token mass (`copy_has_zero_mass`), allowing free duplication and closure capture while preventing double consumption of `Once` capabilities (`valToks + tr.count ≤ tokenMass`).
     - **Shuffle-Monoid Resource Conservation (`Effect`):** `bracket` and `par` preserve `Balanced` (`count(acquire) = count(release)`) and `PrefixSafe` under arbitrary concurrent interleaving, failure, and cancellation.
     - **Syntactic AST-Mass Partition Identity (`SealLocalizer`):** `shallowSize + residualGateCost = astSize` accounts for the exact number of AST nodes eliminated vs. retained under Positive Seal localization, turning `sealLocalizer` into a cost-monotone `.approx` `Localizer`.

---

## Architecture & Directory Layout

The library is organized into four layers following strict `import` conventions:

```text
Residual.lean                     -- Root umbrella import
Residual/
├── Algebra/                      -- [1. Verification Contracts & Combinators] (language-independent)
│   ├── Cert.lean                 -- Cert, ExactCert, Stratum ([P]/[S]/[T]/[E]), totalCost, dedup
│   ├── Tool.lean                 -- Verdict (exact | approx | refuted), Tool.comp, Localizer
│   └── SpecGraph.lean            -- SoundExtractor, ModuleDAG, ModularExtractor, fiber refactoring
│
├── Kernel/                       -- [2. Orthogonal Micro-Calculi] (every file has zero internal imports)
│   ├── RefTy.lean                -- Shape × List Ref orthogonal refined type product
│   ├── Boundary.lean             -- Single-module total polymorphic core + PrimSig + 2-bit policy + multi-brand Positive Seal
│   ├── Affine.lean               -- Copy (mass 0) vs. Once (mass 1) token-mass conservation
│   └── Effect.lean               -- 5-primitive structured concurrency & shuffle-monoid conservation
│
├── Bridge/                       -- [3. Cross-Layer Bridges] (connects Boundary and Effect to Algebra)
│   ├── SealLocalizer.lean        -- Boundary → Algebra.Tool (astSize_partition + multi-brand gates + sealLocalizer)
│   ├── ModularBoundary.lean      -- Relational DAG linking (evalDAG_rel: multi/single Positive, Negative, Bi-Sealed swap)
│   └── EffectBridge.lean         -- Effect → Cert + parametric capability-bounded Effect staging
│
└── Audit/                        -- [4. Anti-Rot Counterexamples & Concrete Scenarios]
    ├── AlgebraCounterexamples.lean -- Hypothesis-to-counterexample witnesses for Algebra
    ├── KernelCounterexamples.lean  -- Single-hypothesis-drop counterexamples for Kernel
    ├── BridgeCounterexamples.lean  -- Single-hypothesis-drop & non-extension witnesses for Bridge
    └── Scenarios.lean              -- End-to-end scenarios (trySeal, addPos, 2-brand PrimSig DAG, Pos/Neg/ADT DAGs, FSM)
```

### Layer Conventions

1. **`Kernel/*` has zero internal imports.** Each semantic model is self-contained and readable from line 1 without cross-pillar coupling (`RefTy` and `Affine` are kept standalone in `Kernel/` without artificial `Bridge` wrappers).
2. **`Algebra/*` imports only `Algebra/*`.** Defines abstract verification contracts without coupling to any object language.
3. **`Bridge/*` imports `Algebra/*` and `Kernel/*`.** Instantiates `Localizer`, `ModularExtractor`, and `Cert` bridges for `Boundary` and `Effect`.
4. **`Audit/*` maps hypotheses to machine-checked counterexamples.** The header tables in `AlgebraCounterexamples.lean`, `KernelCounterexamples.lean`, and `BridgeCounterexamples.lean` record the exact hypotheses audited via single-hypothesis-drop witnesses.

---

## Trust Strata, Non-Goals & Current Limitations

| Stratum | Responsibility | Proved vs. Assumed |
|---|---|---|
| **`[P]` Platform (TCB)** | Lean 4 kernel, target-language elaborator, runtime primitives | Assumes target elaborators enforce module-name authenticity (`BoundaryMod.modName`) and the pure/total subset, and target runtimes refine `Effect.Exec` (`bracket` uninterruptible release, `par` cleanup join). |
| **`[S]` Specification** | Alignment between extracted `Spec` and human intent `Goal` | Proves that any refactoring preserving `(Spec, Γ)` preserves `Goal` with zero re-review of implementation bodies. |
| **`[T]` Testing / Analysis** | Over-approximators, finite exhaustive checks, refuters | Proves `Tool.comp` propagates exact refutations while rolling back false refutations across `.approx` tools. |
| **`[E]` External** | External IO / FFI contracts | Proves every runtime `.ext` event appears in `declaredExts prog` (`effectExternalCert_dedup`). |

### Explicit Non-Goals

- **Not a monolithic unified calculus:** `Boundary`, `Affine`, and `Effect` are intentionally kept as orthogonal micro-calculi rather than merged into one large AST.
- **Pure, total, reflection-free core in `Kernel/Boundary.lean`:** Divergence, mutation, exceptions, and runtime type inspection (`typeof`, `Array.isArray`) are excluded by design; enforcing that pure code stays within this fragment belongs to a target-language elaborator.
- **Abstract vs. concrete extractors:** `Algebra/SpecGraph.lean` proves compositional consequences of `SoundExtractor` / `ModularExtractor`; `Bridge/ModularBoundary.lean` instantiates it for `BoundaryMod`, while target-compiler instantiations belong to downstream language implementations.

### Current Limitations

- **Visible carrier in `.box tag τ`:** `.box tag τ` seals invariants and encodings over a visible carrier `τ` (`bisealed_adt_representation_independence`, `dag_bisealed_refactor_cert`). Hiding distinct carrier types (`Int × Int` vs. `Int`) across `BoundaryMod` interfaces requires abstract/existential module type signatures (`free_theorem_abstract_rep_independence` models cross-carrier independence via `.tvar` parametricity).
- **Path-insensitive `wrap` gates:** `OwnerGatesValid` and `OwnerGatesValidFamily` provide `EnvBoxValid` / `EnvBoxValidFamily` to `wrap` sites (supporting compositional operators such as `Pos + Pos → Pos`), but do not thread path conditions from enclosing `ite` or `caseSum` branches. Consequently, an `ite`-guarded `wrap x` leaves an unprovable open gate (`∀ x, P x`) in the residual checklist (`branch_guarded_wrap_leaves_residual_gate`), or rolls back to `.exact [wholeTerm]` when a downstream refuter rejects an unreachable closed gate (`dead_code_approx_rollback`). Branch-guarded smart constructors should therefore use `trySeal` (`trySeal_smart_constructor_discharged`).
- **Single-brand `Localizer` instantiation:** `sealLocalizer` instantiates `Algebra.Localizer` for single-brand `SealObl`; the multi-brand AST-mass partition (`astSize_partition_family`) and generic DAG extractor (`gateExtractor` / `multiBoundaryExtractor`) are proved directly without a separate multi-brand `Localizer` wrapper.

---

## Build

With Nix:

```bash
nix develop --command lake build
```

Or directly with Lean 4 / Lake (pinned via `lean-toolchain`):

```bash
lake build
```

## License

[MIT](LICENSE)
