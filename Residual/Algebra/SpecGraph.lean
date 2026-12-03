import Residual.Algebra.Cert

/-!
  Residual/Algebra/SpecGraph.lean
  ==================================
  Forgetful specification extraction (`SoundExtractor`) and compositional separate
  checking over acyclic module graphs (`ModuleDAG`, `ModularExtractor`).

  Layer: `Algebra` (imports only `Residual.Algebra.Cert`).
  Note: Concrete extractors for a specific target language must prove `sound` / `modSound`
  in Layer 2; the theorems here establish the compositional contract Consequences.
-/

namespace Residual

/-! ## 1. Single-Module Forgetful Spec Extraction & Fiber Refactoring -/

structure SoundExtractor {α : Type} (holds : α → Prop) (Impl Spec : Type) where
  extract     : Impl → Spec
  obligations : Impl → List α
  satisfies   : Impl → Spec → Prop
  sound       : ∀ impl, Cert holds (obligations impl) (satisfies impl (extract impl))

/-- If `(spec, Γ₁)` has already been reviewed and `impl₂` stays in the same extracted fiber
    without introducing obligations outside `Γ₁`, `Goal impl₂` follows without re-reviewing `impl₂`. -/
theorem fiber_refactor_no_rereview
    {α Impl Spec : Type} {holds : α → Prop}
    (E : SoundExtractor holds Impl Spec)
    (Goal : Impl → Prop)
    (spec : Spec) (Γ₁ : List α)
    (hCheckedAxioms : AllHold holds Γ₁)
    (hCheckedSpec : ∀ impl, E.satisfies impl spec → Goal impl)
    (impl₂ : Impl)
    (hSameSig : E.extract impl₂ = spec)
    (hNoNewAxioms : ∀ a ∈ E.obligations impl₂, a ∈ Γ₁) :
    Goal impl₂ := by
  apply hCheckedSpec impl₂
  rw [← hSameSig]
  exact (E.sound impl₂).sound (fun a ha => hCheckedAxioms a (hNoNewAxioms a ha))

/-! ## 2. Acyclic Module Dependency Graph & Separate-Check Contract -/

/-- Topologically indexed acyclic module graph: `i` may only import `j` with `j.val < i.val`. -/
structure ModuleDAG (n : Nat) (Impl : Type) where
  impl    : Fin n → Impl
  deps    : Fin n → List (Fin n)
  acyclic : ∀ (i : Fin n), ∀ j ∈ deps i, j.val < i.val

structure ModularExtractor {α : Type} (holds : α → Prop) (Impl Spec : Type) where
  extractMod : Impl → List Spec → Spec
  localObls  : Impl → List Spec → List α
  satisfies  : ∀ {n}, ModuleDAG n Impl → Fin n → Spec → Prop
  modSound :
    ∀ {n} (g : ModuleDAG n Impl) (i : Fin n) (depSpecs : Fin n → Spec),
      (∀ j ∈ g.deps i, satisfies g j (depSpecs j)) →
      AllHold holds (localObls (g.impl i) ((g.deps i).map depSpecs)) →
      satisfies g i (extractMod (g.impl i) ((g.deps i).map depSpecs))

/-! ## 3. Recursive Spec Extraction & Transitive Obligation Closure -/

def mapAttach {α β : Type} : (xs : List α) → (∀ x ∈ xs, β) → List β
  | [],      _ => []
  | x :: xs, f => f x (List.mem_cons_self ..) :: mapAttach xs (fun y hy => f y (List.mem_cons_of_mem x hy))

theorem mapAttach_eq_map {α β : Type} (xs : List α) (g : α → β) :
    mapAttach xs (fun x _ => g x) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [mapAttach, ih]

theorem mem_flatMap_mapAttach {α β : Type} {xs : List α} {f : ∀ x ∈ xs, List β} {y : β} :
    y ∈ (mapAttach xs f).flatten ↔ ∃ (x : α) (hx : x ∈ xs), y ∈ f x hx := by
  induction xs with
  | nil => simp [mapAttach]
  | cons x xs ih =>
    simp only [mapAttach, List.flatten_cons, List.mem_append, List.mem_cons]
    exact ⟨fun | Or.inl hy => ⟨x, Or.inl rfl, hy⟩
               | Or.inr hy => let ⟨z, hz, hyz⟩ := ih.mp hy; ⟨z, Or.inr hz, hyz⟩,
           fun | ⟨_, Or.inl rfl, hyz⟩ => Or.inl hyz
               | ⟨z, Or.inr hz, hyz⟩  => Or.inr (ih.mpr ⟨z, hz, hyz⟩)⟩

def specOf {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) : Spec :=
  E.extractMod (g.impl i)
    (mapAttach (g.deps i) (fun j hj =>
      have : j.val < i.val := g.acyclic i j hj
      specOf E g j))
termination_by i.val

theorem specOf_eq {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl) (i : Fin n) :
    specOf E g i = E.extractMod (g.impl i) ((g.deps i).map (specOf E g)) := by
  rw [specOf]; congr 1; exact mapAttach_eq_map (g.deps i) (specOf E g)

def localOblsOf {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) : List α :=
  E.localObls (g.impl i) ((g.deps i).map (specOf E g))

def transitiveObls {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) : List α :=
  localOblsOf E g i ++
    (mapAttach (g.deps i) (fun j hj =>
      have : j.val < i.val := g.acyclic i j hj
      transitiveObls E g j)).flatten
termination_by i.val

theorem mem_transitiveObls {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) (a : α) :
    a ∈ transitiveObls E g i ↔
      a ∈ localOblsOf E g i ∨ ∃ j ∈ g.deps i, a ∈ transitiveObls E g j := by
  rw [transitiveObls, List.mem_append, mem_flatMap_mapAttach]; simp only [exists_prop]

theorem transitiveObls_eq {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl) (i : Fin n) :
    transitiveObls E g i = localOblsOf E g i ++ ((g.deps i).map (transitiveObls E g)).flatten := by
  rw [transitiveObls]; congr 2; exact mapAttach_eq_map (g.deps i) (transitiveObls E g)

/-! ## 4. Compositional Certificates & DAG Fiber Invariance -/

theorem graph_cert {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) :
    Cert holds (transitiveObls E g i) (E.satisfies g i (specOf E g i)) := by
  constructor
  intro hAll
  rw [specOf_eq]
  apply E.modSound g i (specOf E g)
  · intro j hj
    have : j.val < i.val := g.acyclic i j hj
    exact (graph_cert E g j).sound
      (fun a ha => hAll a ((mem_transitiveObls E g i a).mpr (Or.inr ⟨j, hj, ha⟩)))
  · exact fun a ha => hAll a ((mem_transitiveObls E g i a).mpr (Or.inl ha))
termination_by i.val

theorem graph_cert_dedup {α Impl Spec : Type} [DecidableEq α] {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (i : Fin n) :
    Cert holds (dedup (transitiveObls E g i)) (E.satisfies g i (specOf E g i)) :=
  (graph_cert E g i).dedup

theorem spec_fiber_invariant_across_dag {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat}
    (g₁ g₂ : ModuleDAG n Impl)
    (hSameDeps : ∀ i, g₂.deps i = g₁.deps i)
    (hLocalFiber : ∀ i,
      E.extractMod (g₂.impl i) ((g₁.deps i).map (specOf E g₁)) =
      E.extractMod (g₁.impl i) ((g₁.deps i).map (specOf E g₁)))
    (i : Fin n) :
    specOf E g₂ i = specOf E g₁ i := by
  rw [specOf_eq E g₂ i, specOf_eq E g₁ i, hSameDeps i]
  have hMap : (g₁.deps i).map (specOf E g₂) = (g₁.deps i).map (specOf E g₁) := by
    apply List.map_congr_left
    intro j hj
    have : j.val < i.val := g₁.acyclic i j hj
    exact spec_fiber_invariant_across_dag E g₁ g₂ hSameDeps hLocalFiber j
  rw [hMap, hLocalFiber i]
termination_by i.val

def ModularExtractor.toSoundExtractor {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) (n : Nat) (root : Fin n) :
    SoundExtractor holds (ModuleDAG n Impl) Spec where
  extract g := specOf E g root
  obligations g := transitiveObls E g root
  satisfies g s := E.satisfies g root s
  sound g := graph_cert E g root

theorem graph_fiber_refactor_no_rereview {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat}
    (g₁ g₂ : ModuleDAG n Impl) (root : Fin n)
    (Goal : ModuleDAG n Impl → Prop)
    (hSameDeps : ∀ i, g₂.deps i = g₁.deps i)
    (hLocalFiber : ∀ i,
      E.extractMod (g₂.impl i) ((g₁.deps i).map (specOf E g₁)) =
      E.extractMod (g₁.impl i) ((g₁.deps i).map (specOf E g₁)))
    (hCheckedAxioms : AllHold holds (transitiveObls E g₁ root))
    (hCheckedSpec : ∀ g, E.satisfies g root (specOf E g₁ root) → Goal g)
    (hNoNewTransitiveAxioms :
      ∀ a ∈ transitiveObls E g₂ root, a ∈ transitiveObls E g₁ root) :
    Goal g₂ :=
  fiber_refactor_no_rereview (E.toSoundExtractor n root) Goal
    (specOf E g₁ root) (transitiveObls E g₁ root)
    hCheckedAxioms hCheckedSpec g₂
    (spec_fiber_invariant_across_dag E g₁ g₂ hSameDeps hLocalFiber root)
    hNoNewTransitiveAxioms

theorem graph_topology_change_no_rereview
    {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec)
    {n₁ n₂ : Nat} (g₁ : ModuleDAG n₁ Impl) (root₁ : Fin n₁)
    (g₂ : ModuleDAG n₂ Impl) (root₂ : Fin n₂)
    (Goal : ∀ {k}, ModuleDAG k Impl → Fin k → Prop)
    (hCheckedAxioms : AllHold holds (transitiveObls E g₁ root₁))
    (hCheckedSpec : ∀ {k} (g : ModuleDAG k Impl) (r : Fin k),
      E.satisfies g r (specOf E g₁ root₁) → Goal g r)
    (hSameRootSig : specOf E g₂ root₂ = specOf E g₁ root₁)
    (hNoNewAxioms : ∀ a ∈ transitiveObls E g₂ root₂, a ∈ transitiveObls E g₁ root₁) :
    Goal g₂ root₂ := by
  apply hCheckedSpec g₂ root₂
  rw [← hSameRootSig]
  exact (graph_cert E g₂ root₂).sound (fun a ha => hCheckedAxioms a (hNoNewAxioms a ha))

/-! ## 5. Reachability & Pure Subgraph Theorem -/

inductive Reachable {n : Nat} {Impl : Type} (g : ModuleDAG n Impl) : Fin n → Fin n → Prop where
  | refl (i : Fin n) : Reachable g i i
  | step {i j k : Fin n} (hdep : j ∈ g.deps i) (hrest : Reachable g j k) : Reachable g i k

theorem reachable_local_in_transitive {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    {src dst : Fin n} (hreach : Reachable g src dst)
    {a : α} (hloc : a ∈ localOblsOf E g dst) :
    a ∈ transitiveObls E g src := by
  induction hreach with
  | refl i => exact (mem_transitiveObls E g i a).mpr (Or.inl hloc)
  | step hdep _ ih => exact (mem_transitiveObls E g _ a).mpr (Or.inr ⟨_, hdep, ih hloc⟩)

theorem transitive_has_owner {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (m : Fin n) {a : α} (hm : a ∈ transitiveObls E g m) :
    ∃ dst, Reachable g m dst ∧ a ∈ localOblsOf E g dst := by
  rcases (mem_transitiveObls E g m a).mp hm with hloc | ⟨j, hj, hjTrans⟩
  · exact ⟨m, Reachable.refl m, hloc⟩
  · have : j.val < m.val := g.acyclic m j hj
    rcases transitive_has_owner E g j hjTrans with ⟨dst, hreach, hloc⟩
    exact ⟨dst, Reachable.step hj hreach, hloc⟩
termination_by m.val

theorem transitive_only_empty {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (stratum : α → Stratum) (s : Stratum)
    (i : Fin n)
    (hNoS : ∀ dst, Reachable g i dst → ∀ a ∈ localOblsOf E g dst, stratum a ≠ s) :
    only stratum s (transitiveObls E g i) = [] := by
  cases h : only stratum s (transitiveObls E g i) with
  | nil => rfl
  | cons a _ =>
    exfalso
    have hmem : a ∈ only stratum s (transitiveObls E g i) := by rw [h]; exact List.mem_cons_self ..
    simp only [only, List.mem_filter, decide_eq_true_eq] at hmem
    rcases transitive_has_owner E g i hmem.1 with ⟨dst, hreach, hloc⟩
    exact hNoS dst hreach a hloc hmem.2

theorem pure_subgraph_soundness {α Impl Spec : Type} {holds : α → Prop}
    (E : ModularExtractor holds Impl Spec) {n : Nat} (g : ModuleDAG n Impl)
    (stratum : α → Stratum) (root : Fin n)
    (hNoT : ∀ dst, Reachable g root dst → ∀ a ∈ localOblsOf E g dst, stratum a ≠ .testing)
    (hNoE : ∀ dst, Reachable g root dst → ∀ a ∈ localOblsOf E g dst, stratum a ≠ .external)
    (hP : AllHold holds (only stratum .platform (transitiveObls E g root)))
    (hS : AllHold holds (only stratum .spec (transitiveObls E g root))) :
    E.satisfies g root (specOf E g root) :=
  pure_spec_soundness stratum (graph_cert E g root)
    (transitive_only_empty E g stratum .testing root hNoT)
    (transitive_only_empty E g stratum .external root hNoE)
    hP hS

end Residual
