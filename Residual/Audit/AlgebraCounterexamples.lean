import Residual.Algebra.Tool
import Residual.Algebra.SpecGraph

/-!
  Residual/Audit/AlgebraCounterexamples.lean
  =============================================
  Machine-checked counterexamples and structural witnesses for `Residual/Algebra/*`.

  Audited hypothesis / property mapping (only the rows listed here are claimed):
  | Algebra Target | Violated / Tested Condition | Witness Theorem |
  |---|---|---|
  | `DecisiveTool.ofCheckAll` | Dropping finite obligation without execution | `naive_decidable_drop_unsound` |
  | `Tool.comp` (`.approx` rollback) | Propagating `.refuted` across `.approx` without rollback | `naive_overapprox_refutation_is_false_alarm` |
  | `Tool.comp` associativity | Nesting `.approx` tools (`exact_comp_assoc` drops exactness) | `nested_approx_savepoint_split` |
  | `fiber_refactor_no_rereview` | Dropping `SoundExtractor.sound` | `untruthful_extractor_breaks_goal` |
  | `Cert.dedup` | Diamond module graph obligation duplication | `diamond_dag_dedup_eliminates_double_counting` |
  | `graph_cert` | Checking `localOblsOf` instead of `transitiveObls` | `local_only_axioms_miss_downstream_break` |

  Layer: `Audit` (isolates toy witness types from `Algebra/`).
-/

namespace Residual.Audit

/-- Dropping a finite obligation without executing it is unsound (`fun _ => false`). -/
theorem naive_decidable_drop_unsound :
    ¬ (∃ T : Tool (fun (f : Fin 2 → Bool) => ∀ i, f i = true),
        ∀ f, (T.run f).residual? = some []) := by
  rintro ⟨T, hdrop⟩
  have htrue : ∀ i : Fin 2, (fun _ => false) i = true :=
    T.sound_residual (hdrop _) (fun _ h => by cases h)
  cases htrue ⟨0, by decide⟩

/-! ### Over-Approximation False Alarm vs. CEGAR Rollback -/

inductive ArithDemo where
  | xMinusXNonNeg
  | intervalNonNeg
  deriving DecidableEq

def ArithDemo.holds : ArithDemo → Prop
  | .xMinusXNonNeg => ∀ x : Int, 0 ≤ x → x ≤ 100 → 0 ≤ x - x
  | .intervalNonNeg => ∀ y : Int, -100 ≤ y → y ≤ 100 → 0 ≤ y

def demoIntervalOverApprox : Tool ArithDemo.holds where
  run
    | .xMinusXNonNeg => .approx [.intervalNonNeg]
    | .intervalNonNeg => .exact [.intervalNonNeg]
  sound_exact a Δ h := by
    cases a <;> cases h
    exact ⟨fun hΔ => hΔ _ (List.mem_cons_self ..),
           fun ha x hx => by have : x = .intervalNonNeg := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx a _ h _ := by cases a <;> cases h; intro x _ _; omega
  sound_refute a h := by cases a <;> cases h

def demoIntervalRefuter : Tool ArithDemo.holds where
  run
    | .xMinusXNonNeg => .exact [.xMinusXNonNeg]
    | .intervalNonNeg => .refuted
  sound_exact a Δ h := by
    cases a <;> cases h
    exact ⟨fun hΔ => hΔ _ (List.mem_cons_self ..),
           fun ha x hx => by have : x = .xMinusXNonNeg := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx a _ h := by cases a <;> cases h
  sound_refute a h := by
    cases a <;> cases h
    intro h0; have : (0 : Int) ≤ -1 := h0 (-1) (by omega) (by omega); omega

theorem naive_overapprox_refutation_is_false_alarm :
    (match demoIntervalOverApprox.run .xMinusXNonNeg with
     | .refuted => Verdict.refuted
     | .exact Δ | .approx Δ => runAll demoIntervalRefuter.run Δ) = .refuted ∧
    ArithDemo.holds .xMinusXNonNeg ∧
    (demoIntervalOverApprox.comp demoIntervalRefuter).run .xMinusXNonNeg =
      .exact [.xMinusXNonNeg] :=
  ⟨rfl, fun _ _ _ => by omega, rfl⟩

/-- Without `SoundExtractor.sound`, equal extracted specs cannot protect `Goal`. -/
theorem untruthful_extractor_breaks_goal :
    ∃ (extract : Bool → Unit) (satisfies : Bool → Unit → Prop) (Goal : Bool → Prop)
      (impl₁ impl₂ : Bool),
      extract impl₁ = extract impl₂ ∧
      (∀ i, satisfies i () → Goal i) ∧
      satisfies impl₁ () ∧
      ¬ Goal impl₂ :=
  ⟨fun _ => (), fun i _ => i = true, fun i => i = true, true, false,
   rfl, fun _ h => h, rfl, by decide⟩

/-! ### Nested `.approx` CEGAR `SAVEPOINT` Non-Associativity -/

inductive SavepointObl | A | B | C deriving DecidableEq

def SavepointObl.holds : SavepointObl → Prop
  | .A | .B => True
  | .C      => False

private theorem spSingleton (x : SavepointObl) :
    AllHold SavepointObl.holds [x] ↔ SavepointObl.holds x :=
  ⟨fun h => h x (List.mem_cons_self ..),
   fun hx y hy => by have : y = x := List.mem_singleton.mp hy; simpa [this] using hx⟩

def spT1 : Tool SavepointObl.holds where
  run | .A => .approx [.B] | x => .exact [x]
  sound_exact a _ h := by cases a <;> cases h <;> exact spSingleton _
  sound_approx a _ h _ := by cases a <;> cases h; trivial
  sound_refute a h := by cases a <;> cases h

def spT2 : Tool SavepointObl.holds where
  run | .B => .approx [.C] | x => .exact [x]
  sound_exact a _ h := by cases a <;> cases h <;> exact spSingleton _
  sound_approx a _ h _ := by cases a <;> cases h; trivial
  sound_refute a h := by cases a <;> cases h

def spT3 : Tool SavepointObl.holds where
  run | .C => .refuted | x => .exact [x]
  sound_exact a _ h := by cases a <;> cases h <;> exact spSingleton _
  sound_approx a _ h := by cases a <;> cases h
  sound_refute a h := by cases a <;> cases h; exact id

theorem nested_approx_savepoint_split :
    ((spT1.comp spT2).comp spT3).run .A = .exact [.A] ∧
    (spT1.comp (spT2.comp spT3)).run .A = .approx [.B] ∧
    ((spT1.comp spT2).comp spT3).run .A ≠ (spT1.comp (spT2.comp spT3)).run .A :=
  ⟨rfl, rfl, by decide⟩

/-! ### Diamond DAG Contraction & Transitive Obligation Necessity -/

theorem diamond_dag_dedup_eliminates_double_counting :
    let holds : String → Prop := fun _ => True
    let cost : String → Nat := fun _ => 10
    let E : ModularExtractor holds (List String) Unit :=
      { extractMod := fun _ _ => ()
        localObls  := fun obls _ => obls
        satisfies  := fun _ _ _ => True
        modSound   := fun _ _ _ _ _ => trivial }
    let leaf : Fin 4 := ⟨0, by decide⟩
    let midA : Fin 4 := ⟨1, by decide⟩
    let midB : Fin 4 := ⟨2, by decide⟩
    let root : Fin 4 := ⟨3, by decide⟩
    let deps4 : Fin 4 → List (Fin 4)
      | ⟨0, _⟩ => []
      | ⟨1, _⟩ => [leaf]
      | ⟨2, _⟩ => [leaf]
      | ⟨3, _⟩ => [midA, midB]
    let acyclic4 : ∀ i, ∀ j ∈ deps4 i, j.val < i.val := by
      intro i j hj
      match i with
      | ⟨0, _⟩ => cases hj
      | ⟨1, _⟩ => simp [deps4] at hj; subst hj; simp [leaf]
      | ⟨2, _⟩ => simp [deps4] at hj; subst hj; simp [leaf]
      | ⟨3, _⟩ => simp [deps4] at hj; rcases hj with rfl | rfl <;> simp [midA, midB]
    let impl4 : Fin 4 → List String
      | ⟨0, _⟩ => ["stripe.charge"]
      | _      => []
    let g : ModuleDAG 4 (List String) := ⟨impl4, deps4, acyclic4⟩
    transitiveObls E g root = ["stripe.charge", "stripe.charge"] ∧
    dedup (transitiveObls E g root) = ["stripe.charge"] ∧
    totalCost cost (dedup (transitiveObls E g root)) <
      totalCost cost (transitiveObls E g root) := by
  intro holds cost E leaf midA midB root deps4 acyclic4 impl4 g
  have hLeaf : transitiveObls E g leaf = ["stripe.charge"] := by rw [transitiveObls_eq]; rfl
  have hMidA : transitiveObls E g midA = ["stripe.charge"] := by
    rw [transitiveObls_eq]
    change [] ++ [transitiveObls E g leaf].flatten = ["stripe.charge"]; rw [hLeaf]; rfl
  have hMidB : transitiveObls E g midB = ["stripe.charge"] := by
    rw [transitiveObls_eq]
    change [] ++ [transitiveObls E g leaf].flatten = ["stripe.charge"]; rw [hLeaf]; rfl
  have hRoot : transitiveObls E g root = ["stripe.charge", "stripe.charge"] := by
    rw [transitiveObls_eq]
    change [] ++ [transitiveObls E g midA, transitiveObls E g midB].flatten =
      ["stripe.charge", "stripe.charge"]
    rw [hMidA, hMidB]; rfl
  refine ⟨hRoot, ?_, ?_⟩ <;> (rw [hRoot]; decide)

theorem local_only_axioms_miss_downstream_break :
    let holds : Bool → Prop := fun b => b = true
    let E : ModularExtractor holds Bool Unit :=
      { extractMod := fun _ _ => ()
        localObls := fun impl _ => if impl then [] else [false]
        satisfies := fun {n} g i _ => ∀ dst, Reachable g i dst → g.impl dst = true
        modSound := fun {n} g i _ hDeps hLoc dst hreach => by
          cases hreach with
          | refl =>
            cases hi : g.impl i with
            | true => rfl
            | false =>
              have hmem : false ∈ (if g.impl i then ([] : List Bool) else [false]) := by simp [hi]
              exact absurd (hLoc false hmem) (by decide)
          | step hdep hrest => exact hDeps _ hdep dst hrest }
    let leaf : Fin 2 := ⟨0, by decide⟩
    let root : Fin 2 := ⟨1, by decide⟩
    let deps2 : Fin 2 → List (Fin 2) := fun i => if i.val = 1 then [leaf] else []
    let acyclic2 : ∀ i, ∀ j ∈ deps2 i, j.val < i.val := by
      intro i j hj
      by_cases h1 : i.val = 1
      · simp [deps2, h1] at hj; subst hj; simp [leaf]; omega
      · simp [deps2, h1] at hj
    let g₁ : ModuleDAG 2 Bool := ⟨fun _ => true, deps2, acyclic2⟩
    let g₂ : ModuleDAG 2 Bool := ⟨fun i => i.val == 1, deps2, acyclic2⟩
    specOf E g₁ root = specOf E g₂ root ∧
    localOblsOf E g₁ root = [] ∧
    localOblsOf E g₂ root = [] ∧
    E.satisfies g₁ root (specOf E g₁ root) ∧
    ¬ E.satisfies g₂ root (specOf E g₂ root) ∧
    false ∈ transitiveObls E g₂ root := by
  intro holds E leaf root deps2 acyclic2 g₁ g₂
  have hreach : Reachable g₂ root leaf :=
    Reachable.step (by simp [g₂, deps2, root, leaf]) (Reachable.refl leaf)
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro hsat
    have hleaf : g₂.impl leaf = true := hsat leaf hreach
    simp [g₂, leaf] at hleaf
  · exact reachable_local_in_transitive E g₂ hreach (by simp [localOblsOf, E, g₂, leaf])

end Residual.Audit
