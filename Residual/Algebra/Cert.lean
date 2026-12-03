/-!
  Residual/Algebra/Cert.lean
  =============================
  Core obligation checklists, trust strata, review cost, and contraction (`dedup`).

  Layer: `Algebra` (language-independent verification contracts; zero internal imports).
-/

namespace Residual

/-! ## 1. Certificates (`Cert`) & Exact Certificates (`ExactCert`) -/

/-- Every residual obligation `a ∈ Γ` holds under its semantic interpretation `holds`. -/
def AllHold {α : Type} (holds : α → Prop) (Γ : List α) : Prop :=
  ∀ a ∈ Γ, holds a

/-- `Cert holds Γ P` states that verifying the finite checklist `Γ` is sufficient for `P`. -/
structure Cert {α : Type} (holds : α → Prop) (Γ : List α) (P : Prop) : Prop where
  sound : AllHold holds Γ → P

/-- `ExactCert holds Γ P` states `AllHold holds Γ ↔ P`:
    `Γ` is sufficient for `P`, and refuting any item in `Γ` refutes `P`. -/
structure ExactCert {α : Type} (holds : α → Prop) (Γ : List α) (P : Prop) : Prop
    extends Cert holds Γ P where
  complete : P → AllHold holds Γ

namespace Cert

theorem proven {α : Type} {holds : α → Prop} {P : Prop} (h : P) :
    Cert holds [] P :=
  ⟨fun _ => h⟩

theorem assume {α : Type} {holds : α → Prop} (a : α) :
    Cert holds [a] (holds a) :=
  ⟨fun h => h a (List.mem_cons_self ..)⟩

theorem assumeExact {α : Type} {holds : α → Prop} (a : α) :
    ExactCert holds [a] (holds a) where
  sound h := h a (List.mem_cons_self ..)
  complete ha x hx := by
    have : x = a := List.mem_singleton.mp hx
    simpa [this] using ha

theorem app {α : Type} {holds : α → Prop} {Γ₁ Γ₂ : List α} {P Q : Prop}
    (f : Cert holds Γ₁ (P → Q)) (x : Cert holds Γ₂ P) :
    Cert holds (Γ₁ ++ Γ₂) Q :=
  ⟨fun h =>
    f.sound (fun a ha => h a (List.mem_append_left Γ₂ ha))
            (x.sound (fun a ha => h a (List.mem_append_right Γ₁ ha)))⟩

theorem and {α : Type} {holds : α → Prop} {Γ₁ Γ₂ : List α} {P Q : Prop}
    (p : Cert holds Γ₁ P) (q : Cert holds Γ₂ Q) :
    Cert holds (Γ₁ ++ Γ₂) (P ∧ Q) :=
  ⟨fun h =>
    ⟨p.sound (fun a ha => h a (List.mem_append_left Γ₂ ha)),
     q.sound (fun a ha => h a (List.mem_append_right Γ₁ ha))⟩⟩

theorem weaken {α : Type} {holds : α → Prop} {Γ₁ Γ₂ : List α} {P : Prop}
    (hsub : ∀ a ∈ Γ₁, a ∈ Γ₂) (c : Cert holds Γ₁ P) :
    Cert holds Γ₂ P :=
  ⟨fun h => c.sound (fun a ha => h a (hsub a ha))⟩

end Cert

/-! ## 2. Trust Strata (`[P] / [S] / [T] / [E]`) -/

inductive Stratum where
  | platform  -- [P] TCB: compiler, kernel, runtime
  | spec      -- [S] Human specification alignment
  | testing   -- [T] Empirical testing
  | external  -- [E] External IO / FFI boundaries
  deriving DecidableEq, Repr

def only {α : Type} (stratum : α → Stratum) (s : Stratum) (Γ : List α) : List α :=
  Γ.filter (fun a => decide (stratum a = s))

/-- Partitioning a checklist into the four strata preserves sufficiency. -/
theorem stratified_soundness {α : Type} {holds : α → Prop} {Γ : List α} {P : Prop}
    (stratum : α → Stratum)
    (c : Cert holds Γ P)
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ))
    (hT : AllHold holds (only stratum .testing Γ))
    (hE : AllHold holds (only stratum .external Γ)) :
    P := by
  apply c.sound
  intro a ha
  have hmem : ∀ s, stratum a = s → a ∈ only stratum s Γ := by
    intro s hs; simp [only, List.mem_filter, ha, hs]
  cases hs : stratum a
  · exact hP a (hmem .platform hs)
  · exact hS a (hmem .spec hs)
  · exact hT a (hmem .testing hs)
  · exact hE a (hmem .external hs)

/-- When `[T]` and `[E]` buckets are empty, `[P]` and `[S]` suffice for `P`. -/
theorem pure_spec_soundness {α : Type} {holds : α → Prop} {Γ : List α} {P : Prop}
    (stratum : α → Stratum)
    (c : Cert holds Γ P)
    (hNoT : only stratum .testing Γ = [])
    (hNoE : only stratum .external Γ = [])
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ)) :
    P :=
  stratified_soundness stratum c hP hS
    (by rw [hNoT]; intro _ h; cases h)
    (by rw [hNoE]; intro _ h; cases h)

/-! ## 3. Review Cost & Checklist Contraction (`dedup`) -/

def totalCost {α : Type} (cost : α → Nat) (Γ : List α) : Nat :=
  (Γ.map cost).sum

theorem totalCost_append {α : Type} (cost : α → Nat) (Γ₁ Γ₂ : List α) :
    totalCost cost (Γ₁ ++ Γ₂) = totalCost cost Γ₁ + totalCost cost Γ₂ := by
  simp [totalCost, List.map_append, List.sum_append]

/-- Checklist deduplication: prevents duplicate obligations (e.g., from diamond imports)
    from inflating review cost. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then dedup rest else a :: dedup rest

theorem mem_dedup {α : Type} [DecidableEq α] (Γ : List α) (x : α) :
    x ∈ dedup Γ ↔ x ∈ Γ := by
  induction Γ with
  | nil => simp [dedup]
  | cons a rest ih =>
    dsimp [dedup]
    split
    · rename_i ha
      rw [ih]
      exact ⟨List.mem_cons_of_mem a, fun hx => by
        rcases List.mem_cons.mp hx with rfl | hx' <;> assumption⟩
    · simp only [List.mem_cons, ih]

theorem Cert.dedup {α : Type} [DecidableEq α] {holds : α → Prop} {Γ : List α} {P : Prop}
    (c : Cert holds Γ P) :
    Cert holds (Residual.dedup Γ) P :=
  c.weaken (fun a ha => (mem_dedup Γ a).mpr ha)

theorem ExactCert.dedup {α : Type} [DecidableEq α] {holds : α → Prop} {Γ : List α} {P : Prop}
    (ec : ExactCert holds Γ P) :
    ExactCert holds (Residual.dedup Γ) P where
  sound := (ec.toCert.dedup).sound
  complete hp a ha := ec.complete hp a ((mem_dedup Γ a).mp ha)

theorem totalCost_dedup_le {α : Type} [DecidableEq α] (cost : α → Nat) (Γ : List α) :
    totalCost cost (dedup Γ) ≤ totalCost cost Γ := by
  induction Γ with
  | nil => simp [dedup, totalCost]
  | cons a rest ih =>
    dsimp [dedup]; split <;> (simp only [totalCost, List.map_cons, List.sum_cons] at ih ⊢; omega)

theorem only_dedup_empty {α : Type} [DecidableEq α] (stratum : α → Stratum) (s : Stratum)
    (Γ : List α) (h : only stratum s Γ = []) :
    only stratum s (dedup Γ) = [] := by
  cases hd : only stratum s (dedup Γ) with
  | nil => rfl
  | cons a _ =>
    exfalso
    have hmem : a ∈ only stratum s (dedup Γ) := by rw [hd]; exact List.mem_cons_self ..
    simp only [only, List.mem_filter, decide_eq_true_eq] at hmem
    have hmem' : a ∈ only stratum s Γ := by
      simp only [only, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_dedup Γ a).mp hmem.1, hmem.2⟩
    rw [h] at hmem'; cases hmem'

end Residual
