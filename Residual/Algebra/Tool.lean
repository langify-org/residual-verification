import Residual.Algebra.Cert

/-!
  Residual/Algebra/Tool.lean
  =============================
  Three-way verification `Verdict` (`exact | approx | refuted`), `Tool` composition
  with approximate rollback (`SAVEPOINT` semantics), and cost-monotone `Localizer`
  combinators (`comp`, `bestOf`).

  Layer: `Algebra` (imports only `Residual.Algebra.Cert`).
-/

namespace Residual

/-! ## 1. Three-Way `Verdict` & Unified `Tool` Interface -/

/-- Outcome of checking a single obligation `a`:
    - `exact  Δ` : equivalence (`AllHold Δ ↔ holds a`).
    - `approx Δ` : over-approximation (`AllHold Δ → holds a`); downstream refutation rolls back to `exact [a]`.
    - `refuted`  : disproof (`¬ holds a`). -/
inductive Verdict (α : Type) where
  | exact  (Δ : List α)
  | approx (Δ : List α)
  | refuted
  deriving DecidableEq, Repr

def Verdict.residual? {α : Type} : Verdict α → Option (List α)
  | .exact Δ  => some Δ
  | .approx Δ => some Δ
  | .refuted  => none

def Verdict.and {α : Type} : Verdict α → Verdict α → Verdict α
  | .refuted,   _          => .refuted
  | _,          .refuted   => .refuted
  | .exact Δ₁,  .exact Δ₂  => .exact  (Δ₁ ++ Δ₂)
  | .exact Δ₁,  .approx Δ₂ => .approx (Δ₁ ++ Δ₂)
  | .approx Δ₁, .exact Δ₂  => .approx (Δ₁ ++ Δ₂)
  | .approx Δ₁, .approx Δ₂ => .approx (Δ₁ ++ Δ₂)

structure Tool {α : Type} (holds : α → Prop) where
  run : α → Verdict α
  sound_exact  : ∀ a Δ, run a = .exact  Δ → (AllHold holds Δ ↔ holds a)
  sound_approx : ∀ a Δ, run a = .approx Δ → (AllHold holds Δ → holds a)
  sound_refute : ∀ a,   run a = .refuted  → ¬ holds a

theorem Tool.sound_residual {α : Type} {holds : α → Prop} (T : Tool holds)
    {a : α} {Δ : List α} (h : (T.run a).residual? = some Δ) :
    AllHold holds Δ → holds a := by
  cases hr : T.run a <;> rw [hr] at h <;> cases h
  · exact (T.sound_exact a Δ hr).mp
  · exact T.sound_approx a Δ hr

structure DecisiveTool {α : Type} (holds : α → Prop) extends Tool holds where
  decisive : ∀ a, run a = .exact [] ∨ run a = .refuted

theorem DecisiveTool.decides {α : Type} {holds : α → Prop}
    (T : DecisiveTool holds) (a : α) :
    holds a ∨ ¬ holds a := by
  rcases T.decisive a with hok | href
  · left; exact (T.sound_exact a [] hok).mp (fun _ h => by cases h)
  · right; exact T.sound_refute a href

/-! ### Finite Exhaustive Decision Helper (`checkAll`) -/

def checkAll {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

theorem checkAll_sound {n : Nat} (f : Fin n → Bool) (h : checkAll f = true) :
    ∀ i : Fin n, f i = true :=
  fun i => (List.all_eq_true.mp h) i (List.mem_finRange i)

theorem checkAll_refute {n : Nat} (f : Fin n → Bool) (h : checkAll f = false) :
    ¬ (∀ i : Fin n, f i = true) := by
  intro hall
  have htrue : checkAll f = true := List.all_eq_true.mpr (fun i _ => hall i)
  rw [h] at htrue; cases htrue

def DecisiveTool.ofCheckAll (n : Nat) :
    DecisiveTool (fun (f : Fin n → Bool) => ∀ i, f i = true) where
  run f := if checkAll f then .exact [] else .refuted
  sound_exact f Δ h := by
    cases hc : checkAll f <;> simp [hc] at h
    subst h; exact ⟨fun _ => checkAll_sound f hc, fun _ _ hx => by cases hx⟩
  sound_approx f _ h := by cases hc : checkAll f <;> simp [hc] at h
  sound_refute f h := by
    cases hc : checkAll f <;> simp [hc] at h
    exact checkAll_refute f hc
  decisive f := by cases checkAll f <;> simp

/-! ## 2. Checklist Evaluation (`runAll`) & Composition (`Tool.comp`) -/

def runAll {α : Type} (step : α → Verdict α) : List α → Verdict α
  | []        => .exact []
  | b :: rest => (step b).and (runAll step rest)

theorem runAll_sound_exact {α : Type} {holds : α → Prop} (T : Tool holds) :
    ∀ (Δ res : List α), runAll T.run Δ = .exact res →
      (AllHold holds res ↔ AllHold holds Δ) := by
  intro Δ
  induction Δ with
  | nil => intro res hrun; cases hrun; exact Iff.rfl
  | cons b rest ih =>
    intro res hrun; dsimp [runAll] at hrun
    cases hb : T.run b <;> cases hr : runAll T.run rest <;> simp [hb, hr, Verdict.and] at hrun
    subst hrun
    have hrest := ih _ hr
    have hbiff := T.sound_exact b _ hb
    constructor
    · intro hres x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbiff.mp (fun y hy => hres y (List.mem_append_left _ hy))
      · exact hrest.mp (fun y hy => hres y (List.mem_append_right _ hy)) x hx'
    · intro hΔ x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hbiff.mpr (hΔ b (List.mem_cons_self ..)) x h1
      · exact hrest.mpr (fun y hy => hΔ y (List.mem_cons_of_mem b hy)) x h2

theorem runAll_sound_residual {α : Type} {holds : α → Prop} (T : Tool holds) :
    ∀ (Δ res : List α), (runAll T.run Δ).residual? = some res →
      AllHold holds res → AllHold holds Δ := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ h; cases h
  | cons b rest ih =>
    intro res hrun hres; dsimp [runAll] at hrun
    cases hb : T.run b <;> cases hr : runAll T.run rest <;>
      simp [hb, hr, Verdict.and, Verdict.residual?] at hrun
    all_goals
      subst hrun; intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact T.sound_residual (by simp [hb, Verdict.residual?])
          (fun y hy => hres y (List.mem_append_left _ hy))
      · exact ih _ (by simp [hr, Verdict.residual?])
          (fun y hy => hres y (List.mem_append_right _ hy)) x hx'

theorem runAll_sound_refute {α : Type} {holds : α → Prop} (T : Tool holds) :
    ∀ (Δ : List α), runAll T.run Δ = .refuted → ∃ b ∈ Δ, ¬ holds b := by
  intro Δ
  induction Δ with
  | nil => intro h; cases h
  | cons b rest ih =>
    intro hrun; dsimp [runAll] at hrun
    cases hb : T.run b with
    | refuted => exact ⟨b, List.mem_cons_self .., T.sound_refute b hb⟩
    | exact _ | approx _ =>
      cases hr : runAll T.run rest <;> simp [hb, hr, Verdict.and] at hrun
      rcases ih hr with ⟨x, hx, hnx⟩
      exact ⟨x, List.mem_cons_of_mem b hx, hnx⟩

theorem Tool.applyCert {α : Type} {holds : α → Prop} {Γ res : List α} {P : Prop}
    (T : Tool holds) (c : Cert holds Γ P) (hrun : (runAll T.run Γ).residual? = some res) :
    Cert holds res P :=
  ⟨fun hres => c.sound (runAll_sound_residual T Γ res hrun hres)⟩

theorem Tool.refuteExactCert {α : Type} {holds : α → Prop} {Γ : List α} {P : Prop}
    (T : Tool holds) (ec : ExactCert holds Γ P) (href : runAll T.run Γ = .refuted) :
    ¬ P := by
  rcases runAll_sound_refute T Γ href with ⟨b, hb, hnb⟩
  exact fun hp => hnb (ec.complete hp b hb)

def Tool.id {α : Type} (holds : α → Prop) : Tool holds where
  run a := .exact [a]
  sound_exact a Δ h := by
    cases h
    exact ⟨fun hΔ => hΔ a (List.mem_cons_self ..),
           fun ha x hx => by have : x = a := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx _ _ h := by cases h
  sound_refute _ h := by cases h

/-- Sequential composition of tools:
    - Through `.exact Δ`: forwards `T₂`'s verdict directly (including `.refuted`).
    - Through `.approx Δ`: weakens residuals to `.approx`, and rolls a downstream `.refuted`
      back to `.exact [a]` (`SAVEPOINT` rollback). -/
def Tool.comp {α : Type} {holds : α → Prop} (T₁ T₂ : Tool holds) : Tool holds where
  run a :=
    match T₁.run a with
    | .refuted  => .refuted
    | .exact Δ  => runAll T₂.run Δ
    | .approx Δ =>
      match runAll T₂.run Δ with
      | .exact res  => .approx res
      | .approx res => .approx res
      | .refuted    => .exact [a]
  sound_exact a res hrun := by
    cases h1 : T₁.run a with
    | refuted => rw [h1] at hrun; cases hrun
    | exact Δ => rw [h1] at hrun; exact (runAll_sound_exact T₂ Δ res hrun).trans (T₁.sound_exact a Δ h1)
    | approx Δ =>
      rw [h1] at hrun; dsimp only at hrun
      cases h2 : runAll T₂.run Δ <;> simp [h2] at hrun
      subst hrun
      exact ⟨fun hΔ => hΔ a (List.mem_cons_self ..),
             fun ha x hx => by have : x = a := List.mem_singleton.mp hx; simpa [this] using ha⟩
  sound_approx a res hrun hres := by
    cases h1 : T₁.run a with
    | refuted => rw [h1] at hrun; cases hrun
    | exact Δ =>
      rw [h1] at hrun
      exact (T₁.sound_exact a Δ h1).mp
        (runAll_sound_residual T₂ Δ res (by simp [hrun, Verdict.residual?]) hres)
    | approx Δ =>
      rw [h1] at hrun; dsimp only at hrun
      cases h2 : runAll T₂.run Δ <;> simp [h2] at hrun
      all_goals
        subst hrun
        exact T₁.sound_approx a Δ h1 (runAll_sound_residual T₂ Δ _ (by simp [h2, Verdict.residual?]) hres)
  sound_refute a hrun := by
    cases h1 : T₁.run a with
    | refuted => exact T₁.sound_refute a h1
    | exact Δ =>
      rw [h1] at hrun
      rcases runAll_sound_refute T₂ Δ hrun with ⟨b, hb, hnb⟩
      exact fun ha => hnb ((T₁.sound_exact a Δ h1).mpr ha b hb)
    | approx Δ =>
      rw [h1] at hrun; dsimp only at hrun
      cases h2 : runAll T₂.run Δ <;> simp [h2] at hrun

/-! ## 3. Monoid Laws on Exact Tools -/

theorem verdict_and_exact_nil {α : Type} (v : Verdict α) : v.and (.exact []) = v := by
  cases v <;> simp [Verdict.and]

theorem verdict_and_exact_nil_left {α : Type} (v : Verdict α) : (Verdict.exact []).and v = v := by
  cases v <;> simp [Verdict.and]

theorem verdict_and_assoc {α : Type} (u v w : Verdict α) : (u.and v).and w = u.and (v.and w) := by
  cases u <;> cases v <;> cases w <;> simp [Verdict.and, List.append_assoc]

theorem runAll_id {α : Type} {holds : α → Prop} (Δ : List α) :
    runAll (Tool.id holds).run Δ = .exact Δ := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => dsimp [runAll]; rw [ih]; rfl

theorem runAll_append {α : Type} (step : α → Verdict α) (Δ₁ Δ₂ : List α) :
    runAll step (Δ₁ ++ Δ₂) = (runAll step Δ₁).and (runAll step Δ₂) := by
  induction Δ₁ with
  | nil => simp [runAll, verdict_and_exact_nil_left]
  | cons _ _ ih => simp [runAll, ih, verdict_and_assoc]

theorem Tool.id_comp {α : Type} {holds : α → Prop} (T : Tool holds) (a : α) :
    ((Tool.id holds).comp T).run a = T.run a := by
  simp [Tool.comp, Tool.id, runAll, verdict_and_exact_nil]

theorem Tool.comp_id {α : Type} {holds : α → Prop} (T : Tool holds) (a : α) :
    (T.comp (Tool.id holds)).run a = T.run a := by
  dsimp [Tool.comp]; cases T.run a <;> simp [runAll_id]

def Tool.IsExact {α : Type} {holds : α → Prop} (T : Tool holds) : Prop :=
  ∀ a Δ, T.run a ≠ .approx Δ

theorem runAll_no_approx {α : Type} {holds : α → Prop}
    (T : Tool holds) (hE : T.IsExact) :
    ∀ L R, runAll T.run L ≠ .approx R := by
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons y ys ih =>
    intro R h; dsimp [runAll] at h
    cases hy : T.run y with
    | approx Δy => exact absurd hy (hE y Δy)
    | refuted => simp [hy, Verdict.and] at h
    | exact _ =>
      cases hys : runAll T.run ys with
      | approx Δys => exact ih Δys hys
      | refuted | exact _ => simp [hy, hys, Verdict.and] at h

theorem runAll_exact_comp {α : Type} {holds : α → Prop}
    (T₂ T₃ : Tool holds) (h₂ : T₂.IsExact) :
    ∀ Δ, runAll (T₂.comp T₃).run Δ =
      match runAll T₂.run Δ with
      | .refuted => .refuted
      | .exact res | .approx res => runAll T₃.run res := by
  intro Δ
  induction Δ with
  | nil => rfl
  | cons x xs ih =>
    change ((T₂.comp T₃).run x).and (runAll (T₂.comp T₃).run xs) = _
    rw [ih]; dsimp [Tool.comp, runAll]
    cases hx : T₂.run x with
    | approx Δx => exact absurd hx (h₂ x Δx)
    | refuted => cases runAll T₂.run xs <;> simp [Verdict.and]
    | exact Δx =>
      cases hxs : runAll T₂.run xs with
      | refuted => dsimp [Verdict.and]; cases runAll T₃.run Δx <;> rfl
      | exact _ => simp [Verdict.and, runAll_append]
      | approx Δxs => exact absurd hxs (runAll_no_approx T₂ h₂ xs Δxs)

theorem exact_comp_assoc {α : Type} {holds : α → Prop}
    (T₁ T₂ T₃ : Tool holds) (h₁ : T₁.IsExact) (h₂ : T₂.IsExact) (a : α) :
    ((T₁.comp T₂).comp T₃).run a = (T₁.comp (T₂.comp T₃)).run a := by
  dsimp [Tool.comp]
  cases h1 : T₁.run a with
  | approx Δ => exact absurd h1 (h₁ a Δ)
  | refuted => rfl
  | exact Δ =>
    change (match runAll T₂.run Δ with
            | .refuted => Verdict.refuted
            | .exact Δ' => runAll T₃.run Δ'
            | .approx Δ' => _) = runAll (T₂.comp T₃).run Δ
    rw [runAll_exact_comp T₂ T₃ h₂ Δ]
    cases h2 : runAll T₂.run Δ with
    | refuted | exact _ => rfl
    | approx res => exact absurd h2 (runAll_no_approx T₂ h₂ Δ res)

/-! ## 4. Cost-Monotone `Localizer`s & Portfolio Composition (`bestOf`) -/

structure Localizer {α : Type} (holds : α → Prop) (cost : α → Nat)
    extends Tool holds where
  cost_le : ∀ a Δ, (run a).residual? = some Δ → totalCost cost Δ ≤ cost a

theorem runAll_cost_le {α : Type} {holds : α → Prop} {cost : α → Nat}
    (L : Localizer holds cost) :
    ∀ (Δ res : List α), (runAll L.run Δ).residual? = some res →
      totalCost cost res ≤ totalCost cost Δ := by
  intro Δ
  induction Δ with
  | nil => intro res h; cases h; simp [totalCost]
  | cons b rest ih =>
    intro res hrun; dsimp [runAll] at hrun
    cases hb : L.run b <;> cases hr : runAll L.run rest <;>
      simp [hb, hr, Verdict.and, Verdict.residual?] at hrun
    all_goals
      subst hrun; rw [totalCost_append]
      have h1 := L.cost_le b _ (congrArg Verdict.residual? hb)
      have h2 := ih _ (congrArg Verdict.residual? hr)
      simp only [totalCost, List.map_cons, List.sum_cons] at h1 h2 ⊢
      omega

def Localizer.comp {α : Type} {holds : α → Prop} {cost : α → Nat}
    (L₁ L₂ : Localizer holds cost) : Localizer holds cost where
  toTool := L₁.toTool.comp L₂.toTool
  cost_le a res hrun := by
    dsimp [Tool.comp] at hrun
    cases h1 : L₁.run a with
    | refuted => rw [h1] at hrun; cases hrun
    | exact Δ =>
      rw [h1] at hrun
      exact Nat.le_trans (runAll_cost_le L₂ Δ res hrun)
        (L₁.cost_le a Δ (by simp [h1, Verdict.residual?]))
    | approx Δ =>
      rw [h1] at hrun; dsimp only at hrun
      cases h2 : runAll L₂.run Δ <;> simp [h2, Verdict.residual?] at hrun <;> subst hrun
      · exact Nat.le_trans (runAll_cost_le L₂ Δ _ (by simp [h2, Verdict.residual?]))
          (L₁.cost_le a Δ (by simp [h1, Verdict.residual?]))
      · exact Nat.le_trans (runAll_cost_le L₂ Δ _ (by simp [h2, Verdict.residual?]))
          (L₁.cost_le a Δ (by simp [h1, Verdict.residual?]))
      · simp [totalCost]

def pickBest {α : Type} (cost : α → Nat) (v₁ v₂ : Verdict α) : Verdict α :=
  match v₁, v₂ with
  | .refuted, _ | _, .refuted => .refuted
  | .exact Δ₁,  .exact Δ₂  => if totalCost cost Δ₁ ≤ totalCost cost Δ₂ then .exact Δ₁  else .exact Δ₂
  | .exact Δ₁,  .approx Δ₂ => if totalCost cost Δ₁ ≤ totalCost cost Δ₂ then .exact Δ₁  else .approx Δ₂
  | .approx Δ₁, .exact Δ₂  => if totalCost cost Δ₁ ≤ totalCost cost Δ₂ then .approx Δ₁ else .exact Δ₂
  | .approx Δ₁, .approx Δ₂ => if totalCost cost Δ₁ ≤ totalCost cost Δ₂ then .approx Δ₁ else .approx Δ₂

def Localizer.bestOf {α : Type} {holds : α → Prop} {cost : α → Nat}
    (L₁ L₂ : Localizer holds cost) : Localizer holds cost where
  run a := pickBest cost (L₁.run a) (L₂.run a)
  sound_exact a Δ hrun := by
    dsimp [pickBest] at hrun
    cases h1 : L₁.run a <;> cases h2 : L₂.run a <;> simp [h1, h2] at hrun
    · split at hrun <;> (cases hrun; first | exact L₁.sound_exact a _ h1 | exact L₂.sound_exact a _ h2)
    · split at hrun <;> cases hrun; exact L₁.sound_exact a _ h1
    · split at hrun <;> cases hrun; exact L₂.sound_exact a _ h2
    · split at hrun <;> cases hrun
  sound_approx a Δ hrun := by
    dsimp [pickBest] at hrun
    cases h1 : L₁.run a <;> cases h2 : L₂.run a <;> simp [h1, h2] at hrun
    · split at hrun <;> cases hrun
    · split at hrun <;> cases hrun; exact L₂.sound_approx a _ h2
    · split at hrun <;> cases hrun; exact L₁.sound_approx a _ h1
    · split at hrun <;> (cases hrun; first | exact L₁.sound_approx a _ h1 | exact L₂.sound_approx a _ h2)
  sound_refute a hrun := by
    dsimp [pickBest] at hrun
    cases h1 : L₁.run a with
    | refuted => exact L₁.sound_refute a h1
    | exact _ | approx _ =>
      cases h2 : L₂.run a with
      | refuted => exact L₂.sound_refute a h2
      | exact _ | approx _ => simp [h1, h2] at hrun; split at hrun <;> cases hrun
  cost_le a Δ hrun := by
    dsimp [pickBest] at hrun
    cases h1 : L₁.run a <;> cases h2 : L₂.run a <;> simp [h1, h2] at hrun
    all_goals
      first
      | (split at hrun
         · simp [Verdict.residual?] at hrun; subst hrun
           exact L₁.cost_le a _ (congrArg Verdict.residual? h1)
         · simp [Verdict.residual?] at hrun; subst hrun
           exact L₂.cost_le a _ (congrArg Verdict.residual? h2))
      | (simp [Verdict.residual?] at hrun)

theorem Localizer.bestOf_cost_min {α : Type} {holds : α → Prop} {cost : α → Nat}
    (L₁ L₂ : Localizer holds cost) (a : α) (Δ₁ Δ₂ Δ : List α)
    (h1 : (L₁.run a).residual? = some Δ₁)
    (h2 : (L₂.run a).residual? = some Δ₂)
    (hb : ((L₁.bestOf L₂).run a).residual? = some Δ) :
    totalCost cost Δ ≤ totalCost cost Δ₁ ∧ totalCost cost Δ ≤ totalCost cost Δ₂ := by
  dsimp [Localizer.bestOf, pickBest] at hb
  cases hr1 : L₁.run a <;> cases hr2 : L₂.run a <;> simp [hr1, hr2, Verdict.residual?] at h1 h2
  all_goals
    subst h1; subst h2; simp only [hr1, hr2] at hb
    split at hb <;> (simp [Verdict.residual?] at hb; subst hb; omega)

end Residual
