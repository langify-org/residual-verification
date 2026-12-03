/-!
  Residual/Kernel/Effect.lean
  ==============================
  Structured concurrency primitives (`pure`, `ext`, `seq`, `bracket`, `par`) and
  shuffle-monoid resource conservation (`Balanced ∧ PrefixSafe`) + external containment.

  Layer: `Kernel` (zero internal imports).
  Scope: Proves compositional closure of structured concurrency invariants assuming
  the target runtime implements `bracket` with uninterruptible `release` and `par` with
  sibling cleanup join (`[P]` runtime contract).
-/

namespace Residual.Effect

/-! ## 1. Events, Structured Effect AST, and Concurrent Shuffle (`Interleave`) -/

inductive Event (Ext Res : Type) where
  | ext     (name : Ext)
  | acquire (r : Res)
  | release (r : Res)
  deriving DecidableEq, Repr

inductive Outcome where
  | ok
  | err
  | cancelled
  deriving DecidableEq, Repr

inductive Eff (Ext Res : Type) where
  | pure    (ok : Bool)
  | ext     (name : Ext)
  | seq     (e₁ e₂ : Eff Ext Res)
  | bracket (r : Res) (use : Eff Ext Res)
  | par     (e₁ e₂ : Eff Ext Res)

def declaredExts {Ext Res : Type} : Eff Ext Res → List Ext
  | .pure _      => []
  | .ext name    => [name]
  | .seq e₁ e₂   => declaredExts e₁ ++ declaredExts e₂
  | .bracket _ u => declaredExts u
  | .par e₁ e₂   => declaredExts e₁ ++ declaredExts e₂

inductive Interleave {α : Type} : List α → List α → List α → Prop where
  | nil : Interleave [] [] []
  | left  {x t₁ t₂ t} : Interleave t₁ t₂ t → Interleave (x :: t₁) t₂ (x :: t)
  | right {y t₁ t₂ t} : Interleave t₁ t₂ t → Interleave t₁ (y :: t₂) (y :: t)

/-! ## 2. Shuffle-Monoid Conservation Lemmas -/

theorem interleave_count {α : Type} [DecidableEq α] {t₁ t₂ t : List α}
    (h : Interleave t₁ t₂ t) (e : α) :
    t.count e = t₁.count e + t₂.count e := by
  induction h with
  | nil => rfl
  | left _ ih | right _ ih => simp only [List.count_cons, ih]; omega

theorem interleave_mem {α : Type} {t₁ t₂ t : List α}
    (h : Interleave t₁ t₂ t) {e : α} (he : e ∈ t) :
    e ∈ t₁ ∨ e ∈ t₂ := by
  induction h with
  | nil => cases he
  | left _ ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact Or.inl (List.mem_cons_self ..)
    · exact (ih he').elim (Or.inl ∘ List.mem_cons_of_mem _) Or.inr
  | right _ ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact Or.inr (List.mem_cons_self ..)
    · exact (ih he').elim Or.inl (Or.inr ∘ List.mem_cons_of_mem _)

theorem interleave_prefix {α : Type} {t₁ t₂ t p : List α}
    (h : Interleave t₁ t₂ t) (hp : p <+: t) :
    ∃ p₁ p₂, p₁ <+: t₁ ∧ p₂ <+: t₂ ∧ Interleave p₁ p₂ p := by
  induction h generalizing p with
  | nil =>
    rcases hp with ⟨s, hs⟩
    cases p with
    | nil => exact ⟨[], [], ⟨[], rfl⟩, ⟨[], rfl⟩, .nil⟩
    | cons _ _ => cases hs
  | left _ ih =>
    cases p with
    | nil => exact ⟨[], [], List.nil_prefix, List.nil_prefix, .nil⟩
    | cons a p' =>
      rcases hp with ⟨s, hs⟩
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      rcases ih ⟨s, hs'⟩ with ⟨p₁, p₂, h1, h2, hint⟩
      exact ⟨a :: p₁, p₂, List.cons_prefix_cons.mpr ⟨rfl, h1⟩, h2, .left hint⟩
  | right _ ih =>
    cases p with
    | nil => exact ⟨[], [], List.nil_prefix, List.nil_prefix, .nil⟩
    | cons a p' =>
      rcases hp with ⟨s, hs⟩
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      rcases ih ⟨s, hs'⟩ with ⟨p₁, p₂, h1, h2, hint⟩
      exact ⟨p₁, a :: p₂, h1, List.cons_prefix_cons.mpr ⟨rfl, h2⟩, .right hint⟩

/-! ## 3. Nondeterministic Operational Semantics (`Exec`) -/

inductive Exec {Ext Res : Type} : Eff Ext Res → Outcome → List (Event Ext Res) → Prop where
  | pure_ok    : Exec (.pure true)  .ok  []
  | pure_err   : Exec (.pure false) .err []
  | cancelled  {e} : Exec e .cancelled []
  | ext_run    {name out} : Exec (.ext name) out [.ext name]
  | seq_stop   {e₁ e₂ out tr₁} (hnot : out ≠ .ok) :
      Exec e₁ out tr₁ → Exec (.seq e₁ e₂) out tr₁
  | seq_cont   {e₁ e₂ out₂ tr₁ tr₂} :
      Exec e₁ .ok tr₁ → Exec e₂ out₂ tr₂ → Exec (.seq e₁ e₂) out₂ (tr₁ ++ tr₂)
  | bracket_acq_fail {r u} :
      Exec (.bracket r u) .err []
  | bracket_run {r u out tr_u} :
      Exec u out tr_u →
      Exec (.bracket r u) out ([.acquire r] ++ tr_u ++ [.release r])
  | par_join {e₁ e₂ out₁ out₂ out tr₁ tr₂ tr} :
      Exec e₁ out₁ tr₁ →
      Exec e₂ out₂ tr₂ →
      Interleave tr₁ tr₂ tr →
      Exec (.par e₁ e₂) out tr

/-! ## 4. Resource Conservation & External Containment -/

def Balanced {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    (tr : List (Event Ext Res)) : Prop :=
  ∀ r : Res, tr.count (.acquire r) = tr.count (.release r)

def PrefixSafe {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    (tr : List (Event Ext Res)) : Prop :=
  ∀ p, p <+: tr → ∀ r : Res, p.count (.release r) ≤ p.count (.acquire r)

private theorem append_balanced_prefixSafe {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    {t₁ t₂ : List (Event Ext Res)}
    (hb₁ : Balanced t₁) (hp₁ : PrefixSafe t₁)
    (hb₂ : Balanced t₂) (hp₂ : PrefixSafe t₂) :
    Balanced (t₁ ++ t₂) ∧ PrefixSafe (t₁ ++ t₂) := by
  refine ⟨fun r => by simp only [List.count_append, hb₁ r, hb₂ r], fun p ⟨s, hs⟩ r => ?_⟩
  by_cases hlen : p.length ≤ t₁.length
  · have hp1 : p <+: t₁ := by
      have htake := congrArg (List.take t₁.length) hs
      rw [List.take_append, List.take_left, List.take_of_length_le hlen] at htake
      exact ⟨s.take (t₁.length - p.length), htake⟩
    exact hp₁ p hp1 r
  · have hgt : t₁.length ≤ p.length := by omega
    have htake : p.take t₁.length = t₁ := by
      have h := congrArg (List.take t₁.length) hs
      rwa [List.take_append_of_le_length hgt, List.take_left] at h
    have hp_eq : p = t₁ ++ p.drop t₁.length := by
      have h := (List.take_append_drop t₁.length p).symm; rwa [htake] at h
    have hdrop : p.drop t₁.length <+: t₂ := ⟨s, by
      have h := congrArg (List.drop t₁.length) hs
      rwa [List.drop_append_of_le_length hgt, List.drop_left] at h⟩
    rw [hp_eq, List.count_append, List.count_append]
    have h1 := hb₁ r; have h2 := hp₂ (p.drop t₁.length) hdrop r; omega

private theorem bracket_balanced_prefixSafe {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    (r : Res) {t : List (Event Ext Res)}
    (hb : Balanced t) (hp : PrefixSafe t) :
    Balanced ([.acquire r] ++ t ++ [.release r]) ∧
    PrefixSafe ([.acquire r] ++ t ++ [.release r]) := by
  constructor
  · intro r'
    simp only [List.count_append, List.count_singleton]
    have h := hb r'
    by_cases heq : r = r'
    · subst heq; simp; omega
    · simp [show (Event.acquire (Ext := Ext) r == Event.acquire r') = false by simp [heq],
            show (Event.release (Ext := Ext) r == Event.release r') = false by simp [heq], h]
  · intro p hpref r'
    cases p with
    | nil => simp
    | cons a p' =>
      rcases hpref with ⟨s, hs⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      by_cases hlen : p'.length ≤ t.length
      · have hp' : p' <+: t := by
          have := congrArg (List.take t.length) hs'
          rw [List.take_append, List.take_left, List.take_of_length_le hlen] at this
          exact ⟨s.take (t.length - p'.length), this⟩
        have h1 := hp p' hp' r'
        simp only [List.count_cons,
                   show (Event.acquire (Ext := Ext) r == Event.release r') = false from rfl]
        simp; omega
      · have hfull : p' = t ++ [.release r] := by
          have hlen_eq : p'.length + s.length = t.length + 1 := by
            have := congrArg List.length hs'; simp at this; omega
          have hs_nil : s = [] := by cases s with | nil => rfl | cons _ _ => simp at hlen_eq; omega
          subst hs_nil; simpa using hs'
        rw [hfull]; have h := hb r'
        simp only [List.count_cons, List.count_append]
        by_cases heq : r = r'
        · subst heq; simp; omega
        · simp [show (Event.acquire (Ext := Ext) r == Event.acquire r') = false by simp [heq],
                show (Event.release (Ext := Ext) r == Event.release r') = false by simp [heq], h]

theorem effect_resource_conservation {Ext Res : Type} [DecidableEq Ext] [DecidableEq Res]
    {prog : Eff Ext Res} {out : Outcome} {tr : List (Event Ext Res)}
    (hexec : Exec prog out tr) :
    Balanced tr ∧ PrefixSafe tr := by
  induction hexec with
  | pure_ok | pure_err | cancelled | bracket_acq_fail =>
    exact ⟨fun _ => rfl, fun p ⟨_, hs⟩ _ => by cases p with | nil => simp | cons _ _ => cases hs⟩
  | ext_run =>
    refine ⟨fun _ => by simp, fun p ⟨s, hs⟩ _ => ?_⟩
    cases p with
    | nil => simp
    | cons _ p' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      cases p' with | nil => simp | cons _ _ => cases hs'
  | seq_stop _ _ ih => exact ih
  | seq_cont _ _ ih₁ ih₂ => exact append_balanced_prefixSafe ih₁.1 ih₁.2 ih₂.1 ih₂.2
  | @bracket_run r _ _ _ _ ih => exact bracket_balanced_prefixSafe r ih.1 ih.2
  | @par_join _ _ _ _ _ _ _ _ _ _ hint ih₁ ih₂ =>
    refine ⟨fun r => by rw [interleave_count hint, interleave_count hint, ih₁.1 r, ih₂.1 r],
            fun p hp r => ?_⟩
    rcases interleave_prefix hint hp with ⟨p₁, p₂, hp₁, hp₂, hpint⟩
    rw [interleave_count hpint, interleave_count hpint]
    have h1 := ih₁.2 p₁ hp₁ r; have h2 := ih₂.2 p₂ hp₂ r; omega

theorem effect_external_containment {Ext Res : Type}
    {prog : Eff Ext Res} {out : Outcome} {tr : List (Event Ext Res)}
    (hexec : Exec prog out tr) :
    ∀ name, Event.ext name ∈ tr → name ∈ declaredExts prog := by
  induction hexec with
  | pure_ok | pure_err | cancelled | bracket_acq_fail => intro _ h; cases h
  | ext_run => intro _ h; cases List.mem_singleton.mp h; exact List.mem_cons_self ..
  | seq_stop _ _ ih => intro name h; exact List.mem_append_left _ (ih name h)
  | seq_cont _ _ ih₁ ih₂ =>
    intro name h
    exact (List.mem_append.mp h).elim
      (fun h1 => List.mem_append_left _ (ih₁ name h1))
      (fun h2 => List.mem_append_right _ (ih₂ name h2))
  | bracket_run _ ih =>
    intro name h
    rcases List.mem_append.mp h with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · cases List.mem_singleton.mp h1
      · exact ih name h2
    · cases List.mem_singleton.mp h3
  | par_join _ _ hint ih₁ ih₂ =>
    intro name h
    exact (interleave_mem hint h).elim
      (fun h1 => List.mem_append_left _ (ih₁ name h1))
      (fun h2 => List.mem_append_right _ (ih₂ name h2))

end Residual.Effect
