/-!
  Residual/Kernel/Boundary.lean
  ================================
  Total higher-order polymorphic single-module calculus with a 2-bit `BoundaryPolicy`
  (`canIntro`, `canElim`) and a binary logical relation (`fundamental_theorem`) deriving:
    1. Pair, list, and abstract-type parametricity (`free_theorem_pair_identity`,
       `free_theorem_list_naturality`, `free_theorem_abstract_rep_independence`)
    2. Positive seal invariant preservation (`positive_seal_open`, `positive_seal_integrity`)
       covering both dynamic guarded `trySeal` and context-aware `wrap` (`EnvBoxValid`)
    3. Negative seal non-interference and selective declassification (`m ≠ runner` suffices)
    4. Bi-sealed ADT representation independence over a shared carrier (`m ≠ owner` suffices)

  Layer: `Kernel` (zero internal imports).
  Note: Cross-module linking is handled externally via `SemEnv` and `Bridge/ModularBoundary.lean`
  rather than an inline module-switching term constructor, making module impersonation
  unrepresentable and eliminating `NoElimIn` / `NoPrivGates` AST scans.
-/

namespace Residual

abbrev Mod := String
abbrev Tag := String

/-- Per-tag, per-module 2-bit boundary policy controlling `.box` introduction and elimination. -/
structure BoundaryPolicy where
  canIntro : Tag → Mod → Bool
  canElim  : Tag → Mod → Bool

/-! ## 1. Intrinsically-Typed Polymorphic Single-Module Calculus -/

inductive RTy where
  | int
  | bool
  | tvar (name : String)
  | pair (τ₁ τ₂ : RTy)
  | sum  (τ₁ τ₂ : RTy)
  | list (τ : RTy)
  | arr  (τ₁ τ₂ : RTy)
  | box  (tag : Tag) (τ : RTy)
  deriving DecidableEq, Repr

inductive Mem : RTy → List RTy → Type where
  | here  {τ Γ}   : Mem τ (τ :: Γ)
  | there {τ σ Γ} : Mem τ Γ → Mem τ (σ :: Γ)

inductive Term (pol : BoundaryPolicy) (m : Mod) : List RTy → RTy → Type where
  | litInt  {Γ} (n : Int) : Term pol m Γ .int
  | litBool {Γ} (b : Bool) : Term pol m Γ .bool
  | addInt  {Γ} (e₁ e₂ : Term pol m Γ .int) : Term pol m Γ .int
  | eqInt   {Γ} (e₁ e₂ : Term pol m Γ .int) : Term pol m Γ .bool
  | ltInt   {Γ} (e₁ e₂ : Term pol m Γ .int) : Term pol m Γ .bool
  | var     {Γ τ} (x : Mem τ Γ) : Term pol m Γ τ
  | pair    {Γ τ₁ τ₂} (e₁ : Term pol m Γ τ₁) (e₂ : Term pol m Γ τ₂) : Term pol m Γ (.pair τ₁ τ₂)
  | fst     {Γ τ₁ τ₂} (e : Term pol m Γ (.pair τ₁ τ₂)) : Term pol m Γ τ₁
  | snd     {Γ τ₁ τ₂} (e : Term pol m Γ (.pair τ₁ τ₂)) : Term pol m Γ τ₂
  | inl     {Γ τ₁ τ₂} (e : Term pol m Γ τ₁) : Term pol m Γ (.sum τ₁ τ₂)
  | inr     {Γ τ₁ τ₂} (e : Term pol m Γ τ₂) : Term pol m Γ (.sum τ₁ τ₂)
  | caseSum {Γ τ₁ τ₂ σ} (e : Term pol m Γ (.sum τ₁ τ₂))
              (l : Term pol m (τ₁ :: Γ) σ) (r : Term pol m (τ₂ :: Γ) σ) : Term pol m Γ σ
  | nil     {Γ τ} : Term pol m Γ (.list τ)
  | cons    {Γ τ} (hd : Term pol m Γ τ) (tl : Term pol m Γ (.list τ)) : Term pol m Γ (.list τ)
  | foldr   {Γ τ σ} (step : Term pol m Γ (.arr τ (.arr σ σ)))
              (init : Term pol m Γ σ) (xs : Term pol m Γ (.list τ)) : Term pol m Γ σ
  | lam     {Γ τ₁ τ₂} (body : Term pol m (τ₁ :: Γ) τ₂) : Term pol m Γ (.arr τ₁ τ₂)
  | app     {Γ τ₁ τ₂} (f : Term pol m Γ (.arr τ₁ τ₂)) (a : Term pol m Γ τ₁) : Term pol m Γ τ₂
  | ite     {Γ τ} (c : Term pol m Γ .bool) (t f : Term pol m Γ τ) : Term pol m Γ τ
  | wrap    {Γ τ} (tag : Tag) (hIntro : pol.canIntro tag m = true)
              (e : Term pol m Γ τ) : Term pol m Γ (.box tag τ)
  | trySeal {Γ τ} (tag : Tag) (hIntro : pol.canIntro tag m = true)
              (pred : Term pol m [τ] .bool) (e : Term pol m Γ τ) :
              Term pol m Γ (.sum (.box tag τ) .bool)
  | unwrap  {Γ τ} (tag : Tag) (hElim : pol.canElim tag m = true)
              (e : Term pol m Γ (.box tag τ)) : Term pol m Γ τ

/-! ## 2. Total Erasure Denotational Semantics -/

@[reducible] def SemTy (ρ : String → Type) : RTy → Type
  | .int      => Int
  | .bool     => Bool
  | .tvar x   => ρ x
  | .pair a b => SemTy ρ a × SemTy ρ b
  | .sum a b  => Sum (SemTy ρ a) (SemTy ρ b)
  | .list a   => List (SemTy ρ a)
  | .arr a b  => SemTy ρ a → SemTy ρ b
  | .box _ a  => SemTy ρ a

@[reducible] def SemEnv (ρ : String → Type) : List RTy → Type
  | []     => Unit
  | τ :: Γ => SemTy ρ τ × SemEnv ρ Γ

def lookup {ρ : String → Type} : ∀ {τ Γ}, Mem τ Γ → SemEnv ρ Γ → SemTy ρ τ
  | _, _, .here,    (v, _)   => v
  | _, _, .there x, (_, env) => lookup x env

def denote {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ τ}, Term pol m Γ τ → SemEnv ρ Γ → SemTy ρ τ
  | _, _,                      .litInt n,         _   => n
  | _, _,                      .litBool b,        _   => b
  | _, _,                      .addInt e₁ e₂,     env => denote e₁ env + denote e₂ env
  | _, _,                      .eqInt e₁ e₂,      env => decide (denote e₁ env = denote e₂ env)
  | _, _,                      .ltInt e₁ e₂,      env => decide (denote e₁ env < denote e₂ env)
  | _, _,                      .var x,            env => lookup x env
  | _, _,                      .pair e₁ e₂,       env => (denote e₁ env, denote e₂ env)
  | _, _,                      .fst e,            env => (denote e env).1
  | _, _,                      .snd e,            env => (denote e env).2
  | _, _,                      .inl e,            env => Sum.inl (denote e env)
  | _, _,                      .inr e,            env => Sum.inr (denote e env)
  | _, _,                      .caseSum e l r,    env =>
      match denote e env with
      | .inl a => denote l (a, env)
      | .inr b => denote r (b, env)
  | _, _,                      .nil,              _   => []
  | _, _,                      .cons hd tl,       env => denote hd env :: denote tl env
  | _, _,                      .foldr f z xs,     env => (denote xs env).foldr (denote f env) (denote z env)
  | _, _,                      .lam body,         env => fun x => denote body (x, env)
  | _, _,                      .app f a,          env => denote f env (denote a env)
  | _, _,                      .ite c t f,        env => if denote c env then denote t env else denote f env
  | _, .box _ τ,               .wrap _ _ e,       env => denote (τ := τ) e env
  | _, .sum (.box _ τ) .bool,  .trySeal _ _ p e,  env =>
      let v := denote (τ := τ) e env
      if denote p (v, ()) then Sum.inl v else Sum.inr false
  | _, τ,                      .unwrap tag _ e,   env => denote (τ := .box tag τ) e env

/-! ## 3. Gate Quantifier `AllGates` -/

def AllGates {pol : BoundaryPolicy} {m : Mod}
    (W  : ∀ {Γ τ} (tag : Tag), pol.canIntro tag m = true → Term pol m Γ τ → Prop)
    (TS : ∀ {τ}   (tag : Tag), pol.canIntro tag m = true → Term pol m [τ] .bool → Prop)
    (U  : ∀ {Γ τ} (tag : Tag), pol.canElim  tag m = true → Term pol m Γ (.box tag τ) → Prop) :
    ∀ {Γ τ}, Term pol m Γ τ → Prop
  | _, _, .litInt _ | _, _, .litBool _ | _, _, .var _ | _, _, .nil => True
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e | _, _, .lam e =>
      AllGates W TS U e
  | _, _, .addInt e₁ e₂ | _, _, .eqInt e₁ e₂ | _, _, .ltInt e₁ e₂
  | _, _, .pair e₁ e₂   | _, _, .cons e₁ e₂  | _, _, .app e₁ e₂ =>
      AllGates W TS U e₁ ∧ AllGates W TS U e₂
  | _, _, .caseSum e₁ e₂ e₃ | _, _, .foldr e₁ e₂ e₃ | _, _, .ite e₁ e₂ e₃ =>
      AllGates W TS U e₁ ∧ AllGates W TS U e₂ ∧ AllGates W TS U e₃
  | _, _, .wrap tag h e      => AllGates W TS U e ∧ W tag h e
  | _, _, .trySeal tag h p e => AllGates W TS U p ∧ AllGates W TS U e ∧ TS tag h p
  | _, _, .unwrap tag h e    => AllGates W TS U e ∧ U tag h e

theorem AllGates.mono {pol : BoundaryPolicy} {m : Mod}
    {W₁ W₂   : ∀ {Γ τ} (tag : Tag), pol.canIntro tag m = true → Term pol m Γ τ → Prop}
    {TS₁ TS₂ : ∀ {τ}   (tag : Tag), pol.canIntro tag m = true → Term pol m [τ] .bool → Prop}
    {U₁ U₂   : ∀ {Γ τ} (tag : Tag), pol.canElim  tag m = true → Term pol m Γ (.box tag τ) → Prop}
    (hW  : ∀ {Γ τ} (tag : Tag) (h : pol.canIntro tag m = true) (e : Term pol m Γ τ),
             W₁ tag h e → W₂ tag h e)
    (hTS : ∀ {τ}   (tag : Tag) (h : pol.canIntro tag m = true) (p : Term pol m [τ] .bool),
             TS₁ tag h p → TS₂ tag h p)
    (hU  : ∀ {Γ τ} (tag : Tag) (h : pol.canElim tag m = true) (e : Term pol m Γ (.box tag τ)),
             U₁ tag h e → U₂ tag h e)
    {Γ τ} (e : Term pol m Γ τ) (h : AllGates W₁ TS₁ U₁ e) : AllGates W₂ TS₂ U₂ e := by
  induction e with
  | wrap tag hA e' ih => exact ⟨ih h.1, hW tag hA e' h.2⟩
  | trySeal tag hA p e' ihp ihe => exact ⟨ihp h.1, ihe h.2.1, hTS tag hA p h.2.2⟩
  | unwrap tag hA e' ih => exact ⟨ih h.1, hU tag hA e' h.2⟩
  | _ => simp_all [AllGates]

theorem AllGates.trivial {pol : BoundaryPolicy} {m : Mod} {Γ τ} (e : Term pol m Γ τ) :
    AllGates (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) e := by
  induction e <;> simp_all [AllGates]

/-! ## 4. Binary Logical Relation & Fundamental Theorem -/

abbrev BoxRel (ρ₁ ρ₂ : String → Type) :=
  ∀ (_ : Tag) (τ : RTy),
    (SemTy ρ₁ τ → SemTy ρ₂ τ → Prop) → (SemTy ρ₁ τ → SemTy ρ₂ τ → Prop)

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil  : ListRel R [] []
  | cons {a b xs ys} (h : R a b) (htl : ListRel R xs ys) : ListRel R (a :: xs) (b :: ys)

def Rel {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop)
    (Rbox : BoxRel ρ₁ ρ₂) :
    ∀ (τ : RTy), SemTy ρ₁ τ → SemTy ρ₂ τ → Prop
  | .int,      n₁, n₂ => n₁ = n₂
  | .bool,     b₁, b₂ => b₁ = b₂
  | .tvar x,   v₁, v₂ => Rvar x v₁ v₂
  | .pair a b, p₁, p₂ => Rel Rvar Rbox a p₁.1 p₂.1 ∧ Rel Rvar Rbox b p₁.2 p₂.2
  | .sum a b,  s₁, s₂ =>
      match s₁, s₂ with
      | .inl x₁, .inl x₂ => Rel Rvar Rbox a x₁ x₂
      | .inr y₁, .inr y₂ => Rel Rvar Rbox b y₁ y₂
      | _, _ => False
  | .list a,   l₁, l₂ => ListRel (Rel Rvar Rbox a) l₁ l₂
  | .arr a b,  f₁, f₂ => ∀ x₁ x₂, Rel Rvar Rbox a x₁ x₂ → Rel Rvar Rbox b (f₁ x₁) (f₂ x₂)
  | .box t a,  v₁, v₂ => Rbox t a (Rel Rvar Rbox a) v₁ v₂

def RelEnv {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop)
    (Rbox : BoxRel ρ₁ ρ₂) :
    ∀ {Γ}, SemEnv ρ₁ Γ → SemEnv ρ₂ Γ → Prop
  | [],     (),       ()       => True
  | τ :: _, (v₁, e₁), (v₂, e₂) => Rel Rvar Rbox τ v₁ v₂ ∧ RelEnv Rvar Rbox e₁ e₂

theorem lookup_rel {ρ₁ ρ₂ : String → Type}
    {Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop} {Rbox : BoxRel ρ₁ ρ₂} :
    ∀ {τ Γ} (x : Mem τ Γ) {γ₁ : SemEnv ρ₁ Γ} {γ₂ : SemEnv ρ₂ Γ},
      RelEnv Rvar Rbox γ₁ γ₂ → Rel Rvar Rbox τ (lookup x γ₁) (lookup x γ₂)
  | _, _, .here,    _, _, h => h.1
  | _, _, .there x, _, _, h => lookup_rel x h.2

theorem foldr_rel {α₁ α₂ β₁ β₂ : Type}
    {Rα : α₁ → α₂ → Prop} {Rβ : β₁ → β₂ → Prop}
    {f₁ : α₁ → β₁ → β₁} {f₂ : α₂ → β₂ → β₂}
    (hf : ∀ a₁ a₂, Rα a₁ a₂ → ∀ b₁ b₂, Rβ b₁ b₂ → Rβ (f₁ a₁ b₁) (f₂ a₂ b₂))
    {z₁ : β₁} {z₂ : β₂} (hz : Rβ z₁ z₂)
    {xs₁ : List α₁} {xs₂ : List α₂} (hxs : ListRel Rα xs₁ xs₂) :
    Rβ (xs₁.foldr f₁ z₁) (xs₂.foldr f₂ z₂) := by
  induction hxs with
  | nil => exact hz
  | cons ha _ ih => exact hf _ _ ha _ _ ih

abbrev RespectsRel {pol : BoundaryPolicy} {m : Mod} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop) (Rbox : BoxRel ρ₁ ρ₂)
    {Γ τ} (e : Term pol m Γ τ) : Prop :=
  AllGates
    (fun {Γ a} tag _ e' =>
      ∀ (γ₁ : SemEnv ρ₁ Γ) (γ₂ : SemEnv ρ₂ Γ), RelEnv Rvar Rbox γ₁ γ₂ →
        Rel Rvar Rbox a (denote e' γ₁) (denote e' γ₂) →
        Rbox tag a (Rel Rvar Rbox a) (denote e' γ₁) (denote e' γ₂))
    (fun {a} tag _ p =>
      ∀ (v₁ : SemTy ρ₁ a) (v₂ : SemTy ρ₂ a),
        Rel Rvar Rbox a v₁ v₂ →
        denote (ρ := ρ₁) p (v₁, ()) = true →
        denote (ρ := ρ₂) p (v₂, ()) = true →
        Rbox tag a (Rel Rvar Rbox a) v₁ v₂)
    (fun {Γ a} tag _ e' =>
      ∀ (γ₁ : SemEnv ρ₁ Γ) (γ₂ : SemEnv ρ₂ Γ), RelEnv Rvar Rbox γ₁ γ₂ →
        Rbox tag a (Rel Rvar Rbox a) (denote (τ := .box tag a) e' γ₁) (denote (τ := .box tag a) e' γ₂) →
        Rel Rvar Rbox a (denote (τ := .box tag a) e' γ₁) (denote (τ := .box tag a) e' γ₂))
    e

/-- Fundamental Theorem of the Logical Relation. -/
theorem fundamental_theorem {pol : BoundaryPolicy} {m : Mod} {ρ₁ ρ₂ : String → Type}
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop)
    (Rbox : BoxRel ρ₁ ρ₂) :
    ∀ {Γ τ} (e : Term pol m Γ τ),
      RespectsRel Rvar Rbox e →
      ∀ γ₁ γ₂, RelEnv Rvar Rbox γ₁ γ₂ →
        Rel Rvar Rbox τ (denote e γ₁) (denote e γ₂)
  | _, _, .litInt _,          _,  _,  _,  _  => rfl
  | _, _, .litBool _,         _,  _,  _,  _  => rfl
  | _, _, .addInt e₁ e₂,      hr, γ₁, γ₂, hγ => by
      have h1 : denote e₁ γ₁ = denote e₁ γ₂ := fundamental_theorem Rvar Rbox e₁ hr.1 γ₁ γ₂ hγ
      have h2 : denote e₂ γ₁ = denote e₂ γ₂ := fundamental_theorem Rvar Rbox e₂ hr.2 γ₁ γ₂ hγ
      simp [denote, Rel, h1, h2]
  | _, _, .eqInt e₁ e₂,       hr, γ₁, γ₂, hγ => by
      have h1 : denote e₁ γ₁ = denote e₁ γ₂ := fundamental_theorem Rvar Rbox e₁ hr.1 γ₁ γ₂ hγ
      have h2 : denote e₂ γ₁ = denote e₂ γ₂ := fundamental_theorem Rvar Rbox e₂ hr.2 γ₁ γ₂ hγ
      simp [denote, Rel, h1, h2]
  | _, _, .ltInt e₁ e₂,       hr, γ₁, γ₂, hγ => by
      have h1 : denote e₁ γ₁ = denote e₁ γ₂ := fundamental_theorem Rvar Rbox e₁ hr.1 γ₁ γ₂ hγ
      have h2 : denote e₂ γ₁ = denote e₂ γ₂ := fundamental_theorem Rvar Rbox e₂ hr.2 γ₁ γ₂ hγ
      simp [denote, Rel, h1, h2]
  | _, _, .var x,             _,  _,  _,  hγ => lookup_rel x hγ
  | _, _, .pair e₁ e₂,        hr, γ₁, γ₂, hγ =>
      ⟨fundamental_theorem Rvar Rbox e₁ hr.1 γ₁ γ₂ hγ,
       fundamental_theorem Rvar Rbox e₂ hr.2 γ₁ γ₂ hγ⟩
  | _, _, .fst e,             hr, γ₁, γ₂, hγ => (fundamental_theorem Rvar Rbox e hr γ₁ γ₂ hγ).1
  | _, _, .snd e,             hr, γ₁, γ₂, hγ => (fundamental_theorem Rvar Rbox e hr γ₁ γ₂ hγ).2
  | _, _, .inl e,             hr, γ₁, γ₂, hγ => fundamental_theorem Rvar Rbox e hr γ₁ γ₂ hγ
  | _, _, .inr e,             hr, γ₁, γ₂, hγ => fundamental_theorem Rvar Rbox e hr γ₁ γ₂ hγ
  | _, _, .caseSum e l r,     hr, γ₁, γ₂, hγ => by
      have he := fundamental_theorem Rvar Rbox e hr.1 γ₁ γ₂ hγ
      dsimp [denote]
      cases h1 : denote e γ₁ <;> cases h2 : denote e γ₂ <;> simp [Rel, h1, h2] at he
      · exact fundamental_theorem Rvar Rbox l hr.2.1 (_, γ₁) (_, γ₂) ⟨he, hγ⟩
      · exact fundamental_theorem Rvar Rbox r hr.2.2 (_, γ₁) (_, γ₂) ⟨he, hγ⟩
  | _, _, .nil,               _,  _,  _,  _  => ListRel.nil
  | _, _, .cons hd tl,        hr, γ₁, γ₂, hγ =>
      ListRel.cons
        (fundamental_theorem Rvar Rbox hd hr.1 γ₁ γ₂ hγ)
        (fundamental_theorem Rvar Rbox tl hr.2 γ₁ γ₂ hγ)
  | _, _, .foldr f z xs,      hr, γ₁, γ₂, hγ =>
      foldr_rel
        (fundamental_theorem Rvar Rbox f hr.1 γ₁ γ₂ hγ)
        (fundamental_theorem Rvar Rbox z hr.2.1 γ₁ γ₂ hγ)
        (fundamental_theorem Rvar Rbox xs hr.2.2 γ₁ γ₂ hγ)
  | _, _, .lam body,          hr, γ₁, γ₂, hγ =>
      fun x₁ x₂ hx => fundamental_theorem Rvar Rbox body hr (x₁, γ₁) (x₂, γ₂) ⟨hx, hγ⟩
  | _, _, .app f a,           hr, γ₁, γ₂, hγ =>
      fundamental_theorem Rvar Rbox f hr.1 γ₁ γ₂ hγ _ _
        (fundamental_theorem Rvar Rbox a hr.2 γ₁ γ₂ hγ)
  | _, _, .ite c t f,         hr, γ₁, γ₂, hγ => by
      have hc : denote c γ₁ = denote c γ₂ := fundamental_theorem Rvar Rbox c hr.1 γ₁ γ₂ hγ
      dsimp [denote]; rw [hc]
      cases denote c γ₂
      · exact fundamental_theorem Rvar Rbox f hr.2.2 γ₁ γ₂ hγ
      · exact fundamental_theorem Rvar Rbox t hr.2.1 γ₁ γ₂ hγ
  | _, _, .wrap _ _ e,        hr, γ₁, γ₂, hγ =>
      hr.2 γ₁ γ₂ hγ (fundamental_theorem Rvar Rbox e hr.1 γ₁ γ₂ hγ)
  | _, _, .trySeal _ _ p e,   hr, γ₁, γ₂, hγ => by
      have he := fundamental_theorem Rvar Rbox e hr.2.1 γ₁ γ₂ hγ
      have hp : denote p (denote e γ₁, ()) = denote p (denote e γ₂, ()) :=
        fundamental_theorem Rvar Rbox p hr.1 (denote e γ₁, ()) (denote e γ₂, ()) ⟨he, trivial⟩
      dsimp [denote]
      cases hb2 : denote p (denote e γ₂, ())
      · rw [hb2] at hp; simp [hp, Rel]
      · have hb1 : denote p (denote e γ₁, ()) = true := by rwa [hb2] at hp
        simp [hb1, Rel]
        exact hr.2.2 (denote e γ₁) (denote e γ₂) he hb1 hb2
  | _, _, .unwrap _ _ e,      hr, γ₁, γ₂, hγ =>
      hr.2 γ₁ γ₂ hγ (fundamental_theorem Rvar Rbox e hr.1 γ₁ γ₂ hγ)

/-! ## 5. Parametricity Corollaries -/

theorem free_theorem_pair_identity
    {pol : BoundaryPolicy} {m : Mod}
    (f : Term pol m [] (.arr (.pair (.tvar "Id") (.tvar "Owner"))
                             (.pair (.tvar "Id") (.tvar "Owner"))))
    (ρ : String → Type) (id₀ : ρ "Id") (owner₀ : ρ "Owner") :
    denote (ρ := ρ) f () (id₀, owner₀) = (id₀, owner₀) := by
  let Rvar : ∀ x, ρ x → ρ x → Prop := fun x a b =>
    if hx : x = "Id" then a = hx ▸ id₀ ∧ b = hx ▸ id₀
    else if hy : x = "Owner" then a = hy ▸ owner₀ ∧ b = hy ▸ owner₀
    else a = b
  let Rbox : BoxRel ρ ρ := fun _ _ inner => inner
  have hResp : RespectsRel Rvar Rbox f :=
    AllGates.mono (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ _ _ h => h)
      f (AllGates.trivial f)
  have hF := fundamental_theorem Rvar Rbox f hResp () () trivial
  have hOut := hF (id₀, owner₀) (id₀, owner₀)
    ⟨by show Rvar "Id" id₀ id₀; simp [Rvar], by show Rvar "Owner" owner₀ owner₀; simp [Rvar]⟩
  exact Prod.ext (by simpa [Rel, Rvar] using hOut.1.1) (by simpa [Rel, Rvar] using hOut.2.1)

private theorem listRel_map_graph {A B : Type} (h : A → B) :
    ∀ xs : List A, ListRel (fun a b => h a = b) xs (xs.map h)
  | [] => ListRel.nil
  | _ :: xs => ListRel.cons rfl (listRel_map_graph h xs)

private theorem listRel_graph_eq_map {A B : Type} (h : A → B) :
    ∀ {xs : List A} {ys : List B}, ListRel (fun a b => h a = b) xs ys → xs.map h = ys
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons heq htl => by simp [heq, listRel_graph_eq_map h htl]

theorem free_theorem_list_naturality
    {pol : BoundaryPolicy} {m : Mod}
    (g : Term pol m [] (.arr (.list (.tvar "T")) (.list (.tvar "T"))))
    {A B : Type} (h : A → B) (xs : List A) :
    let ρ₁ : String → Type := fun x => if x = "T" then A else Unit
    let ρ₂ : String → Type := fun x => if x = "T" then B else Unit
    (denote (ρ := ρ₁) g () xs).map h = denote (ρ := ρ₂) g () (xs.map h) := by
  intro ρ₁ ρ₂
  let Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop := fun x =>
    if hx : x = "T" then hx ▸ (fun (a : A) (b : B) => h a = b) else fun _ _ => True
  let Rbox : BoxRel ρ₁ ρ₂ := fun _ _ inner => inner
  have hResp : RespectsRel Rvar Rbox g :=
    AllGates.mono (fun _ _ _ _ _ _ _ hr => hr) (fun _ _ _ _ _ _ hr _ _ => hr) (fun _ _ _ _ _ _ _ hr => hr)
      g (AllGates.trivial g)
  have hG := fundamental_theorem Rvar Rbox g hResp () () trivial
  have hIn : ListRel (fun a b => h a = b) xs (xs.map h) := listRel_map_graph h xs
  have hOut : ListRel (fun a b => h a = b)
      (denote (ρ := ρ₁) g () xs) (denote (ρ := ρ₂) g () (xs.map h)) :=
    hG xs (xs.map h) (by dsimp [SemTy, Rel, Rvar, ρ₁, ρ₂]; exact hIn)
  exact listRel_graph_eq_map h hOut

/-- Abstract-type representation independence across distinct host carriers (`Int × Int` vs `Int`)
    derived from `.tvar` parametricity alone (independent of `.box` policy bits). -/
theorem free_theorem_abstract_rep_independence
    {pol : BoundaryPolicy} {m : Mod}
    (client : Term pol m []
      (.arr (.arr (.tvar "Rep") .int) (.arr (.tvar "Rep") .int))) :
    let ρ₁ : String → Type := fun x => if x = "Rep" then Int × Int else Int
    let ρ₂ : String → Type := fun _ => Int
    let getCents₁ : Int × Int → Int := fun p => p.1 * 100 + p.2
    let getCents₂ : Int → Int := fun c => c
    denote (ρ := ρ₁) client () getCents₁ (12, 34) =
    denote (ρ := ρ₂) client () getCents₂ 1234 := by
  intro ρ₁ ρ₂ getCents₁ getCents₂
  let Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop := fun x =>
    if hx : x = "Rep" then hx ▸ (fun (p : Int × Int) (c : Int) => p.1 * 100 + p.2 = c)
    else fun _ _ => True
  let Rbox : BoxRel ρ₁ ρ₂ := fun _ _ inner => inner
  have hResp : RespectsRel Rvar Rbox client :=
    AllGates.mono (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ _ _ h => h)
      client (AllGates.trivial client)
  have hC := fundamental_theorem Rvar Rbox client hResp () () trivial
  exact hC getCents₁ getCents₂ (fun _ _ ha => ha) (12, 34) 1234 (by show (12 : Int) * 100 + 34 = 1234; omega)

/-! ## 6. Positive Seal Integrity (`trySeal` + Context-Aware `EnvBoxValid` `wrap`) -/

abbrev PosBoxRel {ρ : String → Type} (B : Tag) (P : ∀ τ, SemTy ρ τ → Prop) : BoxRel ρ ρ :=
  fun tag a inner v₁ v₂ => inner v₁ v₂ ∧ (tag = B → P a v₁ ∧ P a v₂)

/-- Unary environment validity: every `Box B` value in scope already satisfies `P`. -/
abbrev EnvBoxValid {ρ : String → Type} (B : Tag) (P : ∀ τ, SemTy ρ τ → Prop)
    {Γ : List RTy} (γ : SemEnv ρ Γ) : Prop :=
  RelEnv (fun _ x y => x = y) (PosBoxRel B P) γ γ

private theorem listRel_symm {α : Type} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) :
    ∀ {xs ys}, ListRel R xs ys → ListRel R ys xs
  | _, _, .nil => .nil
  | _, _, .cons h htl => .cons (hsym h) (listRel_symm hsym htl)

private theorem listRel_trans {α : Type} {R : α → α → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {xs ys zs : List α} (h₁ : ListRel R xs ys) (h₂ : ListRel R ys zs) : ListRel R xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons ha _ ih =>
    cases h₂ with
    | cons hb htl => exact .cons (htrans ha hb) (ih htl)

private theorem posRel_symm {ρ : String → Type} {B : Tag} {P : ∀ τ, SemTy ρ τ → Prop} :
    ∀ {τ : RTy} {v₁ v₂ : SemTy ρ τ},
      Rel (fun _ x y => x = y) (PosBoxRel B P) τ v₁ v₂ →
      Rel (fun _ x y => x = y) (PosBoxRel B P) τ v₂ v₁
  | .int,      _,  _,  h => h.symm
  | .bool,     _,  _,  h => h.symm
  | .tvar _,   _,  _,  h => h.symm
  | .pair _ _, _,  _,  h => ⟨posRel_symm h.1, posRel_symm h.2⟩
  | .sum _ _,  s₁, s₂, h => by
      cases s₁ <;> cases s₂ <;> simp [Rel] at h ⊢
      · exact posRel_symm h
      · exact posRel_symm h
  | .list _,   _,  _,  h => listRel_symm posRel_symm h
  | .arr _ _,  _,  _,  h => fun x₁ x₂ hx => posRel_symm (h x₂ x₁ (posRel_symm hx))
  | .box _ _,  _,  _,  h => ⟨posRel_symm h.1, fun ht => ⟨(h.2 ht).2, (h.2 ht).1⟩⟩

private theorem posRel_trans {ρ : String → Type} {B : Tag} {P : ∀ τ, SemTy ρ τ → Prop} :
    ∀ {τ : RTy} {v₁ v₂ v₃ : SemTy ρ τ},
      Rel (fun _ x y => x = y) (PosBoxRel B P) τ v₁ v₂ →
      Rel (fun _ x y => x = y) (PosBoxRel B P) τ v₂ v₃ →
      Rel (fun _ x y => x = y) (PosBoxRel B P) τ v₁ v₃
  | .int,      _,  _,  _,  h₁, h₂ => h₁.trans h₂
  | .bool,     _,  _,  _,  h₁, h₂ => h₁.trans h₂
  | .tvar _,   _,  _,  _,  h₁, h₂ => h₁.trans h₂
  | .pair _ _, _,  _,  _,  h₁, h₂ => ⟨posRel_trans h₁.1 h₂.1, posRel_trans h₁.2 h₂.2⟩
  | .sum _ _,  s₁, s₂, s₃, h₁, h₂ => by
      cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [Rel] at h₁ h₂ ⊢ <;> exact posRel_trans h₁ h₂
  | .list _,   _,  _,  _,  h₁, h₂ => listRel_trans posRel_trans h₁ h₂
  | .arr a _,  _,  _,  _,  h₁, h₂ => fun x₁ x₃ hx =>
      have hx₁ : Rel (fun _ x y => x = y) (PosBoxRel B P) a x₁ x₁ := posRel_trans hx (posRel_symm hx)
      posRel_trans (h₁ x₁ x₁ hx₁) (h₂ x₁ x₃ hx)
  | .box _ _,  _,  _,  _,  h₁, h₂ => ⟨posRel_trans h₁.1 h₂.1, fun ht => ⟨(h₁.2 ht).1, (h₂.2 ht).2⟩⟩

private theorem envBoxValid_of_relEnv {ρ : String → Type} {B : Tag} {P : ∀ τ, SemTy ρ τ → Prop} :
    ∀ {Γ : List RTy} {γ₁ γ₂ : SemEnv ρ Γ},
      RelEnv (fun _ x y => x = y) (PosBoxRel B P) γ₁ γ₂ →
      EnvBoxValid B P γ₁ ∧ EnvBoxValid B P γ₂
  | [],     (),       (),       _ => ⟨trivial, trivial⟩
  | _ :: _, (_, _),   (_, _),   h =>
      let ⟨he₁, he₂⟩ := envBoxValid_of_relEnv h.2
      ⟨⟨posRel_trans h.1 (posRel_symm h.1), he₁⟩, ⟨posRel_trans (posRel_symm h.1) h.1, he₂⟩⟩

/-- Owner-local gate condition for Positive Seal `B`:
    - Every `wrap B e'` inside `owner` may assume `EnvBoxValid B P γ` (input `Box B`s satisfy `P`).
    - Every `trySeal B p e'` inside `owner` need only satisfy `denote p (v, ()) = true → P v`.
    - Non-owner modules (`m ≠ owner`) have zero gate obligations. -/
abbrev OwnerGatesValid {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    (B : Tag) (owner : Mod) (P : ∀ τ, SemTy ρ τ → Prop)
    {Γ τ} (e : Term pol m Γ τ) : Prop :=
  AllGates
    (fun {_ a} tag _ e' => m = owner → tag = B → ∀ γ, EnvBoxValid B P γ → P a (denote e' γ))
    (fun {a}   tag _ p  => m = owner → tag = B → ∀ v, denote (ρ := ρ) p (v, ()) = true → P a v)
    (fun _ _ _ => True)
    e

/-- Open-term Positive Seal preservation across arbitrary module environments `γ`
    (the compositional engine used by `Bridge/ModularBoundary.lean`). -/
theorem positive_seal_open
    {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {Γ τ} (e : Term pol m Γ τ)
    (hgate : OwnerGatesValid (ρ := ρ) B owner P e)
    (γ : SemEnv ρ Γ) (hγ : EnvBoxValid B P γ) :
    Rel (fun _ x y => x = y) (PosBoxRel B P) τ (denote (ρ := ρ) e γ) (denote (ρ := ρ) e γ) := by
  have hResp : RespectsRel (fun _ a b => a = b) (PosBoxRel B P) e :=
    AllGates.mono
      (fun tag hA _ hw γ₁ γ₂ hrelEnv hrel =>
        let ⟨hv₁, hv₂⟩ := envBoxValid_of_relEnv hrelEnv
        ⟨hrel, fun htag => by
          subst htag
          have hm := hIntroOnlyOwner m hA
          exact ⟨hw hm rfl γ₁ hv₁, hw hm rfl γ₂ hv₂⟩⟩)
      (fun tag hA _ hts v₁ v₂ hrel hb₁ hb₂ =>
        ⟨hrel, fun htag => by
          subst htag
          have hm := hIntroOnlyOwner m hA
          exact ⟨hts hm rfl v₁ hb₁, hts hm rfl v₂ hb₂⟩⟩)
      (fun _ _ _ _ _ _ _ hrel => hrel.1)
      e hgate
  exact fundamental_theorem (fun _ a b => a = b) (PosBoxRel B P) e hResp γ γ hγ

/-- Closed Positive Seal integrity: `P` holds on any closed `Box B τ` term. -/
theorem positive_seal_integrity
    {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {B : Tag} {owner : Mod} {P : ∀ τ, SemTy ρ τ → Prop}
    (hIntroOnlyOwner : ∀ mod, pol.canIntro B mod = true → mod = owner)
    {τ : RTy} (e : Term pol m [] (.box B τ))
    (hgate : OwnerGatesValid (ρ := ρ) B owner P e) :
    P τ (denote (ρ := ρ) (τ := .box B τ) e ()) :=
  ((positive_seal_open hIntroOnlyOwner e hgate () trivial).2 rfl).1

/-! ## 7. Negative Seal Non-Interference & Bi-Sealed ADTs (`m ≠ runner` / `m ≠ owner`) -/

abbrev NegBoxRel {ρ : String → Type} (S : Tag) : BoxRel ρ ρ :=
  fun tag _ inner v₁ v₂ => tag = S ∨ inner v₁ v₂

theorem respectsRel_neg_of_ne {pol : BoundaryPolicy} {m runner : Mod} {ρ : String → Type} {S : Tag}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    (hNotRunner : m ≠ runner) {Γ τ} (e : Term pol m Γ τ) :
    RespectsRel (fun _ a b => a = b) (NegBoxRel (ρ := ρ) S) e :=
  AllGates.mono
    (fun _ _ _ _ _ _ _ hrel => Or.inr hrel)
    (fun _ _ _ _ _ _ hrel _ _ => Or.inr hrel)
    (fun _ hA _ _ _ _ _ hrel =>
      match hrel with
      | Or.inl htag => absurd (hElimOnlyRunner m (htag ▸ hA)) hNotRunner
      | Or.inr hinner => hinner)
    e (AllGates.trivial e)

/-- Negative Seal non-interference: any term `f : Box S τ → Int` in module `m ≠ runner`
    is independent of the `Box S τ` payload without scanning the AST. -/
theorem secret_cannot_leak_to_int
    {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {S : Tag} {runner : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    (hNotRunner : m ≠ runner)
    {τ : RTy} (f : Term pol m [] (.arr (.box S τ) .int))
    (x₁ x₂ : SemTy ρ τ) :
    denote (ρ := ρ) f () x₁ = denote (ρ := ρ) f () x₂ :=
  fundamental_theorem (fun _ a b => a = b) (NegBoxRel S) f
    (respectsRel_neg_of_ne hElimOnlyRunner hNotRunner f) () () trivial x₁ x₂ (Or.inl rfl)

def RTy.firstOrderNoBox : RTy → Bool
  | .int | .bool | .tvar _ => true
  | .pair a b | .sum a b => a.firstOrderNoBox && b.firstOrderNoBox
  | .list a => a.firstOrderNoBox
  | .arr _ _ | .box _ _ => false

theorem rel_eq_of_firstOrder {ρ : String → Type} {Rbox : BoxRel ρ ρ} :
    ∀ {τ : RTy}, τ.firstOrderNoBox = true →
      ∀ {v₁ v₂ : SemTy ρ τ}, Rel (fun _ a b => a = b) Rbox τ v₁ v₂ → v₁ = v₂
  | .int,      _,   _,  _,  h => h
  | .bool,     _,   _,  _,  h => h
  | .tvar _,   _,   _,  _,  h => h
  | .pair _ _, hfo, _,  _,  h => by
      simp only [RTy.firstOrderNoBox, Bool.and_eq_true] at hfo
      exact Prod.ext (rel_eq_of_firstOrder hfo.1 h.1) (rel_eq_of_firstOrder hfo.2 h.2)
  | .sum _ _,  hfo, s₁, s₂, h => by
      simp only [RTy.firstOrderNoBox, Bool.and_eq_true] at hfo
      cases s₁ <;> cases s₂ <;> simp [Rel] at h
      · exact congrArg Sum.inl (rel_eq_of_firstOrder hfo.1 h)
      · exact congrArg Sum.inr (rel_eq_of_firstOrder hfo.2 h)
  | .list a,   hfo, xs, ys, h => by
      have hsub : ∀ {l₁ l₂}, ListRel (Rel (fun _ x y => x = y) Rbox a) l₁ l₂ → l₁ = l₂ := by
        intro l₁ l₂ hl
        induction hl with
        | nil => rfl
        | cons ha _ ih => rw [rel_eq_of_firstOrder (τ := a) hfo ha, ih]
      exact hsub h
  | .arr _ _,  hfo, _,  _,  _ => by cases hfo
  | .box _ _,  hfo, _,  _,  _ => by cases hfo

private def RTy.rsize : RTy → Nat
  | .int | .bool | .tvar _ => 1
  | .pair a b | .sum a b | .arr a b => 1 + a.rsize + b.rsize
  | .list a | .box _ a => 1 + a.rsize

private abbrev DeclBoxRel {ρ : String → Type} (S : Tag) {τ : RTy}
    (PublicEq : SemTy ρ τ → SemTy ρ τ → Prop) : BoxRel ρ ρ :=
  fun tag a inner v₁ v₂ =>
    (tag = S ∧ ∃ hτ : a = τ, PublicEq (hτ ▸ v₁) (hτ ▸ v₂)) ∨ inner v₁ v₂

private theorem listRel_iff_eq {α : Type} {R : α → α → Prop} (hR : ∀ x y, R x y ↔ x = y) :
    ∀ (l₁ l₂ : List α), ListRel R l₁ l₂ ↔ l₁ = l₂ := by
  intro l₁ l₂
  refine ⟨fun h => ?_, fun he => ?_⟩
  · induction h with
    | nil => rfl
    | cons hx _ ih => rw [(hR _ _).mp hx, ih]
  · subst he
    induction l₁ with
    | nil => exact .nil
    | cons x _ ih => exact .cons ((hR x x).mpr rfl) ih

private theorem declRel_iff_eq {ρ : String → Type} (S : Tag) {τ : RTy}
    (PublicEq : SemTy ρ τ → SemTy ρ τ → Prop) :
    ∀ (σ : RTy), σ.rsize ≤ τ.rsize → ∀ (v₁ v₂ : SemTy ρ σ),
      Rel (fun _ a b => a = b) (DeclBoxRel S PublicEq) σ v₁ v₂ ↔ v₁ = v₂
  | .int,      _, _,  _  => Iff.rfl
  | .bool,     _, _,  _  => Iff.rfl
  | .tvar _,   _, _,  _  => Iff.rfl
  | .pair a b, h, p₁, p₂ => by
      have ha := declRel_iff_eq S PublicEq a (by simp only [RTy.rsize] at h; omega)
      have hb := declRel_iff_eq S PublicEq b (by simp only [RTy.rsize] at h; omega)
      exact ⟨fun hr => Prod.ext ((ha _ _).mp hr.1) ((hb _ _).mp hr.2),
             fun he => by subst he; exact ⟨(ha _ _).mpr rfl, (hb _ _).mpr rfl⟩⟩
  | .sum a b,  h, s₁, s₂ => by
      have ha := declRel_iff_eq S PublicEq a (by simp only [RTy.rsize] at h; omega)
      have hb := declRel_iff_eq S PublicEq b (by simp only [RTy.rsize] at h; omega)
      refine ⟨fun hr => ?_, fun he => ?_⟩
      · cases s₁ <;> cases s₂ <;> simp [Rel] at hr
        · exact congrArg Sum.inl ((ha _ _).mp hr)
        · exact congrArg Sum.inr ((hb _ _).mp hr)
      · subst he
        cases s₁
        · exact (ha _ _).mpr rfl
        · exact (hb _ _).mpr rfl
  | .list a,   h, l₁, l₂ =>
      listRel_iff_eq (declRel_iff_eq S PublicEq a (by simp only [RTy.rsize] at h; omega)) l₁ l₂
  | .arr a b,  h, f₁, f₂ => by
      have ha := declRel_iff_eq S PublicEq a (by simp only [RTy.rsize] at h; omega)
      have hb := declRel_iff_eq S PublicEq b (by simp only [RTy.rsize] at h; omega)
      refine ⟨fun hr => ?_, fun he => ?_⟩
      · funext x; exact (hb _ _).mp (hr x x ((ha x x).mpr rfl))
      · subst he; intro x₁ x₂ hx
        have hxe : x₁ = x₂ := (ha _ _).mp hx
        subst hxe; exact (hb _ _).mpr rfl
  | .box _ a,  h, v₁, v₂ => by
      have ha := declRel_iff_eq S PublicEq a (by simp only [RTy.rsize] at h; omega)
      have hne : a ≠ τ := fun he => by subst he; simp only [RTy.rsize] at h; omega
      refine ⟨fun hr => ?_, fun he => Or.inr ((ha _ _).mpr he)⟩
      rcases hr with ⟨_, hτ, _⟩ | hinner
      · exact absurd hτ hne
      · exact (ha _ _).mp hinner

/-- Selective declassification non-interference for any `client` in module `m ≠ runner`
    over an arbitrary payload type `τ` (including higher-order functions and nested `.box`es). -/
theorem declassification_noninterference
    {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {S : Tag} {runner : Mod}
    (hElimOnlyRunner : ∀ mod, pol.canElim S mod = true → mod = runner)
    (hNotRunner : m ≠ runner)
    {τ : RTy}
    (client : Term pol m [] (.arr (.arr (.box S τ) .int) (.arr (.box S τ) .int)))
    (PublicEq : SemTy ρ τ → SemTy ρ τ → Prop)
    (d : SemTy ρ τ → Int)
    (hDeclass : ∀ x₁ x₂, PublicEq x₁ x₂ → d x₁ = d x₂)
    (x₁ x₂ : SemTy ρ τ) (hPub : PublicEq x₁ x₂) :
    denote (ρ := ρ) client () d x₁ = denote (ρ := ρ) client () d x₂ := by
  have hResp : RespectsRel (fun _ a b => a = b) (DeclBoxRel S PublicEq) client :=
    AllGates.mono
      (fun _ _ _ _ _ _ _ hrel => Or.inr hrel)
      (fun _ _ _ _ _ _ hrel _ _ => Or.inr hrel)
      (fun _ hA _ _ _ _ _ hrel =>
        match hrel with
        | Or.inl ⟨htag, _⟩ => absurd (hElimOnlyRunner m (htag ▸ hA)) hNotRunner
        | Or.inr hinner => hinner)
      client (AllGates.trivial client)
  have hC := fundamental_theorem (fun _ a b => a = b) (DeclBoxRel S PublicEq) client hResp () () trivial
  have hdRel : Rel (fun _ a b => a = b) (DeclBoxRel S PublicEq) (.arr (.box S τ) .int) d d := by
    intro y₁ y₂ hy
    rcases hy with ⟨_, hτ, hpy⟩ | hinner
    · cases hτ; exact hDeclass y₁ y₂ hpy
    · exact congrArg d ((declRel_iff_eq S PublicEq τ (Nat.le_refl _) y₁ y₂).mp hinner)
  exact hC d d hdRel x₁ x₂ (Or.inl ⟨rfl, rfl, hPub⟩)

abbrev ADTBoxRel {ρ₁ ρ₂ : String → Type} (T : Tag)
    (R_ADT : ∀ τ', SemTy ρ₁ τ' → SemTy ρ₂ τ' → Prop) : BoxRel ρ₁ ρ₂ :=
  fun tag a inner v₁ v₂ => if tag = T then R_ADT a v₁ v₂ else inner v₁ v₂

theorem respectsRel_adt_of_ne {pol : BoundaryPolicy} {m owner : Mod} {ρ₁ ρ₂ : String → Type}
    {T : Tag} (hIntro : ∀ mod, pol.canIntro T mod = true → mod = owner)
    (hElim  : ∀ mod, pol.canElim  T mod = true → mod = owner)
    (hNotOwner : m ≠ owner)
    (Rvar : ∀ x, ρ₁ x → ρ₂ x → Prop)
    (R_ADT : ∀ τ', SemTy ρ₁ τ' → SemTy ρ₂ τ' → Prop)
    {Γ τ} (e : Term pol m Γ τ) :
    RespectsRel Rvar (ADTBoxRel T R_ADT) e :=
  AllGates.mono
    (fun tag hA _ _ _ _ _ hrel => by
      have htag : tag ≠ T := fun ht => hNotOwner (hIntro m (ht ▸ hA))
      simp [ADTBoxRel, htag, hrel])
    (fun tag hA _ _ _ _ hrel _ _ => by
      have htag : tag ≠ T := fun ht => hNotOwner (hIntro m (ht ▸ hA))
      simp [ADTBoxRel, htag, hrel])
    (fun tag hA _ _ _ _ _ hrel => by
      have htag : tag ≠ T := fun ht => hNotOwner (hElim m (ht ▸ hA))
      simpa [ADTBoxRel, htag] using hrel)
    e (AllGates.trivial e)

/-- Bi-Sealed ADT representation independence for any `client` in module `m ≠ owner`. -/
theorem bisealed_adt_representation_independence
    {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {T : Tag} {owner : Mod}
    (hIntro : ∀ mod, pol.canIntro T mod = true → mod = owner)
    (hElim  : ∀ mod, pol.canElim  T mod = true → mod = owner)
    (hNotOwner : m ≠ owner)
    {τ : RTy}
    (client : Term pol m [] (.arr (.arr (.box T τ) .int) (.arr (.box T τ) .int)))
    (R_ADT : ∀ τ', SemTy ρ τ' → SemTy ρ τ' → Prop)
    (op₁ op₂ : SemTy ρ τ → Int)
    (hOpRel : ∀ a₁ a₂, R_ADT τ a₁ a₂ → op₁ a₁ = op₂ a₂)
    (x₁ x₂ : SemTy ρ τ) (hxRel : R_ADT τ x₁ x₂) :
    denote (ρ := ρ) client () op₁ x₁ = denote (ρ := ρ) client () op₂ x₂ := by
  have hResp := respectsRel_adt_of_ne hIntro hElim hNotOwner (fun _ (a b : ρ _) => a = b) R_ADT client
  have hC := fundamental_theorem (fun _ a b => a = b) (ADTBoxRel T R_ADT) client hResp () () trivial
  exact hC op₁ op₂ (fun a₁ a₂ ha => hOpRel a₁ a₂ (by simpa [Rel, ADTBoxRel] using ha))
           x₁ x₂ (by simp [Rel, ADTBoxRel, hxRel])

end Residual
