import Residual.Algebra.Cert
import Residual.Algebra.Tool
import Residual.Algebra.SpecGraph
import Residual.Kernel.Boundary
import Residual.Bridge.ModularBoundary

/-!
  Residual/Bridge/ContractBridge.lean
  =====================================
  Language-agnostic Assume–Guarantee Manifest Contracts, Path-Conditioned Obligations,
  Theorem-Backed Concrete Witness Refutation, and Graded Trust-Stratum Evidence over
  `Kernel.Boundary`, `Algebra.Cert`, `Algebra.Tool`, `Algebra.SpecGraph`, and
  `Bridge.ModularBoundary`.

  Provides:
    1. Multi-argument function types (`arrs`), environment application (`evalAppEnv`),
       currying (`curryEnv`), and syntactic `FnContract` (`req` / `ens` / `satisfiedBy`).
    2. Cast-free `SemEnv` append/split, total `Term.rename` / `Term.weakenRight`,
       path-conditioned telescopes (`PathFrame` + computable `evalPath`), universal
       `ContractObl`, module-scoped `ScopedObl`, and linked-environment `FixedEnvObl`.
    3. Theorem-backed concrete witness refutation (`checkWitness`, `findWitness?`,
       `witnessTool`, `trivialDischargeTool`, plus `FixedEnvObl` variants), finite-domain
       enumeration (`RTy.enumFinite?`, `enumEnvFinite?`), and vacuity-guarded exhaustive
       `[P]` discharge (`checkFiniteDomain`, `finiteDischargeTool`, `fixedFiniteDischargeTool`).
    4. Assume–Guarantee Cut over `SpecGraph.ModularExtractor` (`ModSpec`, `ContractMod`,
       `contractExtractor`, `dag_contract_cert`, `dag_contract_of_tool`,
       `contract_non_obligated_zero_local`, `contract_obl_has_owner`).
    5. Graded evidence semilattice over `Residual.Stratum` (`[P] ≤ [S] ≤ [T] ≤ [E]`)
       and `GradedCert`, proving non-laundering (`[T] ⊔ [P] = [T]`) and connecting
       directly to `Residual.pure_spec_soundness`.

  Layer: `Bridge` (connects `Kernel.Boundary` + `Bridge.ModularBoundary` to `Algebra.*`).
-/

namespace Residual

/-! ## 1. Function Application over `SemEnv` & `FnContract` -/

/-- Curried multi-argument function type `p₁ → p₂ → ... → ret`. -/
@[reducible] def arrs {sig : PrimSig} : List (RTy sig) → RTy sig → RTy sig
  | [],      ret => ret
  | a :: ps, ret => .arr a (arrs ps ret)

/-- Apply a curried semantic function to an argument telescope `SemEnv ρ ps`. -/
def evalAppEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig},
      SemTy ρ (arrs ps ret) → SemEnv ρ ps → SemTy ρ ret
  | [],     _, v, ()       => v
  | _ :: _, _, f, (x, env) => evalAppEnv (f x) env

/-- Curry an environment-taking semantic function into `SemTy ρ (arrs ps ret)`. -/
def curryEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig},
      (SemEnv ρ ps → SemTy ρ ret) → SemTy ρ (arrs ps ret)
  | [],     _, f => f ()
  | _ :: _, _, f => fun x => curryEnv (fun γ => f (x, γ))

theorem evalAppEnv_curryEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {ps : List (RTy sig)} {ret : RTy sig}
      (f : SemEnv ρ ps → SemTy ρ ret) (γ : SemEnv ρ ps),
      evalAppEnv (curryEnv f) γ = f γ
  | [],     _, _, ()     => rfl
  | _ :: _, _, f, (x, γ) => evalAppEnv_curryEnv (fun γ' => f (x, γ')) γ

/-- Syntactic precondition/postcondition contract for a function `arrs ps ret` in module `m`. -/
structure FnContract (sig : PrimSig) (pol : BoundaryPolicy) (m : Mod)
    (ps : List (RTy sig)) (ret : RTy sig) where
  req : Term sig pol m ps .bool
  ens : Term sig pol m (ret :: ps) .bool

/-- Semantic satisfaction of a syntactic `FnContract` by `f : SemTy ρ (arrs ps ret)`. -/
def FnContract.satisfiedBy {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig}
    (ρ : String → Type) (c : FnContract sig pol m ps ret) (f : SemTy ρ (arrs ps ret)) : Prop :=
  ∀ (γ : SemEnv ρ ps),
    denote (ρ := ρ) c.req γ = true →
    denote (ρ := ρ) c.ens (evalAppEnv f γ, γ) = true

/-- Trivial contract (`requires: true`, `ensures: true`). -/
def FnContract.trivial {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig} : FnContract sig pol m ps ret where
  req := .litBool true
  ens := .litBool true

theorem FnContract.trivial_satisfiedBy {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig}
    (ρ : String → Type) (f : SemTy ρ (arrs ps ret)) :
    (FnContract.trivial (sig := sig) (pol := pol) (m := m) (ps := ps) (ret := ret)).satisfiedBy ρ f :=
  fun _ _ => rfl

/-- Computable counterexample checker for `FnContract.satisfiedBy`. -/
def FnContract.checkWitness {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig}
    (ρ : String → Type) (c : FnContract sig pol m ps ret)
    (f : SemTy ρ (arrs ps ret)) (γ : SemEnv ρ ps) : Bool :=
  denote (ρ := ρ) c.req γ && !(denote (ρ := ρ) c.ens (evalAppEnv f γ, γ))

theorem FnContract.checkWitness_sound {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig} {ρ : String → Type}
    (c : FnContract sig pol m ps ret) (f : SemTy ρ (arrs ps ret)) (γ : SemEnv ρ ps)
    (h : c.checkWitness ρ f γ = true) :
    ¬ c.satisfiedBy ρ f := by
  intro hSat
  simp only [FnContract.checkWitness, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hEns := hSat γ h.1
  rw [h.2] at hEns; cases hEns

/-- Direct Assume–Guarantee cut step for calling a contracted function. -/
theorem fnContract_cut {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps : List (RTy sig)} {ret : RTy sig} {ρ : String → Type}
    (c : FnContract sig pol m ps ret) (f : SemTy ρ (arrs ps ret))
    (hSat : c.satisfiedBy ρ f) (γ : SemEnv ρ ps)
    (hReq : denote (ρ := ρ) c.req γ = true) :
    denote (ρ := ρ) c.ens (evalAppEnv f γ, γ) = true :=
  hSat γ hReq

/-! ## 2. Cast-Free `SemEnv` Append/Split, Term Weakening, `PathFrame` & `ContractObl` -/

/-- Cast-free concatenation of two semantic environments. -/
def appendEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}, SemEnv ρ Γ₁ → SemEnv ρ Γ₂ → SemEnv ρ (Γ₁ ++ Γ₂)
  | [],     _, (),      γ₂ => γ₂
  | _ :: _, _, (v, γ₁), γ₂ => (v, appendEnv γ₁ γ₂)

/-- Cast-free splitting of a concatenated semantic environment. -/
def splitEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)}, SemEnv ρ (Γ₁ ++ Γ₂) → SemEnv ρ Γ₁ × SemEnv ρ Γ₂
  | [],     _, γ      => ((), γ)
  | _ :: _, _, (v, γ) => let p := splitEnv γ; ((v, p.1), p.2)

theorem splitEnv_appendEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)} (γ₁ : SemEnv ρ Γ₁) (γ₂ : SemEnv ρ Γ₂),
      splitEnv (appendEnv γ₁ γ₂) = (γ₁, γ₂)
  | [],     _, (),      _  => rfl
  | _ :: _, _, (_, γ₁), γ₂ => by simp [appendEnv, splitEnv, splitEnv_appendEnv γ₁ γ₂]

theorem appendEnv_splitEnv {sig : PrimSig} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ : List (RTy sig)} (γ : SemEnv ρ (Γ₁ ++ Γ₂)),
      appendEnv (splitEnv γ).1 (splitEnv γ).2 = γ
  | [],     _, _      => rfl
  | _ :: _, _, (_, γ) => by simp [splitEnv, appendEnv, appendEnv_splitEnv γ]

/-- Lift a variable renaming under one additional binder. -/
def liftRen {sig : PrimSig} {Γ Δ : List (RTy sig)} {σ : RTy sig}
    (r : ∀ {τ}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ Δ) :
    ∀ {τ}, Mem (sig := sig) τ (σ :: Γ) → Mem (sig := sig) τ (σ :: Δ)
  | _, .here    => .here
  | _, .there x => .there (r x)

/-- Total de Bruijn renaming on `Boundary.Term`. -/
def Term.rename {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ Δ : List (RTy sig)} {τ : RTy sig},
      (∀ {σ}, Mem (sig := sig) σ Γ → Mem (sig := sig) σ Δ) →
      Term sig pol m Γ τ → Term sig pol m Δ τ
  | _, _, _, _, .litInt n          => .litInt n
  | _, _, _, _, .litBool b         => .litBool b
  | _, _, _, _, .lit c             => .lit c
  | _, _, _, r, .prim1 op e        => .prim1 op (e.rename r)
  | _, _, _, r, .prim2 op e₁ e₂    => .prim2 op (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .pred1 op e        => .pred1 op (e.rename r)
  | _, _, _, r, .pred2 op e₁ e₂    => .pred2 op (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .addInt e₁ e₂      => .addInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .eqInt e₁ e₂       => .eqInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .ltInt e₁ e₂       => .ltInt (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .var x             => .var (r x)
  | _, _, _, r, .pair e₁ e₂        => .pair (e₁.rename r) (e₂.rename r)
  | _, _, _, r, .fst e             => .fst (e.rename r)
  | _, _, _, r, .snd e             => .snd (e.rename r)
  | _, _, _, r, .inl e             => .inl (e.rename r)
  | _, _, _, r, .inr e             => .inr (e.rename r)
  | _, _, _, r, .caseSum e l r'    => .caseSum (e.rename r) (l.rename (liftRen r)) (r'.rename (liftRen r))
  | _, _, _, _, .nil               => .nil
  | _, _, _, r, .cons hd tl        => .cons (hd.rename r) (tl.rename r)
  | _, _, _, r, .foldr f z xs      => .foldr (f.rename r) (z.rename r) (xs.rename r)
  | _, _, _, r, .lam body          => .lam (body.rename (liftRen r))
  | _, _, _, r, .app f a           => .app (f.rename r) (a.rename r)
  | _, _, _, r, .ite c t f         => .ite (c.rename r) (t.rename r) (f.rename r)
  | _, _, _, r, .wrap tag h e      => .wrap tag h (e.rename r)
  | _, _, _, r, .trySeal tag h p e => .trySeal tag h p (e.rename r)
  | _, _, _, r, .unwrap tag h e    => .unwrap tag h (e.rename r)

private theorem lookup_liftRen {sig : PrimSig} {ρ : String → Type} {Γ Δ : List (RTy sig)} {σ : RTy sig}
    {r : ∀ {τ}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ Δ}
    {γ : SemEnv ρ Γ} {δ : SemEnv ρ Δ}
    (h : ∀ {τ} (x : Mem (sig := sig) τ Γ), lookup (r x) δ = lookup x γ)
    (v : SemTy ρ σ) :
    ∀ {τ} (y : Mem (sig := sig) τ (σ :: Γ)), lookup (liftRen r y) (v, δ) = lookup y (v, γ)
  | _, .here    => rfl
  | _, .there y => h y

theorem denote_rename {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ Δ : List (RTy sig)} {τ : RTy sig}
      (r : ∀ {σ}, Mem (sig := sig) σ Γ → Mem (sig := sig) σ Δ)
      (e : Term sig pol m Γ τ) (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ),
      (∀ {σ} (x : Mem (sig := sig) σ Γ), lookup (r x) δ = lookup x γ) →
      denote (ρ := ρ) (e.rename r) δ = denote (ρ := ρ) e γ
  | _, _, _, _, .litInt _,         _, _, _ => rfl
  | _, _, _, _, .litBool _,        _, _, _ => rfl
  | _, _, _, _, .lit _,            _, _, _ => rfl
  | _, _, _, r, .prim1 _ e,        γ, δ, h => congrArg _ (denote_rename r e γ δ h)
  | _, _, _, r, .prim2 _ e₁ e₂,    γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .pred1 _ e,        γ, δ, h => congrArg _ (denote_rename r e γ δ h)
  | _, _, _, r, .pred2 _ e₁ e₂,    γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .addInt e₁ e₂,     γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .eqInt e₁ e₂,      γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .ltInt e₁ e₂,      γ, δ, h => by simp [Term.rename, denote, denote_rename r e₁ γ δ h, denote_rename r e₂ γ δ h]
  | _, _, _, r, .var x,            _, _, h => h x
  | _, _, _, r, .pair e₁ e₂,       γ, δ, h => Prod.ext (denote_rename r e₁ γ δ h) (denote_rename r e₂ γ δ h)
  | _, _, _, r, .fst e,            γ, δ, h => congrArg Prod.fst (denote_rename r e γ δ h)
  | _, _, _, r, .snd e,            γ, δ, h => congrArg Prod.snd (denote_rename r e γ δ h)
  | _, _, _, r, .inl e,            γ, δ, h => congrArg Sum.inl (denote_rename r e γ δ h)
  | _, _, _, r, .inr e,            γ, δ, h => congrArg Sum.inr (denote_rename r e γ δ h)
  | _, _, _, r, .caseSum e l r',   γ, δ, h => by
      dsimp [Term.rename, denote]; rw [denote_rename r e γ δ h]
      cases denote (ρ := ρ) e γ with
      | inl a => exact denote_rename (liftRen r) l (a, γ) (a, δ) (lookup_liftRen h a)
      | inr b => exact denote_rename (liftRen r) r' (b, γ) (b, δ) (lookup_liftRen h b)
  | _, _, _, _, .nil,              _, _, _ => rfl
  | _, _, _, r, .cons hd tl,       γ, δ, h => by simp [Term.rename, denote, denote_rename r hd γ δ h, denote_rename r tl γ δ h]
  | _, _, _, r, .foldr f z xs,     γ, δ, h => by simp [Term.rename, denote, denote_rename r f γ δ h, denote_rename r z γ δ h, denote_rename r xs γ δ h]
  | _, _, _, r, .lam body,         γ, δ, h => funext fun x => denote_rename (liftRen r) body (x, γ) (x, δ) (lookup_liftRen h x)
  | _, _, _, r, .app f a,          γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r f γ δ h, denote_rename r a γ δ h]
  | _, _, _, r, .ite c t f,        γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r c γ δ h, denote_rename r t γ δ h, denote_rename r f γ δ h]
  | _, _, _, r, .wrap _ _ e,       γ, δ, h => denote_rename r e γ δ h
  | _, _, _, r, .trySeal _ _ _ e,  γ, δ, h => by dsimp [Term.rename, denote]; rw [denote_rename r e γ δ h]
  | _, _, _, r, .unwrap _ _ e,     γ, δ, h => denote_rename r e γ δ h

/-- Weaken a context index `Mem τ Γ` into `Γ ++ Δ`. -/
def Mem.weakenRight {sig : PrimSig} {τ : RTy sig} :
    ∀ {Γ Δ : List (RTy sig)}, Mem (sig := sig) τ Γ → Mem (sig := sig) τ (Γ ++ Δ)
  | _, _, .here    => .here
  | _, _, .there x => .there x.weakenRight

theorem lookup_weakenRight {sig : PrimSig} {ρ : String → Type} {τ : RTy sig} :
    ∀ {Γ Δ : List (RTy sig)} (x : Mem (sig := sig) τ Γ)
      (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ),
      lookup (x.weakenRight (Δ := Δ)) (appendEnv γ δ) = lookup x γ
  | _, _, .here,    (_, _), _ => rfl
  | _, _, .there x, (_, γ), δ => lookup_weakenRight x γ δ

/-- Lift a term from context `Γ` into `Γ ++ Δ` without changing its denotation. -/
def Term.weakenRight {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} {τ : RTy sig}
    (e : Term sig pol m Γ τ) (Δ : List (RTy sig)) : Term sig pol m (Γ ++ Δ) τ :=
  e.rename (fun x => x.weakenRight (Δ := Δ))

theorem denote_weakenRight {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {Γ Δ : List (RTy sig)} {τ : RTy sig}
    (e : Term sig pol m Γ τ) (γ : SemEnv ρ Γ) (δ : SemEnv ρ Δ) :
    denote (ρ := ρ) (e.weakenRight Δ) (appendEnv γ δ) = denote (ρ := ρ) e γ :=
  denote_rename (fun x => x.weakenRight (Δ := Δ)) e γ (appendEnv γ δ)
    (fun x => lookup_weakenRight x γ δ)

/-- Path-conditioned telescope tracking branch guards (`assumeTrue`, `assumeFalse`),
    sum-branch narrowings (`assumeInl`, `assumeInr`), and local bindings (`bindLet`)
    from an entry context `Γ` to an obligation site context `Δ`. -/
inductive PathFrame (sig : PrimSig) (pol : BoundaryPolicy) (m : Mod) :
    List (RTy sig) → List (RTy sig) → Type where
  | nil         {Γ} : PathFrame sig pol m Γ Γ
  | assumeTrue  {Γ Δ} (cond : Term sig pol m Γ .bool)
                      (rest : PathFrame sig pol m Γ Δ) : PathFrame sig pol m Γ Δ
  | assumeFalse {Γ Δ} (cond : Term sig pol m Γ .bool)
                      (rest : PathFrame sig pol m Γ Δ) : PathFrame sig pol m Γ Δ
  | bindLet     {Γ Δ a} (rhs : Term sig pol m Γ a)
                        (rest : PathFrame sig pol m (a :: Γ) Δ) : PathFrame sig pol m Γ Δ
  | assumeInl   {Γ Δ τ₁ τ₂} (scrut : Term sig pol m Γ (.sum τ₁ τ₂))
                            (rest : PathFrame sig pol m (τ₁ :: Γ) Δ) : PathFrame sig pol m Γ Δ
  | assumeInr   {Γ Δ τ₁ τ₂} (scrut : Term sig pol m Γ (.sum τ₁ τ₂))
                            (rest : PathFrame sig pol m (τ₂ :: Γ) Δ) : PathFrame sig pol m Γ Δ

/-- Sequential composition of path telescopes. -/
def PathFrame.append {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (RTy sig)},
      PathFrame sig pol m Γ₁ Γ₂ → PathFrame sig pol m Γ₂ Γ₃ → PathFrame sig pol m Γ₁ Γ₃
  | _, _, _, .nil,                  q => q
  | _, _, _, .assumeTrue c rest,    q => .assumeTrue c (rest.append q)
  | _, _, _, .assumeFalse c rest,   q => .assumeFalse c (rest.append q)
  | _, _, _, .bindLet rhs rest,     q => .bindLet rhs (rest.append q)
  | _, _, _, .assumeInl scrut rest, q => .assumeInl scrut (rest.append q)
  | _, _, _, .assumeInr scrut rest, q => .assumeInr scrut (rest.append q)

/-- Computable total path evaluation: returns `some δ` iff every guard along the path
    is satisfied by `γ`, producing the extended environment `δ : SemEnv ρ Δ`. -/
def evalPath {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ Δ : List (RTy sig)}, PathFrame sig pol m Γ Δ → SemEnv ρ Γ → Option (SemEnv ρ Δ)
  | _, _, .nil,                  γ => some γ
  | _, _, .assumeTrue c rest,    γ => if denote (ρ := ρ) c γ = true  then evalPath rest γ else none
  | _, _, .assumeFalse c rest,   γ => if denote (ρ := ρ) c γ = false then evalPath rest γ else none
  | _, _, .bindLet rhs rest,     γ => evalPath rest (denote (ρ := ρ) rhs γ, γ)
  | _, _, .assumeInl scrut rest, γ =>
      match denote (ρ := ρ) scrut γ with
      | .inl v => evalPath rest (v, γ)
      | .inr _ => none
  | _, _, .assumeInr scrut rest, γ =>
      match denote (ρ := ρ) scrut γ with
      | .inl _ => none
      | .inr v => evalPath rest (v, γ)

theorem evalPath_append {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (RTy sig)}
      (p : PathFrame sig pol m Γ₁ Γ₂) (q : PathFrame sig pol m Γ₂ Γ₃)
      (γ : SemEnv ρ Γ₁),
      evalPath (ρ := ρ) (p.append q) γ = (evalPath (ρ := ρ) p γ).bind (evalPath (ρ := ρ) q)
  | _, _, _, .nil,                  _, _ => rfl
  | _, _, _, .assumeTrue c rest,    q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) c γ
      · rfl
      · exact evalPath_append rest q γ
  | _, _, _, .assumeFalse c rest,   q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) c γ
      · exact evalPath_append rest q γ
      · rfl
  | _, _, _, .bindLet rhs rest,     q, γ => evalPath_append rest q (denote (ρ := ρ) rhs γ, γ)
  | _, _, _, .assumeInl scrut rest, q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) scrut γ
      · exact evalPath_append rest q (_, γ)
      · rfl
  | _, _, _, .assumeInr scrut rest, q, γ => by
      dsimp [PathFrame.append, evalPath]; cases denote (ρ := ρ) scrut γ
      · rfl
      · exact evalPath_append rest q (_, γ)

def Term.isLitTrue {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} : Term sig pol m Γ .bool → Bool
  | .litBool true => true
  | _             => false

def Term.isLitFalse {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {Γ : List (RTy sig)} : Term sig pol m Γ .bool → Bool
  | .litBool false => true
  | _              => false

theorem Term.denote_of_isLitTrue {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {Γ : List (RTy sig)} (e : Term sig pol m Γ .bool)
    (h : e.isLitTrue = true) (γ : SemEnv ρ Γ) : denote (ρ := ρ) e γ = true := by
  cases e with
  | litBool b => cases b <;> first | rfl | cases h
  | _ => cases h

theorem Term.denote_of_isLitFalse {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {Γ : List (RTy sig)} (e : Term sig pol m Γ .bool)
    (h : e.isLitFalse = true) (γ : SemEnv ρ Γ) : denote (ρ := ρ) e γ = false := by
  cases e with
  | litBool b => cases b <;> first | rfl | cases h
  | _ => cases h

/-- Syntactic check detecting unconditionally unreachable paths (`assumeTrue false` / `assumeFalse true`). -/
def PathFrame.isStaticallyUnreachable {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} :
    ∀ {Γ Δ : List (RTy sig)}, PathFrame sig pol m Γ Δ → Bool
  | _, _, .nil                  => false
  | _, _, .assumeTrue c rest    => c.isLitFalse || rest.isStaticallyUnreachable
  | _, _, .assumeFalse c rest   => c.isLitTrue  || rest.isStaticallyUnreachable
  | _, _, .bindLet _ rest       => rest.isStaticallyUnreachable
  | _, _, .assumeInl _ rest     => rest.isStaticallyUnreachable
  | _, _, .assumeInr _ rest     => rest.isStaticallyUnreachable

theorem PathFrame.evalPath_eq_none_of_unreachable
    {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {Γ Δ : List (RTy sig)} (p : PathFrame sig pol m Γ Δ) :
    ∀ (γ : SemEnv ρ Γ), p.isStaticallyUnreachable = true → evalPath (ρ := ρ) p γ = none := by
  induction p with
  | nil => intro _ h; cases h
  | assumeTrue c rest ih =>
    intro γ h; simp only [PathFrame.isStaticallyUnreachable, Bool.or_eq_true] at h; dsimp [evalPath]
    rcases h with hF | hR
    · rw [c.denote_of_isLitFalse hF γ]; rfl
    · split; exact ih γ hR; rfl
  | assumeFalse c rest ih =>
    intro γ h; simp only [PathFrame.isStaticallyUnreachable, Bool.or_eq_true] at h; dsimp [evalPath]
    rcases h with hT | hR
    · rw [c.denote_of_isLitTrue hT γ]; rfl
    · split; exact ih γ hR; rfl
  | bindLet rhs rest ih => intro γ h; exact ih (denote (ρ := ρ) rhs γ, γ) h
  | assumeInl scrut rest ih =>
    intro γ h; dsimp [evalPath]; cases denote (ρ := ρ) scrut γ
    · exact ih (_, γ) h
    · rfl
  | assumeInr scrut rest ih =>
    intro γ h; dsimp [evalPath]; cases denote (ρ := ρ) scrut γ
    · rfl
    · exact ih (_, γ) h

/-- Pure-syntax path-conditioned contract obligation inside module `m`. -/
structure ContractObl (sig : PrimSig) (pol : BoundaryPolicy) where
  m      : Mod
  entryΓ : List (RTy sig)
  gateΓ  : List (RTy sig)
  path   : PathFrame sig pol m entryΓ gateΓ
  check  : Term sig pol m gateΓ .bool

/-- Universal semantic validity of a `ContractObl`. -/
def ContractObl.holds {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (obl : ContractObl sig pol) : Prop :=
  ∀ (γ : SemEnv ρ obl.entryΓ),
    match evalPath (ρ := ρ) obl.path γ with
    | some δ => denote (ρ := ρ) obl.check δ = true
    | none   => True

theorem ContractObl.holds_iff {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (obl : ContractObl sig pol) :
    obl.holds ρ ↔
      ∀ (γ : SemEnv ρ obl.entryΓ) (δ : SemEnv ρ obl.gateΓ),
        evalPath (ρ := ρ) obl.path γ = some δ → denote (ρ := ρ) obl.check δ = true := by
  constructor
  · intro h γ δ hp; have hγ := h γ; rw [hp] at hγ; exact hγ
  · intro h γ; cases hp : evalPath (ρ := ρ) obl.path γ with
    | none => trivial
    | some δ => exact h γ δ hp

theorem ContractObl.holds_of_litBool_true {sig : PrimSig} {pol : BoundaryPolicy}
    (ρ : String → Type) {m : Mod} {entryΓ gateΓ : List (RTy sig)}
    (path : PathFrame sig pol m entryΓ gateΓ) :
    ContractObl.holds ρ ⟨m, entryΓ, gateΓ, path, .litBool true⟩ :=
  (ContractObl.holds_iff _).mpr (fun _ _ _ => rfl)

theorem ContractObl.holds_of_unreachable {sig : PrimSig} {pol : BoundaryPolicy}
    (ρ : String → Type) (obl : ContractObl sig pol)
    (hUnreach : obl.path.isStaticallyUnreachable = true) :
    obl.holds ρ :=
  (ContractObl.holds_iff _).mpr (fun γ _ hp => by
    rw [PathFrame.evalPath_eq_none_of_unreachable obl.path γ hUnreach] at hp; cases hp)

/-! ### Module-Scoped & Linked-Environment Obligations (`ScopedObl`, `FixedEnvObl`) -/

/-- Pure-syntax function-entry obligation inside a module with import context `depΓ` and
    free function parameters `paramΓ` (so `entryΓ = paramΓ ++ depΓ` with zero casts). -/
structure ScopedObl (sig : PrimSig) (pol : BoundaryPolicy) (depΓ : List (RTy sig)) where
  m      : Mod
  paramΓ : List (RTy sig)
  gateΓ  : List (RTy sig)
  path   : PathFrame sig pol m (paramΓ ++ depΓ) gateΓ
  check  : Term sig pol m gateΓ .bool

def ScopedObl.toContractObl {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (obl : ScopedObl sig pol depΓ) : ContractObl sig pol where
  m      := obl.m
  entryΓ := obl.paramΓ ++ depΓ
  gateΓ  := obl.gateΓ
  path   := obl.path
  check  := obl.check

/-- Validity of `obl` at a concrete linked dependency environment `depEnv : SemEnv ρ depΓ`,
    quantifying only over the function parameters `paramEnv : SemEnv ρ obl.paramΓ`. -/
def ScopedObl.holdsAt {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (ρ : String → Type) (obl : ScopedObl sig pol depΓ) (depEnv : SemEnv ρ depΓ) : Prop :=
  ∀ (paramEnv : SemEnv ρ obl.paramΓ) (δ : SemEnv ρ obl.gateΓ),
    evalPath (ρ := ρ) obl.path (appendEnv paramEnv depEnv) = some δ →
    denote (ρ := ρ) obl.check δ = true

/-- Modular Assume–Guarantee validity of `obl` over all dependency environments satisfying `P_dep`. -/
def ScopedObl.holdsUnder {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (ρ : String → Type) (P_dep : SemEnv ρ depΓ → Prop) (obl : ScopedObl sig pol depΓ) : Prop :=
  ∀ (depEnv : SemEnv ρ depΓ), P_dep depEnv → obl.holdsAt ρ depEnv

theorem ScopedObl.toContractObl_holds_iff {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type} (obl : ScopedObl sig pol depΓ) :
    obl.toContractObl.holds ρ ↔ ∀ (depEnv : SemEnv ρ depΓ), obl.holdsAt ρ depEnv := by
  rw [ContractObl.holds_iff]
  exact ⟨fun h depEnv paramEnv δ hp => h (appendEnv paramEnv depEnv) δ hp,
         fun h γ δ hp => h (splitEnv γ).2 (splitEnv γ).1 δ (by rwa [appendEnv_splitEnv γ])⟩

theorem ScopedObl.holdsAt_of_toContractObl {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type} (obl : ScopedObl sig pol depΓ)
    (depEnv : SemEnv ρ depΓ) (h : obl.toContractObl.holds ρ) :
    obl.holdsAt ρ depEnv :=
  (obl.toContractObl_holds_iff.mp h) depEnv

theorem ScopedObl.holdsUnder_of_toContractObl {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type} (P_dep : SemEnv ρ depΓ → Prop)
    (obl : ScopedObl sig pol depΓ) (h : obl.toContractObl.holds ρ) :
    obl.holdsUnder ρ P_dep :=
  fun depEnv _ => obl.holdsAt_of_toContractObl depEnv h

/-- Build the postcondition `ScopedObl` directly from an `FnContract` and function body
    living in context `ps ++ depΓ`. -/
def ScopedObl.ofFnBody {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ps depΓ : List (RTy sig)} {ret : RTy sig}
    (c : FnContract sig pol m ps ret)
    (body : Term sig pol m (ps ++ depΓ) ret) : ScopedObl sig pol depΓ where
  m      := m
  paramΓ := ps
  gateΓ  := ret :: (ps ++ depΓ)
  path   := .assumeTrue (c.req.weakenRight depΓ) (.bindLet body .nil)
  check  := c.ens.weakenRight depΓ

theorem ScopedObl.ofFnBody_holdsAt_iff {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {ps depΓ : List (RTy sig)} {ret : RTy sig}
    (c : FnContract sig pol m ps ret)
    (body : Term sig pol m (ps ++ depΓ) ret)
    (depEnv : SemEnv ρ depΓ) :
    (ScopedObl.ofFnBody c body).holdsAt ρ depEnv ↔
      c.satisfiedBy ρ (curryEnv (fun γ => denote (ρ := ρ) body (appendEnv γ depEnv))) := by
  constructor
  · intro h γ hReq
    have hp : evalPath (ρ := ρ) (ScopedObl.ofFnBody c body).path (appendEnv γ depEnv) =
        some (denote (ρ := ρ) body (appendEnv γ depEnv), appendEnv γ depEnv) := by
      dsimp [ScopedObl.ofFnBody, evalPath]; rw [denote_weakenRight c.req γ depEnv, hReq]; rfl
    have hCheck := h γ _ hp
    have hEns := denote_weakenRight c.ens (denote (ρ := ρ) body (appendEnv γ depEnv), γ) depEnv
    dsimp [appendEnv] at hEns; dsimp [ScopedObl.ofFnBody] at hCheck
    rw [evalAppEnv_curryEnv]; rwa [hEns] at hCheck
  · intro h γ δ hp
    dsimp [ScopedObl.ofFnBody, evalPath] at hp
    rw [denote_weakenRight c.req γ depEnv] at hp
    cases hReq : denote (ρ := ρ) c.req γ with
    | false => rw [hReq] at hp; cases hp
    | true =>
      simp only [hReq, ↓reduceIte] at hp; cases Option.some.inj hp
      have hSat : denote (ρ := ρ) c.ens (denote (ρ := ρ) body (appendEnv γ depEnv), γ) = true := by
        have h' := h γ hReq
        rwa [evalAppEnv_curryEnv (ps := ps) (fun γ' => denote (ρ := ρ) body (appendEnv γ' depEnv)) γ] at h'
      have hEns := denote_weakenRight c.ens (denote (ρ := ρ) body (appendEnv γ depEnv), γ) depEnv
      dsimp [appendEnv] at hEns; dsimp [ScopedObl.ofFnBody]; rwa [hEns]

/-- Concrete linked obligation pairing a `ScopedObl` with its resolved dependency environment
    `depEnv`, allowing heterogeneous modules' obligations to be checked in one `Tool` pass
    using only concrete first-order parameter proposals. -/
structure FixedEnvObl (sig : PrimSig) (pol : BoundaryPolicy) (ρ : String → Type) where
  depΓ   : List (RTy sig)
  depEnv : SemEnv ρ depΓ
  obl    : ScopedObl sig pol depΓ

def FixedEnvObl.holds {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (f : FixedEnvObl sig pol ρ) : Prop :=
  f.obl.holdsAt ρ f.depEnv

/-! ## 3. Theorem-Backed Concrete Witness Refutation & Trivial Discharger (`Tool`s) -/

/-- Computable counterexample witness verifier for `ContractObl`. -/
def checkWitness {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (obl : ContractObl sig pol) (γ : SemEnv ρ obl.entryΓ) : Bool :=
  match evalPath (ρ := ρ) obl.path γ with
  | some δ => !(denote (ρ := ρ) obl.check δ)
  | none   => false

theorem checkWitness_sound {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (obl : ContractObl sig pol) (γ : SemEnv ρ obl.entryΓ)
    (h : checkWitness ρ obl γ = true) :
    ¬ obl.holds ρ := by
  intro hHolds
  dsimp [checkWitness] at h
  cases hp : evalPath (ρ := ρ) obl.path γ with
  | none => rw [hp] at h; cases h
  | some δ =>
    have hc := (ContractObl.holds_iff obl).mp hHolds γ δ hp
    simp [hp, hc] at h

/-- Search a finite candidate list for a verified counterexample witness. -/
def findWitness? {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (obl : ContractObl sig pol) : List (SemEnv ρ obl.entryΓ) → Option (SemEnv ρ obl.entryΓ)
  | []      => none
  | γ :: gs => if checkWitness ρ obl γ then some γ else findWitness? ρ obl gs

theorem findWitness?_sound {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (obl : ContractObl sig pol) :
    ∀ (candidates : List (SemEnv ρ obl.entryΓ)) (γ : SemEnv ρ obl.entryΓ),
      findWitness? ρ obl candidates = some γ →
      checkWitness ρ obl γ = true ∧ ¬ obl.holds ρ
  | [],      _, h => by cases h
  | c :: cs, γ, h => by
      dsimp [findWitness?] at h
      cases hc : checkWitness ρ obl c with
      | true => simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨hc, checkWitness_sound obl c hc⟩
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact findWitness?_sound obl cs γ h

private def mkExactStepTool {α : Type} {holds : α → Prop}
    (step : α → Option Bool)
    (hTrue  : ∀ a, step a = some true  → holds a)
    (hFalse : ∀ a, step a = some false → ¬ holds a) : Tool holds where
  run a := match step a with | some true => .exact [] | some false => .refuted | none => .exact [a]
  sound_exact a Δ h := by
    cases hs : step a with
    | none =>
      simp only [hs, Verdict.exact.injEq] at h; subst h
      exact ⟨fun hΔ => hΔ a (List.mem_cons_self ..),
             fun ha x hx => by have : x = a := List.mem_singleton.mp hx; simpa [this] using ha⟩
    | some b => cases b with
      | true => simp only [hs, Verdict.exact.injEq] at h; subst h; exact ⟨fun _ => hTrue a hs, fun _ _ hx => by cases hx⟩
      | false => simp [hs] at h
  sound_approx a _ h := by cases hs : step a with | none => simp [hs] at h | some b => cases b <;> simp [hs] at h
  sound_refute a h := by cases hs : step a with | none => simp [hs] at h | some b => cases b with | true => simp [hs] at h | false => exact hFalse a hs

private theorem mkExactStepTool_isExact {α : Type} {holds : α → Prop}
    (step : α → Option Bool)
    (hTrue  : ∀ a, step a = some true  → holds a)
    (hFalse : ∀ a, step a = some false → ¬ holds a) :
    (mkExactStepTool step hTrue hFalse).IsExact := by
  intro a Δ h; dsimp [mkExactStepTool] at h
  cases hs : step a with | none => simp [hs] at h | some b => cases b <;> simp [hs] at h

/-- Genuine `Residual.Tool` turning any untrusted witness proposer into a theorem-backed refutation pass. -/
def witnessTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (propose : (obl : ContractObl sig pol) → List (SemEnv ρ obl.entryΓ)) :
    Tool (ContractObl.holds (sig := sig) (pol := pol) ρ) :=
  mkExactStepTool
    (fun obl => match findWitness? ρ obl (propose obl) with | some _ => some false | none => none)
    (fun obl h => by cases hf : findWitness? ρ obl (propose obl) <;> simp [hf] at h)
    (fun obl h => by
      cases hf : findWitness? ρ obl (propose obl) with
      | none => simp [hf] at h
      | some γ => exact (findWitness?_sound obl (propose obl) γ hf).2)

theorem witnessTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (propose : (obl : ContractObl sig pol) → List (SemEnv ρ obl.entryΓ)) :
    (witnessTool ρ propose).IsExact :=
  mkExactStepTool_isExact _ _ _

/-- Partial canonical inhabitant builder for built-in types only (returns `none` for
    `.base` and `.tvar` so uninhabited types can never fabricate unsound witnesses). -/
def RTy.defaultVal? {sig : PrimSig} {ρ : String → Type} : (τ : RTy sig) → Option (SemTy ρ τ)
  | .int      => some 0
  | .bool     => some false
  | .base _   => none
  | .tvar _   => none
  | .pair a b => match a.defaultVal?, b.defaultVal? with | some va, some vb => some (va, vb) | _, _ => none
  | .sum a b  => match a.defaultVal? with | some va => some (.inl va) | none => b.defaultVal?.map .inr
  | .list _   => some []
  | .arr _ b  => b.defaultVal?.map (fun vb _ => vb)
  | .box _ a  => a.defaultVal?

def defaultEnv? {sig : PrimSig} {ρ : String → Type} :
    (Γ : List (RTy sig)) → Option (SemEnv ρ Γ)
  | []     => some ()
  | τ :: Γ => match τ.defaultVal?, defaultEnv? Γ with | some v, some γ => some (v, γ) | _, _ => none

/-- Shared exact discharge decision core for both `ContractObl` and `FixedEnvObl`. -/
private def trivialStepCore {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {paramΓ gateΓ : List (RTy sig)}
    (unreach : Bool) (evalFrom : SemEnv ρ paramΓ → Option (SemEnv ρ gateΓ))
    (check : Term sig pol m gateΓ .bool) : Option Bool :=
  if check.isLitTrue || unreach then
    some true
  else
    match paramΓ, evalFrom with
    | [], ef =>
      match ef () with
      | none   => some true
      | some δ => some (denote (ρ := ρ) check δ)
    | τ :: ps, ef =>
      match defaultEnv? (ρ := ρ) (τ :: ps) with
      | some γ =>
        match ef γ with
        | some δ => if !(denote (ρ := ρ) check δ) then some false else none
        | none   => none
      | none => none

private theorem trivialStepCore_true {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {paramΓ gateΓ : List (RTy sig)} {unreach : Bool}
    {evalFrom : SemEnv ρ paramΓ → Option (SemEnv ρ gateΓ)}
    {check : Term sig pol m gateΓ .bool}
    (hUnreach : unreach = true → ∀ γ, evalFrom γ = none)
    (h : trivialStepCore unreach evalFrom check = some true) :
    ∀ γ δ, evalFrom γ = some δ → denote (ρ := ρ) check δ = true := by
  dsimp [trivialStepCore] at h
  cases ht : (check.isLitTrue || unreach) with
  | true =>
    intro γ δ hp
    rcases (Bool.or_eq_true _ _).mp ht with hLit | hU
    · exact check.denote_of_isLitTrue hLit δ
    · rw [hUnreach hU γ] at hp; cases hp
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    cases paramΓ with
    | nil =>
      cases hp : evalFrom () with
      | none => intro γ _ hpe; cases γ; rw [hp] at hpe; cases hpe
      | some δ =>
        simp only [hp, Option.some.injEq] at h
        intro γ δ' hpe; cases γ; rw [hp] at hpe; cases hpe; exact h
    | cons τ ps =>
      cases hdef : defaultEnv? (ρ := ρ) (τ :: ps) with
      | none => simp [hdef] at h
      | some γ =>
        simp only [hdef] at h
        cases hp : evalFrom γ with
        | none => simp [hp] at h
        | some δ => simp only [hp] at h; cases hd : denote (ρ := ρ) check δ <;> simp [hd] at h

private theorem trivialStepCore_false {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {paramΓ gateΓ : List (RTy sig)} {unreach : Bool}
    {evalFrom : SemEnv ρ paramΓ → Option (SemEnv ρ gateΓ)}
    {check : Term sig pol m gateΓ .bool}
    (h : trivialStepCore unreach evalFrom check = some false) :
    ¬ (∀ γ δ, evalFrom γ = some δ → denote (ρ := ρ) check δ = true) := by
  dsimp [trivialStepCore] at h
  cases ht : (check.isLitTrue || unreach) with
  | true => simp [ht] at h
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    cases paramΓ with
    | nil =>
      cases hp : evalFrom () with
      | none => simp [hp] at h
      | some δ =>
        simp only [hp, Option.some.injEq] at h
        intro hall; have hc := hall () δ hp; rw [h] at hc; cases hc
    | cons τ ps =>
      cases hdef : defaultEnv? (ρ := ρ) (τ :: ps) with
      | none => simp [hdef] at h
      | some γ =>
        simp only [hdef] at h
        cases hp : evalFrom γ with
        | none => simp [hp] at h
        | some δ =>
          simp only [hp] at h
          cases hd : denote (ρ := ρ) check δ with
          | true => simp [hd] at h
          | false => intro hall; have hc := hall γ δ hp; rw [hd] at hc; cases hc

/-- Exact `[P]` trivial discharger for `ContractObl`:
    discharges syntactic `.litBool true` checks and unreachable paths, decides closed
    obligations (`entryΓ = []`), and refutes open obligations only with a concrete witness
    from `defaultEnv?` (100% sound even on uninhabited `entryΓ`). -/
def trivialDischargeTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type) :
    Tool (ContractObl.holds (sig := sig) (pol := pol) ρ) :=
  mkExactStepTool
    (fun obl => trivialStepCore obl.path.isStaticallyUnreachable (evalPath (ρ := ρ) obl.path) obl.check)
    (fun obl h => (ContractObl.holds_iff obl).mpr
      (trivialStepCore_true (fun hu γ => PathFrame.evalPath_eq_none_of_unreachable obl.path γ hu) h))
    (fun obl h hHolds => trivialStepCore_false h ((ContractObl.holds_iff obl).mp hHolds))

theorem trivialDischargeTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type) :
    (trivialDischargeTool (sig := sig) (pol := pol) ρ).IsExact :=
  mkExactStepTool_isExact _ _ _

/-! ### Concrete & Abstract Witness Refutation for `ScopedObl` and `FixedEnvObl` -/

def ScopedObl.checkWitness {sig : PrimSig} {pol : BoundaryPolicy} {depΓ : List (RTy sig)}
    (ρ : String → Type) (obl : ScopedObl sig pol depΓ)
    (depEnv : SemEnv ρ depΓ) (paramEnv : SemEnv ρ obl.paramΓ) : Bool :=
  Residual.checkWitness ρ obl.toContractObl (appendEnv paramEnv depEnv)

theorem ScopedObl.checkWitness_sound {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type}
    (obl : ScopedObl sig pol depΓ) (depEnv : SemEnv ρ depΓ) (paramEnv : SemEnv ρ obl.paramΓ)
    (h : obl.checkWitness ρ depEnv paramEnv = true) :
    ¬ obl.holdsAt ρ depEnv := by
  intro hAt
  dsimp [ScopedObl.checkWitness, Residual.checkWitness, ScopedObl.toContractObl] at h
  cases hev : evalPath (ρ := ρ) obl.path (appendEnv paramEnv depEnv) with
  | none => rw [hev] at h; cases h
  | some δ => simp [hev, hAt paramEnv δ hev] at h

theorem ScopedObl.checkWitness_refutes_holdsUnder {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type}
    (P_dep : SemEnv ρ depΓ → Prop)
    (obl : ScopedObl sig pol depΓ) (depEnv : SemEnv ρ depΓ) (paramEnv : SemEnv ρ obl.paramΓ)
    (hDep : P_dep depEnv) (h : obl.checkWitness ρ depEnv paramEnv = true) :
    ¬ obl.holdsUnder ρ P_dep :=
  fun hUnder => obl.checkWitness_sound depEnv paramEnv h (hUnder depEnv hDep)

theorem ScopedObl.checkWitness_refutes_toContractObl {sig : PrimSig} {pol : BoundaryPolicy}
    {depΓ : List (RTy sig)} {ρ : String → Type}
    (obl : ScopedObl sig pol depΓ) (depEnv : SemEnv ρ depΓ) (paramEnv : SemEnv ρ obl.paramΓ)
    (h : obl.checkWitness ρ depEnv paramEnv = true) :
    ¬ obl.toContractObl.holds ρ :=
  Residual.checkWitness_sound obl.toContractObl (appendEnv paramEnv depEnv) h

def FixedEnvObl.checkWitness {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (f : FixedEnvObl sig pol ρ) (paramEnv : SemEnv ρ f.obl.paramΓ) : Bool :=
  f.obl.checkWitness ρ f.depEnv paramEnv

theorem FixedEnvObl.checkWitness_sound {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (f : FixedEnvObl sig pol ρ) (paramEnv : SemEnv ρ f.obl.paramΓ)
    (h : f.checkWitness paramEnv = true) :
    ¬ f.holds :=
  f.obl.checkWitness_sound f.depEnv paramEnv h

def FixedEnvObl.findWitness? {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (f : FixedEnvObl sig pol ρ) :
    List (SemEnv ρ f.obl.paramΓ) → Option (SemEnv ρ f.obl.paramΓ)
  | []      => none
  | p :: ps => if f.checkWitness p then some p else f.findWitness? ps

theorem FixedEnvObl.findWitness?_sound {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (f : FixedEnvObl sig pol ρ) :
    ∀ (candidates : List (SemEnv ρ f.obl.paramΓ)) (p : SemEnv ρ f.obl.paramΓ),
      f.findWitness? candidates = some p →
      f.checkWitness p = true ∧ ¬ f.holds
  | [],      _, h => by cases h
  | c :: cs, p, h => by
      dsimp [FixedEnvObl.findWitness?] at h
      cases hc : f.checkWitness c with
      | true => simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨hc, f.checkWitness_sound c hc⟩
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact f.findWitness?_sound cs p h

/-- Genuine `Residual.Tool` over `FixedEnvObl`: tests first-order parameter proposals
    against each module's resolved `depEnv` without fabricating higher-order imports. -/
def fixedWitnessTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (propose : (f : FixedEnvObl sig pol ρ) → List (SemEnv ρ f.obl.paramΓ)) :
    Tool (FixedEnvObl.holds (sig := sig) (pol := pol) (ρ := ρ)) :=
  mkExactStepTool
    (fun f => match f.findWitness? (propose f) with | some _ => some false | none => none)
    (fun f h => by cases hf : f.findWitness? (propose f) <;> simp [hf] at h)
    (fun f h => by
      cases hf : f.findWitness? (propose f) with
      | none => simp [hf] at h
      | some p => exact (f.findWitness?_sound (propose f) p hf).2)

theorem fixedWitnessTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (propose : (f : FixedEnvObl sig pol ρ) → List (SemEnv ρ f.obl.paramΓ)) :
    (fixedWitnessTool ρ propose).IsExact :=
  mkExactStepTool_isExact _ _ _

/-- Exact `[P]` trivial discharger for `FixedEnvObl`. -/
def fixedTrivialDischargeTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type) :
    Tool (FixedEnvObl.holds (sig := sig) (pol := pol) (ρ := ρ)) :=
  mkExactStepTool
    (fun f => trivialStepCore f.obl.path.isStaticallyUnreachable
      (fun p => evalPath (ρ := ρ) f.obl.path (appendEnv p f.depEnv)) f.obl.check)
    (fun f h => trivialStepCore_true
      (fun hu p => PathFrame.evalPath_eq_none_of_unreachable f.obl.path (appendEnv p f.depEnv) hu) h)
    (fun _ h => trivialStepCore_false h)

theorem fixedTrivialDischargeTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type) :
    (fixedTrivialDischargeTool (sig := sig) (pol := pol) ρ).IsExact :=
  mkExactStepTool_isExact _ _ _

/-! ### Finite-Domain Enumeration & Vacuity-Guarded Exhaustive `[P]` Discharge -/

/-- Bounded Cartesian product: returns `none` if `xs.length * ys.length > cap`,
    otherwise `some` exhaustive product list `xs × ys`. -/
def listProductCap {α β : Type} (cap : Nat) (xs : List α) (ys : List β) :
    Option (List (α × β)) :=
  if xs.length * ys.length ≤ cap then
    some (xs.flatMap fun x => ys.map fun y => (x, y))
  else
    none

theorem mem_listProductCap {α β : Type} {cap : Nat} {xs : List α} {ys : List β}
    {ps : List (α × β)} (h : listProductCap cap xs ys = some ps)
    {a : α} {b : β} (ha : a ∈ xs) (hb : b ∈ ys) :
    (a, b) ∈ ps := by
  dsimp [listProductCap] at h
  split at h
  · cases h
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  · cases h

/-- Computable finite-domain enumerator over `RTy`, parameterized by a base-type
    enumerator `baseEnum?` and state-space cap `cap`. Returns `none` for infinite,
    polymorphic, function, or over-cap domains. -/
def RTy.enumFinite? {sig : PrimSig} {ρ : String → Type}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat) :
    (τ : RTy sig) → Option (List (SemTy ρ τ))
  | .bool =>
    if 2 ≤ cap then some [false, true] else none
  | .base b =>
    match baseEnum? b with
    | some xs => if xs.length ≤ cap then some xs else none
    | none    => none
  | .pair a b =>
    match a.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match b.enumFinite? baseEnum? cap with
      | none    => none
      | some ys => listProductCap cap xs ys
  | .sum a b =>
    match a.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match b.enumFinite? baseEnum? cap with
      | none    => none
      | some ys =>
        if xs.length + ys.length ≤ cap then
          some (xs.map Sum.inl ++ ys.map Sum.inr)
        else
          none
  | .box _ a =>
    a.enumFinite? baseEnum? cap
  | .int | .tvar _ | .list _ | .arr _ _ =>
    none

theorem RTy.mem_enumFinite? {sig : PrimSig} {ρ : String → Type}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} :
    ∀ (τ : RTy sig) {xs : List (SemTy ρ τ)},
      τ.enumFinite? baseEnum? cap = some xs →
      ∀ v : SemTy ρ τ, v ∈ xs
  | .bool, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    split at h
    · cases h; cases v <;> simp
    · cases h
  | .base b, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    cases hb : baseEnum? b with
    | none => simp [hb] at h
    | some bs =>
      simp only [hb] at h
      split at h
      · cases h; exact hBase b xs hb v
      · cases h
  | .pair a b, xs, h, (va, vb) => by
    dsimp [RTy.enumFinite?] at h
    cases ha : a.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [ha] at h
    | some xsA =>
      simp only [ha] at h
      cases hb : b.enumFinite? (ρ := ρ) baseEnum? cap with
      | none => simp [hb] at h
      | some xsB =>
        simp only [hb] at h
        exact mem_listProductCap h
          (RTy.mem_enumFinite? hBase a ha va)
          (RTy.mem_enumFinite? hBase b hb vb)
  | .sum a b, xs, h, v => by
    dsimp [RTy.enumFinite?] at h
    cases ha : a.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [ha] at h
    | some xsA =>
      simp only [ha] at h
      cases hb : b.enumFinite? (ρ := ρ) baseEnum? cap with
      | none => simp [hb] at h
      | some xsB =>
        simp only [hb] at h
        split at h
        · cases h
          cases v with
          | inl va =>
            exact List.mem_append_left _
              (List.mem_map.mpr ⟨va, RTy.mem_enumFinite? hBase a ha va, rfl⟩)
          | inr vb =>
            exact List.mem_append_right _
              (List.mem_map.mpr ⟨vb, RTy.mem_enumFinite? hBase b hb vb, rfl⟩)
        · cases h
  | .box _ a, xs, h, v =>
    RTy.mem_enumFinite? hBase a h v
  | .int, _, h, _ | .tvar _, _, h, _ | .list _, _, h, _ | .arr _ _, _, h, _ => by
    cases h

/-- Computable finite-domain enumerator over environment contexts `List (RTy sig)`.
    Subsumes the 0-parameter unit environment `[] ↦ some [()]` whenever `1 ≤ cap`. -/
def enumEnvFinite? {sig : PrimSig} {ρ : String → Type}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat) :
    (Γ : List (RTy sig)) → Option (List (SemEnv ρ Γ))
  | [] =>
    if 1 ≤ cap then some [()] else none
  | τ :: Γ' =>
    match τ.enumFinite? baseEnum? cap with
    | none    => none
    | some xs =>
      match enumEnvFinite? baseEnum? cap Γ' with
      | none    => none
      | some ys => listProductCap cap xs ys

theorem mem_enumEnvFinite? {sig : PrimSig} {ρ : String → Type}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} :
    ∀ (Γ : List (RTy sig)) {envs : List (SemEnv ρ Γ)},
      enumEnvFinite? baseEnum? cap Γ = some envs →
      ∀ γ : SemEnv ρ Γ, γ ∈ envs
  | [], envs, h, () => by
    dsimp [enumEnvFinite?] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · cases h
  | τ :: Γ', envs, h, (v, γ') => by
    dsimp [enumEnvFinite?] at h
    cases hτ : τ.enumFinite? (ρ := ρ) baseEnum? cap with
    | none => simp [hτ] at h
    | some xs =>
      simp only [hτ] at h
      cases hΓ : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ' with
      | none => simp [hΓ] at h
      | some ys =>
        simp only [hΓ] at h
        exact mem_listProductCap h
          (RTy.mem_enumFinite? hBase τ hτ v)
          (mem_enumEnvFinite? hBase Γ' hΓ γ')

/-- Universal semantic validity of an optional-boolean obligation evaluator:
    `none` = path unreachable / precondition false, `some true` = reached & holds,
    `some false` = reached & violated. -/
def EvalHolds {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) : Prop :=
  ∀ γ, match eval γ with
    | some b => b = true
    | none   => True

theorem EvalHolds_iff {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) :
    EvalHolds eval ↔ ∀ γ b, eval γ = some b → b = true := by
  constructor
  · intro h γ b hev; have hγ := h γ; rw [hev] at hγ; exact hγ
  · intro h γ; cases hev : eval γ with
    | none => trivial
    | some b => exact h γ b hev

/-- Single-evaluator core for `ContractObl`. -/
def evalContractObl {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (obl : ContractObl sig pol) (γ : SemEnv ρ obl.entryΓ) : Option Bool :=
  (evalPath (ρ := ρ) obl.path γ).map (denote (ρ := ρ) obl.check)

theorem ContractObl.holds_iff_eval {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (obl : ContractObl sig pol) :
    obl.holds ρ ↔ EvalHolds (evalContractObl ρ obl) := by
  constructor
  · intro h γ
    dsimp [evalContractObl]
    have hγ := h γ
    cases hp : evalPath (ρ := ρ) obl.path γ with
    | none => trivial
    | some δ => rw [hp] at hγ; exact hγ
  · intro h γ
    have hγ := h γ
    dsimp [evalContractObl] at hγ
    cases hp : evalPath (ρ := ρ) obl.path γ with
    | none => trivial
    | some δ => rw [hp] at hγ; exact hγ

/-- Single-evaluator core for `FixedEnvObl`. -/
def evalFixedObl {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (fobl : FixedEnvObl sig pol ρ) (γ : SemEnv ρ fobl.obl.paramΓ) : Option Bool :=
  (evalPath (ρ := ρ) fobl.obl.path (appendEnv γ fobl.depEnv)).map (denote (ρ := ρ) fobl.obl.check)

theorem FixedEnvObl.holds_iff_eval {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (fobl : FixedEnvObl sig pol ρ) :
    fobl.holds ↔ EvalHolds (evalFixedObl fobl) := by
  constructor
  · intro h γ
    dsimp [evalFixedObl]
    cases hp : evalPath (ρ := ρ) fobl.obl.path (appendEnv γ fobl.depEnv) with
    | none => trivial
    | some δ => exact h γ δ hp
  · intro h γ δ hp
    have hγ := h γ
    dsimp [evalFixedObl] at hγ
    rw [hp] at hγ
    exact hγ

/-- Outcome of vacuity-guarded exhaustive finite-domain checking over `SemEnv ρ Γ`:
    - `proved`: every input passes AND at least one input reached `some true` (non-vacuous `[P]`).
    - `refuted witness`: concrete input `witness` reached `some false` (`[P]` disproof).
    - `vacuous`: finite domain enumerated, but every input returned `none` (0 reaching inputs).
    - `notFinite`: domain is infinite or exceeds the enumeration cap. -/
inductive FiniteCheckResult {sig : PrimSig} (Γ : List (RTy sig)) (ρ : String → Type) where
  | proved
  | refuted (witness : SemEnv ρ Γ)
  | vacuous
  | notFinite

private def scanFiniteEnvs {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (eval : SemEnv ρ Γ → Option Bool) :
    Bool → List (SemEnv ρ Γ) → FiniteCheckResult Γ ρ
  | seen, []      => if seen then .proved else .vacuous
  | seen, γ :: gs =>
    match eval γ with
    | some false => .refuted γ
    | some true  => scanFiniteEnvs eval true gs
    | none       => scanFiniteEnvs eval seen gs

/-- Vacuity-guarded exhaustive finite-domain checker over any evaluator `eval`. -/
def checkFiniteDomain {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (eval : SemEnv ρ Γ → Option Bool) : FiniteCheckResult Γ ρ :=
  match enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none      => .notFinite
  | some envs => scanFiniteEnvs eval false envs

private theorem scanFiniteEnvs_proved {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)},
      scanFiniteEnvs eval seen envs = .proved →
      (∀ γ ∈ envs, match eval γ with | some b => b = true | none => True) ∧
      (seen = true ∨ ∃ γ ∈ envs, eval γ = some true)
  | true, [], _ => ⟨(fun _ h => nomatch h), Or.inl rfl⟩
  | false, [], h => by cases h
  | seen, γ :: gs, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none =>
      rw [hev] at h
      rcases scanFiniteEnvs_proved h with ⟨hAll, hSeen⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hev]; trivial
        · exact hAll x hx'
      · rcases hSeen with hs | ⟨x, hx, hxt⟩
        · exact Or.inl hs
        · exact Or.inr ⟨x, List.mem_cons_of_mem γ hx, hxt⟩
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h
      | true =>
        rw [hev] at h
        rcases scanFiniteEnvs_proved h with ⟨hAll, _⟩
        refine ⟨fun x hx => ?_, Or.inr ⟨γ, List.mem_cons_self .., hev⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hev]
        · exact hAll x hx'

private theorem scanFiniteEnvs_refuted {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)} {w : SemEnv ρ Γ},
      scanFiniteEnvs eval seen envs = .refuted w →
      eval w = some false
  | true, [], _, h => by cases h
  | false, [], _, h => by cases h
  | seen, γ :: gs, w, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none => rw [hev] at h; exact scanFiniteEnvs_refuted h
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h; exact hev
      | true  => rw [hev] at h; exact scanFiniteEnvs_refuted h

private theorem scanFiniteEnvs_vacuous {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {eval : SemEnv ρ Γ → Option Bool} :
    ∀ {seen : Bool} {envs : List (SemEnv ρ Γ)},
      scanFiniteEnvs eval seen envs = .vacuous →
      seen = false ∧ ∀ γ ∈ envs, eval γ = none
  | true, [], h => by cases h
  | false, [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | seen, γ :: gs, h => by
    dsimp [scanFiniteEnvs] at h
    cases hev : eval γ with
    | none =>
      rw [hev] at h
      rcases scanFiniteEnvs_vacuous h with ⟨hSeen, hAll⟩
      refine ⟨hSeen, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hev
      · exact hAll x hx'
    | some b =>
      cases b with
      | false => rw [hev] at h; cases h
      | true  =>
        rw [hev] at h
        rcases scanFiniteEnvs_vacuous h with ⟨hSeen, _⟩
        cases hSeen

theorem checkFiniteDomain_proved {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool}
    (h : checkFiniteDomain baseEnum? cap eval = .proved) :
    EvalHolds eval ∧ ∃ γ : SemEnv ρ Γ, eval γ = some true := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    rcases scanFiniteEnvs_proved h with ⟨hAll, hSeen⟩
    refine ⟨fun γ => hAll γ (mem_enumEnvFinite? hBase Γ he γ), ?_⟩
    rcases hSeen with hFalse | ⟨γ, _, hγ⟩
    · cases hFalse
    · exact ⟨γ, hγ⟩

theorem checkFiniteDomain_refuted {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool} {γ : SemEnv ρ Γ}
    (h : checkFiniteDomain baseEnum? cap eval = .refuted γ) :
    eval γ = some false ∧ ¬ EvalHolds eval := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    have hFalse : eval γ = some false := scanFiniteEnvs_refuted h
    refine ⟨hFalse, fun hHolds => ?_⟩
    have hγ := hHolds γ
    rw [hFalse] at hγ
    cases hγ

theorem checkFiniteDomain_vacuous {sig : PrimSig} {ρ : String → Type} {Γ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} {eval : SemEnv ρ Γ → Option Bool}
    (h : checkFiniteDomain baseEnum? cap eval = .vacuous) :
    ∀ γ : SemEnv ρ Γ, eval γ = none := by
  dsimp [checkFiniteDomain] at h
  cases he : enumEnvFinite? (ρ := ρ) baseEnum? cap Γ with
  | none => rw [he] at h; cases h
  | some envs =>
    rw [he] at h
    exact fun γ => (scanFiniteEnvs_vacuous h).2 γ (mem_enumEnvFinite? hBase Γ he γ)

private def finiteStepCore {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod} {ρ : String → Type}
    {paramΓ gateΓ : List (RTy sig)}
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (check : Term sig pol m gateΓ .bool)
    (eval : SemEnv ρ paramΓ → Option Bool) : Option Bool :=
  if check.isLitTrue then
    some true
  else
    match checkFiniteDomain baseEnum? cap eval with
    | .proved    => some true
    | .refuted _ => some false
    | .vacuous   => none
    | .notFinite => none

private theorem finiteStepCore_true {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {paramΓ gateΓ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs)
    {cap : Nat} {check : Term sig pol m gateΓ .bool}
    {eval : SemEnv ρ paramΓ → Option Bool}
    (hLit : check.isLitTrue = true → EvalHolds eval)
    (h : finiteStepCore baseEnum? cap check eval = some true) :
    EvalHolds eval := by
  dsimp [finiteStepCore] at h
  cases hl : check.isLitTrue with
  | true  => exact hLit hl
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : checkFiniteDomain baseEnum? cap eval with
    | proved    => exact (checkFiniteDomain_proved hBase hc).1
    | refuted _ => simp [hc] at h
    | vacuous   => simp [hc] at h
    | notFinite => simp [hc] at h

private theorem finiteStepCore_false {sig : PrimSig} {pol : BoundaryPolicy} {m : Mod}
    {ρ : String → Type} {paramΓ gateΓ : List (RTy sig)}
    {baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))}
    {cap : Nat} {check : Term sig pol m gateΓ .bool}
    {eval : SemEnv ρ paramΓ → Option Bool}
    (h : finiteStepCore baseEnum? cap check eval = some false) :
    ¬ EvalHolds eval := by
  dsimp [finiteStepCore] at h
  cases hl : check.isLitTrue with
  | true  => simp [hl] at h
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : checkFiniteDomain baseEnum? cap eval with
    | proved    => simp [hc] at h
    | refuted _ => exact (checkFiniteDomain_refuted hc).2
    | vacuous   => simp [hc] at h
    | notFinite => simp [hc] at h

/-- Exact `[P]` vacuity-guarded finite-domain discharger for `ContractObl`:
    discharges syntactic `.litBool true` checks and non-vacuous finite domains
    (`.proved`), refutes on any concrete finite counterexample (`.refuted`),
    and leaves `.vacuous` or `.notFinite` obligations residual
    (never laundering vacuous contradictory preconditions into `[P]`). -/
def finiteDischargeTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs) :
    Tool (ContractObl.holds (sig := sig) (pol := pol) ρ) :=
  mkExactStepTool
    (fun obl => finiteStepCore baseEnum? cap obl.check (evalContractObl ρ obl))
    (fun obl h => (ContractObl.holds_iff_eval obl).mpr
      (finiteStepCore_true hBase
        (fun hl => (ContractObl.holds_iff_eval obl).mp
          ((ContractObl.holds_iff obl).mpr fun _ δ _ => obl.check.denote_of_isLitTrue hl δ)) h))
    (fun obl h hHolds => finiteStepCore_false h ((ContractObl.holds_iff_eval obl).mp hHolds))

theorem finiteDischargeTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs) :
    (finiteDischargeTool (sig := sig) (pol := pol) ρ baseEnum? cap hBase).IsExact :=
  mkExactStepTool_isExact _ _ _

/-- Exact `[P]` vacuity-guarded finite-domain discharger for `FixedEnvObl`:
    discharges syntactic `.litBool true` checks and non-vacuous finite parameter domains
    (`.proved`), refutes on any concrete finite counterexample (`.refuted`),
    and leaves `.vacuous` or `.notFinite` obligations residual
    (never laundering vacuous contradictory preconditions into `[P]`). -/
def fixedFiniteDischargeTool {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs) :
    Tool (FixedEnvObl.holds (sig := sig) (pol := pol) (ρ := ρ)) :=
  mkExactStepTool
    (fun f => finiteStepCore baseEnum? cap f.obl.check (evalFixedObl f))
    (fun f h => (FixedEnvObl.holds_iff_eval f).mpr
      (finiteStepCore_true hBase
        (fun hl => (FixedEnvObl.holds_iff_eval f).mp
          (fun _ δ _ => f.obl.check.denote_of_isLitTrue hl δ)) h))
    (fun f h hHolds => finiteStepCore_false h ((FixedEnvObl.holds_iff_eval f).mp hHolds))

theorem fixedFiniteDischargeTool_isExact {sig : PrimSig} {pol : BoundaryPolicy} (ρ : String → Type)
    (baseEnum? : (b : sig.Base) → Option (List (sig.Sem b))) (cap : Nat)
    (hBase : ∀ b xs, baseEnum? b = some xs → ∀ v : sig.Sem b, v ∈ xs) :
    (fixedFiniteDischargeTool (sig := sig) (pol := pol) ρ baseEnum? cap hBase).IsExact :=
  mkExactStepTool_isExact _ _ _

/-! ## 4. Assume–Guarantee Cut over `SpecGraph.ModularExtractor` -/

/-- Extracted module specification carrying both export type and semantic contract predicate
    (or `.illTyped` on import-type mismatch). -/
inductive ModSpec (sig : PrimSig) (ρ : String → Type) where
  | illTyped
  | ok (expTy : RTy sig) (pred : SemTy ρ expTy → Prop)

def ModSpec.ty? {sig : PrimSig} {ρ : String → Type} : ModSpec sig ρ → Option (RTy sig)
  | .illTyped => none
  | .ok τ _   => some τ

/-- Slot-wise satisfaction of dependency specifications `depSpecs` by a linked `SemEnv`. -/
def DepSpecsHold {sig : PrimSig} {ρ : String → Type} :
    ∀ (impTys : List (RTy sig)), List (ModSpec sig ρ) → SemEnv ρ impTys → Prop
  | [],       [],               ()       => True
  | τ :: tys, .ok τ' P :: rest, (v, env) =>
      (∃ h : τ = τ', P (h ▸ v)) ∧ DepSpecsHold tys rest env
  | _,        _,                _        => False

/-- A module packaged with its Assume–Guarantee manifest (`impAssumes` / `expGuarantees`),
    local path-conditioned obligations `localObls`, and modular local soundness proof `hLocal`. -/
structure ContractMod (sig : PrimSig) (pol : BoundaryPolicy) (ρ : String → Type) where
  base          : BoundaryMod sig pol
  impAssumes    : SemEnv ρ base.impTys → Prop
  expGuarantees : SemTy ρ base.expTy → Prop
  localObls     : List (ContractObl sig pol)
  hLocal        : ∀ (depEnv : SemEnv ρ base.impTys),
    impAssumes depEnv →
    AllHold (ContractObl.holds (sig := sig) (pol := pol) ρ) localObls →
    expGuarantees (denote (ρ := ρ) base.body depEnv)

def ContractMod.trivial {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (base : BoundaryMod sig pol) : ContractMod sig pol ρ where
  base          := base
  impAssumes    := fun _ => True
  expGuarantees := fun _ => True
  localObls     := []
  hLocal        := fun _ _ _ => True.intro

/-- Assume–Guarantee Cut spec extractor: uses the 2nd argument `depSpecs` both to verify
    import type compatibility and to guard `m.expGuarantees` by manifest entailment
    (`DepSpecsHold → m.impAssumes`). -/
def extractContractSpec {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type}
    (m : ContractMod sig pol ρ) (depSpecs : List (ModSpec sig ρ)) : ModSpec sig ρ :=
  if depSpecs.map ModSpec.ty? = m.base.impTys.map some then
    .ok m.base.expTy (fun v =>
      (∀ depEnv, DepSpecsHold m.base.impTys depSpecs depEnv → m.impAssumes depEnv) →
      m.expGuarantees v)
  else
    .illTyped

private theorem buildSemEnv_of_depSpecs {sig : PrimSig} {pol : BoundaryPolicy}
    {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ))
    (depSpecs : Fin n → ModSpec sig ρ) :
    ∀ (deps : List (Fin n)) (impTys : List (RTy sig)),
      (deps.map depSpecs).map ModSpec.ty? = impTys.map some →
      (∀ j ∈ deps, ∀ τ P, depSpecs j = .ok τ P →
        ∃ (v : SemTy ρ τ),
          evalDAG (ρ := ρ) (g.mapImpl ContractMod.base) j = some ⟨τ, v⟩ ∧ P v) →
      ∃ (env : SemEnv ρ impTys),
        buildSemEnv impTys (deps.map (evalDAG (ρ := ρ) (g.mapImpl ContractMod.base))) = some env ∧
        DepSpecsHold impTys (deps.map depSpecs) env
  | [], [] => fun _ _ => ⟨(), rfl, True.intro⟩
  | [], _ :: _ => fun h _ => by cases h
  | _ :: _, [] => fun h _ => by cases h
  | j :: js, τ :: tys => fun hmap hDeps => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      cases hdj : depSpecs j with
      | illTyped => rw [hdj] at hmap; cases hmap.1
      | ok τ' P =>
        rw [hdj] at hmap; dsimp [ModSpec.ty?] at hmap
        have hEq : τ' = τ := Option.some.inj hmap.1; subst hEq
        rcases hDeps j (List.mem_cons_self ..) τ' P hdj with ⟨v, hev, hPv⟩
        rcases buildSemEnv_of_depSpecs g depSpecs js tys hmap.2
                 (fun k hk => hDeps k (List.mem_cons_of_mem j hk))
          with ⟨envRest, hRest, hHoldRest⟩
        refine ⟨(v, envRest), ?_, ?_⟩
        · simp [buildSemEnv, hev, hRest]
        · rw [List.map_cons, hdj]; exact ⟨⟨rfl, hPv⟩, hHoldRest⟩

/-- Compositional `SpecGraph.ModularExtractor` implementing the Assume–Guarantee Cut over
    `ModuleDAG n (ContractMod sig pol ρ)`. -/
def contractExtractor {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} :
    ModularExtractor
      (ContractObl.holds (sig := sig) (pol := pol) ρ)
      (ContractMod sig pol ρ)
      (ModSpec sig ρ) where
  extractMod m depSpecs := extractContractSpec m depSpecs
  localObls m _ := m.localObls
  satisfies g i s :=
    ∀ (τ : RTy sig) (P : SemTy ρ τ → Prop), s = .ok τ P →
      ∃ (v : SemTy ρ τ),
        evalDAG (ρ := ρ) (g.mapImpl ContractMod.base) i = some ⟨τ, v⟩ ∧ P v
  modSound g i depSpecs hDeps hLoc τ P hs := by
    dsimp [extractContractSpec] at hs
    by_cases hmatch : ((g.deps i).map depSpecs).map ModSpec.ty? = (g.impl i).base.impTys.map some
    · simp only [hmatch, ↓reduceIte, ModSpec.ok.injEq] at hs
      rcases hs with ⟨hTy, hPred⟩; subst hTy
      have hPredEq :
          (fun v =>
            (∀ depEnv, DepSpecsHold (g.impl i).base.impTys ((g.deps i).map depSpecs) depEnv →
              (g.impl i).impAssumes depEnv) →
            (g.impl i).expGuarantees v) = P := eq_of_heq hPred
      subst hPredEq
      rcases buildSemEnv_of_depSpecs g depSpecs (g.deps i) (g.impl i).base.impTys hmatch hDeps
        with ⟨depEnv, hBuild, hDepHold⟩
      refine ⟨denote (ρ := ρ) (g.impl i).base.body depEnv, ?_, fun hEntail => ?_⟩
      · have hB :
            buildSemEnv ((g.mapImpl ContractMod.base).impl i).impTys
              (((g.mapImpl ContractMod.base).deps i).map
                (evalDAG (ρ := ρ) (g.mapImpl ContractMod.base))) = some depEnv := hBuild
        rw [evalDAG_eq, hB]; rfl
      · exact (g.impl i).hLocal depEnv (hEntail depEnv hDepHold) hLoc
    · simp only [hmatch, ↓reduceIte] at hs; cases hs

theorem specOf_contractExtractor_ty_eq_dagSig
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (i : Fin n) :
    (specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g i).ty? =
      dagSig (g.mapImpl ContractMod.base) i := by
  have hStep : ∀ (m : ContractMod sig pol ρ) (ds : List (ModSpec sig ρ)),
      (extractContractSpec m ds).ty? = extractModSig m.base (ds.map ModSpec.ty?) := by
    intro m ds; dsimp [extractContractSpec, extractModSig]; split <;> rfl
  rw [specOf_eq, dagSig_eq]
  change (extractContractSpec (g.impl i)
            ((g.deps i).map (specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g))).ty? =
         extractModSig (g.impl i).base ((g.deps i).map (dagSig (g.mapImpl ContractMod.base)))
  rw [hStep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have : j.val < i.val := g.acyclic i j hj
  exact specOf_contractExtractor_ty_eq_dagSig g j
termination_by i.val

/-- Direct satisfaction of each declared dependency's `expGuarantees` on a linked `SemEnv`. -/
def DepGuaranteesHold {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) :
    List (Fin n) → ∀ (impTys : List (RTy sig)), SemEnv ρ impTys → Prop
  | [],      [],       ()       => True
  | j :: js, τ :: tys, (v, env) =>
      (∃ h : τ = (g.impl j).base.expTy, (g.impl j).expGuarantees (h ▸ v)) ∧
      DepGuaranteesHold g js tys env
  | _,       _,        _        => False

private theorem depGuarantees_of_depSpecs
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) :
    ∀ (deps : List (Fin n)) (impTys : List (RTy sig)) (env : SemEnv ρ impTys),
      (∀ j ∈ deps, ∀ τ P,
        specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g j = .ok τ P →
        ∀ v, P v → ∃ h : τ = (g.impl j).base.expTy, (g.impl j).expGuarantees (h ▸ v)) →
      DepSpecsHold impTys (deps.map (specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g)) env →
      DepGuaranteesHold g deps impTys env
  | [],      [],       (),       _,   _ => True.intro
  | [],      _ :: _,   _,        _,   h => False.elim h
  | _ :: _,  [],       _,        _,   h => False.elim h
  | j :: js, τ :: tys, (v, env), hIH, hHold => by
      simp only [List.map_cons] at hHold
      cases hsj : specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g j with
      | illTyped => rw [hsj] at hHold; exact False.elim hHold
      | ok τ' P =>
        rw [hsj] at hHold
        rcases hHold with ⟨⟨hEq, hPv⟩, hRest⟩; subst hEq
        rcases hIH j (List.mem_cons_self ..) τ P hsj v hPv with ⟨hExp, hGuar⟩
        exact ⟨⟨hExp, hGuar⟩,
          depGuarantees_of_depSpecs g js tys env
            (fun k hk => hIH k (List.mem_cons_of_mem j hk)) hRest⟩

theorem specOf_contractExtractor_entails
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (i : Fin n)
    (hCompat : ∀ k, Reachable g i k →
      ∀ env, DepGuaranteesHold g (g.deps k) (g.impl k).base.impTys env →
        (g.impl k).impAssumes env) :
    ∀ (τ : RTy sig) (P : SemTy ρ τ → Prop),
      specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g i = .ok τ P →
      ∀ v, P v → ∃ h : τ = (g.impl i).base.expTy, (g.impl i).expGuarantees (h ▸ v) := by
  intro τ P hSpec v hPv
  rw [specOf_eq] at hSpec
  dsimp [contractExtractor, extractContractSpec] at hSpec
  split at hSpec
  · rcases ModSpec.ok.inj hSpec with ⟨hTy, hPred⟩; subst hTy
    have hPredEq :
        (fun w =>
          (∀ depEnv,
            DepSpecsHold (g.impl i).base.impTys
              ((g.deps i).map (specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g))
              depEnv →
            (g.impl i).impAssumes depEnv) →
          (g.impl i).expGuarantees w) = P := eq_of_heq hPred
    subst hPredEq
    refine ⟨rfl, hPv (fun depEnv hDepSpecs => ?_)⟩
    apply hCompat i (Reachable.refl i) depEnv
    apply depGuarantees_of_depSpecs g (g.deps i) (g.impl i).base.impTys depEnv _ hDepSpecs
    intro j hj
    have : j.val < i.val := g.acyclic i j hj
    exact specOf_contractExtractor_entails g j (fun k hk => hCompat k (Reachable.step hj hk))
  · cases hSpec
termination_by i.val

/-- Compositional Assume–Guarantee `Cert` over a `ModuleDAG` of `ContractMod`s. -/
theorem dag_contract_cert
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (root : Fin n)
    (hSig : dagSig (g.mapImpl ContractMod.base) root = some (g.impl root).base.expTy)
    (hCompat : ∀ k, Reachable g root k →
      ∀ env, DepGuaranteesHold g (g.deps k) (g.impl k).base.impTys env →
        (g.impl k).impAssumes env) :
    Cert (ContractObl.holds (sig := sig) (pol := pol) ρ)
         (transitiveObls (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root)
         (∃ (v : SemTy ρ (g.impl root).base.expTy),
           evalDAG (ρ := ρ) (g.mapImpl ContractMod.base) root =
             some ⟨(g.impl root).base.expTy, v⟩ ∧
           (g.impl root).expGuarantees v) := by
  refine ⟨fun hAll => ?_⟩
  have hSat := (graph_cert (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root).sound hAll
  have hTy := specOf_contractExtractor_ty_eq_dagSig g root
  rw [hSig] at hTy
  cases hSpec : specOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root with
  | illTyped => rw [hSpec] at hTy; cases hTy
  | ok τ P =>
    rcases hSat τ P hSpec with ⟨v, hev, hPv⟩
    rcases specOf_contractExtractor_entails g root hCompat τ P hSpec v hPv with ⟨hEq, hGuar⟩
    subst hEq
    exact ⟨v, hev, hGuar⟩

/-- Applying any sound `Residual.Tool` to `dag_contract_cert` reduces residual obligations
    while preserving end-to-end contract soundness. -/
theorem dag_contract_of_tool
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (T : Tool (ContractObl.holds (sig := sig) (pol := pol) ρ))
    (g : ModuleDAG n (ContractMod sig pol ρ)) (root : Fin n) {res : List (ContractObl sig pol)}
    (hSig : dagSig (g.mapImpl ContractMod.base) root = some (g.impl root).base.expTy)
    (hCompat : ∀ k, Reachable g root k →
      ∀ env, DepGuaranteesHold g (g.deps k) (g.impl k).base.impTys env →
        (g.impl k).impAssumes env)
    (hRun : (runAll T.run
      (transitiveObls (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root)).residual? =
      some res) :
    Cert (ContractObl.holds (sig := sig) (pol := pol) ρ) res
         (∃ (v : SemTy ρ (g.impl root).base.expTy),
           evalDAG (ρ := ρ) (g.mapImpl ContractMod.base) root =
             some ⟨(g.impl root).base.expTy, v⟩ ∧
           (g.impl root).expGuarantees v) :=
  T.applyCert (dag_contract_cert g root hSig hCompat) hRun

/-- Blame localization: any module with `localObls = []` contributes zero local obligations. -/
theorem contract_non_obligated_zero_local
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (i : Fin n)
    (hEmpty : (g.impl i).localObls = []) :
    localOblsOf (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g i = [] :=
  hEmpty

/-- Blame ownership: every obligation in `transitiveObls` belongs to a reachable module's `localObls`. -/
theorem contract_obl_has_owner
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (root : Fin n)
    {obl : ContractObl sig pol}
    (hMem : obl ∈ transitiveObls (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root) :
    ∃ dst, Reachable g root dst ∧ obl ∈ (g.impl dst).localObls :=
  transitive_has_owner (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root hMem

/-- A concrete counterexample witness on any reachable module's local obligation refutes
    the root's transitive obligation checklist. -/
theorem dag_contract_refute_of_reachable_witness
    {sig : PrimSig} {pol : BoundaryPolicy} {ρ : String → Type} {n : Nat}
    (g : ModuleDAG n (ContractMod sig pol ρ)) (root dst : Fin n)
    (hReach : Reachable g root dst)
    {obl : ContractObl sig pol} (hLoc : obl ∈ (g.impl dst).localObls)
    (γ : SemEnv ρ obl.entryΓ) (hWit : checkWitness ρ obl γ = true) :
    ¬ AllHold (ContractObl.holds (sig := sig) (pol := pol) ρ)
        (transitiveObls (contractExtractor (sig := sig) (pol := pol) (ρ := ρ)) g root) :=
  fun hAll =>
    checkWitness_sound obl γ hWit
      (hAll obl (reachable_local_in_transitive contractExtractor g hReach hLoc))

/-! ## 5. Graded Evidence Semilattice over `Residual.Stratum` (`[P] ≤ [S] ≤ [T] ≤ [E]`) -/

/-- Trust-risk rank: `.platform` (`[P]`, 0) ≤ `.spec` (`[S]`, 1) ≤ `.testing` (`[T]`, 2) ≤ `.external` (`[E]`, 3). -/
def Stratum.rank : Stratum → Nat
  | .platform => 0
  | .spec     => 1
  | .testing  => 2
  | .external => 3

def Stratum.le (a b : Stratum) : Bool := decide (a.rank ≤ b.rank)

/-- Weakest-link join on trust strata: `[T] ⊔ [P] = [T]`, never laundering `[T]` or `[E]` into `[P]`. -/
def Stratum.join (a b : Stratum) : Stratum := if a.rank ≤ b.rank then b else a

def Stratum.joinList : List Stratum → Stratum
  | []      => .platform
  | s :: ss => s.join (joinList ss)

/-- Overall weakest-link trust stratum of an obligation checklist `Γ`. -/
def checklistStratum {α : Type} (stratum : α → Stratum) (Γ : List α) : Stratum :=
  Stratum.joinList (Γ.map stratum)

theorem Stratum.join_comm (a b : Stratum) : a.join b = b.join a := by cases a <;> cases b <;> rfl
theorem Stratum.join_assoc (a b c : Stratum) : (a.join b).join c = a.join (b.join c) := by cases a <;> cases b <;> cases c <;> rfl
theorem Stratum.join_idem (a : Stratum) : a.join a = a := by cases a <;> rfl
theorem Stratum.platform_join (a : Stratum) : Stratum.platform.join a = a := by cases a <;> rfl
theorem Stratum.join_platform (a : Stratum) : a.join .platform = a := by cases a <;> rfl
theorem Stratum.external_join (a : Stratum) : Stratum.external.join a = .external := by cases a <;> rfl
theorem Stratum.join_external (a : Stratum) : a.join .external = .external := by cases a <;> rfl
theorem Stratum.testing_join_platform : Stratum.testing.join .platform = .testing := rfl
theorem Stratum.platform_join_testing : Stratum.platform.join .testing = .testing := rfl
theorem Stratum.rank_join (a b : Stratum) : (a.join b).rank = max a.rank b.rank := by cases a <;> cases b <;> rfl
theorem Stratum.rank_le_join_left (a b : Stratum) : a.rank ≤ (a.join b).rank := by rw [Stratum.rank_join]; exact Nat.le_max_left ..
theorem Stratum.rank_le_join_right (a b : Stratum) : b.rank ≤ (a.join b).rank := by rw [Stratum.rank_join]; exact Nat.le_max_right ..
theorem Stratum.join_eq_platform_iff (a b : Stratum) : a.join b = .platform ↔ a = .platform ∧ b = .platform := by cases a <;> cases b <;> simp [Stratum.join, Stratum.rank]
theorem Stratum.no_launder_testing_left (a : Stratum) : Stratum.testing.join a ≠ .platform := by cases a <;> decide
theorem Stratum.no_launder_testing_right (a : Stratum) : a.join .testing ≠ .platform := by cases a <;> decide

theorem Stratum.joinList_append (xs ys : List Stratum) :
    Stratum.joinList (xs ++ ys) = (Stratum.joinList xs).join (Stratum.joinList ys) := by
  induction xs with
  | nil => simp [Stratum.joinList, Stratum.platform_join]
  | cons x rest ih => simp [Stratum.joinList, ih, Stratum.join_assoc]

theorem checklistStratum_append {α : Type} (stratum : α → Stratum) (Γ₁ Γ₂ : List α) :
    checklistStratum stratum (Γ₁ ++ Γ₂) =
      (checklistStratum stratum Γ₁).join (checklistStratum stratum Γ₂) := by
  simp [checklistStratum, List.map_append, Stratum.joinList_append]

theorem checklistStratum_mem_le {α : Type} (stratum : α → Stratum) {Γ : List α} {a : α}
    (ha : a ∈ Γ) : (stratum a).rank ≤ (checklistStratum stratum Γ).rank := by
  induction Γ with
  | nil => cases ha
  | cons _ _ ih =>
    simp only [checklistStratum, List.map_cons, Stratum.joinList]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Stratum.rank_le_join_left ..
    · exact Nat.le_trans (ih htl) (Stratum.rank_le_join_right ..)

theorem checklistStratum_le_iff {α : Type} (stratum : α → Stratum) (Γ : List α) (g : Stratum) :
    (checklistStratum stratum Γ).rank ≤ g.rank ↔ ∀ a ∈ Γ, (stratum a).rank ≤ g.rank := by
  induction Γ with
  | nil => simp [checklistStratum, Stratum.joinList, Stratum.rank]
  | cons _ _ ih =>
    simp only [checklistStratum, List.map_cons, Stratum.joinList, Stratum.rank_join,
               Nat.max_le, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨hx, hxs⟩ => ⟨hx, ih.mp hxs⟩, fun ⟨hx, hxs⟩ => ⟨hx, ih.mpr hxs⟩⟩

theorem checklistStratum_no_launder_testing {α : Type} (stratum : α → Stratum)
    {Γ : List α} {a : α} (ha : a ∈ Γ) (hT : stratum a = .testing) :
    checklistStratum stratum Γ ≠ .platform := by
  intro hEq; have hle := checklistStratum_mem_le stratum ha; rw [hT, hEq] at hle; cases hle

theorem checklistStratum_no_launder_external {α : Type} (stratum : α → Stratum)
    {Γ : List α} {a : α} (ha : a ∈ Γ) (hE : stratum a = .external) :
    checklistStratum stratum Γ = .external := by
  have hle := checklistStratum_mem_le stratum ha; rw [hE] at hle
  cases h : checklistStratum stratum Γ with
  | external => rfl
  | platform | spec | testing => rw [h] at hle; simp [Stratum.rank] at hle

theorem checklistStratum_dedup {α : Type} [DecidableEq α] (stratum : α → Stratum) (Γ : List α) :
    checklistStratum stratum (dedup Γ) = checklistStratum stratum Γ := by
  have h₁ : (checklistStratum stratum (dedup Γ)).rank ≤ (checklistStratum stratum Γ).rank :=
    (checklistStratum_le_iff stratum (dedup Γ) _).mpr
      (fun a ha => checklistStratum_mem_le stratum ((mem_dedup Γ a).mp ha))
  have h₂ : (checklistStratum stratum Γ).rank ≤ (checklistStratum stratum (dedup Γ)).rank :=
    (checklistStratum_le_iff stratum Γ _).mpr
      (fun a ha => checklistStratum_mem_le stratum ((mem_dedup Γ a).mpr ha))
  cases c₁ : checklistStratum stratum (dedup Γ) <;>
    cases c₂ : checklistStratum stratum Γ <;>
    simp [c₁, c₂, Stratum.rank] at h₁ h₂ ⊢

theorem checklistStratum_le_spec_implies_pure {α : Type} (stratum : α → Stratum) {Γ : List α}
    (hLe : (checklistStratum stratum Γ).rank ≤ Stratum.spec.rank) :
    only stratum .testing Γ = [] ∧ only stratum .external Γ = [] := by
  have hNo : ∀ s : Stratum, Stratum.spec.rank < s.rank → only stratum s Γ = [] := by
    intro s hs
    cases ho : only stratum s Γ with
    | nil => rfl
    | cons a _ =>
      exfalso
      have hmem : a ∈ only stratum s Γ := by rw [ho]; exact List.mem_cons_self ..
      simp only [only, List.mem_filter, decide_eq_true_eq] at hmem
      have hrank := checklistStratum_mem_le stratum hmem.1
      rw [hmem.2] at hrank; omega
  exact ⟨hNo .testing (by decide), hNo .external (by decide)⟩

theorem graded_pure_spec_soundness {α : Type} {holds : α → Prop} {Γ : List α} {P : Prop}
    (stratum : α → Stratum) (c : Cert holds Γ P)
    (hLe : (checklistStratum stratum Γ).rank ≤ Stratum.spec.rank)
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ)) : P :=
  let ⟨hNoT, hNoE⟩ := checklistStratum_le_spec_implies_pure stratum hLe
  pure_spec_soundness stratum c hNoT hNoE hP hS

/-- Certificate carrying an explicit upper-bound trust grade `grade : Stratum` covering `Γ`. -/
structure GradedCert {α : Type} (holds : α → Prop) (stratum : α → Stratum)
    (Γ : List α) (grade : Stratum) (P : Prop) : Prop where
  cert         : Cert holds Γ P
  grade_covers : ∀ a ∈ Γ, (stratum a).rank ≤ grade.rank

namespace GradedCert

theorem proven {α : Type} {holds : α → Prop} {stratum : α → Stratum} {P : Prop} (h : P) :
    GradedCert holds stratum [] .platform P :=
  ⟨Cert.proven h, fun _ ha => by cases ha⟩

theorem ofCert {α : Type} {holds : α → Prop} (stratum : α → Stratum) {Γ : List α} {P : Prop}
    (c : Cert holds Γ P) : GradedCert holds stratum Γ (checklistStratum stratum Γ) P :=
  ⟨c, fun _ ha => checklistStratum_mem_le stratum ha⟩

theorem app {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ₁ Γ₂ : List α} {g₁ g₂ : Stratum} {P Q : Prop}
    (f : GradedCert holds stratum Γ₁ g₁ (P → Q))
    (x : GradedCert holds stratum Γ₂ g₂ P) :
    GradedCert holds stratum (Γ₁ ++ Γ₂) (g₁.join g₂) Q :=
  ⟨f.cert.app x.cert, fun a ha =>
    (List.mem_append.mp ha).elim
      (fun h1 => Nat.le_trans (f.grade_covers a h1) (Stratum.rank_le_join_left g₁ g₂))
      (fun h2 => Nat.le_trans (x.grade_covers a h2) (Stratum.rank_le_join_right g₁ g₂))⟩

theorem and {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ₁ Γ₂ : List α} {g₁ g₂ : Stratum} {P Q : Prop}
    (p : GradedCert holds stratum Γ₁ g₁ P)
    (q : GradedCert holds stratum Γ₂ g₂ Q) :
    GradedCert holds stratum (Γ₁ ++ Γ₂) (g₁.join g₂) (P ∧ Q) :=
  ⟨p.cert.and q.cert, fun a ha =>
    (List.mem_append.mp ha).elim
      (fun h1 => Nat.le_trans (p.grade_covers a h1) (Stratum.rank_le_join_left g₁ g₂))
      (fun h2 => Nat.le_trans (q.grade_covers a h2) (Stratum.rank_le_join_right g₁ g₂))⟩

theorem weakenGrade {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g₁ g₂ : Stratum} {P : Prop}
    (hle : g₁.rank ≤ g₂.rank) (c : GradedCert holds stratum Γ g₁ P) :
    GradedCert holds stratum Γ g₂ P :=
  ⟨c.cert, fun a ha => Nat.le_trans (c.grade_covers a ha) hle⟩

theorem dedup {α : Type} [DecidableEq α] {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g : Stratum} {P : Prop}
    (c : GradedCert holds stratum Γ g P) :
    GradedCert holds stratum (Residual.dedup Γ) g P :=
  ⟨c.cert.dedup, fun a ha => c.grade_covers a ((mem_dedup Γ a).mp ha)⟩

/-- Non-laundering for `GradedCert`: a certificate with any `[T]` obligation in `Γ` can never
    carry grade `.platform` (`[P]`). -/
theorem no_launder_testing {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {g : Stratum} {P : Prop}
    (c : GradedCert holds stratum Γ g P)
    {a : α} (ha : a ∈ Γ) (hT : stratum a = .testing) : g ≠ .platform := by
  intro hg; have hle := c.grade_covers a ha; rw [hT, hg] at hle; cases hle

theorem sound_platform {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {P : Prop}
    (c : GradedCert holds stratum Γ .platform P)
    (hP : AllHold holds (only stratum .platform Γ)) : P := by
  apply c.cert.sound; intro a ha
  have hle := c.grade_covers a ha
  have hs : stratum a = .platform := by
    cases h : stratum a with
    | platform => rfl
    | spec | testing | external => rw [h] at hle; simp [Stratum.rank] at hle
  exact hP a (by simp [only, List.mem_filter, ha, hs])

theorem sound_pure_spec {α : Type} {holds : α → Prop} {stratum : α → Stratum}
    {Γ : List α} {P : Prop}
    (c : GradedCert holds stratum Γ .spec P)
    (hP : AllHold holds (only stratum .platform Γ))
    (hS : AllHold holds (only stratum .spec Γ)) : P :=
  graded_pure_spec_soundness stratum c.cert
    ((checklistStratum_le_iff stratum Γ .spec).mpr c.grade_covers) hP hS

end GradedCert

end Residual
