/-!
  Residual/Kernel/Affine.lean
  ==============================
  Graded `Copy` (mass 0) vs. `Once` (mass 1) operational semantics and
  Conservation of Token Mass (`valToks id v + tr.count id ≤ tokenMass id env e`).

  Layer: `Kernel` (zero internal imports).
  Scope: Models static token IDs and reusable closures in a minimal immutable core;
  generative runtime allocation (`mint`) is intentionally kept out of this core model.
-/

namespace Residual.Affine

abbrev TokId := Nat

/-! ## 1. Types (`Copy` vs. `Once`) & Expression Semantics -/

inductive ATy where
  | int
  | once
  | pair (τ₁ τ₂ : ATy)
  | arr  (τ₁ τ₂ : ATy)
  deriving DecidableEq, Repr

def ATy.isCopy : ATy → Bool
  | .int        => true
  | .once       => false
  | .pair τ₁ τ₂ => τ₁.isCopy && τ₂.isCopy
  | .arr _ _    => true

inductive AExpr where
  | lit     (n : Int)
  | add     (e₁ e₂ : AExpr)
  | var     (idx : Nat)
  | tok     (id : TokId)
  | consume (e : AExpr)
  | pair    (e₁ e₂ : AExpr)
  | ite     (c t f : AExpr)
  | letIn   (e₁ e₂ : AExpr)
  | lam     (body : AExpr)
  | app     (f a : AExpr)
  deriving DecidableEq

inductive AVal where
  | vInt  (n : Int)
  | vTok  (id : TokId)
  | vPair (v₁ v₂ : AVal)
  | vClos (body : AExpr) (env : List AVal)

def evalT : Nat → List AVal → AExpr → Option (AVal × List TokId)
  | 0, _, _ => none
  | fuel + 1, env, e =>
    match e with
    | .lit n => some (.vInt n, [])
    | .add e₁ e₂ =>
      match evalT fuel env e₁, evalT fuel env e₂ with
      | some (.vInt n₁, tr₁), some (.vInt n₂, tr₂) => some (.vInt (n₁ + n₂), tr₁ ++ tr₂)
      | _, _ => none
    | .var i => (env[i]?).map (fun v => (v, []))
    | .tok id => some (.vTok id, [])
    | .consume e' =>
      match evalT fuel env e' with
      | some (.vTok id, tr) => some (.vInt 1, tr ++ [id])
      | _ => none
    | .pair e₁ e₂ =>
      match evalT fuel env e₁, evalT fuel env e₂ with
      | some (v₁, tr₁), some (v₂, tr₂) => some (.vPair v₁ v₂, tr₁ ++ tr₂)
      | _, _ => none
    | .ite c t f =>
      match evalT fuel env c with
      | some (.vInt n, trc) =>
        match evalT fuel env (if n == 0 then f else t) with
        | some (v, trb) => some (v, trc ++ trb)
        | none => none
      | _ => none
    | .letIn e₁ e₂ =>
      match evalT fuel env e₁ with
      | some (v₁, tr₁) =>
        match evalT fuel (v₁ :: env) e₂ with
        | some (v₂, tr₂) => some (v₂, tr₁ ++ tr₂)
        | none => none
      | none => none
    | .lam body => some (.vClos body env, [])
    | .app f a =>
      match evalT fuel env f, evalT fuel env a with
      | some (.vClos body cenv, trf), some (va, tra) =>
        match evalT fuel (va :: cenv) body with
        | some (vr, trr) => some (vr, trf ++ tra ++ trr)
        | none => none
      | _, _ => none

/-! ## 2. Static Usage Bounds & Graded Typing (`HasAType`) -/

def maxUses (i : Nat) : AExpr → Nat
  | .lit _ | .tok _ => 0
  | .var j => if i == j then 1 else 0
  | .consume e => maxUses i e
  | .add e₁ e₂ | .pair e₁ e₂ | .app e₁ e₂ => maxUses i e₁ + maxUses i e₂
  | .ite c t f => maxUses i c + max (maxUses i t) (maxUses i f)
  | .letIn e₁ e₂ => maxUses i e₁ + maxUses (i + 1) e₂
  | .lam body => maxUses (i + 1) body

def litToks (id : TokId) : AExpr → Nat
  | .tok id' => if id == id' then 1 else 0
  | .lit _ | .var _ => 0
  | .consume e | .lam e => litToks id e
  | .add e₁ e₂ | .pair e₁ e₂ | .letIn e₁ e₂ | .app e₁ e₂ => litToks id e₁ + litToks id e₂
  | .ite c t f => litToks id c + max (litToks id t) (litToks id f)

inductive HasAType : List ATy → AExpr → ATy → Prop where
  | lit {Γ} (n : Int) : HasAType Γ (.lit n) .int
  | add {Γ e₁ e₂} : HasAType Γ e₁ .int → HasAType Γ e₂ .int → HasAType Γ (.add e₁ e₂) .int
  | var {Γ i τ} (h : Γ[i]? = some τ) : HasAType Γ (.var i) τ
  | tok {Γ} (id : TokId) : HasAType Γ (.tok id) .once
  | consume {Γ e} : HasAType Γ e .once → HasAType Γ (.consume e) .int
  | pair {Γ e₁ e₂ τ₁ τ₂} : HasAType Γ e₁ τ₁ → HasAType Γ e₂ τ₂ → HasAType Γ (.pair e₁ e₂) (.pair τ₁ τ₂)
  | ite {Γ c t f τ} : HasAType Γ c .int → HasAType Γ t τ → HasAType Γ f τ → HasAType Γ (.ite c t f) τ
  | letIn {Γ e₁ e₂ τ₁ τ₂} :
      HasAType Γ e₁ τ₁ → HasAType (τ₁ :: Γ) e₂ τ₂ →
      (τ₁.isCopy = false → maxUses 0 e₂ ≤ 1) →
      HasAType Γ (.letIn e₁ e₂) τ₂
  | lam {Γ body τ₁ τ₂} :
      HasAType (τ₁ :: Γ) body τ₂ →
      (τ₁.isCopy = false → maxUses 0 body ≤ 1) →
      (∀ i τ, Γ[i]? = some τ → τ.isCopy = false → maxUses (i + 1) body = 0) →
      (∀ id, litToks id body = 0) →
      HasAType Γ (.lam body) (.arr τ₁ τ₂)
  | app {Γ f a τ₁ τ₂} : HasAType Γ f (.arr τ₁ τ₂) → HasAType Γ a τ₁ → HasAType Γ (.app f a) τ₂

inductive ValHasType : AVal → ATy → Prop where
  | vInt (n : Int) : ValHasType (.vInt n) .int
  | vTok (id : TokId) : ValHasType (.vTok id) .once
  | vPair {v₁ v₂ : AVal} {τ₁ τ₂ : ATy}
      (h₁ : ValHasType v₁ τ₁) (h₂ : ValHasType v₂ τ₂) :
      ValHasType (.vPair v₁ v₂) (.pair τ₁ τ₂)
  | vClos {body : AExpr} {cenv : List AVal} {cΓ : List ATy} {τ₁ τ₂ : ATy}
      (hBody : HasAType (τ₁ :: cΓ) body τ₂)
      (hUse0 : τ₁.isCopy = false → maxUses 0 body ≤ 1)
      (hCap  : ∀ i τ, cΓ[i]? = some τ → τ.isCopy = false → maxUses (i + 1) body = 0)
      (hLit  : ∀ id, litToks id body = 0)
      (hLen  : cenv.length = cΓ.length)
      (hCenv : ∀ (i : Nat) (v : AVal) (τ : ATy),
                 cenv[i]? = some v → cΓ[i]? = some τ → ValHasType v τ) :
      ValHasType (.vClos body cenv) (.arr τ₁ τ₂)

def EnvHasType (env : List AVal) (Γ : List ATy) : Prop :=
  env.length = Γ.length ∧
  ∀ (i : Nat) (v : AVal) (τ : ATy), env[i]? = some v → Γ[i]? = some τ → ValHasType v τ

theorem envHasType_cons {v : AVal} {τ : ATy} {env : List AVal} {Γ : List ATy}
    (hv : ValHasType v τ) (hEnv : EnvHasType env Γ) :
    EnvHasType (v :: env) (τ :: Γ) := by
  refine ⟨by simp [hEnv.1], fun i w σ hw hσ => ?_⟩
  cases i with
  | zero => simp at hw hσ; subst hw; subst hσ; exact hv
  | succ i' => simp only [List.getElem?_cons_succ] at hw hσ; exact hEnv.2 i' w σ hw hσ

/-! ## 3. Token-Mass Potential & Conservation Theorem -/

def valToks (id : TokId) : AVal → Nat
  | .vInt _ | .vClos _ _ => 0
  | .vTok id' => if id == id' then 1 else 0
  | .vPair v₁ v₂ => valToks id v₁ + valToks id v₂

/-- Well-typed `Copy` values carry zero token mass, so `maxUses k e * valToks id v = 0`. -/
theorem copy_has_zero_mass {v : AVal} {τ : ATy}
    (hv : ValHasType v τ) (hc : τ.isCopy = true) (id : TokId) :
    valToks id v = 0 := by
  induction hv with
  | vInt _ | vClos _ _ _ _ _ _ _ => rfl
  | vTok _ => cases hc
  | vPair _ _ ih₁ ih₂ =>
    simp only [ATy.isCopy, Bool.and_eq_true] at hc
    simp [valToks, ih₁ hc.1, ih₂ hc.2]

def envMass (id : TokId) (e : AExpr) : Nat → List AVal → Nat
  | _, [] => 0
  | k, v :: rest => maxUses k e * valToks id v + envMass id e (k + 1) rest

def tokenMass (id : TokId) (env : List AVal) (e : AExpr) : Nat :=
  litToks id e + envMass id e 0 env

private theorem envMass_var_ge (id : TokId) (j : Nat) :
    ∀ k (env : List AVal) (v : AVal),
      env[j]? = some v → valToks id v ≤ envMass id (.var (k + j)) k env := by
  intro k env
  induction env generalizing j k with
  | nil => intro _ h; cases h
  | cons _ rest ih =>
    intro v h
    cases j with
    | zero => simp at h; subst h; simp [envMass, maxUses]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at h
      have hsub := ih j' (k + 1) v h
      have heq : k + (j' + 1) = (k + 1) + j' := by omega
      rw [heq]; dsimp [envMass]; omega

private theorem envMass_add (id : TokId) (e₁ e₂ e : AExpr)
    (h : ∀ k, maxUses k e = maxUses k e₁ + maxUses k e₂) :
    ∀ k env, envMass id e k env = envMass id e₁ k env + envMass id e₂ k env := by
  intro k env
  induction env generalizing k with
  | nil => simp [envMass]
  | cons _ _ ih => simp only [envMass, h k, Nat.add_mul, ih (k + 1)]; omega

private theorem envMass_le_of_uses_le (id : TokId) (e₁ e₂ : AExpr)
    (h : ∀ k, maxUses k e₁ ≤ maxUses k e₂) :
    ∀ k env, envMass id e₁ k env ≤ envMass id e₂ k env := by
  intro k env
  induction env generalizing k with
  | nil => simp [envMass]
  | cons v _ ih =>
    simp only [envMass]
    have h1 := Nat.mul_le_mul_right (valToks id v) (h k)
    have h2 := ih (k + 1)
    omega

private theorem envMass_shift (id : TokId) (e₂ : AExpr) :
    ∀ k env, envMass id e₂ (k + 1) env = envMass id (.lam e₂) k env := by
  intro k env
  induction env generalizing k with
  | nil => simp [envMass]
  | cons _ _ ih => simp only [envMass, maxUses, ih (k + 1)]

private theorem envMass_zero_of_copy_or_unused (id : TokId) (e : AExpr) :
    ∀ (k : Nat) (env : List AVal) (Γ : List ATy),
      EnvHasType env Γ →
      (∀ i τ, Γ[i]? = some τ → τ.isCopy = false → maxUses (k + i) e = 0) →
      envMass id e k env = 0 := by
  intro k env
  induction env generalizing k with
  | nil => intro _ _ _; rfl
  | cons v rest ih =>
    intro Γ hEnv hCap
    cases Γ with
    | nil => simp [EnvHasType] at hEnv
    | cons τ Γ' =>
      have hv : ValHasType v τ := hEnv.2 0 v τ rfl rfl
      have hRest : EnvHasType rest Γ' :=
        ⟨by have := hEnv.1; simp at this; exact this,
         fun i w σ hw hσ => hEnv.2 (i + 1) w σ hw hσ⟩
      have hHead : maxUses k e * valToks id v = 0 := by
        cases hc : τ.isCopy with
        | true => simp [copy_has_zero_mass hv hc id]
        | false => have h0 := hCap 0 τ rfl hc; simp at h0; simp [h0]
      have hTail : envMass id e (k + 1) rest = 0 :=
        ih (k + 1) Γ' hRest (fun i σ hσ hnc => by
          have := hCap (i + 1) σ hσ hnc
          have heq : (k + 1) + i = k + (i + 1) := by omega
          rw [heq]; exact this)
      simp [envMass, hHead, hTail]

private theorem ite_branch_mass (id : TokId) (env : List AVal) (c t f b : AExpr)
    (hb_uses : ∀ k, maxUses k b ≤ max (maxUses k t) (maxUses k f))
    (hb_lit  : litToks id b ≤ max (litToks id t) (litToks id f)) :
    tokenMass id env c + tokenMass id env b ≤ tokenMass id env (.ite c t f) := by
  have hadd := envMass_add id c b (.pair c b) (fun _ => rfl) 0 env
  have hle := envMass_le_of_uses_le id (.pair c b) (.ite c t f)
    (fun k => by have := hb_uses k; simp [maxUses]; omega) 0 env
  simp only [tokenMass, litToks]
  omega

/-- Conservation of Token Mass and type preservation across big-step evaluation. -/
theorem affine_token_conservation (id : TokId) :
    ∀ fuel env Γ e τ v tr,
      EnvHasType env Γ → HasAType Γ e τ → evalT fuel env e = some (v, tr) →
      ValHasType v τ ∧ valToks id v + tr.count id ≤ tokenMass id env e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro env Γ e τ v tr hEnv hTy hEval
    cases hTy with
    | lit n => cases hEval; exact ⟨.vInt n, by simp [valToks, tokenMass]⟩
    | tok id' => cases hEval; exact ⟨.vTok id', by simp [valToks, tokenMass, litToks]⟩
    | @var _ i _ hgetΓ =>
      dsimp [evalT] at hEval
      cases hget : env[i]? with
      | none => simp [hget] at hEval
      | some w =>
        simp [hget] at hEval; rcases hEval with ⟨rfl, rfl⟩
        refine ⟨hEnv.2 i w τ hget hgetΓ, ?_⟩
        have hge := envMass_var_ge id i 0 env w hget
        simp only [Nat.zero_add] at hge
        simp only [List.count_nil, Nat.add_zero, tokenMass, litToks]; omega
    | @add _ e₁ e₂ h1Ty h2Ty =>
      dsimp [evalT] at hEval
      cases h1 : evalT fuel env e₁ with
      | none => simp [h1] at hEval
      | some p₁ =>
        rcases p₁ with ⟨v₁, tr₁⟩
        cases h2 : evalT fuel env e₂ with
        | none => simp [h1, h2] at hEval
        | some p₂ =>
          rcases p₂ with ⟨v₂, tr₂⟩
          cases v₁ with
          | vInt n₁ =>
            cases v₂ with
            | vInt n₂ =>
              simp [h1, h2] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have ⟨_, hm₁⟩ := ih env Γ e₁ .int (.vInt n₁) tr₁ hEnv h1Ty h1
              have ⟨_, hm₂⟩ := ih env Γ e₂ .int (.vInt n₂) tr₂ hEnv h2Ty h2
              refine ⟨.vInt (n₁ + n₂), ?_⟩
              rw [List.count_append]
              have hadd := envMass_add id e₁ e₂ (.add e₁ e₂) (fun _ => rfl) 0 env
              simp only [valToks, tokenMass, litToks, hadd] at hm₁ hm₂ ⊢; omega
            | _ => simp [h1, h2] at hEval
          | _ => simp [h1, h2] at hEval
    | @consume _ e' hSub =>
      dsimp [evalT] at hEval
      cases h1 : evalT fuel env e' with
      | none => simp [h1] at hEval
      | some p =>
        rcases p with ⟨w, tr'⟩
        cases w with
        | vTok id' =>
          simp [h1] at hEval; rcases hEval with ⟨rfl, rfl⟩
          have ⟨_, hcons⟩ := ih env Γ e' .once (.vTok id') tr' hEnv hSub h1
          refine ⟨.vInt 1, ?_⟩
          rw [List.count_append]
          simp only [valToks, List.count_singleton] at hcons ⊢
          have hMass : tokenMass id env (.consume e') = tokenMass id env e' := by
            simp only [tokenMass, litToks]
            have ha := envMass_le_of_uses_le id (.consume e') e' (fun _ => Nat.le_refl _) 0 env
            have hb := envMass_le_of_uses_le id e' (.consume e') (fun _ => Nat.le_refl _) 0 env
            omega
          rw [hMass]
          by_cases hEq : id' = id
          · subst hEq; simp at hcons ⊢; omega
          · simp [beq_false_of_ne (Ne.symm hEq), beq_false_of_ne hEq] at hcons ⊢; omega
        | _ => simp [h1] at hEval
    | @pair _ e₁ e₂ τ₁ τ₂ h1Ty h2Ty =>
      dsimp [evalT] at hEval
      cases h1 : evalT fuel env e₁ with
      | none => simp [h1] at hEval
      | some p₁ =>
        rcases p₁ with ⟨v₁, tr₁⟩
        cases h2 : evalT fuel env e₂ with
        | none => simp [h1, h2] at hEval
        | some p₂ =>
          rcases p₂ with ⟨v₂, tr₂⟩
          simp [h1, h2] at hEval; rcases hEval with ⟨rfl, rfl⟩
          have ⟨hok₁, hm₁⟩ := ih env Γ e₁ τ₁ v₁ tr₁ hEnv h1Ty h1
          have ⟨hok₂, hm₂⟩ := ih env Γ e₂ τ₂ v₂ tr₂ hEnv h2Ty h2
          refine ⟨.vPair hok₁ hok₂, ?_⟩
          rw [List.count_append]
          have hadd := envMass_add id e₁ e₂ (.pair e₁ e₂) (fun _ => rfl) 0 env
          simp only [valToks, tokenMass, litToks, hadd] at hm₁ hm₂ ⊢; omega
    | @ite _ c t f _ hcTy htTy hfTy =>
      dsimp [evalT] at hEval
      cases hc : evalT fuel env c with
      | none => simp [hc] at hEval
      | some pc =>
        rcases pc with ⟨vc, trc⟩
        cases vc with
        | vInt n =>
          simp [hc] at hEval
          cases hb : evalT fuel env (if n = 0 then f else t) with
          | none => rw [hb] at hEval; cases hEval
          | some pb =>
            rcases pb with ⟨vb, trb⟩
            rw [hb] at hEval; dsimp only at hEval; cases hEval
            have ⟨_, hmc⟩ := ih env Γ c .int (.vInt n) trc hEnv hcTy hc
            by_cases hn : n = 0
            · subst hn; simp only [↓reduceIte] at hb
              have ⟨hokb, hmb⟩ := ih env Γ f τ v trb hEnv hfTy hb
              have hbr := ite_branch_mass id env c t f f (fun _ => Nat.le_max_right ..) (Nat.le_max_right ..)
              refine ⟨hokb, by rw [List.count_append]; simp only [valToks] at hmc; omega⟩
            · simp only [hn, ↓reduceIte] at hb
              have ⟨hokb, hmb⟩ := ih env Γ t τ v trb hEnv htTy hb
              have hbr := ite_branch_mass id env c t f t (fun _ => Nat.le_max_left ..) (Nat.le_max_left ..)
              refine ⟨hokb, by rw [List.count_append]; simp only [valToks] at hmc; omega⟩
        | _ => simp [hc] at hEval
    | @letIn _ e₁ e₂ τ₁ _ h1Ty h2Ty hUse0 =>
      dsimp [evalT] at hEval
      cases h1 : evalT fuel env e₁ with
      | none => simp [h1] at hEval
      | some p₁ =>
        rcases p₁ with ⟨v₁, tr₁⟩; simp [h1] at hEval
        cases h2 : evalT fuel (v₁ :: env) e₂ with
        | none => simp [h2] at hEval
        | some p₂ =>
          rcases p₂ with ⟨v₂, tr₂⟩; simp [h2] at hEval; rcases hEval with ⟨rfl, rfl⟩
          have ⟨hok₁, hm₁⟩ := ih env Γ e₁ τ₁ v₁ tr₁ hEnv h1Ty h1
          have ⟨hok₂, hm₂⟩ := ih (v₁ :: env) (τ₁ :: Γ) e₂ τ v₂ tr₂ (envHasType_cons hok₁ hEnv) h2Ty h2
          have huse0 : maxUses 0 e₂ * valToks id v₁ ≤ valToks id v₁ := by
            cases hc : τ₁.isCopy with
            | true => simp [copy_has_zero_mass hok₁ hc id]
            | false => simpa using Nat.mul_le_mul_right (valToks id v₁) (hUse0 hc)
          have hadd := envMass_add id e₁ (.lam e₂) (.letIn e₁ e₂) (fun _ => rfl) 0 env
          have hshift := envMass_shift id e₂ 0 env
          refine ⟨hok₂, by rw [List.count_append]; simp only [tokenMass, litToks, envMass] at hm₁ hm₂ ⊢; omega⟩
    | lam hBody hUse0 hCap hLit =>
      cases hEval; exact ⟨.vClos hBody hUse0 hCap hLit hEnv.1 hEnv.2, by simp [valToks, tokenMass]⟩
    | @app _ f a τ₁ _ hfTy haTy =>
      dsimp [evalT] at hEval
      cases hf : evalT fuel env f with
      | none => simp [hf] at hEval
      | some pf =>
        rcases pf with ⟨vf, trf⟩
        cases ha : evalT fuel env a with
        | none => simp [hf, ha] at hEval
        | some pa =>
          rcases pa with ⟨va, tra⟩
          cases vf with
          | vClos body cenv =>
            simp [hf, ha] at hEval
            cases hr : evalT fuel (va :: cenv) body with
            | none => simp [hr] at hEval
            | some pr =>
              rcases pr with ⟨vr, trr⟩; simp [hr] at hEval; rcases hEval with ⟨rfl, rfl⟩
              have ⟨hokf, hmf⟩ := ih env Γ f (.arr τ₁ τ) (.vClos body cenv) trf hEnv hfTy hf
              have ⟨hoka, hma⟩ := ih env Γ a τ₁ va tra hEnv haTy ha
              cases hokf with
              | @vClos _ _ cΓ _ _ hBodyTy hUse0 hCap hZeroLit hCenvLen hCenvTy =>
                have hCenv : EnvHasType cenv cΓ := ⟨hCenvLen, hCenvTy⟩
                have ⟨hokr, hmr⟩ :=
                  ih (va :: cenv) (τ₁ :: cΓ) body τ vr trr (envHasType_cons hoka hCenv) hBodyTy hr
                have hZeroMass : envMass id body 1 cenv = 0 :=
                  envMass_zero_of_copy_or_unused id body 1 cenv cΓ hCenv
                    (fun i σ hσ hnc => by
                      have := hCap i σ hσ hnc
                      have heq : 1 + i = i + 1 := by omega
                      rw [heq]; exact this)
                have hUse0Le : maxUses 0 body * valToks id va ≤ valToks id va := by
                  cases hc : τ₁.isCopy with
                  | true => simp [copy_has_zero_mass hoka hc id]
                  | false => simpa using Nat.mul_le_mul_right (valToks id va) (hUse0 hc)
                have hadd := envMass_add id f a (.app f a) (fun _ => rfl) 0 env
                refine ⟨hokr, by
                  rw [List.count_append, List.count_append]
                  simp only [valToks, tokenMass, litToks, envMass, hZeroLit id, hZeroMass] at hmf hma hmr ⊢
                  omega⟩
          | _ => simp [hf, ha] at hEval

/-- Closed well-typed programs with `litToks id e ≤ 1` consume token `id` at most once. -/
theorem affine_no_double_consume (id : TokId) (fuel : Nat) (e : AExpr) (τ : ATy)
    (v : AVal) (tr : List TokId)
    (hTy : HasAType [] e τ)
    (hFresh : litToks id e ≤ 1)
    (hEval : evalT fuel [] e = some (v, tr)) :
    tr.count id ≤ 1 := by
  have hEmpty : EnvHasType [] [] := ⟨rfl, fun _ _ _ h => by simp at h⟩
  have ⟨_, hmass⟩ := affine_token_conservation id fuel [] [] e τ v tr hEmpty hTy hEval
  simp only [tokenMass, envMass, Nat.add_zero] at hmass
  omega

end Residual.Affine
