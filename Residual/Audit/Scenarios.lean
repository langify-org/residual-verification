import Residual.Bridge.SealLocalizer
import Residual.Bridge.ModularBoundary
import Residual.Bridge.EffectBridge
import Residual.Kernel.Affine

/-!
  Residual/Audit/Scenarios.lean
  ================================
  Concrete end-to-end verification scenarios exercising `Algebra`, `Kernel`, and `Bridge`:
    1. `trySeal_smart_constructor_discharged` (guarded smart constructor via `trySeal`)
    2. `envBoxValid_addPos_preserves_seal` (`Pos + Pos → Pos` inside `owner` via `EnvBoxValid`)
    3. `modular_dag_linking_and_zero_non_owner_obls` (Positive Seal over 3-module `ModuleDAG`)
    3D. `two_brand_authorized_task_universal_client` & `two_brand_dependent_trySeal_cert` (2-brand `PrimSig` DAGs)
    4. `dag_linked_noninterference_below_runner` (multi-module Negative Seal over `evalDAG`)
    5. `dag_bisealed_ledger_refactor_zero_client_obls` (Bi-Sealed ADT swap across `ModuleDAG`)
    6. `dead_code_approx_rollback` & `branch_guarded_wrap_leaves_residual_gate` (`.approx` rollback & path-insensitivity)
    7. `real_order_fsm_proved_and_buggy_refuted` (`DecisiveTool.ofCheckAll`)
    8. `capability_observer_checkout_and_dedup` (observer + dynamic `EffectBridge` + `dedup` on `declaredExts`)
    9. `copy_capture_and_reuse_ok` & `safe_branching_typed` (`Affine`)

  Layer: `Audit` (concrete regression scenarios).
-/

namespace Residual.Audit

/-! ## 1. Policy, Environment & Gate Classifier (`gatePosChecker`) -/

def appPol : BoundaryPolicy where
  canIntro tag m :=
    if tag == "Positive" then m == "auth"
    else if tag == "Balance" then m == "ledger"
    else true
  canElim tag m :=
    if tag == "Secret" then m == "runner"
    else if tag == "Balance" then m == "ledger"
    else true

theorem appPol_pos_only_auth (m : Mod) (h : appPol.canIntro "Positive" m = true) :
    m = "auth" := by simpa [appPol] using h

theorem appPol_secret_only_runner (m : Mod) (h : appPol.canElim "Secret" m = true) :
    m = "runner" := by simpa [appPol] using h

theorem appPol_bal_intro_only_ledger (m : Mod) (h : appPol.canIntro "Balance" m = true) :
    m = "ledger" := by simpa [appPol] using h

theorem appPol_bal_elim_only_ledger (m : Mod) (h : appPol.canElim "Balance" m = true) :
    m = "ledger" := by simpa [appPol] using h

abbrev effEnv : String → Type := effTypeEnv String String (fun _ => Int)

@[reducible] def posPred : ∀ τ : RTy PrimSig.empty, SemTy effEnv τ → Prop
  | .int, n => n > 0
  | _,    _ => True

/-- Decidable classifier for common `"Positive"` gates:
    - `wrapSite (.litInt n)` with `n > 0` (any context `Γ`) → `some true`
    - `wrapSite (.litInt n)` in closed `Γ = []` with `n ≤ 0` → `some false`
    - `trySealPred (0 < x)` → `some true` -/
def classifyPosGate : OwnerGate PrimSig.empty appPol "auth" → Option Bool
  | @OwnerGate.wrapSite _ _ _ Γ .int (.litInt n) =>
      if decide (n > 0) then some true
      else match Γ with | [] => some false | _ => none
  | @OwnerGate.trySealPred _ _ _ .int (.ltInt (.litInt z) (.var .here)) =>
      if decide (z = 0) then some true else none
  | _ => none

private theorem classifyPosGate_true {g : OwnerGate PrimSig.empty appPol "auth"}
    (h : classifyPosGate g = some true) :
    g.holds (ρ := effEnv) "Positive" posPred := by
  dsimp [classifyPosGate] at h
  cases g with
  | @wrapSite Γ τ inner =>
    cases τ <;> try simp at h
    cases inner <;> try simp at h
    rename_i n
    by_cases hpos : n > 0
    · intro _ _; exact hpos
    · cases Γ <;> simp [hpos] at h
  | @trySealPred τ p =>
    cases τ <;> try simp at h
    cases p <;> try simp at h
    rename_i e₁ e₂
    cases e₁ <;> try simp at h
    rename_i z
    cases e₂ <;> try simp at h
    rename_i v; cases v with
    | here =>
      by_cases hz : z = 0
      · subst hz; intro n hn; dsimp [denote, lookup] at hn; exact of_decide_eq_true hn
      · simp [hz] at h
    | there v' => cases v'

private theorem classifyPosGate_false {g : OwnerGate PrimSig.empty appPol "auth"}
    (h : classifyPosGate g = some false) :
    ¬ g.holds (ρ := effEnv) "Positive" posPred := by
  dsimp [classifyPosGate] at h
  cases g with
  | @wrapSite Γ τ inner =>
    cases τ <;> try simp at h
    cases inner <;> try simp at h
    rename_i n
    by_cases hpos : n > 0
    · simp [hpos] at h
    · cases Γ with
      | nil => intro hall; exact hpos (hall () trivial)
      | cons _ _ => simp [hpos] at h
  | @trySealPred τ p =>
    cases τ <;> try simp at h
    cases p <;> try simp at h
    rename_i e₁ e₂
    cases e₁ <;> try simp at h
    rename_i z
    cases e₂ <;> try simp at h
    rename_i v; cases v with
    | here => by_cases hz : z = 0 <;> simp [hz] at h
    | there v' => cases v'

def gatePosChecker :
    Localizer (SealObl.holds (sig := PrimSig.empty) (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") posPred)
              (SealObl.astCost (sig := PrimSig.empty) (pol := appPol) (B := "Positive") (owner := "auth")) where
  run
    | .wholeTerm e => .exact [.wholeTerm e]
    | .ownerGate g =>
      match classifyPosGate g with
      | some true  => .exact []
      | some false => .refuted
      | none       => .exact [.ownerGate g]
  sound_exact a Δ hrun := by
    cases a with
    | wholeTerm e =>
      cases hrun
      exact ⟨fun h => h _ (List.mem_cons_self ..),
             fun he x hx => by have : x = .wholeTerm e := List.mem_singleton.mp hx; simpa [this] using he⟩
    | ownerGate g =>
      dsimp at hrun
      cases hc : classifyPosGate g with
      | none =>
        rw [hc] at hrun; cases hrun
        exact ⟨fun h => h _ (List.mem_cons_self ..),
               fun hg x hx => by have : x = .ownerGate g := List.mem_singleton.mp hx; simpa [this] using hg⟩
      | some b =>
        cases b with
        | true =>
          rw [hc] at hrun; cases hrun
          exact ⟨fun _ => classifyPosGate_true hc, fun _ _ hx => by cases hx⟩
        | false => rw [hc] at hrun; cases hrun
  sound_approx a _ hrun := by
    cases a with
    | wholeTerm _ => cases hrun
    | ownerGate g =>
      dsimp at hrun
      cases hc : classifyPosGate g <;> simp [hc] at hrun
      rename_i b; cases b <;> simp at hrun
  sound_refute a hrun := by
    cases a with
    | wholeTerm _ => cases hrun
    | ownerGate g =>
      dsimp at hrun
      cases hc : classifyPosGate g with
      | none => rw [hc] at hrun; cases hrun
      | some b =>
        cases b with
        | true => rw [hc] at hrun; cases hrun
        | false => exact classifyPosGate_false hc
  cost_le a Δ hrun := by
    cases a with
    | wholeTerm _ => simp only [Verdict.residual?, Option.some.injEq] at hrun; subst hrun; simp [totalCost]
    | ownerGate g =>
      dsimp at hrun
      cases hc : classifyPosGate g with
      | none => simp [hc, Verdict.residual?] at hrun; subst hrun; simp [totalCost]
      | some b =>
        cases b with
        | true => simp [hc, Verdict.residual?] at hrun; subst hrun; simp [totalCost]
        | false => simp [hc, Verdict.residual?] at hrun

def realSealPipeline :
    Localizer (SealObl.holds (sig := PrimSig.empty) (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") posPred)
              (SealObl.astCost (sig := PrimSig.empty) (pol := appPol) (B := "Positive") (owner := "auth")) :=
  (sealLocalizer (sig := PrimSig.empty) (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") (P := posPred)
    appPol_pos_only_auth).comp gatePosChecker

/-! ## 2. Guarded Smart Constructor (`trySeal`), `EnvBoxValid` `addPos`, & `.approx` Rollback -/

/-- Guarded smart constructor in `"auth"` applying `trySeal "Positive" (0 < x)` to any input `n`,
    falling back to `wrap 1` when `n ≤ 0`. -/
def guardedSmartMint (n : Int) : Term PrimSig.empty appPol "auth" [] (.box "Positive" .int) :=
  .app (.lam
    (.caseSum (.trySeal "Positive" rfl (.ltInt (.litInt 0) (.var .here)) (.var .here))
      (.var .here)
      (.wrap "Positive" rfl (.litInt 1))))
    (.litInt n)

/-- `realSealPipeline` discharges `guardedSmartMint n` to `.approx []` for every integer `n`. -/
theorem trySeal_smart_constructor_discharged (n : Int) :
    realSealPipeline.run (.wholeTerm (guardedSmartMint n)) = .approx [] ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) (guardedSmartMint (-99)) () = 1 ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) (guardedSmartMint 42) () = 42 ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) (guardedSmartMint n) () > 0 := by
  have hrun : (runAll realSealPipeline.run [SealObl.wholeTerm (guardedSmartMint n)]).residual? = some [] := rfl
  have hcert := realSealPipeline.toTool.applyCert (Cert.assume (SealObl.wholeTerm (guardedSmartMint n))) hrun
  exact ⟨rfl, rfl, rfl, hcert.sound (fun _ h => by cases h)⟩

/-- Zero-overhead invariant-preserving addition `Pos + Pos → Pos` inside `"auth"` using `wrap`:
    its extracted `OwnerGate` obligation holds via `EnvBoxValid` (`a > 0 → b > 0 → a + b > 0`). -/
def authAddPos : Term PrimSig.empty appPol "auth" []
    (.arr (.box "Positive" .int) (.arr (.box "Positive" .int) (.box "Positive" .int))) :=
  .lam (.lam
    (.wrap "Positive" rfl
      (.addInt (.unwrap "Positive" rfl (.var .here))
               (.unwrap "Positive" rfl (.var (.there .here))))))

theorem envBoxValid_addPos_preserves_seal :
    AllHold (OwnerGate.holds (pol := appPol) (owner := "auth") (ρ := effEnv) "Positive" posPred)
      (collectOwnerGates "Positive" "auth" authAddPos) := by
  intro g hg
  simp [authAddPos, collectOwnerGates] at hg
  subst hg
  intro γ hγ
  rcases γ with ⟨(b : Int), (a : Int), ⟨⟩⟩
  have hb : b > 0 := by simpa [posPred] using hγ.1.2.1 rfl
  have ha : a > 0 := by simpa [posPred] using hγ.2.1.2.1 rfl
  change b + a > 0
  omega

/-- Dead-code `wrap(-1)` inside `"auth"` triggers automatic rollback through `.approx` when
    `gatePosChecker` refutes the closed `wrapSite (-1)` obligation. -/
def deadCodeWrapAuth : Term PrimSig.empty appPol "auth" [] (.box "Positive" .int) :=
  .ite (.eqInt (.litInt 1) (.litInt 2))
    (.wrap "Positive" rfl (.litInt (-1)))
    (.wrap "Positive" rfl (.litInt 42))

theorem dead_code_approx_rollback :
    realSealPipeline.run (.wholeTerm deadCodeWrapAuth) = .exact [.wholeTerm deadCodeWrapAuth] ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) deadCodeWrapAuth () = 42 :=
  ⟨rfl, rfl⟩

/-- Branch-guarded `wrap` (`λx. if 0 < x then wrap x else wrap 1`) illustrates why `wrap` gates
    are path-insensitive: `realSealPipeline` discharges `wrap 1` and leaves the open gate
    `wrapSite x` (`∀ x, x > 0`, which is unprovable) as a residual obligation rather than
    falsely refuting the program; `trySeal` (`guardedSmartMint`) discharges all inputs to `[]`. -/
def branchGuardedWrap (n : Int) : Term PrimSig.empty appPol "auth" [] (.box "Positive" .int) :=
  .app (.lam
    (.ite (.ltInt (.litInt 0) (.var .here))
      (.wrap "Positive" rfl (.var .here))
      (.wrap "Positive" rfl (.litInt 1))))
    (.litInt n)

theorem branch_guarded_wrap_leaves_residual_gate (n : Int) :
    let openGate : OwnerGate PrimSig.empty appPol "auth" := .wrapSite (Γ := [.int]) (.var .here)
    realSealPipeline.run (.wholeTerm (branchGuardedWrap n)) = .approx [.ownerGate openGate] ∧
    ¬ openGate.holds (ρ := effEnv) "Positive" posPred ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) (branchGuardedWrap n) () > 0 := by
  intro openGate
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have h0 : (0 : Int) > 0 := h (0, ()) ⟨rfl, trivial⟩
    omega
  · show (if decide ((0 : Int) < n) = true then n else 1) > 0
    by_cases h : (0 : Int) < n
    · simp [h]
    · simp [h]

/-! ## 3. Multi-Module `ModuleDAG` Scenarios (Positive Seal, Negative Seal, Bi-Sealed Refactor) -/

/-! ### 3A. Positive Seal Separate Checking (`auth ← billing ← app`) -/

def modAuth : BoundaryMod PrimSig.empty appPol where
  modName := "auth"
  impTys  := []
  expTy   := .pair (.box "Positive" .int)
                   (.arr (.box "Positive" .int) (.arr (.box "Positive" .int) (.box "Positive" .int)))
  body    := .pair (guardedSmartMint 21) authAddPos

def modBilling : BoundaryMod PrimSig.empty appPol where
  modName := "billing"
  impTys  := [modAuth.expTy]
  expTy   := .box "Positive" .int
  body    := .app (.app (.snd (.var .here)) (.fst (.var .here))) (.fst (.var .here))

def modApp : BoundaryMod PrimSig.empty appPol where
  modName := "app"
  impTys  := [modBilling.expTy]
  expTy   := .box "Positive" .int
  body    := .fst (.pair (.var .here) (.litInt 999))

def appDAG : ModuleDAG 3 (BoundaryMod PrimSig.empty appPol) where
  impl
    | ⟨0, _⟩ => modAuth
    | ⟨1, _⟩ => modBilling
    | ⟨2, _⟩ => modApp
  deps
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [⟨0, by decide⟩]
    | ⟨2, _⟩ => [⟨1, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ => cases hj
    | ⟨1, _⟩ => simp at hj; subst hj; exact Nat.zero_lt_one
    | ⟨2, _⟩ => simp at hj; subst hj; exact Nat.lt_succ_self 1

theorem modular_dag_linking_and_zero_non_owner_obls :
    let E := boundaryExtractor (pol := appPol) (ρ := effEnv) "Positive" "auth" posPred appPol_pos_only_auth
    let billingIdx : Fin 3 := ⟨1, by decide⟩
    let appIdx     : Fin 3 := ⟨2, by decide⟩
    localOblsOf E appDAG billingIdx = [] ∧
    localOblsOf E appDAG appIdx = [] ∧
    specOf E appDAG appIdx = some (.box "Positive" .int) ∧
    (∃ v, evalDAG (ρ := effEnv) appDAG appIdx = some ⟨.box "Positive" .int, v⟩ ∧ v > 0) := by
  intro E billingIdx appIdx
  have hBilNil : localOblsOf E appDAG billingIdx = [] :=
    boundaryExtractor_non_owner_localObls_nil "Positive" "auth" posPred appPol_pos_only_auth
      appDAG billingIdx (by decide)
  have hAppNil : localOblsOf E appDAG appIdx = [] :=
    boundaryExtractor_non_owner_localObls_nil "Positive" "auth" posPred appPol_pos_only_auth
      appDAG appIdx (by decide)
  have hSpec0 : specOf E appDAG ⟨0, by decide⟩ = some modAuth.expTy := by rw [specOf_eq]; rfl
  have hSpec1 : specOf E appDAG billingIdx = some modBilling.expTy := by
    rw [specOf_eq]; change E.extractMod modBilling [specOf E appDAG ⟨0, by decide⟩] = _
    rw [hSpec0]; rfl
  have hSpec2 : specOf E appDAG appIdx = some (.box "Positive" .int) := by
    rw [specOf_eq]; change E.extractMod modApp [specOf E appDAG billingIdx] = _
    rw [hSpec1]; rfl
  have hCert := dag_positive_seal_cert appPol_pos_only_auth appDAG appIdx hSpec2
  refine ⟨hBilNil, hAppNil, hSpec2, hCert.sound ?_⟩
  intro g hg
  have hTrans0 : transitiveObls E appDAG ⟨0, by decide⟩ =
      collectOwnerGates "Positive" "auth" modAuth.body := by
    rw [transitiveObls_eq]; rfl
  have hTrans1 : transitiveObls E appDAG billingIdx =
      collectOwnerGates "Positive" "auth" modAuth.body := by
    rw [transitiveObls_eq]
    change localOblsOf E appDAG billingIdx ++ [transitiveObls E appDAG ⟨0, by decide⟩].flatten = _
    rw [hBilNil, hTrans0]; simp
  have hTrans2 : transitiveObls E appDAG appIdx =
      collectOwnerGates "Positive" "auth" modAuth.body := by
    rw [transitiveObls_eq]
    change localOblsOf E appDAG appIdx ++ [transitiveObls E appDAG billingIdx].flatten = _
    rw [hAppNil, hTrans1]; simp
  rw [hTrans2] at hg
  simp only [modAuth, collectOwnerGates, List.mem_append] at hg
  rcases hg with hMint | hAdd
  · simp [guardedSmartMint, collectOwnerGates] at hMint
    rcases hMint with rfl | rfl
    · intro v hv; dsimp [denote, lookup] at hv; exact of_decide_eq_true hv
    · intro _ _; show (1 : Int) > 0; decide
  · exact envBoxValid_addPos_preserves_seal g hAdd

/-! ### 3B. Multi-Module Negative Seal Non-Interference (`pricing ← handler ← runner`) -/

def modPricing : BoundaryMod PrimSig.empty appPol where
  modName := "pricing"
  impTys  := []
  expTy   := .arr .int .int
  body    := .lam (.addInt (.var .here) (.litInt 50))

/-- Open module importing `modPricing` and taking a concrete secret `.box "Secret" .int`. -/
def modHandler : BoundaryMod PrimSig.empty appPol where
  modName := "handler"
  impTys  := [modPricing.expTy]
  expTy   := .arr (.box "Secret" .int) .int
  body    := .lam (.app (.var (.there .here)) (.litInt 7))

def modTopRunner : BoundaryMod PrimSig.empty appPol where
  modName := "runner"
  impTys  := [modHandler.expTy]
  expTy   := .int
  body    := .litInt 0

def runnerTopDAG : ModuleDAG 3 (BoundaryMod PrimSig.empty appPol) where
  impl
    | ⟨0, _⟩ => modPricing
    | ⟨1, _⟩ => modHandler
    | ⟨2, _⟩ => modTopRunner
  deps
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [⟨0, by decide⟩]
    | ⟨2, _⟩ => [⟨1, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ => cases hj
    | ⟨1, _⟩ => simp at hj; subst hj; exact Nat.zero_lt_one
    | ⟨2, _⟩ => simp at hj; subst hj; exact Nat.lt_succ_self 1

/-- Multi-module non-interference via `dag_top_runner_noninterference`: `modHandler` (node 1)
    links against `modPricing` (node 0) through `evalDAG`, and since `"runner"` appears only at
    the top node `2`, the linked export cannot observe a concrete `.box "Secret" .int` payload. -/
theorem dag_linked_noninterference_below_runner
    (s₁ s₂ : Int) :
    ∃ (f : SemTy effEnv (.box "Secret" .int) → Int),
      evalDAG (ρ := effEnv) runnerTopDAG ⟨1, by decide⟩ =
        some ⟨.arr (.box "Secret" .int) .int, f⟩ ∧
      f s₁ = f s₂ := by
  have hRunnerTop : ∀ (j : Fin 3), j.val < 3 - 1 → (runnerTopDAG.impl j).modName ≠ "runner" := by
    intro j hj
    match j with
    | ⟨0, _⟩ => dsimp [runnerTopDAG, modPricing]; decide
    | ⟨1, _⟩ => dsimp [runnerTopDAG, modHandler]; decide
    | ⟨2, _⟩ => simp at hj
  have hSig0 : dagSig runnerTopDAG ⟨0, by decide⟩ = some modPricing.expTy := by
    rw [dagSig_eq]; rfl
  have hSig1 : dagSig runnerTopDAG ⟨1, by decide⟩ =
      some (.arr (.box "Secret" .int) .int) := by
    rw [dagSig_eq]; change extractModSig modHandler [dagSig runnerTopDAG ⟨0, by decide⟩] = _
    rw [hSig0]; rfl
  rcases dag_top_runner_noninterference (ρ := effEnv) appPol_secret_only_runner runnerTopDAG
           hRunnerTop ⟨1, by decide⟩ (by decide) rfl hSig1
    with ⟨f, hev, hni⟩
  exact ⟨f, hev, hni s₁ s₂⟩

/-! ### 3C. Multi-Module Bi-Sealed ADT Refactoring (`ledger₁ ↔ ledger₂ ← cart ← report`) -/

abbrev LedgerSig : RTy PrimSig.empty :=
  .pair (.arr .int (.box "Balance" .int))
    (.pair (.arr (.box "Balance" .int) (.arr (.box "Balance" .int) (.box "Balance" .int)))
           (.arr (.box "Balance" .int) .int))

/-- Implementation 1 of `"ledger"`: stores balances shifted by `+ 1000`. -/
def modLedgerShifted : BoundaryMod PrimSig.empty appPol where
  modName := "ledger"
  impTys  := []
  expTy   := LedgerSig
  body :=
    .pair (.lam (.wrap "Balance" rfl (.addInt (.var .here) (.litInt 1000))))
      (.pair
        (.lam (.lam
          (.wrap "Balance" rfl
            (.addInt
              (.addInt (.unwrap "Balance" rfl (.var (.there .here)))
                       (.unwrap "Balance" rfl (.var .here)))
              (.litInt (-1000))))))
        (.lam (.addInt (.unwrap "Balance" rfl (.var .here)) (.litInt (-1000)))))

/-- Implementation 2 of `"ledger"`: stores balances directly without offset. -/
def modLedgerDirect : BoundaryMod PrimSig.empty appPol where
  modName := "ledger"
  impTys  := []
  expTy   := LedgerSig
  body :=
    .pair (.lam (.wrap "Balance" rfl (.var .here)))
      (.pair
        (.lam (.lam
          (.wrap "Balance" rfl
            (.addInt (.unwrap "Balance" rfl (.var (.there .here)))
                     (.unwrap "Balance" rfl (.var .here))))))
        (.lam (.unwrap "Balance" rfl (.var .here))))

def modCart : BoundaryMod PrimSig.empty appPol where
  modName := "cart"
  impTys  := [LedgerSig]
  expTy   := .pair (.box "Balance" .int) (.arr (.box "Balance" .int) .int)
  body :=
    let mk  : Term PrimSig.empty appPol "cart" [LedgerSig] (.arr .int (.box "Balance" .int)) :=
      .fst (.var .here)
    let add : Term PrimSig.empty appPol "cart" [LedgerSig]
        (.arr (.box "Balance" .int) (.arr (.box "Balance" .int) (.box "Balance" .int))) :=
      .fst (.snd (.var .here))
    let rd  : Term PrimSig.empty appPol "cart" [LedgerSig] (.arr (.box "Balance" .int) .int) :=
      .snd (.snd (.var .here))
    .pair (.app (.app add (.app mk (.litInt 250))) (.app mk (.litInt 750))) rd

def modReport : BoundaryMod PrimSig.empty appPol where
  modName := "report"
  impTys  := [modCart.expTy]
  expTy   := .int
  body    := .app (.snd (.var .here)) (.fst (.var .here))

def ledgerDAG (ledgerImpl : BoundaryMod PrimSig.empty appPol) :
    ModuleDAG 3 (BoundaryMod PrimSig.empty appPol) where
  impl
    | ⟨0, _⟩ => ledgerImpl
    | ⟨1, _⟩ => modCart
    | ⟨2, _⟩ => modReport
  deps
    | ⟨0, _⟩ => []
    | ⟨1, _⟩ => [⟨0, by decide⟩]
    | ⟨2, _⟩ => [⟨1, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ => cases hj
    | ⟨1, _⟩ => simp at hj; subst hj; exact Nat.zero_lt_one
    | ⟨2, _⟩ => simp at hj; subst hj; exact Nat.lt_succ_self 1

@[reducible] def shiftedBalanceRel :
    ∀ τ : RTy PrimSig.empty, SemTy effEnv τ → SemTy effEnv τ → Prop
  | .int, v₁, v₂ => v₁ = v₂ + 1000
  | _,    v₁, v₂ => v₁ = v₂

/-- Swapping `modLedgerShifted` for `modLedgerDirect` inside `ledgerDAG` leaves `ownerNodes`
    as `[0]` (excluding `"cart"` and `"report"`), and discharging module `0`'s simulation via
    `omega` guarantees identical linked root outputs `evalDAG g₁ 2 = evalDAG g₂ 2`. -/
theorem dag_bisealed_ledger_refactor_zero_client_obls :
    let g₁ := ledgerDAG modLedgerShifted
    let g₂ := ledgerDAG modLedgerDirect
    let root : Fin 3 := ⟨2, by decide⟩
    ownerNodes "ledger" g₁ = [⟨0, by decide⟩] ∧
    ∃ (v : Int),
      evalDAG (ρ := effEnv) g₁ root = some ⟨.int, v⟩ ∧
      evalDAG (ρ := effEnv) g₂ root = some ⟨.int, v⟩ := by
  intro g₁ g₂ root
  have hClients : ∀ k, Reachable g₁ root k →
      (g₁.impl k).modName ≠ "ledger" → g₂.impl k = g₁.impl k := by
    intro k _ hne
    match k with
    | ⟨0, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hSig0 : dagSig g₁ ⟨0, by decide⟩ = some LedgerSig := by rw [dagSig_eq]; rfl
  have hSig1 : dagSig g₁ ⟨1, by decide⟩ = some modCart.expTy := by
    rw [dagSig_eq]; change extractModSig modCart [dagSig g₁ ⟨0, by decide⟩] = _
    rw [hSig0]; rfl
  have hSig2 : dagSig g₁ root = some .int := by
    rw [dagSig_eq]; change extractModSig modReport [dagSig g₁ ⟨1, by decide⟩] = _
    rw [hSig1]; rfl
  have hCert := dag_bisealed_refactor_cert (ρ := effEnv) (T := "Balance")
    appPol_bal_intro_only_ledger appPol_bal_elim_only_ledger shiftedBalanceRel
    g₁ g₂ root (fun _ _ => rfl) hClients rfl hSig2
  have hNodes : ownerNodes "ledger" g₁ = [⟨0, by decide⟩] := by decide
  refine ⟨hNodes, hCert.sound ?_⟩
  intro k hk
  rw [hNodes, List.mem_singleton] at hk
  subst hk
  change ModStepRel _ _ modLedgerShifted modLedgerDirect
  apply ModStepRel.of_sim
  intro _ _ _
  dsimp [modLedgerShifted, modLedgerDirect, Rel, denote, lookup]
  refine ⟨?_, ?_, ?_⟩
  · intro (n₁ : Int) (n₂ : Int) (hn : n₁ = n₂)
    simp only [ADTBoxRel, eq_self, ↓reduceIte, shiftedBalanceRel, SemTy]; omega
  · intro (x₁ : Int) (x₂ : Int) hx (y₁ : Int) (y₂ : Int) hy
    simp only [ADTBoxRel, eq_self, ↓reduceIte, shiftedBalanceRel, SemTy] at hx hy ⊢; omega
  · intro (x₁ : Int) (x₂ : Int) hx
    simp only [ADTBoxRel, eq_self, ↓reduceIte, shiftedBalanceRel, SemTy] at hx
    show x₁ + (-1000) = x₂; omega

/-! ### 3D. Two-Brand `PrimSig` DAG (`AuthenticatedActor` + `AuthorizedTask`: 0 wraps → `Γ = []`, 1 wrap → 1 gate) -/

inductive StrBase where | str deriving DecidableEq, Repr

inductive StrPred1 : StrBase → Type where
  | isNonEmpty : StrPred1 .str

inductive StrPred2 : StrBase → StrBase → Type where
  | strEq : StrPred2 .str .str

def strPrimSig : PrimSig where
  Base      := StrBase
  Lit       := fun | .str => String
  Op1       := fun _ _ => Empty
  Op2       := fun _ _ _ => Empty
  Pred1     := StrPred1
  Pred2     := StrPred2
  Sem       := fun | .str => String
  evalLit   := fun {b} c => match b, c with | .str, s => s
  evalOp1   := fun op => Empty.elim op
  evalOp2   := fun op => Empty.elim op
  evalPred1 := fun op x => match op with | .isNonEmpty => decide (x ≠ "")
  evalPred2 := fun op x y => match op with | .strEq => decide (x = y)

def twoBrandPol : BoundaryPolicy where
  canIntro tag m :=
    if tag == "AuthenticatedActor" then m == "auth"
    else if tag == "AuthorizedTask" then m == "task"
    else true
  canElim _ _ := true

def twoBrandOwnerOf : Tag → Option Mod
  | "AuthenticatedActor" => some "auth"
  | "AuthorizedTask"     => some "task"
  | _                    => none

theorem twoBrand_intro_owner (tag owner m' : String)
    (hOwn : twoBrandOwnerOf tag = some owner) (hIntro : twoBrandPol.canIntro tag m' = true) :
    m' = owner := by
  by_cases h1 : tag = "AuthenticatedActor"
  · subst h1; simp [twoBrandOwnerOf] at hOwn; subst hOwn; simpa [twoBrandPol] using hIntro
  · by_cases h2 : tag = "AuthorizedTask"
    · subst h2; simp [twoBrandOwnerOf] at hOwn; subst hOwn; simpa [twoBrandPol] using hIntro
    · simp [twoBrandOwnerOf] at hOwn

abbrev StrTy     : RTy strPrimSig := .base .str
abbrev ActorTy   : RTy strPrimSig := .box "AuthenticatedActor" StrTy
abbrev TaskRecTy : RTy strPrimSig := .pair StrTy StrTy -- (taskId, ownerId)
abbrev AuthTaskCarrierTy : RTy strPrimSig := .pair TaskRecTy ActorTy
abbrev AuthTaskTy : RTy strPrimSig := .box "AuthorizedTask" AuthTaskCarrierTy

/-- Declared brand predicates as closed `Term`s:
    - `AuthenticatedActor`: `userId ≠ ""`
    - `AuthorizedTask`: `actor.userId = task.ownerId` -/
def actorDeclPred : Term strPrimSig twoBrandPol "auth" [StrTy] .bool :=
  .pred1 StrPred1.isNonEmpty (.var .here)

def authTaskDeclPred : Term strPrimSig twoBrandPol "task" [AuthTaskCarrierTy] .bool :=
  .pred2 StrPred2.strEq
    (.unwrap "AuthenticatedActor" rfl (.snd (.var .here)))
    (.snd (.fst (.var .here)))

/-- Brand declaration record: carrier type, owning module, and closed guard predicate `Term`. -/
structure BrandDecl (sig : PrimSig) (pol : BoundaryPolicy) where
  owner   : Mod
  carrier : RTy sig
  pred    : Term sig pol owner [carrier] .bool

def twoBrandDecls : Tag → Option (BrandDecl strPrimSig twoBrandPol)
  | "AuthenticatedActor" => some ⟨"auth", StrTy, actorDeclPred⟩
  | "AuthorizedTask"     => some ⟨"task", AuthTaskCarrierTy, authTaskDeclPred⟩
  | _                    => none

/-- Predicate family derived directly from `twoBrandDecls` (zero catch-all `True` for wrong carriers):
    every tracked brand's invariant IS the denotation of its declared predicate. -/
@[reducible] def declBrandPs : Tag → ∀ τ : RTy strPrimSig, SemTy (fun _ => Unit) τ → Prop :=
  fun tag τ v =>
    match twoBrandDecls tag with
    | some d => ∃ h : τ = d.carrier, denote (ρ := fun _ => Unit) d.pred (h ▸ v, ()) = true
    | none   => False

/-- Proof-carrying predicate discipline: every `trySeal` gate uses its declared brand predicate. -/
def UsesDeclPreds {m : Mod} {Γ : List (RTy strPrimSig)} {τ : RTy strPrimSig}
    (e : Term strPrimSig twoBrandPol m Γ τ) : Prop :=
  AllGates
    (fun _ _ _ => True)
    (fun {a} tag _ p =>
      twoBrandOwnerOf tag = some m →
      ∀ v, Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds twoBrandOwnerOf declBrandPs)) a v v →
        denote (ρ := fun _ => Unit) p (v, ()) = true → declBrandPs tag a v)
    (fun _ _ _ => True)
    e

/-- Any non-owner module satisfies `UsesDeclPreds` automatically (zero obligations). -/
theorem non_owner_usesDeclPreds {m : Mod} (hNoOwn : ∀ tag, twoBrandOwnerOf tag ≠ some m)
    {Γ τ} (e : Term strPrimSig twoBrandPol m Γ τ) : UsesDeclPreds e :=
  AllGates.mono (fun _ _ _ _ => trivial)
    (fun tag _ _ _ hOwn => absurd hOwn (hNoOwn tag))
    (fun _ _ _ _ => trivial) e (AllGates.trivial e)

/-- Proof-carrying module packaging a `BoundaryMod` with `UsesDeclPreds`. -/
structure CheckedMod where
  base  : BoundaryMod strPrimSig twoBrandPol
  hDecl : UsesDeclPreds base.body

/-- Wrap-only `ModularExtractor` built in 4 lines from upstream `gateExtractor` and
    `collectMultiOwnerGates_wrapOnly_sound` (zero `modSound` duplication). -/
def twoBrandWrapExtractor :
    ModularExtractor (MultiOwnerGate.holds (sig := strPrimSig) (pol := twoBrandPol)
                        (ρ := fun _ => Unit) twoBrandOwnerOf declBrandPs)
      CheckedMod (Option (RTy strPrimSig)) :=
  gateExtractor twoBrandOwnerOf declBrandPs
    (fun m => m.base)
    (fun m => (collectMultiOwnerGates twoBrandOwnerOf m.base.body).filter MultiOwnerGate.isWrap)
    (fun m h => collectMultiOwnerGates_wrapOnly_sound twoBrandOwnerOf declBrandPs m.base.body m.hDecl h)
    twoBrand_intro_owner

/-- Module 0 (`"auth"`): exposes `tryAuth : Str → Sum AuthenticatedActor Bool`.
    Notice `hDecl` closes by pure identity (`⟨rfl, hv⟩`), exercising the proof-carrying
    elaboration path without per-site manual predicate proofs. -/
def modAuthStr : CheckedMod where
  base := {
    modName := "auth"
    impTys  := []
    expTy   := .arr StrTy (.sum ActorTy .bool)
    body    := .lam (.trySeal "AuthenticatedActor" rfl actorDeclPred (.var .here))
  }
  hDecl := by
    dsimp [UsesDeclPreds, AllGates]
    exact ⟨trivial, trivial, fun _ v _ hv => ⟨rfl, hv⟩⟩

/-- Module 1A (`"task"` with `trySeal` only): authorizes `(task, actor)`.
    Again `hDecl` closes by identity (`⟨rfl, hv⟩`). -/
def modTaskTrySealOnly : CheckedMod where
  base := {
    modName := "task"
    impTys  := []
    expTy   := .arr AuthTaskCarrierTy (.sum AuthTaskTy .bool)
    body    := .lam (.trySeal "AuthorizedTask" rfl authTaskDeclPred (.var .here))
  }
  hDecl := by
    dsimp [UsesDeclPreds, AllGates]
    exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial, fun _ v _ hv => ⟨rfl, hv⟩⟩

/-- Module 1B (`"task"` with 1 unchecked `wrap` relying on `EnvBoxValidFamily`):
    renames `taskId` while preserving `ownerId` and `actor`. -/
def modTaskWithOneWrap : CheckedMod where
  base := {
    modName := "task"
    impTys  := []
    expTy   := .arr AuthTaskTy (.arr StrTy AuthTaskTy)
    body    := .lam (.lam
      (.wrap "AuthorizedTask" rfl
        (.pair (.pair (.var .here) (.snd (.fst (.unwrap "AuthorizedTask" rfl (.var (.there .here))))))
               (.snd (.unwrap "AuthorizedTask" rfl (.var (.there .here)))))))
  }
  hDecl := by dsimp [UsesDeclPreds, AllGates]; trivial

abbrev ApiFnTy : RTy strPrimSig :=
  .arr StrTy (.arr StrTy (.arr StrTy (.sum AuthTaskTy .bool)))

private theorem api_owns_nothing (tag : Tag) : twoBrandOwnerOf tag ≠ some "api" := by
  unfold twoBrandOwnerOf; split <;> decide

/-- Concrete non-vacuous client body for `"api"` taking `(tid, ownerId, actorId)`. -/
def sampleApiTrySealBody :
    Term strPrimSig twoBrandPol "api" [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy] ApiFnTy :=
  .lam (.lam (.lam
    (.caseSum (.app (.var (.there (.there (.there .here)))) (.var .here))
      (.app (.var (.there (.there (.there (.there (.there .here))))))
        (.pair (.pair (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
               (.var .here)))
      (.inr (.litBool false)))))

def twoBrandTrySealDAG
    (clientBody : Term strPrimSig twoBrandPol "api"
      [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy] ApiFnTy) :
    ModuleDAG 3 CheckedMod where
  impl
    | ⟨0, _⟩ => modAuthStr
    | ⟨1, _⟩ => modTaskTrySealOnly
    | ⟨2, _⟩ => ⟨⟨"api", [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy], ApiFnTy, clientBody⟩,
                 non_owner_usesDeclPreds api_owns_nothing clientBody⟩
  deps | ⟨0, _⟩ => [] | ⟨1, _⟩ => [] | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => cases hj
    | ⟨2, _⟩ =>
      simp at hj
      rcases hj with rfl | rfl
      · exact Nat.zero_lt_two
      · exact Nat.one_lt_two

def twoBrandOneWrapDAG
    (clientBody : Term strPrimSig twoBrandPol "api"
      [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy, modTaskWithOneWrap.base.expTy] ApiFnTy) :
    ModuleDAG 4 CheckedMod where
  impl
    | ⟨0, _⟩ => modAuthStr
    | ⟨1, _⟩ => modTaskTrySealOnly
    | ⟨2, _⟩ => modTaskWithOneWrap
    | ⟨3, _⟩ => ⟨⟨"api", [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy, modTaskWithOneWrap.base.expTy],
                   ApiFnTy, clientBody⟩,
                 non_owner_usesDeclPreds api_owns_nothing clientBody⟩
  deps
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => []
    | ⟨3, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  acyclic i j hj := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => cases hj
    | ⟨3, _⟩ =>
      simp at hj
      rcases hj with rfl | rfl | rfl
      · exact Nat.zero_lt_succ 2
      · exact Nat.succ_lt_succ Nat.zero_lt_two
      · exact Nat.lt_succ_self 2

/-- Universally-quantified non-owner client acceptance theorem (cannot be proved by `rfl` evaluation):
    1. For ANY non-owner `"api"` body `clientA` over `trySeal`-only `"auth"` and `"task"`:
       `transitiveObls = []`, and every `.inl ((tid', ownerId'), actorId')` produced for arbitrary
       inputs satisfies `actorId' = ownerId' ∧ ownerId' ≠ "" ∧ actorId' ≠ ""`.
    2. For ANY non-owner `"api"` body `clientB` also importing `modTaskWithOneWrap`:
       `localOblsOf api = []`, `transitiveObls.length = 1` (localized strictly to `"task"`'s `wrap`),
       and discharging that single gate proves the exact same cross-brand invariant for all outputs.
    3. Concrete non-vacuous witness: `sampleApiTrySealBody` evaluates to `Sum.inl (("t1", "alice"), "alice")`. -/
theorem two_brand_authorized_task_universal_client
    (clientA : Term strPrimSig twoBrandPol "api"
      [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy] ApiFnTy)
    (clientB : Term strPrimSig twoBrandPol "api"
      [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy, modTaskWithOneWrap.base.expTy] ApiFnTy) :
    let gA := twoBrandTrySealDAG clientA
    let gB := twoBrandOneWrapDAG clientB
    let rA : Fin 3 := ⟨2, by decide⟩
    let rB : Fin 4 := ⟨3, by decide⟩
    transitiveObls twoBrandWrapExtractor gA rA = [] ∧
    (∃ (f : String → String → String → Sum ((String × String) × String) Bool),
      evalDAG (ρ := fun _ => Unit) (gA.mapImpl (·.base)) rA = some ⟨ApiFnTy, f⟩ ∧
      ∀ tid ownerId actorId tid' ownerId' actorId',
        f tid ownerId actorId = Sum.inl ((tid', ownerId'), actorId') →
        actorId' = ownerId' ∧ ownerId' ≠ "" ∧ actorId' ≠ "") ∧
    localOblsOf twoBrandWrapExtractor gB rB = [] ∧
    (transitiveObls twoBrandWrapExtractor gB rB).length = 1 ∧
    (∃ (f : String → String → String → Sum ((String × String) × String) Bool),
      evalDAG (ρ := fun _ => Unit) (gB.mapImpl (·.base)) rB = some ⟨ApiFnTy, f⟩ ∧
      ∀ tid ownerId actorId tid' ownerId' actorId',
        f tid ownerId actorId = Sum.inl ((tid', ownerId'), actorId') →
        actorId' = ownerId' ∧ ownerId' ≠ "" ∧ actorId' ≠ "") ∧
    (∃ f, evalDAG (ρ := fun _ => Unit)
        ((twoBrandTrySealDAG sampleApiTrySealBody).mapImpl (·.base)) rA = some ⟨ApiFnTy, f⟩ ∧
      f "t1" "alice" "alice" = Sum.inl (("t1", "alice"), "alice")) := by
  intro gA gB rA rB
  have hNonOwnA : localOblsOf twoBrandWrapExtractor gA rA = [] := by
    dsimp [localOblsOf, twoBrandWrapExtractor, gateExtractor, gA, twoBrandTrySealDAG]
    rw [collectMultiOwnerGates_non_owner_nil twoBrandOwnerOf api_owns_nothing clientA]; rfl
  have hOblsA : transitiveObls twoBrandWrapExtractor gA rA = [] := by
    rw [transitiveObls_eq]
    have h0 : transitiveObls twoBrandWrapExtractor gA ⟨0, by decide⟩ = [] := by
      rw [transitiveObls_eq]; rfl
    have h1 : transitiveObls twoBrandWrapExtractor gA ⟨1, by decide⟩ = [] := by
      rw [transitiveObls_eq]; rfl
    change localOblsOf twoBrandWrapExtractor gA rA ++
      [transitiveObls twoBrandWrapExtractor gA ⟨0, by decide⟩,
       transitiveObls twoBrandWrapExtractor gA ⟨1, by decide⟩].flatten = []
    rw [hNonOwnA, h0, h1]; rfl
  have hSpecA0 : specOf twoBrandWrapExtractor gA ⟨0, by decide⟩ = some modAuthStr.base.expTy := by
    rw [specOf_eq]; rfl
  have hSpecA1 : specOf twoBrandWrapExtractor gA ⟨1, by decide⟩ = some modTaskTrySealOnly.base.expTy := by
    rw [specOf_eq]; rfl
  have hSpecA2 : specOf twoBrandWrapExtractor gA rA = some ApiFnTy := by
    rw [specOf_eq]
    change extractModSig (gA.impl rA).base
      [specOf twoBrandWrapExtractor gA ⟨0, by decide⟩,
       specOf twoBrandWrapExtractor gA ⟨1, by decide⟩] = _
    rw [hSpecA0, hSpecA1]; rfl
  have hSatA := (graph_cert twoBrandWrapExtractor gA rA).sound
    (by rw [hOblsA]; intro _ h; cases h) ApiFnTy hSpecA2
  -- Part 2: 1-wrap DAG
  have hNonOwnB : localOblsOf twoBrandWrapExtractor gB rB = [] := by
    dsimp [localOblsOf, twoBrandWrapExtractor, gateExtractor, gB, twoBrandOneWrapDAG]
    rw [collectMultiOwnerGates_non_owner_nil twoBrandOwnerOf api_owns_nothing clientB]; rfl
  have hTransB0 : transitiveObls twoBrandWrapExtractor gB ⟨0, by decide⟩ = [] := by
    rw [transitiveObls_eq]; rfl
  have hTransB1 : transitiveObls twoBrandWrapExtractor gB ⟨1, by decide⟩ = [] := by
    rw [transitiveObls_eq]; rfl
  have hTransB2 : transitiveObls twoBrandWrapExtractor gB ⟨2, by decide⟩ =
      (collectMultiOwnerGates twoBrandOwnerOf modTaskWithOneWrap.base.body).filter MultiOwnerGate.isWrap := by
    rw [transitiveObls_eq]; simp [localOblsOf, twoBrandWrapExtractor, gateExtractor, gB, twoBrandOneWrapDAG]
  have hOblsB : transitiveObls twoBrandWrapExtractor gB rB =
      (collectMultiOwnerGates twoBrandOwnerOf modTaskWithOneWrap.base.body).filter MultiOwnerGate.isWrap := by
    rw [transitiveObls_eq]
    change localOblsOf twoBrandWrapExtractor gB rB ++
      [transitiveObls twoBrandWrapExtractor gB ⟨0, by decide⟩,
       transitiveObls twoBrandWrapExtractor gB ⟨1, by decide⟩,
       transitiveObls twoBrandWrapExtractor gB ⟨2, by decide⟩].flatten = _
    rw [hNonOwnB, hTransB0, hTransB1, hTransB2]; simp
  have hSpecB0 : specOf twoBrandWrapExtractor gB ⟨0, by decide⟩ = some modAuthStr.base.expTy := by
    rw [specOf_eq]; rfl
  have hSpecB1 : specOf twoBrandWrapExtractor gB ⟨1, by decide⟩ = some modTaskTrySealOnly.base.expTy := by
    rw [specOf_eq]; rfl
  have hSpecB2 : specOf twoBrandWrapExtractor gB ⟨2, by decide⟩ = some modTaskWithOneWrap.base.expTy := by
    rw [specOf_eq]; rfl
  have hSpecB3 : specOf twoBrandWrapExtractor gB rB = some ApiFnTy := by
    rw [specOf_eq]
    change extractModSig (gB.impl rB).base
      [specOf twoBrandWrapExtractor gB ⟨0, by decide⟩,
       specOf twoBrandWrapExtractor gB ⟨1, by decide⟩,
       specOf twoBrandWrapExtractor gB ⟨2, by decide⟩] = _
    rw [hSpecB0, hSpecB1, hSpecB2]; rfl
  have hWrapValid : AllHold (MultiOwnerGate.holds (ρ := fun _ => Unit) twoBrandOwnerOf declBrandPs)
      (transitiveObls twoBrandWrapExtractor gB rB) := by
    rw [hOblsB]
    intro g hg
    simp [modTaskWithOneWrap, collectMultiOwnerGates, MultiOwnerGate.isWrap, twoBrandOwnerOf] at hg
    rcases hg with ⟨rfl, _⟩
    intro γ hγ
    rcases γ with ⟨(_newId : String), ⟨⟨_tid, ownerId⟩, actorId⟩, ⟨⟩⟩
    rcases hγ.2.1.2.1 with ⟨hTy, hPred⟩
    cases hTy
    exact ⟨rfl, hPred⟩
  have hSatB := (graph_cert twoBrandWrapExtractor gB rB).sound hWrapValid ApiFnTy hSpecB3
  -- Shared extraction of cross-brand invariant from `Rel ... ApiFnTy f f`
  have extractInv :
      ∀ (f : String → String → String → Sum ((String × String) × String) Bool),
        Rel (fun _ x y => x = y) (PosBoxRelFamily (trackedPreds twoBrandOwnerOf declBrandPs)) ApiFnTy f f →
        ∀ tid ownerId actorId tid' ownerId' actorId',
          f tid ownerId actorId = Sum.inl ((tid', ownerId'), actorId') →
          actorId' = ownerId' ∧ ownerId' ≠ "" ∧ actorId' ≠ "" := by
    intro f hfRel tid ownerId actorId tid' ownerId' actorId' hEq
    have hOut := hfRel tid tid rfl ownerId ownerId rfl actorId actorId rfl
    rw [hEq] at hOut
    rcases hOut.2.1 with ⟨hTy1, hTask⟩
    cases hTy1
    rcases hOut.1.2.2.1 with ⟨hTy2, hActor⟩
    cases hTy2
    have hEqId : actorId' = ownerId' := by
      change decide (actorId' = ownerId') = true at hTask
      exact of_decide_eq_true hTask
    have hNeActor : actorId' ≠ "" := by
      change decide (actorId' ≠ "") = true at hActor
      exact of_decide_eq_true hActor
    exact ⟨hEqId, hEqId ▸ hNeActor, hNeActor⟩
  refine ⟨hOblsA, ?_, hNonOwnB, ?_, ?_, ?_⟩
  · rcases hSatA with ⟨f, hev, hfRel⟩
    exact ⟨f, hev, extractInv f hfRel⟩
  · rw [hOblsB]; rfl
  · rcases hSatB with ⟨f, hev, hfRel⟩
    exact ⟨f, hev, extractInv f hfRel⟩
  · have he0 : evalDAG (ρ := fun _ => Unit) ((twoBrandTrySealDAG sampleApiTrySealBody).mapImpl (·.base))
        ⟨0, by decide⟩ =
        some ⟨modAuthStr.base.expTy, denote (ρ := fun _ => Unit) modAuthStr.base.body ()⟩ := by
      rw [evalDAG_eq]; rfl
    have he1 : evalDAG (ρ := fun _ => Unit) ((twoBrandTrySealDAG sampleApiTrySealBody).mapImpl (·.base))
        ⟨1, by decide⟩ =
        some ⟨modTaskTrySealOnly.base.expTy, denote (ρ := fun _ => Unit) modTaskTrySealOnly.base.body ()⟩ := by
      rw [evalDAG_eq]; rfl
    refine ⟨denote (ρ := fun _ => Unit) sampleApiTrySealBody
              (denote (ρ := fun _ => Unit) modAuthStr.base.body (),
               (denote (ρ := fun _ => Unit) modTaskTrySealOnly.base.body (), ())), ?_, rfl⟩
    rw [evalDAG_eq]
    change (buildSemEnv (sampleApiTrySealBody |> fun _ => [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy])
      [evalDAG (ρ := fun _ => Unit) ((twoBrandTrySealDAG sampleApiTrySealBody).mapImpl (·.base)) ⟨0, by decide⟩,
       evalDAG (ρ := fun _ => Unit) ((twoBrandTrySealDAG sampleApiTrySealBody).mapImpl (·.base)) ⟨1, by decide⟩]).map _ = _
    rw [he0, he1]; rfl

/-- Dependent-brand `trySeal` gate demonstration exercising `dag_multi_positive_seal_cert`:
    `"AuthorizedTask"`'s semantic invariant `actor = owner ∧ owner ≠ ""` is stronger than
    `authTaskDeclPred` (`actor === owner` alone); `"task"`'s `trySeal` gate discharges `owner ≠ ""`
    strictly via the `Rel` hypothesis inherited from `"AuthenticatedActor"` (`actor ≠ ""`).
    Holds for EVERY non-owner `"api"` body exporting `.box "AuthorizedTask" AuthTaskCarrierTy`. -/
@[reducible] def dependentBrandPs : Tag → ∀ τ : RTy strPrimSig, SemTy (fun _ => Unit) τ → Prop
  | "AuthenticatedActor", .base .str, s => s ≠ ""
  | "AuthorizedTask", .pair (.pair (.base .str) (.base .str)) (.box "AuthenticatedActor" (.base .str)), p =>
      p.2 = p.1.2 ∧ p.1.2 ≠ ""
  | _, _, _ => False

theorem two_brand_dependent_trySeal_cert
    (clientBody : Term strPrimSig twoBrandPol "api"
      [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy] AuthTaskTy) :
    let g : ModuleDAG 3 (BoundaryMod strPrimSig twoBrandPol) := {
      impl := fun
        | ⟨0, _⟩ => modAuthStr.base
        | ⟨1, _⟩ => modTaskTrySealOnly.base
        | ⟨2, _⟩ => ⟨"api", [modAuthStr.base.expTy, modTaskTrySealOnly.base.expTy], AuthTaskTy, clientBody⟩
      deps := fun | ⟨0, _⟩ => [] | ⟨1, _⟩ => [] | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩]
      acyclic := fun i j hj => by
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ => cases hj
        | ⟨2, _⟩ => simp at hj; rcases hj with rfl | rfl; exact Nat.zero_lt_two; exact Nat.one_lt_two
    }
    let E := multiBoundaryExtractor (ρ := fun _ => Unit) twoBrandOwnerOf dependentBrandPs twoBrand_intro_owner
    let r : Fin 3 := ⟨2, by decide⟩
    localOblsOf E g r = [] ∧
    ∃ (v : (String × String) × String),
      evalDAG (ρ := fun _ => Unit) g r = some ⟨AuthTaskTy, v⟩ ∧
      v.2 = v.1.2 ∧ v.1.2 ≠ "" := by
  intro g E r
  have hNonOwn : localOblsOf E g r = [] :=
    multiBoundaryExtractor_non_owner_localObls_nil twoBrandOwnerOf dependentBrandPs twoBrand_intro_owner
      g r api_owns_nothing
  have hSpec0 : specOf E g ⟨0, by decide⟩ = some modAuthStr.base.expTy := by rw [specOf_eq]; rfl
  have hSpec1 : specOf E g ⟨1, by decide⟩ = some modTaskTrySealOnly.base.expTy := by rw [specOf_eq]; rfl
  have hSpec2 : specOf E g r = some AuthTaskTy := by
    rw [specOf_eq]
    change extractModSig (g.impl r) [specOf E g ⟨0, by decide⟩, specOf E g ⟨1, by decide⟩] = _
    rw [hSpec0, hSpec1]; rfl
  have hCert := dag_multi_positive_seal_cert twoBrand_intro_owner g r (B := "AuthorizedTask") rfl hSpec2
  have hAll : AllHold (MultiOwnerGate.holds (ρ := fun _ => Unit) twoBrandOwnerOf dependentBrandPs)
      (transitiveObls E g r) := by
    have hT0 : transitiveObls E g ⟨0, by decide⟩ =
        collectMultiOwnerGates twoBrandOwnerOf modAuthStr.base.body := by
      rw [transitiveObls_eq]; simp [localOblsOf, E, multiBoundaryExtractor, gateExtractor, g]
    have hT1 : transitiveObls E g ⟨1, by decide⟩ =
        collectMultiOwnerGates twoBrandOwnerOf modTaskTrySealOnly.base.body := by
      rw [transitiveObls_eq]; simp [localOblsOf, E, multiBoundaryExtractor, gateExtractor, g]
    have hTr : transitiveObls E g r =
        collectMultiOwnerGates twoBrandOwnerOf modAuthStr.base.body ++
        collectMultiOwnerGates twoBrandOwnerOf modTaskTrySealOnly.base.body := by
      rw [transitiveObls_eq]
      change localOblsOf E g r ++ [transitiveObls E g ⟨0, by decide⟩, transitiveObls E g ⟨1, by decide⟩].flatten = _
      rw [hNonOwn, hT0, hT1]; simp
    rw [hTr]
    intro gate hgate
    simp [modAuthStr, modTaskTrySealOnly, actorDeclPred, authTaskDeclPred,
          collectMultiOwnerGates, twoBrandOwnerOf] at hgate
    rcases hgate with rfl | rfl
    · intro (v : String) _ hv
      change decide (v ≠ "") = true at hv
      show v ≠ ""
      exact of_decide_eq_true hv
    · intro v hvRel hv
      rcases v with ⟨⟨_tid, (ownerId : String)⟩, (actorId : String)⟩
      change decide (actorId = ownerId) = true at hv
      have hEq : actorId = ownerId := of_decide_eq_true hv
      have hActorNe : actorId ≠ "" := hvRel.2.2.1
      exact ⟨hEq, hEq ▸ hActorNe⟩
  rcases hCert.sound hAll with ⟨v, hev, hPs, _⟩
  exact ⟨hNonOwn, v, hev, hPs⟩

/-! ## 4. Executable Finite State Machine Verification (`DecisiveTool.ofCheckAll`) -/

inductive OrderState where | openOrder | archived deriving DecidableEq
inductive OrderAction where | edit | archive deriving DecidableEq

def stepOrder : OrderState → OrderAction → Option OrderState
  | .openOrder, .archive => some .archived
  | .openOrder, .edit    => some .openOrder
  | .archived,  _        => none

def buggyStepOrder : OrderState → OrderAction → Option OrderState
  | .openOrder, .archive => some .archived
  | .openOrder, .edit    => some .openOrder
  | .archived,  .archive => none
  | .archived,  .edit    => some .openOrder

def archivedNeverReopensCheck (step : OrderState → OrderAction → Option OrderState)
    (idx : Fin 4) : Bool :=
  let (s, a) := match idx.val / 2, idx.val % 2 with
    | 0, 0 => (OrderState.openOrder, OrderAction.archive)
    | 0, _ => (OrderState.openOrder, OrderAction.edit)
    | _, 0 => (OrderState.archived,  OrderAction.archive)
    | _, _ => (OrderState.archived,  OrderAction.edit)
  !(s == .archived) || (step s a != some .openOrder)

theorem real_order_fsm_proved_and_buggy_refuted :
    let T := (DecisiveTool.ofCheckAll 4).toTool
    (∀ i : Fin 4, archivedNeverReopensCheck stepOrder i = true) ∧
    T.run (archivedNeverReopensCheck buggyStepOrder) = .refuted ∧
    ¬ (∀ i : Fin 4, archivedNeverReopensCheck buggyStepOrder i = true) := by
  intro T
  have hGood : (runAll T.run [archivedNeverReopensCheck stepOrder]).residual? = some [] := rfl
  have hCert := T.applyCert (Cert.assume (archivedNeverReopensCheck stepOrder)) hGood
  have hRef : runAll T.run [archivedNeverReopensCheck buggyStepOrder] = .refuted := rfl
  exact ⟨hCert.sound (fun _ h => by cases h), rfl,
         T.refuteExactCert (Cert.assumeExact (archivedNeverReopensCheck buggyStepOrder)) hRef⟩

/-! ## 5. Dynamic Capability + Observer Effect Construction & `declaredExts` `dedup` -/

abbrev EffTy : RTy PrimSig.empty := .tvar "Eff"
abbrev EffBinTy : RTy PrimSig.empty := .arr EffTy (.arr EffTy EffTy)
abbrev EffUnaryTy : RTy PrimSig.empty := .arr EffTy EffTy
abbrev EffObsTy : RTy PrimSig.empty := .arr EffTy .int

/-- Capability + observer environment `[amount, extCount, seq, par, withDb, dbSave, stripe]`. -/
abbrev CheckoutCtx : List (RTy PrimSig.empty) :=
  [.int, EffObsTy, EffBinTy, EffBinTy, EffUnaryTy, EffTy, EffTy]

def declaredExtCount (p : Effect.Eff String String) : Int :=
  Int.ofNat (Effect.declaredExts p).length

/-- Pure code dynamically assembles `wf` (branching on `0 < amount` between
    `withDb (par dbSave (seq stripe dbSave))` and `dbSave`) AND observes `wf` via `extCount`
    to compute `(amount + extCount wf, wf)`. -/
def checkoutBuilder : Term PrimSig.empty appPol "app" CheckoutCtx (.pair .int EffTy) :=
  let amount   : Term PrimSig.empty appPol "app" CheckoutCtx .int := .var .here
  let extCount : Term PrimSig.empty appPol "app" CheckoutCtx EffObsTy := .var (.there .here)
  let seq      : Term PrimSig.empty appPol "app" CheckoutCtx EffBinTy := .var (.there (.there .here))
  let par      : Term PrimSig.empty appPol "app" CheckoutCtx EffBinTy := .var (.there (.there (.there .here)))
  let withDb   : Term PrimSig.empty appPol "app" CheckoutCtx EffUnaryTy :=
    .var (.there (.there (.there (.there .here))))
  let dbSave   : Term PrimSig.empty appPol "app" CheckoutCtx EffTy :=
    .var (.there (.there (.there (.there (.there .here)))))
  let stripe   : Term PrimSig.empty appPol "app" CheckoutCtx EffTy :=
    .var (.there (.there (.there (.there (.there (.there .here))))))
  let wf : Term PrimSig.empty appPol "app" CheckoutCtx EffTy :=
    .ite (.ltInt (.litInt 0) amount)
      (.app withDb (.app (.app par dbSave) (.app (.app seq stripe) dbSave)))
      dbSave
  .pair (.addInt amount (.app extCount wf)) wf

def checkoutEnv (amount : Int) : SemEnv effEnv CheckoutCtx :=
  (amount,
   (declaredExtCount,
    ((Effect.Eff.seq : Effect.Eff String String → _ → _),
     ((Effect.Eff.par : Effect.Eff String String → _ → _),
      ((Effect.Eff.bracket "dbConn" : Effect.Eff String String → _),
       ((Effect.Eff.ext "db.save" : Effect.Eff String String),
        ((Effect.Eff.ext "stripe.charge" : Effect.Eff String String), ())))))))

def altCheckoutEnv (amount : Int) : SemEnv effEnv CheckoutCtx :=
  (amount,
   (declaredExtCount,
    ((Effect.Eff.seq : Effect.Eff String String → _ → _),
     ((Effect.Eff.par : Effect.Eff String String → _ → _),
      ((Effect.Eff.bracket "redis" : Effect.Eff String String → _),
       ((Effect.Eff.ext "audit.log" : Effect.Eff String String),
        ((Effect.Eff.ext "email.send" : Effect.Eff String String), ())))))))

/-- Applies BOTH `parametric_capability_noninterference` and `parametric_capability_external_cert`
    to the same environment `checkoutEnv amount` (which contains the observer `declaredExtCount`),
    and applies `Effect.effectExternalCert_dedup` to the assembled positive-amount workflow whose
    `declaredExts` naturally repeats `"db.save"` across concurrent branches. -/
theorem capability_observer_checkout_and_dedup
    (amount : Int)
    (extValid : String → Prop)
    (hDb : extValid "db.save") (hStripe : extValid "stripe.charge")
    (out : Effect.Outcome) (tr : List (Effect.Event String String))
    (hExec : Effect.Exec (denote (ρ := effEnv) checkoutBuilder (checkoutEnv amount)).2 out tr) :
    let wfPos := (denote (ρ := effEnv) checkoutBuilder (checkoutEnv 50)).2
    (denote (ρ := effEnv) checkoutBuilder (checkoutEnv amount)).1 =
      (denote (ρ := effEnv) checkoutBuilder (altCheckoutEnv amount)).1 ∧
    (∀ name, Effect.Event.ext name ∈ tr → extValid name) ∧
    totalCost (fun _ : String => 10) (dedup (Effect.declaredExts wfPos)) <
      totalCost (fun _ : String => 10) (Effect.declaredExts wfPos) ∧
    (∀ out' tr', Effect.Exec wfPos out' tr' →
      ∀ name, Effect.Event.ext name ∈ tr' → extValid name) := by
  intro wfPos
  -- 1. Pure fee non-interference under count-preserving capability swap `checkoutEnv ↔ altCheckoutEnv`
  let Rlen : Effect.Eff String String → Effect.Eff String String → Prop :=
    fun p₁ p₂ => (Effect.declaredExts p₁).length = (Effect.declaredExts p₂).length
  have hSwapBin : ∀ (c : Effect.Eff String String → Effect.Eff String String → Effect.Eff String String),
      (∀ a b, Effect.declaredExts (c a b) = Effect.declaredExts a ++ Effect.declaredExts b) →
      Rel (effVarRel (fun _ => Int) Rlen) (fun _ _ inner => inner) EffBinTy c c := by
    intro c hc a₁ a₂ ha b₁ b₂ hb
    have ha' : Rlen a₁ a₂ := (effVarRel_eff (fun _ => Int) Rlen a₁ a₂).mp ha
    have hb' : Rlen b₁ b₂ := (effVarRel_eff (fun _ => Int) Rlen b₁ b₂).mp hb
    apply (effVarRel_eff (fun _ => Int) Rlen (c a₁ b₁) (c a₂ b₂)).mpr
    dsimp [Rlen] at ha' hb' ⊢
    rw [hc, hc, List.length_append, List.length_append, ha', hb']
  have hSwapEnv : RelEnv (effVarRel (fun _ => Int) Rlen)
      (fun _ _ inner => inner) (checkoutEnv amount) (altCheckoutEnv amount) := by
    refine ⟨rfl, ?_, hSwapBin Effect.Eff.seq (fun _ _ => rfl),
            hSwapBin Effect.Eff.par (fun _ _ => rfl), ?_, rfl, rfl, trivial⟩
    · intro p₁ p₂ hp
      have hp' : Rlen p₁ p₂ := (effVarRel_eff (fun _ => Int) Rlen p₁ p₂).mp hp
      exact congrArg Int.ofNat hp'
    · intro p₁ p₂ hp; exact hp
  have hFeeEq :
      denote (ρ := effEnv) (.fst checkoutBuilder) (checkoutEnv amount) =
      denote (ρ := effEnv) (.fst checkoutBuilder) (altCheckoutEnv amount) :=
    parametric_capability_noninterference (fun _ => Int) Rlen rfl
      (.fst checkoutBuilder) (checkoutEnv amount) (altCheckoutEnv amount) hSwapEnv
  -- 2. Diagonal `CapEnvPreserves` accepts `declaredExtCount` alongside capabilities
  let allowed : List String := ["db.save", "stripe.charge"]
  let P : Effect.Eff String String → Prop :=
    fun p => ∀ name ∈ Effect.declaredExts p, name ∈ allowed
  have hObsDiag :=
    capEnv_accepts_first_order_observer (sig := PrimSig.empty) (σ := .int) (fun _ => Int) P rfl declaredExtCount
  have hBinDiag : ∀ (c : Effect.Eff String String → Effect.Eff String String → Effect.Eff String String),
      (∀ a b, Effect.declaredExts (c a b) = Effect.declaredExts a ++ Effect.declaredExts b) →
      Rel (effVarRel (fun _ => Int) (fun a b => a = b ∧ P a)) (fun _ _ inner => inner) EffBinTy c c := by
    intro c hc a₁ a₂ ha b₁ b₂ hb
    have ha' := (effVarRel_eff (fun _ => Int) _ a₁ a₂).mp ha
    have hb' := (effVarRel_eff (fun _ => Int) _ b₁ b₂).mp hb
    refine (effVarRel_eff (fun _ => Int) _ (c a₁ b₁) (c a₂ b₂)).mpr ⟨?_, ?_⟩
    · rw [ha'.1, hb'.1]
    · intro n hn; rw [hc] at hn; exact (List.mem_append.mp hn).elim (ha'.2 n) (hb'.2 n)
  have hBrkDiag : Rel (effVarRel (fun _ => Int) (fun a b => a = b ∧ P a))
      (fun _ _ inner => inner) EffUnaryTy (Effect.Eff.bracket "dbConn") (Effect.Eff.bracket "dbConn") := by
    intro a₁ a₂ ha
    have ha' := (effVarRel_eff (fun _ => Int) _ a₁ a₂).mp ha
    exact (effVarRel_eff (fun _ => Int) _ _ _).mpr ⟨congrArg (Effect.Eff.bracket "dbConn") ha'.1, ha'.2⟩
  have hCapDb : P (.ext "db.save") := by
    intro n hn; simp [Effect.declaredExts] at hn; subst hn; simp [allowed]
  have hCapSt : P (.ext "stripe.charge") := by
    intro n hn; simp [Effect.declaredExts] at hn; subst hn; simp [allowed]
  have hCapEnv : CapEnvPreserves (fun _ => Int) P (checkoutEnv amount) :=
    ⟨rfl, hObsDiag, hBinDiag Effect.Eff.seq (fun _ _ => rfl),
     hBinDiag Effect.Eff.par (fun _ _ => rfl), hBrkDiag,
     ⟨rfl, hCapDb⟩, ⟨rfl, hCapSt⟩, trivial⟩
  have hCert := parametric_capability_external_cert (fun _ => Int) allowed extValid
    (.snd checkoutBuilder) (checkoutEnv amount) hCapEnv
  have hAllowedOk : AllHold extValid allowed := by
    intro a ha; simp [allowed] at ha; rcases ha with rfl | rfl <;> assumption
  -- 3. `Effect.effectExternalCert_dedup` on the assembled `wfPos` (where `"db.save"` repeats)
  have hDedupCert := Effect.effectExternalCert_dedup extValid wfPos
  have hDedupOk : AllHold extValid (dedup (Effect.declaredExts wfPos)) := by
    intro a ha
    have hd : dedup (Effect.declaredExts wfPos) = ["stripe.charge", "db.save"] := rfl
    rw [hd] at ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  exact ⟨hFeeEq, hCert.sound hAllowedOk out tr hExec, by decide, hDedupCert.sound hDedupOk⟩

/-! ## 6. `Affine` Positive Scenarios (`Copy` Closure Capture & Branching `Once`) -/

def copyClosureDemo : Affine.AExpr :=
  .letIn (.lit 10)
    (.letIn (.lam (.add (.var 0) (.var 1)))
      (.pair (.app (.var 0) (.lit 100)) (.app (.var 0) (.lit 200))))

theorem copy_capture_and_reuse_ok :
    Affine.HasAType [] copyClosureDemo (.pair .int .int) ∧
    Affine.evalT 10 [] copyClosureDemo = some (.vPair (.vInt 110) (.vInt 210), []) := by
  refine ⟨?_, rfl⟩
  apply Affine.HasAType.letIn (.lit 10) _ (fun h => by cases h)
  apply Affine.HasAType.letIn
  · apply Affine.HasAType.lam (τ₁ := .int) (τ₂ := .int)
    · exact .add (.var rfl) (.var rfl)
    · intro h; cases h
    · intro i σ hσ hnc
      cases i with
      | zero => simp at hσ; subst hσ; cases hnc
      | succ _ => simp at hσ
    · intro _; rfl
  · exact .pair (.app (.var rfl) (.lit 100)) (.app (.var rfl) (.lit 200))
  · intro h; cases h

def safeBranchingCharge (cond : Int) : Affine.AExpr :=
  .letIn (.tok 42) (.ite (.lit cond) (.consume (.var 0)) (.consume (.var 0)))

theorem safe_branching_typed (cond : Int) :
    Affine.HasAType [] (safeBranchingCharge cond) .int ∧
    Affine.litToks 42 (safeBranchingCharge cond) ≤ 1 := by
  refine ⟨?_, by simp [safeBranchingCharge, Affine.litToks]⟩
  apply Affine.HasAType.letIn (.tok 42)
  · exact .ite (.lit cond) (.consume (.var rfl)) (.consume (.var rfl))
  · intro _; simp [Affine.maxUses]

end Residual.Audit
