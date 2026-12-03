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

@[reducible] def posPred : ∀ τ, SemTy effEnv τ → Prop
  | .int, n => n > 0
  | _,    _ => True

/-- Decidable classifier for common `"Positive"` gates:
    - `wrapSite (.litInt n)` with `n > 0` (any context `Γ`) → `some true`
    - `wrapSite (.litInt n)` in closed `Γ = []` with `n ≤ 0` → `some false`
    - `trySealPred (0 < x)` → `some true` -/
def classifyPosGate : OwnerGate appPol "auth" → Option Bool
  | @OwnerGate.wrapSite _ _ Γ .int (.litInt n) =>
      if decide (n > 0) then some true
      else match Γ with | [] => some false | _ => none
  | @OwnerGate.trySealPred _ _ .int (.ltInt (.litInt z) (.var .here)) =>
      if decide (z = 0) then some true else none
  | _ => none

private theorem classifyPosGate_true {g : OwnerGate appPol "auth"}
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

private theorem classifyPosGate_false {g : OwnerGate appPol "auth"}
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
    Localizer (SealObl.holds (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") posPred)
              (SealObl.astCost (pol := appPol) (B := "Positive") (owner := "auth")) where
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
    Localizer (SealObl.holds (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") posPred)
              (SealObl.astCost (pol := appPol) (B := "Positive") (owner := "auth")) :=
  (sealLocalizer (pol := appPol) (ρ := effEnv) (B := "Positive") (owner := "auth") (P := posPred)
    appPol_pos_only_auth).comp gatePosChecker

/-! ## 2. Guarded Smart Constructor (`trySeal`), `EnvBoxValid` `addPos`, & `.approx` Rollback -/

/-- Guarded smart constructor in `"auth"` applying `trySeal "Positive" (0 < x)` to any input `n`,
    falling back to `wrap 1` when `n ≤ 0`. -/
def guardedSmartMint (n : Int) : Term appPol "auth" [] (.box "Positive" .int) :=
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
def authAddPos : Term appPol "auth" []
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
  have hb : b > 0 := by simpa [posPred] using (hγ.1.2 rfl).1
  have ha : a > 0 := by simpa [posPred] using (hγ.2.1.2 rfl).1
  change b + a > 0
  omega

/-- Dead-code `wrap(-1)` inside `"auth"` triggers automatic rollback through `.approx` when
    `gatePosChecker` refutes the closed `wrapSite (-1)` obligation. -/
def deadCodeWrapAuth : Term appPol "auth" [] (.box "Positive" .int) :=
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
def branchGuardedWrap (n : Int) : Term appPol "auth" [] (.box "Positive" .int) :=
  .app (.lam
    (.ite (.ltInt (.litInt 0) (.var .here))
      (.wrap "Positive" rfl (.var .here))
      (.wrap "Positive" rfl (.litInt 1))))
    (.litInt n)

theorem branch_guarded_wrap_leaves_residual_gate (n : Int) :
    let openGate : OwnerGate appPol "auth" := .wrapSite (Γ := [.int]) (.var .here)
    realSealPipeline.run (.wholeTerm (branchGuardedWrap n)) = .approx [.ownerGate openGate] ∧
    ¬ openGate.holds (ρ := effEnv) "Positive" posPred ∧
    denote (ρ := effEnv) (τ := .box "Positive" .int) (branchGuardedWrap (-5)) () = 1 := by
  intro openGate
  refine ⟨rfl, ?_, rfl⟩
  intro h
  have h0 : (0 : Int) > 0 := h (0, ()) ⟨rfl, trivial⟩
  omega

/-! ## 3. Multi-Module `ModuleDAG` Scenarios (Positive Seal, Negative Seal, Bi-Sealed Refactor) -/

/-! ### 3A. Positive Seal Separate Checking (`auth ← billing ← app`) -/

def modAuth : BoundaryMod appPol where
  modName := "auth"
  impTys  := []
  expTy   := .pair (.box "Positive" .int)
                   (.arr (.box "Positive" .int) (.arr (.box "Positive" .int) (.box "Positive" .int)))
  body    := .pair (guardedSmartMint 21) authAddPos

def modBilling : BoundaryMod appPol where
  modName := "billing"
  impTys  := [modAuth.expTy]
  expTy   := .box "Positive" .int
  body    := .app (.app (.snd (.var .here)) (.fst (.var .here))) (.fst (.var .here))

def modApp : BoundaryMod appPol where
  modName := "app"
  impTys  := [modBilling.expTy]
  expTy   := .box "Positive" .int
  body    := .fst (.pair (.var .here) (.litInt 999))

def appDAG : ModuleDAG 3 (BoundaryMod appPol) where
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

def modPricing : BoundaryMod appPol where
  modName := "pricing"
  impTys  := []
  expTy   := .arr .int .int
  body    := .lam (.addInt (.var .here) (.litInt 50))

/-- Open module importing `modPricing` and taking a concrete secret `.box "Secret" .int`. -/
def modHandler : BoundaryMod appPol where
  modName := "handler"
  impTys  := [modPricing.expTy]
  expTy   := .arr (.box "Secret" .int) .int
  body    := .lam (.app (.var (.there .here)) (.litInt 7))

def modTopRunner : BoundaryMod appPol where
  modName := "runner"
  impTys  := [modHandler.expTy]
  expTy   := .int
  body    := .litInt 0

def runnerTopDAG : ModuleDAG 3 (BoundaryMod appPol) where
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

abbrev LedgerSig : RTy :=
  .pair (.arr .int (.box "Balance" .int))
    (.pair (.arr (.box "Balance" .int) (.arr (.box "Balance" .int) (.box "Balance" .int)))
           (.arr (.box "Balance" .int) .int))

/-- Implementation 1 of `"ledger"`: stores balances shifted by `+ 1000`. -/
def modLedgerShifted : BoundaryMod appPol where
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
def modLedgerDirect : BoundaryMod appPol where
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

def modCart : BoundaryMod appPol where
  modName := "cart"
  impTys  := [LedgerSig]
  expTy   := .pair (.box "Balance" .int) (.arr (.box "Balance" .int) .int)
  body :=
    let mk  : Term appPol "cart" [LedgerSig] (.arr .int (.box "Balance" .int)) :=
      .fst (.var .here)
    let add : Term appPol "cart" [LedgerSig]
        (.arr (.box "Balance" .int) (.arr (.box "Balance" .int) (.box "Balance" .int))) :=
      .fst (.snd (.var .here))
    let rd  : Term appPol "cart" [LedgerSig] (.arr (.box "Balance" .int) .int) :=
      .snd (.snd (.var .here))
    .pair (.app (.app add (.app mk (.litInt 250))) (.app mk (.litInt 750))) rd

def modReport : BoundaryMod appPol where
  modName := "report"
  impTys  := [modCart.expTy]
  expTy   := .int
  body    := .app (.snd (.var .here)) (.fst (.var .here))

def ledgerDAG (ledgerImpl : BoundaryMod appPol) : ModuleDAG 3 (BoundaryMod appPol) where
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

@[reducible] def shiftedBalanceRel : ∀ τ, SemTy effEnv τ → SemTy effEnv τ → Prop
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

abbrev EffTy : RTy := .tvar "Eff"
abbrev EffBinTy : RTy := .arr EffTy (.arr EffTy EffTy)
abbrev EffUnaryTy : RTy := .arr EffTy EffTy
abbrev EffObsTy : RTy := .arr EffTy .int

/-- Capability + observer environment `[amount, extCount, seq, par, withDb, dbSave, stripe]`. -/
abbrev CheckoutCtx : List RTy :=
  [.int, EffObsTy, EffBinTy, EffBinTy, EffUnaryTy, EffTy, EffTy]

def declaredExtCount (p : Effect.Eff String String) : Int :=
  Int.ofNat (Effect.declaredExts p).length

/-- Pure code dynamically assembles `wf` (branching on `0 < amount` between
    `withDb (par dbSave (seq stripe dbSave))` and `dbSave`) AND observes `wf` via `extCount`
    to compute `(amount + extCount wf, wf)`. -/
def checkoutBuilder : Term appPol "app" CheckoutCtx (.pair .int EffTy) :=
  let amount   : Term appPol "app" CheckoutCtx .int := .var .here
  let extCount : Term appPol "app" CheckoutCtx EffObsTy := .var (.there .here)
  let seq      : Term appPol "app" CheckoutCtx EffBinTy := .var (.there (.there .here))
  let par      : Term appPol "app" CheckoutCtx EffBinTy := .var (.there (.there (.there .here)))
  let withDb   : Term appPol "app" CheckoutCtx EffUnaryTy :=
    .var (.there (.there (.there (.there .here))))
  let dbSave   : Term appPol "app" CheckoutCtx EffTy :=
    .var (.there (.there (.there (.there (.there .here)))))
  let stripe   : Term appPol "app" CheckoutCtx EffTy :=
    .var (.there (.there (.there (.there (.there (.there .here))))))
  let wf : Term appPol "app" CheckoutCtx EffTy :=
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
  have hObsDiag : Rel (effVarRel (fun _ => Int) (fun a b => a = b ∧ P a))
      (fun _ _ inner => inner) EffObsTy declaredExtCount declaredExtCount := by
    intro a₁ a₂ ha
    exact congrArg declaredExtCount ((effVarRel_eff (fun _ => Int) _ a₁ a₂).mp ha).1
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
