import SolanaFlashGuard.Core.Slot

/-!
# Unbounded Atomic Flash-Loan Adversary Framework

A flash-loan attacker on Solana (via Kamino, Marginfi, Solend, or Jito-bundled CPIs)
can borrow an arbitrary budget `B : Nat` at the start of a slot, execute any finite
sequence of protocol + external-environment instructions within that slot, and repay
`B` at the end—with zero collateral and zero downside risk.

Formally, this framework models flash-loan security via universal quantification over:
1. Arbitrary initial flash-loan capital `B : Nat`, and
2. Arbitrary finite sequences of atomic same-slot actions `bundle : List Action`.

If a protocol proves `NoAtomicExtraction` (or `EquityPreserved`), no flash-loan
strategy—regardless of capital size or instruction ordering—can drain it.
-/

namespace SolanaFlashGuard.Core

/-- Generic state-transition interface for any Solana protocol paired with its
    mutable external environment (stake pools, AMMs, oracles, etc.). -/
class FlashLoanSystem (State : Type) (Action : outParam Type) where
  /-- Single atomic step (protocol instruction OR external environment mutation). -/
  step : State → Action → State
  /-- Slot in which an action executes. -/
  actionSlot : Action → Slot
  /-- Protocol's net solvency / LP equity denominated in a consistent numeraire. -/
  protocolEquity : State → Nat
  /-- Attacker's total net wealth (wallet + positions minus flash-loan debt). -/
  attackerWealth : State → Int
  /-- Inject an arbitrary flash-loan budget `B` (credited to wallet AND debt equally,
      so net wealth starts unchanged while liquid capital becomes unbounded). -/
  withFlashLoan : State → Nat → State
  /-- Valid / well-formed initial protocol state invariant. -/
  valid : State → Prop

/-- Execute an atomic sequence of actions (single tx or Jito same-slot bundle). -/
def execBundle {State Action : Type} [sys : FlashLoanSystem State Action]
    (s : State) (bundle : List Action) : State :=
  bundle.foldl sys.step s

theorem execBundle_nil {State Action : Type} [FlashLoanSystem State Action] (s : State) :
    execBundle s [] = s := rfl

theorem execBundle_cons {State Action : Type} [FlashLoanSystem State Action]
    (s : State) (a : Action) (rest : List Action) :
    execBundle s (a :: rest) = execBundle (FlashLoanSystem.step s a) rest := rfl

theorem execBundle_append {State Action : Type} [FlashLoanSystem State Action]
    (s : State) (b₁ b₂ : List Action) :
    execBundle s (b₁ ++ b₂) = execBundle (execBundle s b₁) b₂ := by
  induction b₁ generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (FlashLoanSystem.step s a)

/-- Master Security Property 1: No unbounded flash-loan attacker can increase
    their net wealth within a single Solana slot. -/
def NoAtomicExtraction (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∀ (s : State) (B : Nat) (slot : Slot) (bundle : List Action),
    sys.valid s →
    allSameSlot sys.actionSlot slot bundle →
    let s₀ := sys.withFlashLoan s B
    sys.attackerWealth (execBundle s₀ bundle) ≤ sys.attackerWealth s₀

/-- Master Security Property 2: No unbounded flash-loan bundle can reduce
    protocol equity / LP backing within a single Solana slot. -/
def EquityNonDecreasing (State Action : Type) [sys : FlashLoanSystem State Action] : Prop :=
  ∀ (s : State) (B : Nat) (slot : Slot) (bundle : List Action),
    sys.valid s →
    allSameSlot sys.actionSlot slot bundle →
    let s₀ := sys.withFlashLoan s B
    sys.protocolEquity (execBundle s₀ bundle) ≥ sys.protocolEquity s₀

/-- Constructive Exploit Witness: proves a protocol is concretely vulnerable to a
    same-slot flash-loan attack that yields strictly positive attacker profit. -/
structure FlashLoanExploit (State Action : Type) [sys : FlashLoanSystem State Action] where
  initState    : State
  flashBudget  : Nat
  slot         : Slot
  bundle       : List Action
  h_valid      : sys.valid initState
  h_same_slot  : allSameSlot sys.actionSlot slot bundle
  h_profitable :
    let s₀ := sys.withFlashLoan initState flashBudget
    sys.attackerWealth (execBundle s₀ bundle) > sys.attackerWealth s₀

/-- Inductive lifting lemma: if every single valid step preserves validity and never
    decreases protocol equity, then NO arbitrary same-slot flash-loan bundle of ANY
    length or budget can decrease protocol equity. -/
theorem equityNonDecreasing_of_step
    {State Action : Type} [sys : FlashLoanSystem State Action]
    (h_flash_valid : ∀ s B, sys.valid s → sys.valid (sys.withFlashLoan s B))
    (h_step_valid  : ∀ s a, sys.valid s → sys.valid (sys.step s a))
    (h_step_equity : ∀ s a, sys.valid s → sys.protocolEquity (sys.step s a) ≥ sys.protocolEquity s) :
    EquityNonDecreasing State Action := by
  intro s B slot bundle hvalid _
  have h0 : sys.valid (sys.withFlashLoan s B) := h_flash_valid s B hvalid
  suffices ∀ (st : State) (bs : List Action),
      sys.valid st → sys.protocolEquity (execBundle st bs) ≥ sys.protocolEquity st by
    exact this (sys.withFlashLoan s B) bundle h0
  intro st bs hst
  induction bs generalizing st with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    have hnext_valid := h_step_valid st a hst
    have hstep := h_step_equity st a hst
    have hrest := ih (sys.step st a) hnext_valid
    exact Nat.le_trans hstep hrest

/-- Inductive lifting lemma for attacker wealth: if every single valid step preserves
    validity and never increases attacker net wealth, then NO flash-loan bundle of
    any size or length can extract net value. -/
theorem noAtomicExtraction_of_step
    {State Action : Type} [sys : FlashLoanSystem State Action]
    (h_flash_valid : ∀ s B, sys.valid s → sys.valid (sys.withFlashLoan s B))
    (h_step_valid  : ∀ s a, sys.valid s → sys.valid (sys.step s a))
    (h_step_wealth : ∀ s a, sys.valid s → sys.attackerWealth (sys.step s a) ≤ sys.attackerWealth s) :
    NoAtomicExtraction State Action := by
  intro s B slot bundle hvalid _
  have h0 : sys.valid (sys.withFlashLoan s B) := h_flash_valid s B hvalid
  suffices ∀ (st : State) (bs : List Action),
      sys.valid st → sys.attackerWealth (execBundle st bs) ≤ sys.attackerWealth st by
    exact this (sys.withFlashLoan s B) bundle h0
  intro st bs hst
  induction bs generalizing st with
  | nil => exact Int.le_refl _
  | cons a rest ih =>
    have hnext_valid := h_step_valid st a hst
    have hstep := h_step_wealth st a hst
    have hrest := ih (sys.step st a) hnext_valid
    exact Int.le_trans hrest hstep

end SolanaFlashGuard.Core
