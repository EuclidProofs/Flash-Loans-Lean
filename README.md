# Solana Flash Guard (`solana-flash-guard`)

An open-source **Lean 4 formal verification library, hostile Solana environment suite, and kernel axiom auditor** for proving Solana DeFi protocols immune to flash-loan and atomic composability exploits.

- **Pure Lean 4 (zero Mathlib download):** builds in seconds with `lake build`.
- **Unbounded Flash-Loan Adversary (`∀ B : Nat`):** proves immunity across *all* flash-loan budgets and *all* same-slot instruction sequences—not just bounded fuzzer inputs.
- **Hostile External Solana Models:** models SPL/Sanctum stake pools (with permissionless SOL donations & slashing), Raydium/Orca constant-product AMMs, Pyth confidence bands, and SPL vaults *without* fake "prices stay smooth" axioms.
- **Built-in Kernel Axiom Auditor (`lake exe audit-axioms`):** automatically fails CI if any proof contains `sorry` or sneaks in a custom unverified `axiom`.

---

## Exploit & Defense Coverage (10 Kernel-Verified Modules)

### Part A — The Hylo Incident (Dec 11, 2026) & Hylo-Adjacent Pool Exploits

| # | Exploit Class | Module | What Breaks (Proven `exploit_exists`) | Hardened Fix (Proven `Zero Sorry`) |
| :-: | :--- | :--- | :--- | :--- |
| 1 | **Hylo Dual-Rate Stake-Pool Donation** | `Exploits/HyloFamily/HyloDualRateDonation.lean` | Direct SOL transfer into external `hyloSOL` stake pool inflates `liveRate` above `cachedRate / (1 - fee)`, draining the Earn Pool via looped flash-loan swaps | 3 proven fixes: Conservative `min(live, cached)` inflow pricing, On-chain deviation guard `live*(1-fee) ≤ cached`, Unified rate + full `EquityNonDecreasing` flash-loan bundle immunity |
| 2 | **Epoch-Boundary Crank Race (Jito Sandwich)** | `Exploits/HyloFamily/EpochBoundaryRace.lean` | At epoch rollover (`slot = 432000 * k`), attacker sandwiches `[buy at stale epoch → crank LstHeader → redeem at new epoch]` in one Jito bundle | Mandatory fresh-epoch guard / inline crank before pricing (`guardedRoundTrip ≤ solIn` for all `Nat`) |
| 3 | **Reverse-Direction & Slashing/Depeg Rate Arb** | `Exploits/HyloFamily/ReverseDonationRedemption.lean` | Partial Hylo fixes miss either (a) upward donation on *outflows* (redeeming underpriced LST at `cachedRate`) or (b) validator slashing/depeg (`live < cached`) on *inflows* | Bidirectional conservative pricing: `min(live, cached)` on inflows, `max(live, cached)` on outflows—proven safe in both directions under both donations and slashing |
| 4 | **Stability / Earn-Pool Haircut Front-Running** | `Exploits/HyloFamily/StabilityPoolCascade.lean` | Withdrawing from a first-loss Earn Pool before `pendingLoss` is settled dumps the withdrawer's haircut onto remaining honest LPs | Atomic loss settlement before withdraw/deposit preserves remaining LP backing ratio (`remEquity * S ≥ netEquity * remShares`) |
| 5 | **Multi-Asset Basket Cycle Arbitrage** | `Exploits/HyloFamily/FeeRebateSelfLoop.lean` | Multi-collateral baskets (`USDC ↔ hyUSD ↔ hyloSOL ↔ xSOL`) with inconsistent pairwise rates/fees allow profitable 3+ hop flash-loan cycles | Unified numeraire pricing with `bid ≤ ask` envelope proves **every cycle of arbitrary length `k`** returns `out ≤ in` |

### Part B — Most Common Solana Flash-Loan Exploits

| # | Exploit Class | Module | What Breaks (Proven `exploit_exists`) | Hardened Fix (Proven `Zero Sorry`) |
| :-: | :--- | :--- | :--- | :--- |
| 6 | **Vault First-Depositor Share Inflation** | `Exploits/CommonFlashLoan/VaultShareInflation.lean` | Deposit `1` unit + donate `V` tokens directly to vault ATA → victim gets `0` shares, attacker steals 100% of deposit | Virtual share/asset offset (`virtualShares`, `virtualAssets`) proves positive shares and makes self-donation strictly unprofitable |
| 7 | **AMM Spot-Price Oracle Manipulation** | `Exploits/CommonFlashLoan/SpotOracleManipulation.lean` | Flash-swapping into a constant-product AMM pumps `spotPrice` above ANY target debt, draining lending vaults | Conservative collateral cap `min(ammSpot, pyth.lowerBound)` + Pyth staleness/confidence checks bound borrow power independently of AMM flash volume |
| 8 | **Integer Rounding & Dust Fee-Bypass Loops** | `Exploits/CommonFlashLoan/RoundingArbitrageLoop.lean` | Ceiling rounding in user's favor (`out > in`) or `feeFloor = 0` on small chunks amplified via atomic loops | Exact `Nat` floor round-trip conservation (`iterateSafeRoundTrip n x ≤ x` for all `n, x`) + `feeCeil ≥ 1` for every nonzero trade |
| 9 | **Same-Slot Flash-Stake Reward/Gov Sniping** | `Exploits/CommonFlashLoan/SameSlotRewardSniping.lean` | Flash-borrow → stake → claim epoch rewards / vote → unstake in the same Solana slot | Entry-slot gating (`claimSlot > depositSlot`) proves full `NoAtomicExtraction` across arbitrary same-slot bundles |
| 10 | **Solana CPI / Cross-Instruction State Desync** | `Exploits/CommonFlashLoan/CPIReentrancyInconsistency.lean` | Releasing flash liquidity before recording debt breaks global solvency at intermediate instruction boundaries | Checks-Effects-Interactions + `inFlashLock` flag proves `vaultBalance + totalDebt ≥ totalDeposits` at every instruction boundary |

---

## Quick Start

```bash
# 1. Build all modules & proofs (requires elan / Lean 4)
lake build

# 2. Run the automated kernel axiom auditor (fails if any `sorry` or custom axiom exists)
lake exe audit-axioms
```

---

## Onboarding Your Solana Protocol

1. Copy [`SolanaFlashGuard/Template/MyProtocol.lean`](SolanaFlashGuard/Template/MyProtocol.lean).
2. Model your protocol's core pricing/accounting state machine—or translate your pure Rust math crate directly into Lean 4 via **Charon + Aeneas** (see [`docs/SOLANA_AENEAS_INTEGRATION.md`](docs/SOLANA_AENEAS_INTEGRATION.md)).
3. Instantiate `FlashLoanSystem` paired with the hostile external environments (`StakePool`, `ConstantProductAMM`, `PythFeed`, `TokenVault`).
4. Add your safety theorems to `AuditRunner.lean` and run `lake build && lake exe audit-axioms`.

---

## Repository Structure

```text
solana-flash-guard/
├── lakefile.toml
├── lean-toolchain
├── AuditRunner.lean                         # CLI enforcing zero `sorry` & zero custom axioms
├── SolanaFlashGuard.lean                    # Library root
├── SolanaFlashGuard/
│   ├── Core/
│   │   ├── FixedPoint.lean                  # Exact Nat floor/ceil math & rounding lemmas
│   │   ├── Slot.lean                        # Solana Slot, Epoch (432_000 slots), TxContext
│   │   ├── FlashLoan.lean                   # Unbounded flash-loan adversary & lifting theorems
│   │   └── AxiomAudit.lean                  # Kernel `collectAxioms` checker
│   ├── Environments/
│   │   ├── StakePool.lean                   # Hostile SPL/Sanctum stake pool (donate + slash)
│   │   ├── AMM.lean                         # Hostile constant-product AMM (flash pump)
│   │   ├── Oracle.lean                      # Dual-rate LstHeader & Pyth confidence feeds
│   │   └── Vault.lean                       # Hostile SPL tokenized vault (ATA donations)
│   ├── Exploits/
│   │   ├── HyloFamily/                      # Hylo (Dec 11, 2026) + 4 adjacent pool exploits
│   │   └── CommonFlashLoan/                 # 5 classic Solana flash-loan exploits
│   └── Template/
│       └── MyProtocol.lean                  # Ready-to-copy protocol verification template
├── docs/
│   └── SOLANA_AENEAS_INTEGRATION.md         # Connecting Anchor/Rust via Charon + Aeneas
└── .github/workflows/verify.yml             # CI workflow running build + axiom audit
```

## License

MIT
