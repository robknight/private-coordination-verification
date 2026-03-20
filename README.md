# Verification Artifacts

This directory contains the mechanized verification for:

> **Private Coordination via Petri Nets and Zero-Knowledge Proofs**
> Rob Knight, 0xPARC — SBC'26

## Quick Start

```bash
# Requires Python 3.10+ and uv (https://docs.astral.sh/uv/)
uv run --frozen python3 escrow_simple_smt.py
uv run --frozen python3 escrow_simple_chc.py
uv run --frozen python3 transaction_universal_smt.py
```

All three scripts should complete in under a second with no failures.

## What Is Verified

The paper claims 18 universal theorems (SMT) and 4 safety invariants (CHC). The mapping to files is:

### Escrow Protocol Properties (11 universal theorems — SMT)

**File:** `escrow_simple_smt.py` — **Paper Section 5.5**

| # | Theorem | Paper Property |
|---|---------|----------------|
| 1 | Initial marking satisfies conservation | Conservation |
| 2 | lock_wood preserves conservation | Conservation |
| 3 | lock_stone preserves conservation | Conservation |
| 4 | unlock_wood preserves conservation | Conservation |
| 5 | unlock_stone preserves conservation | Conservation |
| 6 | swap preserves conservation | Conservation |
| 7 | Swap produces correct terminal state | Terminal correctness |
| 8 | Locked Wood has enabled transition | Liveness |
| 9 | Locked Stone has enabled transition | Liveness |
| 10 | After swap, unlock is disabled | Mutual exclusion |
| 11 | After unlock, swap is disabled | Mutual exclusion |

These are proved **universally quantified over all markings**, not just reachable ones.

Note: The script also includes a theorem showing that both swap and unlock *are* simultaneously enabled from the same marking (expected to fail as an SMT theorem). This is correct: mutual exclusion is enforced by the nullifier set at runtime, not by the net structure. The script documents this.

### Escrow Reachability Properties (4 safety invariants — CHC)

**File:** `escrow_simple_chc.py` — **Paper Section 5.5**

| Query | Result | Paper Property |
|-------|--------|----------------|
| BadConservation | unsat ✓ | No resource duplication or loss |
| BadTerminal | unsat ✓ | Wood@Bob never coexists with Stone@Bob |
| BadSwapPartial | unsat ✓ | No partial swap |
| BadPostSwap | unsat ✓ | No inconsistent post-swap state |

"unsat" means no reachable state violates the invariant.

### Transaction Properties (7 universal theorems — SMT)

**File:** `transaction_universal_smt.py` — **Paper Section 5.5, transaction rows**

| # | Theorem | Paper Property |
|---|---------|----------------|
| 1 | Cannot delete the same object twice | No double-delete |
| 2 | Every deleted object goes to spent set | (supporting lemma) |
| 3 | Deleted objects removed from live set | (supporting lemma) |
| 4 | Finalization requires all inputs consumed | Finalization correctness |
| 5 | Cannot finalize with unconsumed inputs | (supporting lemma) |
| 6 | Insertions don't modify spent set | (supporting lemma) |
| 7 | Operation sequences maintain invariants | Sequence correctness |

The escrow protocol depends on the transaction system being sound. These theorems establish that the insert/delete/mutate primitives preserve the invariants assumed by the escrow verification.

## Protocol Model

The simplified escrow protocol has:
- **6 places**: Wood@Alice, Wood@Locked, Wood@Bob, Stone@Alice, Stone@Locked, Stone@Bob
- **5 transitions**: lock_wood, lock_stone, unlock_wood, unlock_stone, swap
- **No capabilities, sessions, or control tokens**

Mutual exclusion arises from resource conflict: `swap` and `unlock_wood` both consume Wood@Locked, so the nullifier set ensures at most one succeeds.

## Verification Approach

**SMT** (satisfiability modulo theories): encodes properties as universally quantified formulas. A property is proved by showing its negation unsatisfiable — no marking exists that satisfies the transition relation and violates the invariant. Covers **all possible markings**.

**CHC** (constrained Horn clauses): encodes reachability from the initial marking. A safety property is verified by showing the error state is unreachable. Covers **all reachable states**.

Both use the Z3 solver. The verification assumes the bulletin board correctly enforces nullifier uniqueness and that ZK proofs are sound; it does not verify cryptographic primitives.

## Supporting Files

| File | Purpose |
|------|---------|
| `escrow_protocol.py` | Original (complex) escrow protocol definition |
| `petri_protocol.py` | Protocol definition DSL |
| `petri_net_conservation_smt.py` | Original (complex) escrow SMT verification |
| `escrow_petri_chc.py` | Original (complex) escrow CHC verification |

## Supplementary Verification

Additional scripts explore the three-layer verification architecture in more depth:

| File | What it verifies |
|------|-----------------|
| `podlang_core_minimal_chc.py` | Podlang statement derivation (17 queries) |
| `transaction_system_chc.py` | Transaction system properties via CHC |
| `transaction_podlang_core_chc.py` | Bridge between transactions and Podlang predicates |
| `crafting_example_chc.py` | State machine composition (Axe/Chair example) |
| `state_machines_integrated_chc.py` | State machines integrated with transactions |
