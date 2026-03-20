#!/usr/bin/env python3
"""
Simplified Escrow Protocol CHC Verification

Verifies reachability properties for the minimal escrow protocol
using Z3's Fixedpoint (CHC) engine.

Places: wa, wl, wb, sa, sl, sb
Transitions: lock_wood, lock_stone, unlock_wood, unlock_stone, swap

How to run:
    uv run --frozen python3 escrow_simple_chc.py

Dependencies: z3-solver
"""

from z3 import *

fp = Fixedpoint()
fp.set('engine', 'spacer')

# -------------------------------------------
# State predicate: State(wa, wl, wb, sa, sl, sb)
# All booleans representing resource locations
# -------------------------------------------
State = Function('State', BoolSort(), BoolSort(), BoolSort(),
                          BoolSort(), BoolSort(), BoolSort(), BoolSort())

wa, wl, wb = Bools('wa wl wb')
sa, sl, sb = Bools('sa sl sb')
wa1, wl1, wb1 = Bools('wa1 wl1 wb1')
sa1, sl1, sb1 = Bools('sa1 sl1 sb1')

fp.register_relation(State)
fp.declare_var(wa, wl, wb, sa, sl, sb)
fp.declare_var(wa1, wl1, wb1, sa1, sl1, sb1)

# -------------------------------------------
# Initial state
# -------------------------------------------
fp.rule(State(True, False, False, False, False, True),
        name="initial")

# -------------------------------------------
# Transitions
# -------------------------------------------

# lock_wood: wa -> wl (stone unchanged)
fp.rule(State(False, True, wb, sa, sl, sb),
        State(True, False, wb, sa, sl, sb),
        name="lock_wood")

# lock_stone: sb -> sl (wood unchanged)
fp.rule(State(wa, wl, wb, sa, True, False),
        State(wa, wl, wb, sa, False, True),
        name="lock_stone")

# unlock_wood: wl -> wa (stone unchanged)
fp.rule(State(True, False, wb, sa, sl, sb),
        State(False, True, wb, sa, sl, sb),
        name="unlock_wood")

# unlock_stone: sl -> sb (wood unchanged)
fp.rule(State(wa, wl, wb, sa, False, True),
        State(wa, wl, wb, sa, True, False),
        name="unlock_stone")

# swap: wl, sl -> wb, sa (free assets unchanged)
fp.rule(State(wa, False, True, True, False, sb),
        State(wa, True, False, False, True, sb),
        name="swap")

# -------------------------------------------
# Safety queries
# -------------------------------------------

print("=" * 60)
print("Simplified Escrow: CHC Reachability Verification")
print("=" * 60)
print()

# Query 1: BadConservation
# Can we reach a state where Wood is in 0 or 2+ places?
BadConservation = Function('BadConservation', BoolSort())
fp.register_relation(BadConservation)

wood_bad = Or(
    And(Not(wa), Not(wl), Not(wb)),           # wood lost
    And(wa, wl), And(wa, wb), And(wl, wb),    # wood duplicated
)
stone_bad = Or(
    And(Not(sa), Not(sl), Not(sb)),           # stone lost
    And(sa, sl), And(sa, sb), And(sl, sb),    # stone duplicated
)
fp.rule(BadConservation(),
        And(State(wa, wl, wb, sa, sl, sb), Or(wood_bad, stone_bad)),
        name="bad_conservation")

result = fp.query(BadConservation())
print(f"BadConservation: {result}")
assert str(result) == "unsat", "Conservation violated!"

# Query 2: BadTerminal
# Can we reach wb=True (swap happened) AND sb=True (stone still with Bob)?
# This would mean swap gave Wood to Bob but Stone wasn't taken from Bob.
BadTerminal = Function('BadTerminal', BoolSort())
fp.register_relation(BadTerminal)

fp.rule(BadTerminal(),
        And(State(wa, wl, wb, sa, sl, sb), wb == True, sb == True),
        name="bad_terminal_wood_bob_stone_bob")

result = fp.query(BadTerminal())
print(f"BadTerminal (Wood@Bob with Stone@Bob): {result}")
assert str(result) == "unsat", "Bad terminal state reachable!"

# Query 3: BadSwapPartial
# Can we reach a state where only one asset was swapped?
# wb=True but sa=False, or sa=True but wb=False
BadSwapPartial = Function('BadSwapPartial', BoolSort())
fp.register_relation(BadSwapPartial)

fp.rule(BadSwapPartial(),
        And(State(wa, wl, wb, sa, sl, sb),
            Or(
                And(wb == True, sa == False),  # wood swapped but stone not at Alice
                And(sa == True, wb == False),  # stone at Alice but wood not at Bob
            )),
        name="bad_swap_partial")

result = fp.query(BadSwapPartial())
print(f"BadSwapPartial (one asset swapped, other not): {result}")
assert str(result) == "unsat", "Partial swap reachable!"

# Query 4: BadLockStuck
# Can we reach wl=True, sl=False, sb=False (Wood locked, Stone gone)?
# This would mean Wood is stuck locked with no possible swap.
# Actually this can happen: Alice locks, Bob locks, Bob unlocks.
# Alice's wood is locked, stone is back with Bob. Alice can still unlock.
# So this isn't "stuck" - it's "Alice needs to unlock." Let's verify
# that Alice CAN unlock in this state.

# Instead: can we reach a state where wl=True and unlock_wood is disabled?
# unlock_wood just needs wl=True, so this should be unsat.
BadWoodStuck = Function('BadWoodStuck', BoolSort())
fp.register_relation(BadWoodStuck)

fp.rule(BadWoodStuck(),
        And(State(wa, wl, wb, sa, sl, sb),
            wl == True,
            # unlock_wood requires wl=True, which we have
            # swap requires wl=True AND sl=True
            # so "stuck" = wl=True and neither unlock nor swap possible
            # but unlock is always possible when wl=True, so this is trivially unsat
            Not(wl)),  # contradicts wl==True above
        name="bad_wood_stuck")

# Better formulation: can we reach wl=True with no enabled transition AT ALL?
# Enabled transitions when wl=True: unlock_wood (always), swap (if sl=True)
# So wl=True always has at least unlock_wood. This is trivially true.
# Let's just verify the interesting case:

# Query 4 (revised): After swap, can Alice still have locked wood?
BadPostSwap = Function('BadPostSwap', BoolSort())
fp.register_relation(BadPostSwap)

fp.rule(BadPostSwap(),
        And(State(wa, wl, wb, sa, sl, sb),
            wb == True,  # swap happened (wood at Bob)
            wl == True), # but wood also locked??
        name="bad_post_swap")

result = fp.query(BadPostSwap())
print(f"BadPostSwap (Wood@Bob AND Wood@Locked): {result}")
assert str(result) == "unsat", "Post-swap inconsistency reachable!"

print()
print("=" * 60)
print("All safety queries verified ✓")
print("=" * 60)
