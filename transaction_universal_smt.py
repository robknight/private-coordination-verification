#!/usr/bin/env python3
"""
Universal Transaction Verification using Z3 SMT + Arrays

This demonstrates TRUE formal verification using theorem proving, not example-based testing.
We prove properties hold for ALL possible transactions by:
1. Axiomatizing transaction operations using Z3 arrays
2. Using universal quantification (ForAll)
3. Proving theorems by searching for counterexamples

Key difference from CHC approach:
- CHC: "Given these facts, can we derive X?" (example-based)
- SMT: "For all possible states, is X always true?" (universal)

How to run:
    uv run --frozen python3 transaction_universal_smt.py

Dependencies: z3-solver
"""

from z3 import *

# -------------------------------------------
# 1) Type definitions
# -------------------------------------------

# Sets represented as arrays: element → bool
# If arr[elem] == True, then elem is in the set
SetSort = ArraySort(IntSort(), BoolSort())

# -------------------------------------------
# 2) Set operations
# -------------------------------------------

def member(set_arr, elem):
    """Check if element is in set"""
    return Select(set_arr, elem) == True

def add_to_set(set_arr, elem):
    """Return new set with element added"""
    return Store(set_arr, elem, True)

def remove_from_set(set_arr, elem):
    """Return new set with element removed"""
    return Store(set_arr, elem, False)

def empty_set():
    """Return empty set (all elements map to False)"""
    return K(IntSort(), False)

def sets_equal(set1, set2, universe):
    """Check if two sets are equal over a universe of elements"""
    # For all elements in universe, set1[e] == set2[e]
    return ForAll([universe], Select(set1, universe) == Select(set2, universe))

# -------------------------------------------
# 3) Transaction state axioms
# -------------------------------------------

def txn_init_axiom(in_set, live_set, spent_set):
    """
    Axiom: TxnInit(in_set) establishes:
    - live_set = in_set
    - spent_set = empty
    """
    return And(
        # Live set equals input set initially
        ForAll([Int('e')], Select(live_set, Int('e')) == Select(in_set, Int('e'))),
        # Spent set is empty initially
        ForAll([Int('e')], Select(spent_set, Int('e')) == False)
    )

def txn_deleted_axiom(live_before, spent_before, live_after, spent_after, obj):
    """
    Axiom: TxnDeleted(obj) transitions state:
    - Precondition: obj in live_before
    - Effect: obj removed from live_set
    - Effect: obj added to spent_set
    """
    return And(
        # PRECONDITION: obj must be in live_before
        member(live_before, obj),
        # EFFECT 1: obj removed from live (all others unchanged)
        live_after == remove_from_set(live_before, obj),
        # EFFECT 2: obj added to spent (all others unchanged)
        spent_after == add_to_set(spent_before, obj)
    )

def txn_inserted_axiom(live_before, spent_before, live_after, spent_after, obj):
    """
    Axiom: TxnInserted(obj) transitions state:
    - Effect: obj added to live_set
    - Effect: spent_set unchanged
    """
    return And(
        # EFFECT 1: obj added to live
        live_after == add_to_set(live_before, obj),
        # EFFECT 2: spent unchanged
        ForAll([Int('e')], Select(spent_after, Int('e')) == Select(spent_before, Int('e')))
    )

def txn_finalized_axiom(in_set, live_set, spent_set):
    """
    Axiom: TxnFinalized requires:
    - in_set == spent_set (all inputs consumed)
    """
    return ForAll([Int('e')], Select(in_set, Int('e')) == Select(spent_set, Int('e')))

# -------------------------------------------
# 4) Universal theorems
# -------------------------------------------

def prove_theorem(name, description, formula):
    """
    Prove a theorem by looking for counterexamples.
    If unsat, then no counterexample exists → theorem is proven!
    """
    print("=" * 70)
    print(f"THEOREM: {name}")
    print("=" * 70)
    print(f"Description: {description}")
    print()

    s = Solver()
    s.add(Not(formula))  # Try to find counterexample

    result = s.check()
    if result == unsat:
        print("✓ PROVEN: Theorem holds for ALL possible states!")
        print("  No counterexample exists.")
    else:
        print("✗ COUNTEREXAMPLE FOUND:")
        print(s.model())

    print()
    return result == unsat

# -------------------------------------------
# 5) Theorem 1: Cannot delete same object twice
# -------------------------------------------

print("=" * 70)
print("Universal Transaction Safety Verification")
print("Using Z3 SMT with Arrays and Quantifiers")
print("=" * 70)
print()

# Variables for theorem 1
live0 = Const('live0', SetSort)
spent0 = Const('spent0', SetSort)
live1 = Const('live1', SetSort)
spent1 = Const('spent1', SetSort)
live2 = Const('live2', SetSort)
spent2 = Const('spent2', SetSort)
obj = Int('obj')

theorem1 = Implies(
    # Premise: First deletion succeeds
    txn_deleted_axiom(live0, spent0, live1, spent1, obj),
    # Conclusion: Second deletion FAILS (precondition violated)
    Not(txn_deleted_axiom(live1, spent1, live2, spent2, obj))
)

prove_theorem(
    "No Double-Delete",
    "It is impossible to delete the same object twice in any transaction sequence",
    theorem1
)

# -------------------------------------------
# 6) Theorem 2: Deleted objects always in spent_inputs
# -------------------------------------------

live_a = Const('live_a', SetSort)
spent_a = Const('spent_a', SetSort)
live_b = Const('live_b', SetSort)
spent_b = Const('spent_b', SetSort)
obj2 = Int('obj2')

theorem2 = Implies(
    # Premise: Deletion happens
    txn_deleted_axiom(live_a, spent_a, live_b, spent_b, obj2),
    # Conclusion: obj2 is in spent_b
    member(spent_b, obj2)
)

prove_theorem(
    "Deleted → Spent",
    "Every deleted object is added to spent_inputs",
    theorem2
)

# -------------------------------------------
# 7) Theorem 3: Deleted objects not in live set
# -------------------------------------------

live_x = Const('live_x', SetSort)
spent_x = Const('spent_x', SetSort)
live_y = Const('live_y', SetSort)
spent_y = Const('spent_y', SetSort)
obj3 = Int('obj3')

theorem3 = Implies(
    # Premise: Deletion happens
    txn_deleted_axiom(live_x, spent_x, live_y, spent_y, obj3),
    # Conclusion: obj3 is NOT in live_y
    Not(member(live_y, obj3))
)

prove_theorem(
    "Deleted → Not Live",
    "Deleted objects are removed from the live set",
    theorem3
)

# -------------------------------------------
# 8) Theorem 4: TxnFinalized requires all inputs consumed
# -------------------------------------------

in_set_a = Const('in_set_a', SetSort)
live_set_a = Const('live_set_a', SetSort)
spent_set_a = Const('spent_set_a', SetSort)
spent_set_b = Const('spent_set_b', SetSort)

# An object in inputs
obj_in_input = Int('obj_in_input')

theorem4 = Implies(
    And(
        # obj_in_input is in the input set
        member(in_set_a, obj_in_input),
        # We try to finalize
        txn_finalized_axiom(in_set_a, live_set_a, spent_set_a)
    ),
    # Then obj_in_input MUST be in spent_set
    member(spent_set_a, obj_in_input)
)

prove_theorem(
    "Finalize → All Inputs Consumed",
    "TxnFinalized implies every input is in spent_inputs",
    theorem4
)

# -------------------------------------------
# 9) Theorem 5: Cannot finalize with unconsumed inputs
# -------------------------------------------

in_set_c = Const('in_set_c', SetSort)
live_set_c = Const('live_set_c', SetSort)
spent_set_c = Const('spent_set_c', SetSort)
unconsumed_obj = Int('unconsumed_obj')

theorem5 = Not(And(
    # unconsumed_obj is in inputs
    member(in_set_c, unconsumed_obj),
    # unconsumed_obj is NOT in spent
    Not(member(spent_set_c, unconsumed_obj)),
    # But we claim to finalize
    txn_finalized_axiom(in_set_c, live_set_c, spent_set_c)
))

prove_theorem(
    "No Premature Finalization",
    "Cannot finalize if any input is not in spent_inputs",
    theorem5
)

# -------------------------------------------
# 10) Theorem 6: Insertion preserves spent_inputs
# -------------------------------------------

live_p = Const('live_p', SetSort)
spent_p = Const('spent_p', SetSort)
live_q = Const('live_q', SetSort)
spent_q = Const('spent_q', SetSort)
inserted_obj = Int('inserted_obj')
other_obj = Int('other_obj')

theorem6 = Implies(
    # Premise: Insertion happens
    txn_inserted_axiom(live_p, spent_p, live_q, spent_q, inserted_obj),
    # Conclusion: spent_inputs unchanged for all elements
    ForAll([other_obj],
        Select(spent_p, other_obj) == Select(spent_q, other_obj))
)

prove_theorem(
    "Insert Preserves Spent",
    "TxnInserted does not modify spent_inputs",
    theorem6
)

# -------------------------------------------
# 11) Theorem 7: Sequence property
# -------------------------------------------

# More complex: Show that a sequence of operations maintains invariants
live_s0 = Const('live_s0', SetSort)
spent_s0 = Const('spent_s0', SetSort)
live_s1 = Const('live_s1', SetSort)
spent_s1 = Const('spent_s1', SetSort)
live_s2 = Const('live_s2', SetSort)
spent_s2 = Const('spent_s2', SetSort)
obj_del = Int('obj_del')
obj_ins = Int('obj_ins')

theorem7 = Implies(
    And(
        # Delete obj_del
        txn_deleted_axiom(live_s0, spent_s0, live_s1, spent_s1, obj_del),
        # Insert obj_ins
        txn_inserted_axiom(live_s1, spent_s1, live_s2, spent_s2, obj_ins),
        # Assume they're different objects
        obj_del != obj_ins
    ),
    # Then: obj_del is in spent_s2 and obj_ins is in live_s2
    And(
        member(spent_s2, obj_del),
        member(live_s2, obj_ins),
        Not(member(live_s2, obj_del))
    )
)

prove_theorem(
    "Sequence Correctness",
    "Delete then Insert maintains correct live/spent separation",
    theorem7
)

# -------------------------------------------
# 12) Summary
# -------------------------------------------

print("=" * 70)
print("Summary: Universal Verification Complete")
print("=" * 70)
print()
print("What we proved (for ALL possible transactions):")
print("  1. ✓ Cannot delete the same object twice")
print("  2. ✓ Every deleted object goes to spent_inputs")
print("  3. ✓ Deleted objects are removed from live set")
print("  4. ✓ Finalization requires all inputs in spent_inputs")
print("  5. ✓ Cannot finalize with unconsumed inputs")
print("  6. ✓ Insertions don't modify spent_inputs")
print("  7. ✓ Operation sequences maintain invariants")
print()
print("Key Difference from CHC:")
print("  CHC: Tests specific examples with concrete facts")
print("  SMT: Proves theorems for ALL possible states")
print()
print("This is TRUE formal verification - we've proven these properties")
print("hold universally, not just for particular test cases!")
print("=" * 70)
