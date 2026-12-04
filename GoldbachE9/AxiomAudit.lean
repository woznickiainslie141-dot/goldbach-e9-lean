import GoldbachE9

/-!
# Full `#print axioms` Audit for GoldbachE9

Verifies that every published main theorem and corollary in `GoldbachE9` depends strictly on
standard Lean / Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`, with
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, and ZERO custom mathematical axioms.
-/

#print axioms GoldbachE9.minor_arc_per_box_bound_general
#print axioms GoldbachE9.minor_arc_per_box_bound
#print axioms GoldbachE9.major_arc_proposition_4_1
#print axioms GoldbachE9.major_arc_proposition_4_1_coprime
#print axioms GoldbachE9.typeI_main_asymptotic
#print axioms GoldbachE9.typeII_T3_bound
#print axioms GoldbachE9.theorem_1_smooth
#print axioms GoldbachE9.theorem_1_uniform
#print axioms GoldbachE9.theorem_1_general
#print axioms GoldbachE9.theorem_1_canonical_k8
#print axioms GoldbachE9.theorem_1_canonical_k8_GRH
#print axioms GoldbachE9.corollary_1_part1_e9
#print axioms GoldbachE9.corollary_1_part2_e9_sum_two_squares
#print axioms GoldbachE9.corollary_1_part3_exact_er
#print axioms GoldbachE9.corollary_1_e9_asymptotic
#print axioms GoldbachE9.corollary_1_e9_existence
#print axioms GoldbachE9.corollary_1_e9_sum_two_squares
#print axioms GoldbachE9.corollary_1_general_er_asymptotic
#print axioms GoldbachE9.corollary_1_general_er_existence
#print axioms GoldbachE9.corollary_1_e9_GRH
#print axioms GoldbachE9.corollary_1_e9_sum_two_squares_GRH
#print axioms GoldbachE9.corollary_1_general_er_GRH
