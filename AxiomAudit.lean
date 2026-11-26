import Unfair01Structural
import Unfair01Probabilistic

/-!
# Axiom Audit

Run `lake env lean AxiomAudit.lean` to verify that every main theorem depends
only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
never on `sorryAx`.
-/

#print axioms Unfair01Structural.coeff_bounds_of_factorization
#print axioms Unfair01Structural.exists_first_double_pair
#print axioms Unfair01Structural.exists_three_ap_of_unfair
#print axioms Unfair01Structural.fair_of_threeAPFree_punctured
#print axioms Unfair01Structural.fair_of_natDegree_le_four
#print axioms Unfair01Structural.fair_of_natDegree_le_nine
#print axioms Unfair01Structural.large_gap_tail_reduction
#print axioms Unfair01Structural.large_gap_unconditional
#print axioms Unfair01Probabilistic.mathoverflow_339137_probabilistic_iff
