import WalshRemainder

/-!
# Diameter parity of unlabelled free trees

The counts in the main statement are cardinalities of the finite sets of
vertex- and edge-centred codes defined in CodeTotal.lean. A rooted tree is
a multiset of rooted branches. The central-vertex encoding keeps exactly
the trees with two or more longest branches (plus the singleton), and the
central-edge encoding keeps unordered pairs of equal-height rooted trees.

The proof of the counting theorem uses no diameter distribution theorem.
The final transfer theorem has a hypothesis of weak convergence for the
unconditioned laws. Identifying that law with the Brownian continuum
random tree is Stufler's external scaling-limit theorem.
-/

#check Walsh.parity_ratio
#print axioms Walsh.parity_ratio
#print axioms Walsh.Otter.otter
#print axioms Walsh.residual_law
#print axioms Walsh.decor_squeeze
#check Walsh.recovered_remainder
#print axioms Walsh.recovered_remainder
#check Walsh.scaling_transfer
#print axioms Walsh.scaling_transfer

