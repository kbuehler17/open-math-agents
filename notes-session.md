# mo-512896 working notes (pencil-and-paper, not Lean-checked)

Target: space X with (A,B compact => A∩B compact) and compact K_n with ⋂K_n not compact.

Established:
1. For every non-compact B, F_B = {S ⊆ X\B : B∪S compact} is closed under ∩.
   Hence: B∪{x}, B∪{y} compact with x≠y outside B  =>  B compact.
2. No Alexandrov (up-set) space works.
3. "compact iff finite or cofinite" is impossible (Baire on the Stone remainder).
4. With E=⋂K_n, P=X\E: Hit_B={S: S meets Λ_W for all bad ultrafilters W∋B} must be ∩-closed,
   i.e. the upward closure of {Λ_W} is the positive sets of an ideal I on P (prime condition).
5. Members Λ of that family are closed compact; if singletons are in I, a countable Λ is
   impossible (diagonal chain C_{n+1} ⊆ C_n \ {y_n} of closed positive sets has empty ∩).
   So limit sets must be uncountable, I not σ-complete.
Failed designs: columns over a discrete set; Stone × tail / Stone × cofinite; βN minus a
countable set; ω1 with order topology; cardinality-only topologies (all hereditary).
Pending elsewhere: PR 149515 (reduction via weak P-points, existence step left open).

## Session 2 additions
6. THEOREM A (new, pencil-and-paper): for a proper free filter F on a set P there is NO topology
   on P whose compact sets are exactly Fin ∪ F.
   Proof: P ∈ F compact. Infinite closed sets are compact hence in F; call the family D; it is
   closed under finite ∩. G = ⋂D is closed. If G is finite: for U = P\G ∈ F, {C∩U : C∈D} has FIP
   in compact U, so G∩U ≠ ∅, contradiction. If G is infinite: every infinite S ⊆ G is compact
   (every infinite closed set contains G ⊇ S), so two disjoint infinite subsets of G are both
   in F, contradiction.
   Consequence: the tempting reduction "find a topology with compact = Fin ∪ ultrafilter, then
   take K_n = U_n ∪ E0" is dead.
7. Normalisation: WLOG X = K_1 compact and every K_n dense in X (iterate X := ⋂ cl(K_n)).
8. For a bad open cover 𝒰 of E (no finite subcover), G = X \ ⋃𝒰 is a nonempty closed compact set
   disjoint from E, G∩K_n compact nonempty decreasing with empty intersection, and every compact
   A ⊇ E meets G.
9. "Fibre" designs (P = Bad × ℕ, each bad ultrafilter W converging to all of its fibre) always
   admit two disjoint compactifiers (even levels / odd levels, or ring k / ring k+1).
Open: neither a construction nor a general impossibility proof.
