# mo-512896 — agent 2 (impossibility direction): findings

Status in one line: **no full impossibility proof.** Proven: impossibility for several classes
(Theorems B, C, D below) and a sharp normal form / structure list for any counterexample.
Everything below is pencil-and-paper; each proof is complete unless marked UNPROVED.

Conventions. "Compact" = every open cover has a finite subcover (no separation). An ultrafilter
W on X "is on A" if A ∈ W. Λ_W := set of limits of W (always closed: a non-limit has an open
neighbourhood not in W, all of whose points are non-limits). A set A is compact iff every
ultrafilter on A has a limit in A.

## 0. Standing set-up ("an instance")

X satisfies (a); K_1 ⊇ K_2 ⊇ … compact (WLOG decreasing, by (a)); E = ⋂K_n not compact;
WLOG X = K_1 (compact subsets of a subspace are compact in X, so (a) is inherited by subspaces).
P := X∖E, P_n := K_n∖E (decreasing, ⋂P_n = ∅).
F := {S ⊆ P : E∪S compact}.  Bad := ultrafilters on E with no limit in E (nonempty).

**L1 (trap lemma).** If A is compact and A∩P_n = ∅ for some n, then A∩E is compact.
*Proof.* A∩K_n = A∩E, compact by (a). ∎

**L1'.** If A ⊆ E is not compact and S ⊆ X∖K_n is compact, there is an open V ⊇ S with A∖V not
compact. In particular (S = {p}) every p ∈ P has an open neighbourhood V with A∖V not compact.
*Proof.* If A∖V is compact for all open V ⊇ S then A∪S is compact (cover; finitely many members
cover S, call their union V; A∖V is compact). Then A is compact by L1. ∎

**L1''.** If S ⊆ X∖K_n is compact then every subset of E∩↑S is compact, where ↑S := ⋂{open ⊇ S}.
*Proof.* For A ⊆ E∩↑S, A∪S is compact (any open set ⊇ S contains A); apply L1. ∎

**L2.** F is closed under finite intersections; S ∈ F ⇒ S∩P_n ∈ F; ∅ ∉ F. Hence every S ∈ F
meets every P_n, is infinite, and is contained in no X∖K_n.
*Proof.* (E∪S)∩(E∪S') = E∪(S∩S'), (E∪S)∩K_n = E∪(S∩P_n); use (a). ∎

**L3.** For W ∈ Bad: Λ_W is nonempty, closed, ⊆ P, and meets every S ∈ F (so meets every P_n;
Λ_W∩K_n is a decreasing sequence of nonempty compact sets with empty intersection).

**L4.** If D ⊆ P meets every Λ_W (W ∈ Bad) and cl(D)∩P = D, then D ∈ F.
*Proof.* Ultrafilter U on E∪D. If E ∈ U: either U has a limit in E, or U is bad and has a limit
in Λ_U∩D. If D ∈ U: U has a limit (X compact), which lies in cl(D) ⊆ E∪D. ∎
Corollary: for every S meeting all Λ_W (in particular every S ∈ F), cl(S)∩P ∈ F.

## 1. Normal form

**N1 (T0).** If an instance exists, a T0 instance exists.
*Proof.* q : X → X_0 the Kolmogorov quotient. Open sets of X are q-saturated, so A is compact iff
q(A) is compact iff q⁻¹q(A) is compact; hence X_0 satisfies (a) and K'_n := q⁻¹q(K_n) are compact
decreasing. E' := ⋂K'_n = [E] ∪ Q, where [E] = q⁻¹q(E) and Q is the union of the classes that
meet every K_n but miss E. Suppose E' is compact. If Q = ∅, q(E) = q(E') is compact, so E is
compact. If Q ≠ ∅: each class c ⊆ Q meets every P_n and ⋂P_n = ∅, so c is infinite; choose two
disjoint selectors Q', Q'' of the classes in Q. q(E∪Q') = q(E') = q(E∪Q''), so E∪Q', E∪Q'' are
compact with intersection E — contradiction with (a). So E' is not compact and (X_0, q(K_n)) is
an instance. ∎

**N2 (points of P closed).** In a compact T0 space Y every nonempty closed set contains a closed
point (Zorn gives a minimal nonempty closed set M; cl{x} = M for all x ∈ M, so M is a singleton).
Hence every ultrafilter has a closed point as a limit and **every superset of Y_c (the set of
closed points) is compact**. So E∪X_c is compact, and (E∪X_c, K_n∩(E∪X_c)) is an instance in
which every point of P is a closed point of the space. (So P is a T1 subspace and X∖{p} is open.)

**N3 (E dense).** Replace X by cl(E) (closed, so K_n∩cl(E) is compact).

**N4 (minimal transversal).** Let 𝒟 := {D ⊆ P : cl(D)∩P = D, D meets every Λ_W}.
By L4 𝒟 ⊆ F; by L2+L3, 𝒟 is closed under finite intersections. For any subfamily {D_i} and bad W
the sets Λ_W∩D_i = Λ_W∩cl(D_i) are closed in X with the finite intersection property, so
⋂_i D_i meets Λ_W. Hence **G := ⋂𝒟 ∈ 𝒟**: there is a least relatively closed subset of P meeting
all limit sets of bad ultrafilters, E∪G is compact, and G ⊆ cl(S) for every S ∈ F (L4 Cor.).
Replace X by E∪G (K_n∩(E∪G) compact by (a)). Bad is unchanged, Λ_W becomes Λ_W∩G ≠ ∅.

After N1–N4 (they are compatible in this order: T0, "points of P closed", "E dense" pass to the
subspaces used) we have:

> **Normal form (NF).** X compact T0, E dense, every point of P closed in X, and
> (i) the only relatively closed subset of P meeting all Λ_W is P;
> (ii) every S ∈ F is dense in P (in particular every P_n is dense in P, so X∖K_n has empty
>      interior relative to P);
> (iii) every nonempty relatively open subset of P contains a whole limit set Λ_W of some bad W.

Side remark (was hint 1): the special case "⋂_n cl(P_n) meets every Λ_W" already shows that the
P_n cannot be relatively closed in P: otherwise Λ_W∩P_n would be a decreasing sequence of
nonempty closed sets with empty intersection in a compact space.

**N5 (T1 dichotomy).** Let X be T0 with P ⊆ X_c and E_c := E∩X_c.
 (1) If E_c is not compact, then X_c = E_c∪P with K_n∩X_c is a **T1 instance**.
 (2) If E_c is compact, there is an open O ⊇ E_c with E∖O not compact (else E would be compact),
     and X∖O is an instance in which **no point of E is closed**, P is a set of closed points,
     and every x ∈ E has a point of P in cl{x}; then E = ⋃_{p∈P}(E∩↑p) with every E∩↑F
     (F ⊆ P finite) hereditarily compact (L1'').
So: either a T1 counterexample exists, or one of the very non-T1 type (2). I could not exclude
either type.

## 2. Classes where impossibility is PROVED

**Theorem C (countable character).** In an instance, no bad ultrafilter has a limit in a compact
set S ⊆ X∖K_n (some n) that has a countable outer neighbourhood base in X (open V_1 ⊇ V_2 ⊇ … ⊇ S
such that every open set ⊇ S contains some V_j). In particular no limit of a bad ultrafilter has
a countable neighbourhood base.
*Proof.* Let W be bad with a limit p ∈ S. Then V_j ∈ W, so V_j∩E ∈ W. Every y ∈ E is a non-limit
of W, so has an open O ∋ y with O ∉ W. Recursively pick
y_k ∈ (V_k∩E)∖(O_1∪…∪O_{k-1}) (this set is in W, so nonempty) and open O_k ∋ y_k, O_k ∉ W.
D := {y_k}. D∪S is compact: finitely many members of a cover cover S, their union contains some
V_j ⊇ {y_k : k ≥ j}. S∩K_n = ∅, so D is compact (L1). But {O_k} covers D and
y_{m+1} ∉ O_1∪…∪O_m. Contradiction. ∎

**Corollary C1.** If every point of X∖E (equivalently: of X∖⋂K_n) has a countable neighbourhood
base, then ⋂K_n is compact. In particular **(a) ⇒ countable intersections of compact sets are
compact in every first-countable space** (hence in every second-countable space). Only one bad
ultrafilter with one limit of countable character is needed for the contradiction.
(Proof: X=K_1 compact, so a bad W has a limit, which lies in P.)

**Theorem B (Baire).** In an instance, if every X∖K_n is a countable union of compact sets
(e.g. X∖E countable), then E is countably compact.
*Proof.* If not, there are open U_1 ⊆ U_2 ⊆ … covering E with x_k ∈ E∖U_k. D := {x_k} is infinite
and U_k∩D is finite, so no free ultrafilter on D has a limit in E: D* ⊆ Bad (D* = free
ultrafilters on the countable set D, a compact Hausdorff space ≅ ω*). For compact S ⊆ X∖K_n put
B_S := {V ∈ D* : Λ_V∩S ≠ ∅}. B_S is closed in D* (if V ∉ B_S, finitely many open non-members of V
cover S; their union O gives the neighbourhood {V' : O ∉ V'}). B_S is nowhere dense: if A* ⊆ B_S
for an infinite A ⊆ D, then A∪S is compact (finitely many cover members cover S, union O; A∖O is
finite, else a free ultrafilter on A∖O has no limit in S); so A is compact by L1, impossible since
{U_k} covers A with U_k∩A finite. P = ⋃_n(X∖K_n) is a countable union of such S and every V ∈ D*
has a limit in P, so D* is a countable union of closed nowhere dense sets, contradicting the
Baire category theorem. ∎

**Corollary B1.** If E is Lindelöf and each X∖K_n is σ-compact, then E is compact. In particular
**no countable space is a counterexample** (more generally: E Lindelöf and X∖E countable).
Quantitative form: if E is not countably compact, P cannot be covered by fewer than n(ω*) compact
sets each missing some K_n (n(ω*) = Novák number; n(ω*) ≥ ℵ_2 is the Balcar–Pelant–Simon theorem,
quoted from memory, NOT re-verified here; "uncountably many" is what the proof above gives).

**Theorem D (sequences).** In an instance, if every sequence in E has a subsequence converging in
X (e.g. X sequentially compact; X T1 and sequential), then E is countably compact; if moreover E
is Lindelöf, E is compact.
*Proof.* With U_k, x_k as above: a convergent subsequence x_{k_j} → y has y ∉ E (y ∈ U_k would
force x_i ∈ U_k for infinitely many i > k). So y ∈ P, {x_{k_j}}∪{y} is compact, y ∉ K_n for some n,
and by L1 the infinite set {x_{k_j}} ⊆ D is compact — impossible as before. (T1 sequential compact
⇒ sequentially compact: if (x_k) had no convergent subsequence, pass to an injective subsequence
with range A; every B ⊆ A is sequentially closed, hence closed, so A is infinite closed discrete.) ∎

Not obtained: T1 spaces in general; sequential spaces beyond Theorem D; "X∖E countable" beyond
"E must be countably compact and non-Lindelöf, and every limit of a bad ultrafilter has
uncountable character".

## 3. Further structure every counterexample must have

**S1 (irreducible self-convergent core).** For any ultrafilter U let 𝒮_U := {compact S ∈ U}. By
(a), {Λ_U∩S : S ∈ 𝒮_U} is a filter base of nonempty compact sets (U restricted to S∩S' has a
limit in S∩S'). Start with V_0 = W ∈ Bad; let V_{α+1} be any ultrafilter containing
{Λ_{V_α}}∪{Λ_{V_α}∩S : S ∈ 𝒮_{V_α}}; at limits take an ultrafilter containing all 𝒮_{V_α} and all
Λ_{V_α} (finite intersection property: finitely many of these sets all belong to one V_{γ+1}).
Then 𝒮_{V_α} increases and Λ_{V_α} is a decreasing chain of nonempty closed sets, so
Λ_{V_{α+1}} = Λ_{V_α} for some α. Result:

> there are a nonempty closed Λ ⊆ Λ_W ⊆ P and an ultrafilter V with Λ ∈ V, Λ_V = Λ, K_n ∈ V for
> all n, and F ⊆ V (since E∪S ∈ 𝒮_W ⊆ 𝒮_V and P ∈ V).

Consequences: V contains every nonempty relatively open subset of Λ, so **Λ is irreducible**
(and T1, infinite in NF); for every compact S ∈ V (e.g. S = E∪S', S' ∈ F; S = K_n) the set S∩Λ is
compact and **dense in Λ**; these dense compact sets form a filter base with empty intersection.
So Λ looks like an infinite set with the cofinite topology carrying the tails as compact dense
sets — this part is consistent and gives no contradiction by itself.

**S2 (transversality is not enough; second-order bad ultrafilters).** There is T ⊆ P that meets
every S ∈ F but contains no Λ_W. *Proof.* Otherwise put C_1 = Λ_{W_1}; C_k∩P_{k+1} meets every
S ∈ F (as S∩P_{k+1} ∈ F meets C_k), so contains some C_{k+1} = Λ_{W_{k+1}}: a decreasing sequence
of nonempty closed sets with empty intersection. ∎ Hence S := P∖T meets every Λ_W but E∪S is not
compact: there is an ultrafilter on S ⊆ P all of whose limits lie in P∖S. So non-compactness of
candidate compactifiers must be produced by ultrafilters living on P, not on E. In particular P
is not Noetherian, and "every limit-set transversal compactifies E" designs are impossible.

**S3.** No finite set and no subset of any X∖K_n is in F; for non-compact B ⊆ X at most one
point x ∉ B has B∪{x} compact (hint 2, verified). For each finite Φ ⊆ P there is a bad W with
Λ_W∩Φ = ∅.

**S4.** Closed sets Y with Y∩E non-compact form the complement of an ideal of closed sets and
have no minimal element (if Y were minimal, every bad ultrafilter on Y∩E would contain every
open set meeting Y, hence converge to a point of Y∩E).

Summary of the shape forced on a counterexample (in NF): compact, T0, not first countable at any
limit of a bad ultrafilter, uncountable (or E non-Lindelöf); P = X∖E is a T1 set of closed points
in which every nonempty open set contains a full limit set Λ_W; all compactifiers of E are dense
in P and form a filter base with empty intersection, contained in an ultrafilter V that converges
to exactly the points of an irreducible closed Λ ⊆ P; and there are thin transversals of the Λ_W
that fail to compactify E because of ultrafilters on P converging only outside them.

## 4. Where the impossibility proof stops

Every contradiction above comes from one mechanism: produce a compact A with A∩E non-compact and
A∩P ⊆ X∖K_n (L1), or a decreasing sequence of nonempty closed sets with empty intersection.
To use L1 one needs a non-compact D ⊆ E and a compact S ⊆ X∖K_n with D∖V compact for every open
V ⊇ S ("D converges to S modulo compact sets"). Countable character (Thm C) or Baire category
(Thm B) supply such D. In general the neighbourhood filter of S traced on E need not have a
non-compact pseudo-intersection, and I found no substitute. The hypothetical space is therefore
one where, for every bad W and every p ∈ Λ_W, the trace on E of the neighbourhood filter of p has
only hereditarily-small pseudo-intersections (L1'), i.e. a "non-P-point-like" convergence at
every point of P, with P itself as in §3.

I am NOT convinced either way. The structure in §3 is internally consistent as far as I can see
(the notes' "fibre" and Noetherian designs violate S2/NF(ii), which explains their failure), so
an example is not excluded; any example must be non-first-countable at P and uncountable.

## 5. Steps to double-check

* N1 (T0 quotient) uses the axiom of choice for the two disjoint selectors — fine in ZFC.
* N4/NF: the compatibility of the reductions was checked in the order T0 → E∪X_c → cl(E) → E∪G;
  after the last step points of P are still closed in X, but E may acquire new closed points
  (irrelevant for NF, relevant if one wants to combine NF with N5(2) — NOT claimed).
* The bound n(ω*) ≥ ℵ_2 is quoted, not proved.
* Hints 5 and 6 of the notes (Theorem A, Stone-remainder Baire arguments) were not re-derived
  beyond what Theorem B covers; hint 3 and hint 4 are verified (L3, and G = X∖⋃𝒰 is a closed set
  containing Λ_W for any bad W avoiding the cover).
