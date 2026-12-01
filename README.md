# CompactIntersections

Lean 4 / Mathlib lemmas around the question (MathOverflow 512896):

> Is there a topological space in which the intersection of any two compact sets is compact,
> but some countable intersection of compact sets is not?

The question itself is open here. What is proved (no `sorry`, standard axioms only):

| Declaration | Statement |
|---|---|
| `CompactFilter.no_topology_compact_iff_finite_or_mem` | No topology has compact sets exactly "finite, or in `F`" for a proper filter `F` containing all cofinite sets. |
| `CompactFilter.isCompact_of_two_point_extensions` | If pairwise intersections of compact sets are compact and `B ∪ {x}`, `B ∪ {y}` are compact with `x ≠ y`, `x ∉ B`, then `B` is compact. |
| `CompactIntersections.isCompact_iInter_of_finite_extensions` | With pairwise intersections compact and `K` decreasing: if `⋂ K n` becomes compact after adding finitely many points of each `K n`, it is compact. |
| `CompactIntersections.isCompact_iInter_of_alexandrovDiscrete` | In an Alexandrov-discrete space with pairwise intersections compact, a decreasing sequence of compact sets has compact intersection. |
| `CompactIntersections.isCompact_iInter_of_firstCountable` | In a first-countable space with pairwise intersections compact, the intersection of any nonempty family of compact sets is compact. |
| `CompactIntersections.not_exists_counterexample_of_firstCountable` | Hence no first-countable space is a counterexample to the question. |
| `CompactIntersections.isCompact_inter_iInter_of_inter_subset` | Trap lemma: a compact set meeting some `K n` only inside `E = ⋂ K i` has compact trace on `E`. |
| `CompactIntersections.isCompact_range_of_tendsto_of_notMem_iInter` | A sequence in `E` converging to a point outside `E` has compact range. |
| `CompactIntersections.exists_subset_of_monotone_open_cover_iInter` | If every sequence in `E` has a convergent subsequence, then `E` is countably compact. |
| `CompactIntersections.isCompact_iInter_of_countable` | In a countable space with pairwise intersections compact, the intersection of any nonempty family of compact sets is compact. |
| `CompactIntersections.not_exists_counterexample_of_countable` | Hence no countable space is a counterexample. |

So a counterexample, if one exists, is uncountable, not first-countable and not Alexandrov-discrete.

Toolchain: Lean `v4.33.1`, Mathlib `v4.33.1`. Check with `lake build` then `lake env lean CheckAxioms.lean`.
