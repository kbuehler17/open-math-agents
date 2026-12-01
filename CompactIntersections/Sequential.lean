import CompactIntersections.Trap

/-!
# Sequences

Assume pairwise intersections of compact sets are compact and `E = ⋂ i, K i` with `K i` compact.
If every sequence in `E` has a subsequence converging in the space, then `E` is countably
compact: an increasing sequence of open sets covering `E` has a member containing `E`.
-/

open Set Filter Topology

namespace CompactIntersections

variable {X : Type*} [TopologicalSpace X]

theorem exists_subset_of_monotone_open_cover_iInter
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (hseq : ∀ x : ℕ → X, (∀ k, x k ∈ ⋂ i, K i) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, Tendsto (x ∘ φ) atTop (𝓝 y))
    (U : ℕ → Set X) (hUo : ∀ k, IsOpen (U k)) (hUmono : Monotone U)
    (hcover : ⋂ i, K i ⊆ ⋃ k, U k) :
    ∃ k, ⋂ i, K i ⊆ U k := by
  classical
  by_contra hno
  push Not at hno
  have hpick : ∀ k, ∃ z, z ∈ ⋂ i, K i ∧ z ∉ U k := fun k => not_subset.1 (hno k)
  choose x hxE hxU using hpick
  obtain ⟨φ, hφ, y, hlim⟩ := hseq x hxE
  -- no member of the subsequence with index beyond `m` lies in `U m`
  have hout : ∀ m j, m ≤ φ j → x (φ j) ∉ U m := fun m j hmj h =>
    hxU (φ j) (hUmono hmj h)
  by_cases hy : y ∈ ⋂ i, K i
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hcover hy)
    have hev : ∀ᶠ j in atTop, (x ∘ φ) j ∈ U m := hlim ((hUo m).mem_nhds hm)
    obtain ⟨j, hj⟩ := (hev.and (eventually_ge_atTop m)).exists
    exact hout m j (hj.2.trans (hφ.id_le j)) hj.1
  · have hcomp : IsCompact (range (x ∘ φ)) :=
      isCompact_range_of_tendsto_of_notMem_iInter hinter K hK (fun j => hxE (φ j)) hy hlim
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUo (by
      rintro _ ⟨j, rfl⟩
      exact hcover (hxE (φ j)))
    set m : ℕ := t.sup id with hm
    have hsub : range (x ∘ φ) ⊆ U m := by
      intro z hz
      obtain ⟨k, hkt, hzk⟩ := mem_iUnion₂.1 (ht hz)
      exact hUmono (Finset.le_sup (f := id) hkt) hzk
    exact hout m m (hφ.id_le m) (hsub ⟨m, rfl⟩)

end CompactIntersections
