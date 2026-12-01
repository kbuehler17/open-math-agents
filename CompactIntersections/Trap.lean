import Mathlib

/-!
# The trap lemma

Assume pairwise intersections of compact sets are compact and let `E = ⋂ i, K i` for compact
`K i`. A compact set that meets `K n` only inside `E` has compact trace on `E`. Consequently a
sequence in `E` converging to a point outside `E` has compact range.
-/

open Set Filter Topology

namespace CompactIntersections

variable {X : Type*} [TopologicalSpace X]

/-- If `A` is compact and `A ∩ K n ⊆ E = ⋂ i, K i`, then `A ∩ E` is compact. -/
theorem isCompact_inter_iInter_of_inter_subset
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    {A : Set X} (hA : IsCompact A) (n : ι) (h : A ∩ K n ⊆ ⋂ i, K i) :
    IsCompact (A ∩ ⋂ i, K i) := by
  have heq : A ∩ ⋂ i, K i = A ∩ K n := by
    ext z
    constructor
    · rintro ⟨hzA, hzE⟩
      exact ⟨hzA, mem_iInter.1 hzE n⟩
    · rintro ⟨hzA, hzK⟩
      exact ⟨hzA, h ⟨hzA, hzK⟩⟩
  rw [heq]
  exact hinter _ _ hA (hK n)

/-- A sequence in `E = ⋂ i, K i` that converges to a point outside `E` has compact range. -/
theorem isCompact_range_of_tendsto_of_notMem_iInter
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    {x : ℕ → X} {y : X} (hx : ∀ k, x k ∈ ⋂ i, K i) (hy : y ∉ ⋂ i, K i)
    (hlim : Tendsto x atTop (𝓝 y)) : IsCompact (range x) := by
  obtain ⟨n, hn⟩ : ∃ n, y ∉ K n := by
    by_contra hno
    push Not at hno
    exact hy (mem_iInter.2 hno)
  have hcomp : IsCompact (insert y (range x)) := hlim.isCompact_insert_range
  have h := isCompact_inter_iInter_of_inter_subset hinter K hK hcomp n (by
    rintro z ⟨hz | hz, hzK⟩
    · exact absurd (hz ▸ hzK) hn
    · obtain ⟨k, rfl⟩ := hz
      exact hx k)
  have heq : insert y (range x) ∩ ⋂ i, K i = range x := by
    ext z
    constructor
    · rintro ⟨hz | hz, hzE⟩
      · exact absurd (hz ▸ hzE) hy
      · exact hz
    · rintro ⟨k, rfl⟩
      exact ⟨Or.inr ⟨k, rfl⟩, hx k⟩
  rwa [heq] at h

end CompactIntersections

