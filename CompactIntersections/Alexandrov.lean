import Mathlib

/-!
# Countable intersections of compact sets when pairwise intersections are compact

`isCompact_iInter_of_finite_extensions`: assume pairwise intersections of compact sets are
compact, `K` is a decreasing sequence, and for every `n` the intersection `E = ⋂ n, K n` becomes
compact after adding finitely many points of `K n`. Then `E` is compact.

`isCompact_iInter_of_alexandrovDiscrete`: in an Alexandrov-discrete space where pairwise
intersections of compact sets are compact, a decreasing sequence of compact sets has compact
intersection.
-/

open Set Filter Topology

namespace CompactIntersections

variable {X : Type*} [TopologicalSpace X]

theorem isCompact_iInter_of_finite_extensions
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    (K : ℕ → Set X) (hmono : Antitone K)
    (hfin : ∀ n, ∃ F : Set X, F.Finite ∧ F ⊆ K n ∧ IsCompact ((⋂ n, K n) ∪ F)) :
    IsCompact (⋂ n, K n) := by
  classical
  set E : Set X := ⋂ n, K n with hE
  obtain ⟨F₀, hF₀fin, -, hF₀c⟩ := hfin 0
  -- every point of `F₀` outside `E` leaves some `K m`
  have hleave : ∀ x, x ∉ E → ∃ m, x ∉ K m := by
    intro x hx
    by_contra hno
    push Not at hno
    exact hx (mem_iInter.2 hno)
  choose! g hg using hleave
  set m : ℕ := hF₀fin.toFinset.sup g with hm
  obtain ⟨F₁, -, hF₁sub, hF₁c⟩ := hfin m
  have hkey : (E ∪ F₀) ∩ (E ∪ F₁) = E := by
    ext z
    constructor
    · rintro ⟨hz0, hz1⟩
      by_contra hzE
      have hzF₀ : z ∈ F₀ := hz0.resolve_left hzE
      have hzF₁ : z ∈ F₁ := hz1.resolve_left hzE
      have hle : g z ≤ m := Finset.le_sup (hF₀fin.mem_toFinset.2 hzF₀)
      exact hg z hzE (hmono hle (hF₁sub hzF₁))
    · intro hz
      exact ⟨Or.inl hz, Or.inl hz⟩
  have := hinter _ _ hF₀c hF₁c
  rwa [hkey] at this

theorem isCompact_iInter_of_alexandrovDiscrete [AlexandrovDiscrete X]
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n)) (hmono : Antitone K) :
    IsCompact (⋂ n, K n) := by
  classical
  refine isCompact_iInter_of_finite_extensions hinter K hmono fun n => ?_
  obtain ⟨t, htK, hcover⟩ := (hK n).elim_nhds_subcover (fun x => nhdsKer {x})
    (fun x _ => isOpen_nhdsKer.mem_nhds (subset_nhdsKer (mem_singleton x)))
  refine ⟨↑t, t.finite_toSet, fun x hx => htK x hx, ?_⟩
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  have hpick : ∀ x ∈ t, ∃ i, x ∈ U i := fun x hx =>
    mem_iUnion.1 (hUcov (Or.inr hx))
  by_cases hι : Nonempty ι
  · choose! f hf using hpick
    refine ⟨t.image f, ?_⟩
    rintro z (hz | hz)
    · have hzK : z ∈ K n := mem_iInter.1 hz n
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcover hzK)
      have hsub : nhdsKer {x} ⊆ U (f x) :=
        (hUo (f x)).nhdsKer_subset.2 (singleton_subset_iff.2 (hf x hxt))
      exact mem_iUnion₂.2 ⟨f x, Finset.mem_image_of_mem f hxt, hsub hzx⟩
    · exact mem_iUnion₂.2 ⟨f z, Finset.mem_image_of_mem f hz, hf z hz⟩
  · refine ⟨∅, ?_⟩
    rintro z hz
    obtain ⟨i, -⟩ := mem_iUnion.1 (hUcov hz)
    exact (hι ⟨i⟩).elim

end CompactIntersections
