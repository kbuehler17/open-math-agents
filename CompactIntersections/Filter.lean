import Mathlib

/-!
# No topology has compact sets exactly "finite sets or members of a free filter"

Let `F` be a proper filter on `P` containing every cofinite set. Then no topology on `P`
has the property that a set is compact iff it is finite or belongs to `F`.

Also: if pairwise intersections of compact sets are compact, a set with two distinct
one-point compactifications inside the space is already compact.
-/

open Set Filter Topology

namespace CompactFilter

variable {P : Type*}

/-- No topology has compact sets exactly the finite sets and the members of a proper filter
containing all cofinite sets. -/
theorem no_topology_compact_iff_finite_or_mem
    (F : Filter P) [F.NeBot] (hfree : ∀ s : Set P, s.Finite → sᶜ ∈ F)
    [TopologicalSpace P] :
    ¬ (∀ s : Set P, IsCompact s ↔ s.Finite ∨ s ∈ F) := by
  intro h
  have hcompact : CompactSpace P := ⟨(h univ).2 (Or.inr univ_mem)⟩
  -- every infinite closed set is in `F`
  have hD : ∀ C : Set P, IsClosed C → C.Infinite → C ∈ F := by
    intro C hC hinf
    rcases (h C).1 hC.isCompact with hfin | hmem
    · exact absurd hfin hinf
    · exact hmem
  -- every infinite compact set is in `F`
  have hK : ∀ S : Set P, IsCompact S → S.Infinite → S ∈ F := by
    intro S hS hinf
    rcases (h S).1 hS with hfin | hmem
    · exact absurd hfin hinf
    · exact hmem
  set D : Set (Set P) := {C | IsClosed C ∧ C.Infinite} with hDdef
  set G : Set P := ⋂₀ D with hGdef
  have hGclosed : IsClosed G := isClosed_sInter fun C hC => hC.1
  by_cases hGfin : G.Finite
  · -- `U = Gᶜ ∈ F` is compact but the closed sets in `D` have the FIP on it
    have hU : Gᶜ ∈ F := hfree G hGfin
    have hUc : IsCompact (Gᶜ) := (h _).2 (Or.inr hU)
    have hempty : Gᶜ ∩ ⋂ C : D, (C : Set P) = ∅ := by
      rw [← sInter_eq_iInter]
      exact compl_inter_self G
    obtain ⟨u, hu⟩ := hUc.elim_finite_subfamily_closed (fun C : D => (C : Set P))
      (fun C => C.2.1) hempty
    have hmem : Gᶜ ∩ ⋂ C ∈ u, (C : Set P) ∈ F := by
      refine inter_mem hU ?_
      exact (biInter_finset_mem u).2 fun C _ => hD C C.2.1 C.2.2
    rw [hu] at hmem
    exact (NeBot.ne ‹_›) (empty_mem_iff_bot.1 hmem)
  · -- `G` is infinite: every infinite subset of `G` is compact
    have hGinf : G.Infinite := hGfin
    have hsub : ∀ S : Set P, S ⊆ G → S.Infinite → IsCompact S := by
      intro S hSG hSinf
      rw [isCompact_iff_finite_subfamily_closed]
      intro ι t htc hSt
      -- some `t i` is finite, otherwise all contain `G ⊇ S`
      have hex : ∃ i, (t i).Finite := by
        by_contra hno
        push Not at hno
        obtain ⟨x, hx⟩ := hSinf.nonempty
        have : x ∈ S ∩ ⋂ i, t i := by
          refine ⟨hx, mem_iInter.2 fun i => ?_⟩
          have hmemD : t i ∈ D := ⟨htc i, hno i⟩
          exact (sInter_subset_of_mem hmemD) (hSG hx)
        rw [hSt] at this
        exact this
      obtain ⟨i0, hi0⟩ := hex
      have hfinSt : (S ∩ t i0).Finite := hi0.subset inter_subset_right
      -- each point of `S ∩ t i0` is excluded by some `t i`
      have hchoice : ∀ x ∈ S ∩ t i0, ∃ i, x ∉ t i := by
        intro x hx
        by_contra hno
        push Not at hno
        have : x ∈ S ∩ ⋂ i, t i := ⟨hx.1, mem_iInter.2 hno⟩
        rw [hSt] at this
        exact this
      have : Nonempty ι := ⟨i0⟩
      choose! f hf using hchoice
      classical
      refine ⟨insert i0 (hfinSt.toFinset.image f), ?_⟩
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
      intro hxS hall
      have hx0 : x ∈ t i0 := hall i0 (Finset.mem_insert_self _ _)
      have hxm : x ∈ S ∩ t i0 := ⟨hxS, hx0⟩
      have hfx : f x ∈ insert i0 (hfinSt.toFinset.image f) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (hfinSt.mem_toFinset.2 hxm))
      exact hf x hxm (hall (f x) hfx)
    -- two disjoint infinite subsets of `G`
    let e := hGinf.natEmbedding G
    let A : Set P := range fun n : ℕ => (e (2 * n) : P)
    let B : Set P := range fun n : ℕ => (e (2 * n + 1) : P)
    have hAG : A ⊆ G := by rintro _ ⟨n, rfl⟩; exact (e (2 * n)).2
    have hBG : B ⊆ G := by rintro _ ⟨n, rfl⟩; exact (e (2 * n + 1)).2
    have hAinf : A.Infinite := by
      apply infinite_range_of_injective
      intro m n hmn
      have := e.injective (Subtype.ext hmn)
      omega
    have hBinf : B.Infinite := by
      apply infinite_range_of_injective
      intro m n hmn
      have := e.injective (Subtype.ext hmn)
      omega
    have hAB : A ∩ B = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨m, rfl⟩ ⟨n, hn⟩
      have := e.injective (Subtype.ext hn)
      omega
    have hAF : A ∈ F := hK A (hsub A hAG hAinf) hAinf
    have hBF : B ∈ F := hK B (hsub B hBG hBinf) hBinf
    have : A ∩ B ∈ F := inter_mem hAF hBF
    rw [hAB] at this
    exact (NeBot.ne ‹_›) (empty_mem_iff_bot.1 this)

/-- If pairwise intersections of compact sets are compact, then a set admitting two distinct
one-point compact extensions is itself compact. -/
theorem isCompact_of_two_point_extensions {X : Type*} [TopologicalSpace X]
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {B : Set X} {x y : X} (hxy : x ≠ y) (hx : x ∉ B)
    (hBx : IsCompact (insert x B)) (hBy : IsCompact (insert y B)) : IsCompact B := by
  have h := hinter _ _ hBx hBy
  have heq : insert x B ∩ insert y B = B := by
    ext z
    simp only [mem_inter_iff, mem_insert_iff]
    constructor
    · rintro ⟨rfl | hz, hz'⟩
      · rcases hz' with h1 | h1
        · exact absurd h1 hxy
        · exact absurd h1 hx
      · exact hz
    · intro hz
      exact ⟨Or.inr hz, Or.inr hz⟩
  rwa [heq] at h

end CompactFilter
