import Mathlib

/-!
# First-countable spaces

In a first-countable space in which the intersection of any two compact sets is compact,
the intersection of every nonempty family of compact sets is compact. In particular a
counterexample to MathOverflow question 512896 cannot be first-countable.
-/

open Set Filter Topology

namespace CompactIntersections

variable {X : Type*} [TopologicalSpace X]

/-- In a first-countable space where pairwise intersections of compact sets are compact, the
intersection of any nonempty family of compact sets is compact. -/
theorem isCompact_iInter_of_firstCountable [FirstCountableTopology X]
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} [Nonempty ι] (K : ι → Set X) (hK : ∀ i, IsCompact (K i)) :
    IsCompact (⋂ i, K i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set E : Set X := ⋂ i, K i with hE
  by_contra hEc
  rw [isCompact_iff_ultrafilter_le_nhds] at hEc
  push Not at hEc
  obtain ⟨W, hWE, hWno⟩ := hEc
  have hEW : E ∈ W := le_principal_iff.1 hWE
  have hEK0 : E ⊆ K i₀ := iInter_subset K i₀
  -- `W` has a limit `p` in `K 0`, necessarily outside `E`
  obtain ⟨p, -, hWp⟩ := (isCompact_iff_ultrafilter_le_nhds.1 (hK i₀)) W
    (le_principal_iff.2 (mem_of_superset hEW hEK0))
  have hpE : p ∉ E := fun h => hWno p h hWp
  obtain ⟨n, hpn⟩ : ∃ n, p ∉ K n := by
    by_contra hno
    push Not at hno
    exact hpE (mem_iInter.2 hno)
  obtain ⟨V, hV⟩ := (𝓝 p).exists_antitone_basis
  have hVW : ∀ j, V j ∈ W := fun j => hWp (hV.mem j)
  -- every point of `E` has an open neighbourhood not in `W`
  have hO : ∀ y, y ∈ E → ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ O ∉ W := by
    intro y hy
    have h1 : ¬ (↑W : Filter X) ≤ 𝓝 y := hWno y hy
    rw [le_def] at h1
    push Not at h1
    obtain ⟨S, hS, hSW⟩ := h1
    obtain ⟨O, hOS, hOo, hyO⟩ := mem_nhds_iff.1 hS
    exact ⟨O, hOo, hyO, fun h => hSW (mem_of_superset h hOS)⟩
  choose! O hOo hyO hOW using hO
  -- build the sequence
  obtain ⟨f, hfP, hfr⟩ := exists_seq_of_forall_finset_exists
    (fun a : ℕ × X => a.2 ∈ E ∧ a.2 ∈ V a.1)
    (fun a b : ℕ × X => a.1 < b.1 ∧ b.2 ∉ O a.2)
    (by
      intro s hs
      set j : ℕ := s.sup (fun a => a.1) + 1 with hj
      have hmem : (V j ∩ E) ∩ ⋂ a ∈ s, (O a.2)ᶜ ∈ W := by
        refine inter_mem (inter_mem (hVW j) hEW) ?_
        refine (biInter_finset_mem s).2 fun a ha => ?_
        exact Ultrafilter.compl_mem_iff_notMem.2 (hOW a.2 (hs a ha).1)
      obtain ⟨y, hy⟩ := W.neBot.nonempty_of_mem hmem
      refine ⟨(j, y), ⟨hy.1.2, hy.1.1⟩, fun a ha => ⟨?_, ?_⟩⟩
      · have : a.1 ≤ s.sup (fun a => a.1) := Finset.le_sup (f := fun a : ℕ × X => a.1) ha
        omega
      · exact mem_iInter₂.1 hy.2 a ha)
  set y : ℕ → X := fun k => (f k).2 with hy
  have hyE : ∀ k, y k ∈ E := fun k => (hfP k).1
  have hidx : StrictMono fun k => (f k).1 :=
    strictMono_nat_of_lt_succ fun k => (hfr k (k + 1) (Nat.lt_succ_self k)).1
  have hyV : ∀ k, y k ∈ V k := fun k => hV.antitone (hidx.id_le k) (hfP k).2
  have hlim : Tendsto y atTop (𝓝 p) := hV.tendsto hyV
  have hcomp : IsCompact (insert p (range y)) := hlim.isCompact_insert_range
  have hD : IsCompact (range y) := by
    have h := hinter _ _ hcomp (hK n)
    have heq : insert p (range y) ∩ K n = range y := by
      ext z
      constructor
      · rintro ⟨hz | hz, hzK⟩
        · exact absurd (hz ▸ hzK) hpn
        · exact hz
      · rintro ⟨k, rfl⟩
        exact ⟨Or.inr ⟨k, rfl⟩, mem_iInter.1 (hyE k) n⟩
    rwa [heq] at h
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover (fun k => O (y k)) (fun k => hOo _ (hyE k))
    (by rintro _ ⟨k, rfl⟩; exact mem_iUnion.2 ⟨k, hyO _ (hyE k)⟩)
  set m : ℕ := t.sup id + 1 with hm
  obtain ⟨k, hkt, hmk⟩ := mem_iUnion₂.1 (ht ⟨m, rfl⟩)
  have hkm : k < m := by
    have : k ≤ t.sup id := Finset.le_sup (f := id) hkt
    omega
  exact (hfr k m hkm).2 hmk

/-- Sequence version. -/
theorem isCompact_iInter_nat_of_firstCountable [FirstCountableTopology X]
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n)) : IsCompact (⋂ n, K n) :=
  isCompact_iInter_of_firstCountable hinter K hK

/-- No first-countable space satisfies both conditions of MathOverflow question 512896. -/
theorem not_exists_counterexample_of_firstCountable [FirstCountableTopology X] :
    ¬ ((∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B)) ∧
      ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ¬ IsCompact (⋂ n, K n)) := by
  rintro ⟨hinter, K, hK, hnot⟩
  exact hnot (isCompact_iInter_of_firstCountable hinter K hK)

end CompactIntersections
