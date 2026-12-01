import CompactIntersections.Trap

/-!
# Countable spaces

In a countable space in which the intersection of any two compact sets is compact, every
countable intersection of compact sets is compact.
-/

open Set Filter Topology

namespace CompactIntersections

variable {X : Type*} [TopologicalSpace X]

/-- If `A ⊆ E = ⋂ i, K i`, `s ∉ E`, and every open neighbourhood of `s` contains all but finitely
many points of `A`, then `A` is compact. -/
theorem isCompact_of_forall_open_diff_finite
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    {A : Set X} (hA : A ⊆ ⋂ i, K i) {s : X} (hs : s ∉ ⋂ i, K i)
    (h : ∀ O : Set X, IsOpen O → s ∈ O → (A \ O).Finite) : IsCompact A := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s ∉ K n := by
    by_contra hno
    push Not at hno
    exact hs (mem_iInter.2 hno)
  have hc : IsCompact (insert s A) := by
    rw [isCompact_iff_finite_subcover]
    intro κ V hVo hcov
    obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert s A))
    have hfin := h (V i0) (hVo i0) hi0
    have hpick : ∀ a ∈ A \ V i0, ∃ i, a ∈ V i := fun a ha =>
      mem_iUnion.1 (hcov (mem_insert_of_mem s ha.1))
    have : Nonempty κ := ⟨i0⟩
    choose! f hf using hpick
    refine ⟨insert i0 (hfin.toFinset.image f), ?_⟩
    rintro z (rfl | hz)
    · exact mem_iUnion₂.2 ⟨i0, Finset.mem_insert_self _ _, hi0⟩
    · by_cases hzV : z ∈ V i0
      · exact mem_iUnion₂.2 ⟨i0, Finset.mem_insert_self _ _, hzV⟩
      · have hzm : z ∈ A \ V i0 := ⟨hz, hzV⟩
        exact mem_iUnion₂.2 ⟨f z, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem f (hfin.mem_toFinset.2 hzm)), hf z hzm⟩
  have h1 := isCompact_inter_iInter_of_inter_subset hinter K hK hc n (by
    rintro z ⟨hz | hz, hzK⟩
    · exact absurd (hz ▸ hzK) hn
    · exact hA hz)
  have heq : insert s A ∩ ⋂ i, K i = A := by
    ext z
    constructor
    · rintro ⟨hz | hz, hzE⟩
      · exact absurd (hz ▸ hzE) hs
      · exact hz
    · intro hz
      exact ⟨mem_insert_of_mem s hz, hA hz⟩
  rwa [heq] at h1

/-- A set covered by an increasing sequence of open sets, each meeting it in a finite set, is
finite if compact. -/
theorem finite_of_isCompact_of_monotone_cover {A : Set X} (hA : IsCompact A)
    (U : ℕ → Set X) (hUo : ∀ k, IsOpen (U k)) (hUmono : Monotone U) (hcov : A ⊆ ⋃ k, U k)
    (hfin : ∀ k, (A ∩ U k).Finite) : A.Finite := by
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U hUo hcov
  have hsub : A ⊆ A ∩ U (t.sup id) := fun z hz => by
    obtain ⟨k, hkt, hzk⟩ := mem_iUnion₂.1 (ht hz)
    exact ⟨hz, hUmono (Finset.le_sup (f := id) hkt) hzk⟩
  exact (hfin _).subset hsub

/-- In a countable space where pairwise intersections of compact sets are compact, the
intersection of any nonempty family of compact sets is compact. -/
theorem isCompact_iInter_of_countable [Countable X]
    (hinter : ∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B))
    {ι : Type*} [Nonempty ι] (K : ι → Set X) (hK : ∀ i, IsCompact (K i)) :
    IsCompact (⋂ i, K i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set E : Set X := ⋂ i, K i with hE
  by_contra hEc
  rw [isCompact_iff_finite_subcover] at hEc
  push Not at hEc
  obtain ⟨κ, V, hVo, hVcov, hVno⟩ := hEc
  have hκ : Nonempty κ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    refine hVno ∅ fun z hz => ?_
    obtain ⟨i, -⟩ := mem_iUnion.1 (hVcov hz)
    exact (hne.false i).elim
  obtain ⟨g, hg⟩ := exists_injective_nat X
  have hc : ∀ y, y ∈ E → ∃ i, y ∈ V i := fun y hy => mem_iUnion.1 (hVcov hy)
  choose! c hcV using hc
  set U : ℕ → Set X := fun k => ⋃ y ∈ {y | y ∈ E ∧ g y ≤ k}, V (c y) with hU
  have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_biUnion fun y _ => hVo _
  have hUmono : Monotone U := by
    intro a b hab z hz
    obtain ⟨y, ⟨hyE, hya⟩, hzy⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨y, ⟨hyE, hya.trans hab⟩, hzy⟩
  have hUcov : E ⊆ ⋃ k, U k := fun y hy =>
    mem_iUnion.2 ⟨g y, mem_iUnion₂.2 ⟨y, ⟨hy, le_rfl⟩, hcV y hy⟩⟩
  have hUnot : ∀ k, ¬ E ⊆ U k := by
    intro k hsub
    have hfinS : {y | y ∈ E ∧ g y ≤ k}.Finite :=
      ((Set.finite_Iic k).preimage hg.injOn).subset fun y hy => hy.2
    refine hVno (hfinS.toFinset.image c) fun z hz => ?_
    obtain ⟨y, hyS, hzy⟩ := mem_iUnion₂.1 (hsub hz)
    exact mem_iUnion₂.2 ⟨c y, Finset.mem_image_of_mem c (hfinS.mem_toFinset.2 hyS), hzy⟩
  have hpick : ∀ k, ∃ z, z ∈ E ∧ z ∉ U k := fun k => not_subset.1 (hUnot k)
  choose x hxE hxU using hpick
  have hxout : ∀ m k, m ≤ k → x k ∉ U m := fun m k hmk h => hxU k (hUmono hmk h)
  set D : Set X := range x with hD
  have hDE : D ⊆ E := by rintro _ ⟨k, rfl⟩; exact hxE k
  have hDfin : ∀ A : Set X, A ⊆ D → ∀ m, (A ∩ U m).Finite := by
    intro A hAD m
    refine ((Set.finite_lt_nat m).image x).subset ?_
    rintro z ⟨hzA, hzU⟩
    obtain ⟨k, rfl⟩ := hAD hzA
    refine ⟨k, ?_, rfl⟩
    by_contra hk
    exact hxout m k (not_lt.1 hk) hzU
  have hDinf : D.Infinite := by
    intro hfin
    have := finite_of_isCompact_of_monotone_cover hfin.isCompact U hUo hUmono
      (hDE.trans hUcov) (hDfin D subset_rfl)
    obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hUo (hDE.trans hUcov)
    obtain ⟨k, hkt, hk⟩ := mem_iUnion₂.1 (ht ⟨t.sup id, rfl⟩)
    exact hxout k (t.sup id) (Finset.le_sup (f := id) hkt) hk
  have hF3 : ∀ A : Set X, A ⊆ D → A.Infinite → ∀ s, s ∉ E →
      ∃ O, IsOpen O ∧ s ∈ O ∧ (A \ O).Infinite := by
    intro A hAD hAinf s hs
    by_contra hno
    push Not at hno
    have hcA : IsCompact A := isCompact_of_forall_open_diff_finite hinter K hK
      (hAD.trans hDE) hs (fun O hO hsO => hno O hO hsO)
    exact hAinf (finite_of_isCompact_of_monotone_cover hcA U hUo hUmono
      ((hAD.trans hDE).trans hUcov) (hDfin A hAD))
  -- the recursion: at stage `k` remove a neighbourhood of the point numbered `k`, if outside `E`
  have hstepex : ∀ (k : ℕ) (A : Set X), ∃ A' : Set X, A' ⊆ A ∧
      (A ⊆ D → A.Infinite → A'.Infinite) ∧
      (A ⊆ D → A.Infinite → ∀ q, g q = k → q ∉ E → ∃ O, IsOpen O ∧ q ∈ O ∧ A' ∩ O = ∅) := by
    intro k A
    by_cases h : (A ⊆ D ∧ A.Infinite) ∧ ∃ q, g q = k ∧ q ∉ E
    · obtain ⟨⟨hAD, hAinf⟩, q, hqk, hqE⟩ := h
      obtain ⟨O, hOo, hqO, hinf⟩ := hF3 A hAD hAinf q hqE
      refine ⟨A \ O, sdiff_subset, fun _ _ => hinf, fun _ _ q' hq'k _ => ?_⟩
      have : q' = q := hg (hq'k.trans hqk.symm)
      subst this
      exact ⟨O, hOo, hqO, by ext z; simp⟩
    · refine ⟨A, subset_rfl, fun _ h2 => h2, fun hAD hAinf q hqk hqE => ?_⟩
      exact absurd ⟨⟨hAD, hAinf⟩, q, hqk, hqE⟩ h
  choose step hstep_sub hstep_inf hstep_sep using hstepex
  set A : ℕ → Set X := fun k => Nat.rec D (fun k B => step k B) k with hAdef
  have hAs : ∀ k, A (k + 1) = step k (A k) := fun k => rfl
  have hAinv : ∀ k, A k ⊆ D ∧ (A k).Infinite := by
    intro k
    induction k with
    | zero => exact ⟨subset_rfl, hDinf⟩
    | succ k ih =>
      rw [hAs]
      exact ⟨(hstep_sub k (A k)).trans ih.1, hstep_inf k (A k) ih.1 ih.2⟩
  have hAanti : Antitone A := antitone_nat_of_succ_le fun k => by
    rw [hAs]; exact hstep_sub k (A k)
  have hzex : ∀ k, ∃ z, z ∈ A k ∧ z ∉ U k := by
    intro k
    by_contra hno
    push Not at hno
    exact (hAinv k).2 ((hDfin (A k) (hAinv k).1 k).subset fun z hz => ⟨hz, hno z hz⟩)
  choose z hzA hzU using hzex
  have hzK : ∀ k, z k ∈ K i₀ := fun k =>
    mem_iInter.1 (hDE ((hAinv k).1 (hzA k))) i₀
  obtain ⟨q, -, hq⟩ : ∃ q ∈ K i₀, MapClusterPt q atTop z :=
    (hK i₀).exists_mapClusterPt (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hzK)))
  by_cases hqE : q ∈ E
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hUcov hqE)
    have hfreq : ∃ᶠ k in atTop, z k ∈ U m := hq.frequently ((hUo m).eventually_mem hm)
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (eventually_ge_atTop m)).exists
    exact hzU k (hUmono hk2 hk1)
  · obtain ⟨O, hOo, hqO, hdisj⟩ :=
      hstep_sep (g q) (A (g q)) (hAinv _).1 (hAinv _).2 q rfl hqE
    have hfreq : ∃ᶠ k in atTop, z k ∈ O := hq.frequently (hOo.eventually_mem hqO)
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually (eventually_ge_atTop (g q + 1))).exists
    have hzk : z k ∈ step (g q) (A (g q)) := by
      rw [← hAs]; exact hAanti hk2 (hzA k)
    have : z k ∈ step (g q) (A (g q)) ∩ O := ⟨hzk, hk1⟩
    rw [hdisj] at this
    exact this

/-- No countable space is a counterexample to MathOverflow question 512896. -/
theorem not_exists_counterexample_of_countable [Countable X] :
    ¬ ((∀ A B : Set X, IsCompact A → IsCompact B → IsCompact (A ∩ B)) ∧
      ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ¬ IsCompact (⋂ n, K n)) := by
  rintro ⟨hinter, K, hK, hnot⟩
  exact hnot (isCompact_iInter_of_countable hinter K hK)

end CompactIntersections
