import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TerminalNeighborPathContainedInOtherTerminalPath
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_puncture_orbit_nearest_one_rank

Topic: graphs   Node: 1c021eb627ba

Provenance: helper lemma. A distance-one sufficient case of the nearest-terminal rank route for arXiv:2612.02091v1, Conjecture 4.4. This uses the actual count body of fixed_core_nearest_suffix_cut_kernel.

On a finite tree with at least three distinct marked leaves, assume deletions of two individual marked leaves give equal remaining hull sizes only when an automorphism carries the first leaf to the second. Then the distance-one nearest-terminal counts separate every invariant rational vertex weighting supported at neighbors of marked leaves. Only the empty early extension is needed.
-/

open SimpleGraph Finset

namespace PuncturedTerminal

noncomputable def span {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (S : Finset (Fin q)) : ℕ := (tree_metric_hull G (S.image t)).card

private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩

private theorem anchored_nonempty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hl : G.degree (t i)=1)
    (hx : G.Adj (t i) x) (S : Finset (Fin q)) (hi : i ∉ S) (hS : S.Nonempty) :
    TerminalCutDeck.anchoredHull G t x i S = span G t (insert i S) := by
  classical
  unfold TerminalCutDeck.anchoredHull span
  rw [rooted_hull G ht _ (t i) (mem_image_of_mem _ (mem_insert_self ..))]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_image,exists_exists_and_eq_and,
    core_interval_mem]
  constructor
  · intro h
    obtain ⟨j,hj,hz⟩ := h.elim
      (terminal_neighbor_path_contained_in_other_terminal_path G ht t i x hl hx S hi hS z) id
    exact ⟨j,mem_insert_of_mem hj,hz⟩
  · rintro ⟨j,hj,hz⟩
    rcases mem_insert.mp hj with rfl|hj
    · left
      rw [dist_self] at hz
      have h0 : G.dist (t j) z = 0 := by omega
      have he := ht.connected.dist_eq_zero_iff.mp h0
      rw [← he]; simp
    · exact Or.inr ⟨j,hj,hz⟩

private theorem anchored_empty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hx : G.Adj (t i) x) :
    TerminalCutDeck.anchoredHull G t x i ∅ = 2 := by
  classical
  have he : ((univ : Finset (Fin v)).filter fun z =>
       G.dist (t i) z + G.dist z x = G.dist (t i) x ∨
       ∃ j ∈ (∅ : Finset (Fin q)), G.dist (t i) z + G.dist z (t j) = G.dist (t i) (t j)) =
      coreMetricInterval G (t i) x := by ext z; simp [coreMetricInterval]
  unfold TerminalCutDeck.anchoredHull
  rw [he,core_interval_card G ht,dist_eq_one_iff_adj.mpr hx]

private theorem zero_history {I : Type*} [DecidableEq I] (U : Finset I) (H : Finset I → ℕ)
    (l u w : ℕ) (hu : H ∅=u) :
    TerminalCutDeck.nestedCount U H 0 l u w = ((U.powersetCard l).filter fun T => H T = w).card := by
  classical
  have he := TerminalCutDeck.nested_eq_extension U H 0 l u w
  have hf : ({∅} : Finset (Finset I)).filter (fun S => H S=u) = {∅} := by
    ext S; simp only [mem_filter,mem_singleton]; exact ⟨And.left,fun e => ⟨e,e ▸ hu⟩⟩
  simpa only [zero_add,TerminalCutDeck.extensionCount,powersetCard_zero,hf,sum_singleton,
    sdiff_empty,empty_union] using he

private theorem erase_image {I : Type*} [DecidableEq I] (U : Finset I) (hU : U.Nonempty) :
    U.powersetCard (U.card-1) = U.image (fun j => U.erase j) := by
  classical
  ext T
  simp only [mem_powersetCard,mem_image]
  constructor
  · rintro ⟨ht,hcard⟩
    have hc : (U \ T).card=1 := by rw [card_sdiff_of_subset ht,hcard]; have := card_pos.mpr hU; omega
    obtain ⟨j,hj⟩ := card_eq_one.mp hc
    have hj' : j ∈ U \ T := hj ▸ mem_singleton_self _
    refine ⟨j,(mem_sdiff.mp hj').1,?_⟩
    ext a
    constructor
    · intro ha
      by_contra hn
      have hm : a ∈ U \ T := mem_sdiff.mpr ⟨(mem_erase.mp ha).2,hn⟩
      exact (mem_erase.mp ha).1 (mem_singleton.mp (hj ▸ hm))
    · intro ha
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hj').2 (h ▸ ha),ht ha⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨erase_subset _ _,card_erase_of_mem hj⟩

private theorem puncture_row {q : ℕ} (hq : 3≤q) (i : Fin q) (H : Finset (Fin q) → ℕ)
    (h : Fin q → ℕ) (he : ∀ j, j ≠ i → H ((univ.erase i).erase j) = h j) (w : ℕ) :
    (((univ.erase i).powersetCard (q-2)).filter fun T => H T=w).card =
      ∑ j : Fin q, if j ≠ i ∧ h j=w then 1 else 0 := by
  classical
  let U := univ.erase i
  have hc : U.card=q-1 := by simp [U]
  have hu : U.Nonempty := card_pos.mp (by omega)
  have hec : q-2=U.card-1 := by omega
  rw [hec,erase_image U hu]
  have inject : Set.InjOn (fun j => U.erase j) U := by
    intro a ha b hb het
    by_contra hn
    have hh : a ∈ U.erase b := mem_erase.mpr ⟨hn,ha⟩
    change U.erase a = U.erase b at het
    rw [← het] at hh
    exact (notMem_erase _ _) hh
  have filt : (U.image (fun j => U.erase j)).filter (fun T => H T=w) =
      (U.filter (fun j => h j=w)).image (fun j => U.erase j) := by
    ext T
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hw⟩
      exact ⟨j,⟨hj,(he j (mem_erase.mp hj).1) ▸ hw⟩,rfl⟩
    · rintro ⟨j,⟨hj,hw⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,(he j (mem_erase.mp hj).1).trans hw⟩
  rw [filt,card_image_of_injOn (inject.mono (by intro x hx; exact (mem_filter.mp hx).1))]
  have hh : U.filter (fun j => h j=w) = univ.filter (fun j => j ≠ i ∧ h j=w) := by
    ext j; simp [U, and_assoc]
  rw [hh,card_eq_sum_ones,sum_filter]
  
end PuncturedTerminal

namespace PuncturedTerminal

private theorem fiber_zero {q : ℕ} (b : Fin q → ℚ) (h : Fin q → ℕ)
    (hb : ∑ i, b i=0)
    (hrow : ∀ w, ∑ i, b i * (∑ j : Fin q, if j ≠ i ∧ h j=w then (1 : ℚ) else 0)=0)
    (hconst : ∀ i j, h i=h j → b i=b j) : ∀ i,b i=0 := by
  classical
  intro i
  have hall (j : Fin q) : ∑ k : Fin q, (if j ≠ k then b k else 0) = -b j := by
    have hd := add_sum_erase univ b (mem_univ j)
    have he : ∑ k : Fin q, (if j ≠ k then b k else 0) = ∑ k ∈ univ.erase j, b k := by
      rw [← sum_filter]
      congr 1
      ext k; simp [ne_comm]
    rw [he,hb] at *
    linarith
  have hw := hrow (h i)
  simp_rw [mul_sum] at hw
  rw [sum_comm] at hw
  have hi (j : Fin q) : ∑ k : Fin q,b k * (if j ≠ k ∧ h j=h i then (1 : ℚ) else 0) =
      if h j=h i then -b i else 0 := by
    by_cases he : h j=h i
    · simp only [he, and_true, if_true, mul_ite, mul_one, mul_zero, hall, hconst j i he]
    · simp [he]
  simp_rw [hi] at hw
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_eq_zero] at hw
  have hc : 0 < (univ.filter (fun j => h j=h i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact neg_eq_zero.mp (hw.resolve_left (by exact_mod_cast hc.ne'))

private theorem transpose_row {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (t : Fin q ↪ Fin v) (N : Fin q → Fin v) (hN : ∀ i x,G.dist x (t i)=1 ↔ x=N i)
    (a : Fin v → ℚ) (l u w : ℕ) :
    ∑ x : Fin v, a x * (TerminalCutDeck.count G t x 1 0 l u w : ℚ) =
    ∑ i : Fin q, a (N i) * (TerminalCutDeck.nestedCount (univ.erase i)
      (TerminalCutDeck.anchoredHull G t (N i) i) 0 l u w : ℚ) := by
  classical
  unfold TerminalCutDeck.count
  simp only [Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (N i)]
  · simp only [(hN i (N i)).mpr rfl,if_true,TerminalCutDeck.nestedCount]
  · intro x hx hne
    simp [(hN i x).not.mpr hne]
  · simp

end PuncturedTerminal

open Finset SimpleGraph PuncturedTerminal in
theorem fixed_core_puncture_orbit_nearest_one_rank {v q : ℕ}
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hq : 3 ≤ q) (hl : ∀ i, G.degree (t i)=1)
    (horbit : ∀ i j, span G t (univ.erase i) = span G t (univ.erase j) →
      ∃ e : G ≃g G, e (t i)=t j)
    (a : Fin v → ℚ) (hinv : ∀ (e : G ≃g G) x, a (e x)=a x)
    (hsupport : ∀ x, a x ≠ 0 → ∃ i, G.dist x (t i)=1)
    (hw : ∀ l w, ∑ x, a x * (TerminalCutDeck.count G t x 1 0 l 2 w : ℚ)=0) :
    ∀ x, a x=0 := by
  classical
  have hex (i : Fin q) : ∃ x, G.Adj (t i) x := by
    have hcard : (G.neighborFinset (t i)).card=1 := (card_neighborFinset_eq_degree ..).trans (hl i)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.neighborFinset (t i)).card by omega)
    exact ⟨x,by simpa using hx⟩
  choose N hN using hex
  have hdist (i : Fin q) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun h => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ h,
      fun h => h ▸ hN i⟩
  let b := fun i => a (N i)
  let H := fun j => span G t (univ.erase j)
  have row (l w) := hw l w
  simp_rw [transpose_row G t N hdist a] at row
  have hnil (i : Fin q) := anchored_empty ht t i (N i) (hN i)
  simp_rw [fun i l w => zero_history (univ.erase i) (TerminalCutDeck.anchoredHull G t (N i) i)
        l 2 w (hnil i)] at row
  have hb : ∑ i, b i=0 := by
    have hcard (i : Fin q) : (((univ.erase i).powersetCard 0).filter
        (fun T => TerminalCutDeck.anchoredHull G t (N i) i T=2)).card=1 := by
      rw [powersetCard_zero,filter_eq_self.mpr (fun T hT => (mem_singleton.mp hT) ▸ hnil i),card_singleton]
    simpa only [b,hcard,Nat.cast_one,mul_one] using row 0 2
  have hpair (i j : Fin q) (hne : j ≠ i) :
      TerminalCutDeck.anchoredHull G t (N i) i ((univ.erase i).erase j)=H j := by
    have hs : ((univ.erase i).erase j).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    rw [anchored_nonempty ht t i _ (hl i) (hN i) _ (fun h => (notMem_erase _ _) (mem_of_mem_erase h)) hs]
    congr 1
    ext k
    by_cases he : k=i
    · subst k; simp [hne.symm]
    · simp [he,and_comm]
  have hrow (w) : ∑ i, b i * (∑ j : Fin q, if j≠i ∧ H j=w then (1:ℚ) else 0)=0 := by
    have h := row (q-2) w
    simp_rw [fun i => puncture_row hq i _ H (hpair i) w] at h
    simpa [b] using h
  have he (i j : Fin q) (h : H i=H j) : b i=b j := by
    obtain ⟨e,hej⟩ := horbit i j h
    have hadj := e.map_rel_iff.mpr (hN i)
    rw [hej] at hadj
    have hen := leaf_first_step_distance_unique_neighbor G _ _ (hl j) (hN j) _ hadj
    exact (hinv e (N i)).symm.trans (congrArg a hen)
  have hzero := fiber_zero b H hb hrow he
  intro x
  by_contra h
  obtain ⟨i,hi⟩ := hsupport x h
  exact h ((hdist i x).mp hi ▸ hzero i)
