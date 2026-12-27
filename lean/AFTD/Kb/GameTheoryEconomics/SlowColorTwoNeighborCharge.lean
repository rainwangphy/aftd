import AFTD.Prelude

/-!
# slow_color_two_neighbor_charge

Topic: combinatorial_games   Node: c10fa231d05a

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

Let B be marked vertices in Y and C be marks in W. Each vertex of B has at most two neighbors in W. Withhold H, the vertices of C with at least two neighbors in B, and T, those with at most one neighbor in Y sharing a neighbor in B with H. Select I from the other C marks. If each member of L ⊆ B has a neighbor in I, deleting I from W and B minus L from Y decreases the sum over W of positive Y-degrees plus one per positive degree by at least twice the total size of H union T and L.
-/

open Finset in
theorem slow_color_two_neighbor_charge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W Y B C H T I L : Finset V)
    (by' : B ⊆ Y) (cw : C ⊆ W) (lb : L ⊆ B)
    (high : H = C.filter (fun y => 2 ≤ (B.filter (G.Adj y)).card))
    (tie : T = C.filter (fun y => (Y.filter (G.Adj y)).card ≤ 1 ∧
      ∃ x ∈ B, G.Adj y x ∧ ∃ z ∈ H, G.Adj z x))
    (allowed : I ⊆ C \ (H ∪ T))
    (block : ∀ x ∈ L, ∃ y ∈ I, G.Adj y x)
    (deg : ∀ x ∈ B, (W.filter fun y => G.Adj y x).card ≤ 2) :
    2*((H ∪ T).card + L.card) +
      (∑ y ∈ W \ I, let r := ((Y \ (B \ L)).filter (G.Adj y)).card; if r = 0 then 0 else 1 + r) ≤
      ∑ y ∈ W, let r := (Y.filter (G.Adj y)).card; if r = 0 then 0 else 1 + r := by
  classical
  let F := fun x => (H.filter fun y => G.Adj y x).card
  let d := fun y => (Y.filter (G.Adj y)).card
  let R := B \ L
  let d' := fun y => ((Y \ R).filter (G.Adj y)).card
  let r := fun y => (R.filter (G.Adj y)).card
  let cost := fun a : ℕ => if a = 0 then 0 else 1+a
  have hc : H ⊆ C := by rw [high]; exact filter_subset _ _
  have tc : T ⊆ C := by rw [tie]; exact filter_subset _ _
  have ic : I ⊆ C := allowed.trans sdiff_subset
  have ih : Disjoint I (H ∪ T) := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (allowed hi)).2
  have big (z : V) (hz : z ∈ H) : 2 ≤ (B.filter (G.Adj z)).card :=
    (mem_filter.mp (high ▸ hz : z ∈ C.filter (fun y => 2 ≤ (B.filter (G.Adj y)).card))).2
  have light (y : V) (hy : y ∈ I) : (B.filter (G.Adj y)).card ≤ 1 := by
    by_contra! bad
    have yh : y ∈ H := by
      rw [high]
      exact mem_filter.mpr ⟨ic hy,by omega⟩
    exact disjoint_left.mp ih hy (mem_union_left T yh)
  have uni (x : V) (xb : x ∈ B) (y : V) (yi : y ∈ I) (yx : G.Adj y x) :
      F x ≤ 1 ∧ (F x > 0 → 2 ≤ d y) := by
    have ss : H.filter (fun z => G.Adj z x) ⊂ W.filter (fun z => G.Adj z x) := by
      refine ⟨filter_subset_filter _ (hc.trans cw),?_⟩
      intro h
      exact disjoint_left.mp ih yi (mem_union_left T
        (mem_filter.mp (h (mem_filter.mpr ⟨cw (ic yi),yx⟩))).1)
    have f : F x < 2 := lt_of_lt_of_le (card_lt_card ss) (deg x xb)
    refine ⟨by omega,?_⟩
    intro pos
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (H.filter fun z => G.Adj z x).card from pos)
    obtain ⟨zh,zx⟩ := mem_filter.mp hz
    by_contra! small
    have yt : y ∈ T := by
      rw [tie]
      exact mem_filter.mpr ⟨ic yi,show d y ≤ 1 by omega,x,xb,yx,z,zh,zx⟩
    exact disjoint_left.mp ih yi (mem_union_right _ yt)
  have paid : (∑ x ∈ L, (2+F x)) ≤ ∑ y ∈ I, cost (d y) := by
    have v : (∑ x ∈ L, (2+F x)) ≤
        ∑ x ∈ L, ∑ y ∈ I, if G.Adj y x then 2 + F x else 0 := by
      apply sum_le_sum
      intro x xl
      obtain ⟨y,yi,yx⟩ := block x xl
      exact le_trans (le_of_eq (if_pos yx).symm) (single_le_sum
        (f := fun z => if G.Adj z x then 2 + F x else 0) (fun _ _ => Nat.zero_le _) yi)
    rw [sum_comm] at v
    refine v.trans (sum_le_sum ?_)
    intro y yi
    rw [← sum_filter]
    have small := (card_le_card (filter_subset_filter (G.Adj y) lb)).trans (light _ yi)
    by_cases e : L.filter (G.Adj y) = ∅
    · simp [e]
    obtain ⟨x,eq⟩ := card_eq_one.mp (le_antisymm small (card_pos.mpr (nonempty_iff_ne_empty.mpr e)))
    have xl : x ∈ L.filter (G.Adj y) := by simp [eq]
    obtain ⟨xL,yx⟩ := mem_filter.mp xl
    obtain ⟨a,b⟩ := uni x (lb xL) y yi yx
    have pos : 0 < d y := card_pos.mpr ⟨x,mem_filter.mpr ⟨by' (lb xL),yx⟩⟩
    rw [eq,sum_singleton]
    dsimp [cost]; split <;> omega
  have dr (y : V) : d' y + r y = d y := by
    have e : (Y \ R).filter (G.Adj y) =
        Y.filter (G.Adj y) \ R.filter (G.Adj y) := by ext; simp; tauto
    unfold d' r d
    rw [e]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ (sdiff_subset.trans by'))
  have tied (y : V) (hy : y ∈ T) : cost (d' y) + 2 ≤ cost (d y) := by
    have ty := hy
    rw [tie] at hy
    obtain ⟨yc,lim,x,xb,yx,z,zh,zx⟩ := mem_filter.mp hy
    have small : d y ≤ 1 := lim
    have xr : x ∈ R := by
      refine mem_sdiff.mpr ⟨xb,?_⟩
      intro xl
      obtain ⟨w,wi,wx⟩ := block x xl
      have wy : w ≠ y := by
        intro e; subst w
        exact disjoint_left.mp ih wi (mem_union_right _ ty)
      have yz : y ≠ z := by
        intro e; subst z
        have up := card_le_card (filter_subset_filter (G.Adj y) by')
        have lo := big _ zh
        omega
      have both : ({w,y,z} : Finset V) ⊆ W.filter fun u => G.Adj u x := by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨cw (ic wi),wx⟩,mem_filter.mpr ⟨cw yc,yx⟩,
          mem_filter.mpr ⟨cw (hc zh),zx⟩⟩
      have wz : w ≠ z := by
        rintro rfl; exact disjoint_left.mp ih wi (mem_union_left _ zh)
      have n := (card_le_card both).trans (deg _ xb)
      simp [wy,wz,yz] at n
    have pos : 0 < r y := card_pos.mpr ⟨x,mem_filter.mpr ⟨xr,yx⟩⟩
    have := dr y
    dsimp only [cost]; split_ifs <;> omega
  have ht : Disjoint H T := by
    apply disjoint_left.mpr
    intro y yh yt
    have a := big y yh
    rw [tie] at yt
    have b := (mem_filter.mp yt).2.1
    have c := card_le_card (filter_subset_filter (G.Adj y) by')
    omega
  have part : (∑ y ∈ W \ I, cost (d' y)) + (∑ y ∈ H, r y) + 2*T.card ≤
      ∑ y ∈ W \ I, cost (d y) := by
    have sub : H ∪ T ⊆ W \ I := fun y hy => mem_sdiff.mpr
      ⟨cw (union_subset hc tc hy),fun yi => disjoint_left.mp ih yi hy⟩
    have b : (∑ y ∈ W \ I, (cost (d' y) + (if y ∈ H then r y else 0) +
        (if y ∈ T then 2 else 0))) ≤ ∑ y ∈ W \ I, cost (d y) := by
      apply sum_le_sum
      intro y _
      have h := dr y
      by_cases yt : y ∈ T
      · simpa [yt,show y ∉ H from fun yh => disjoint_left.mp ht yh yt] using tied y yt
      · simp only [if_neg yt,add_zero,cost]
        split_ifs <;> omega
    have fh : (W \ I).filter (fun y => y ∈ H) = H := by
      ext y; simp only [mem_filter]; exact and_iff_right_of_imp fun h => sub (mem_union_left _ h)
    have ft : (W \ I).filter (fun y => y ∈ T) = T := by
      ext y; simp only [mem_filter]; exact and_iff_right_of_imp fun h => sub (mem_union_right _ h)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,fh,ft] at b
    simpa [mul_comm] using b
  have budget : 2 * H.card ≤ ∑ x ∈ B, F x := by
    have b : 2 * H.card ≤ ∑ y ∈ H, (B.filter (G.Adj y)).card := by
      simpa [mul_comm] using sum_le_sum big
    change _ ≤ ∑ y ∈ H, (B.bipartiteAbove G.Adj y).card at b
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at b
    exact b
  have back : (∑ y ∈ H, r y) = ∑ x ∈ R, F x := by
    change (∑ y ∈ H, (R.bipartiteAbove G.Adj y).card) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    rfl
  have split : (∑ x ∈ L, F x) + (∑ x ∈ R, F x) = ∑ x ∈ B, F x := by
    simpa [R, inter_eq_right.mpr lb] using sum_inter_add_sum_sdiff B L F
  have all : (∑ y ∈ I, cost (d y)) + (∑ y ∈ W \ I, cost (d y)) = ∑ y ∈ W, cost (d y) := by
    simpa [inter_eq_right.mpr (ic.trans cw)] using sum_inter_add_sum_sdiff W I (fun y => cost (d y))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at paid
  rw [card_union_of_disjoint ht]
  change 2*(H.card + T.card + L.card) + (∑ y ∈ W \ I, cost (d' y)) ≤ ∑ y ∈ W, cost (d y)
  omega
