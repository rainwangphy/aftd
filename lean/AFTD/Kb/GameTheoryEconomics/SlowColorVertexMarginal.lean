import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorMaximalReply
import AFTD.Kb.GameTheoryEconomics.SlowColorRemovalSum
import AFTD.Kb.GameTheoryEconomics.SlowColorNeighborBudgetDrop
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# slow_color_vertex_marginal

Topic: combinatorial_games   Node: 018b770ac1f0

Provenance: original. Related work: Local deletion bound from the investigation of OP-4562, Hexagon 2612.07336v1 Question 7.1. The cut estimate in arXiv:1612.04702 bounds the saving by one plus the degree. The new bound also accounts for degrees of the neighbors.

In any finite simple graph induced on W and one additional vertex x, if deleting x saves at least 1+t points of ordinary slow-color cost, the sum over neighbors y of x of 1+min(t,deg(y)) is at least t(t+1). The degree is in that same induced graph.
-/

open Finset in
theorem slow_color_vertex_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (n l : ℕ) (W : Finset V) (hx : x ∉ W)
    (hn : (insert x W).card ≤ n) (hl : W.card ≤ l)
    (t : ℕ) (gain : sumColorCost.aux G l W hl + 1 + t ≤
      sumColorCost.aux G n (insert x W) hn) :
    t*(t+1) ≤ ∑ y ∈ W.filter (G.Adj x), (1 + min t (1+(W.filter (G.Adj y)).card)) := by
  classical
  induction n generalizing W l t with
  | zero =>
    have := card_pos.mpr (insert_nonempty x W)
    omega
  | succ n ih =>
    cases t with
    | zero => simp
    | succ p =>
      obtain ⟨M,hm,me,up⟩ := slow_color_aux_upper G (insert x W) n hn (insert_nonempty x W)
      let A := M.erase x
      let D := W.filter (G.Adj x)
      let f := fun y => 1 + (W.filter (G.Adj y)).card
      have aw : A ⊆ W := by
        intro y hy
        obtain ⟨ne,m⟩ := mem_erase.mp hy
        exact (mem_insert.mp (hm m)).resolve_left ne
      have am : A ⊆ M := erase_subset _ _
      obtain ⟨I,ia,inp,ii,blocked,down⟩ := slow_color_maximal_reply G W A aw l hl
      have iw := ia.trans aw
      have ix : x ∉ I := fun h => hx (iw h)
      let g := fun y => 1 + ((W \ I).filter (G.Adj y)).card
      have wk (y : V) : g y ≤ f y :=
        Nat.add_le_add_left (card_le_card (filter_subset_filter _ sdiff_subset)) _
      have resid (q : ℕ) (ca : M.card + q ≤ A.card + (p+1)) (ae : A.Nonempty) :
          q*(q+1) ≤ ∑ y ∈ D \ I, (1 + min q (g y)) := by
        have im := ia.trans am
        have ie := inp ae
        have sm : (insert x W \ I).card ≤ n := by
          have := card_lt_card (sdiff_ssubset (im.trans hm) ie)
          omega
        have eq : insert x W \ I = insert x (W \ I) := by
          ext z
          by_cases e : z = x
          · subst z; simp [ix]
          · simp [e]
        have sm' : (insert x (W \ I)).card ≤ n := by rwa [← eq]
        have b := up I im ie ii sm
        simp only [eq] at b
        have sub : x ∉ W \ I := fun h => hx (mem_sdiff.mp h).1
        have pay : sumColorCost.aux G (W \ I).card (W \ I) le_rfl + 1 + q ≤
            sumColorCost.aux G n (insert x (W \ I)) sm' := by omega
        have step := ih _ (W \ I) sub sm' le_rfl q pay
        have e : (W \ I).filter (G.Adj x) = D \ I := by ext; simp [D]; tauto
        rw [e] at step
        exact step
      by_cases xm : x ∈ M
      · have mc : M.card = A.card+1 := (card_erase_add_one xm).symm
        have play (J : Finset V) (ja : J ⊆ A) (jj : G.IsIndepSet (J : Set V))
            (avoid : ∀ y ∈ J, y ∉ D) :
            ∃ h : (W \ J).card ≤ n, sumColorCost.aux G l W hl + (p+1) ≤
              A.card + sumColorCost.aux G n (W \ J) h := by
          have jm := insert_subset xm (ja.trans am)
          have cross (y : V) (hy : y ∈ J) : ¬G.Adj x y :=
            fun h => avoid y hy (mem_filter.mpr ⟨aw (ja hy),h⟩)
          have ok : G.IsIndepSet (insert x J : Finset V) := by
            intro a ha b hb ne
            rcases mem_insert.mp ha with eax|aj <;> rcases mem_insert.mp hb with ebx|bj
            · exact (ne (eax.trans ebx.symm)).elim
            · subst a; exact cross _ bj
            · subst b; exact fun h => cross _ aj h.symm
            · exact jj aj bj ne
          have sm : (insert x W \ insert x J).card ≤ n := by
            have := card_lt_card (sdiff_ssubset (jm.trans hm) (insert_nonempty _ _))
            omega
          have eq : insert x W \ insert x J = W \ J := by
            ext y
            by_cases e : y = x
            · subst y; simp [hx]
            · simp [e]
          have sm' : (W \ J).card ≤ n := by rwa [← eq]
          have b := up (insert x J) jm (insert_nonempty _ _) ok sm
          simp only [eq] at b
          exact ⟨sm',by omega⟩
        have many : p+1 ≤ (D ∩ A).card := by
          obtain ⟨J,u,hu,ja,_,jj,c⟩ := slow_color_aux_reply G W (A \ D) (sdiff_subset.trans aw) l hl
          obtain ⟨hj,h⟩ := play J (ja.trans sdiff_subset) jj (fun y hy => (mem_sdiff.mp (ja hy)).2)
          have z := slow_color_aux_mono G n u _ _ Subset.rfl hj hu
          have e := card_sdiff_add_card_inter A D
          rw [inter_comm D A]
          omega
        have sum : p+1 ≤ ∑ y ∈ D ∩ I, f y := by
          let J := I \ D
          have ji : J ⊆ I := sdiff_subset
          have jj : G.IsIndepSet (J : Set V) := fun _ ha _ hb ne => ii (ji ha) (ji hb) ne
          obtain ⟨hj,h⟩ := play J (ji.trans ia) jj (fun y hy => (mem_sdiff.mp hy).2)
          have eq : (W \ J) \ (D ∩ I) = W \ I := by ext; simp [J]; tauto
          have sm : ((W \ J) \ (D ∩ I)).card ≤ (W \ I).card := by rw [eq]
          have b := slow_color_removal_sum G W (D ∩ I) (W \ J) sdiff_subset
            n (W \ I).card hj sm
          simp only [eq] at b
          unfold f
          omega
        have strict : ∀ y ∈ D \ I, y ∈ A → g y < f y := by
          intro y hy ya
          obtain ⟨z,zi,yz⟩ := blocked y ya (mem_sdiff.mp hy).2
          have lt : (W \ I).filter (G.Adj y) ⊂ W.filter (G.Adj y) := by
            refine ⟨filter_subset_filter _ sdiff_subset,?_⟩
            intro h
            exact (mem_sdiff.mp (mem_filter.mp (h (mem_filter.mpr ⟨iw zi,yz⟩))).1).2 zi
          exact Nat.add_lt_add_left (card_lt_card lt) _
        have ae : A.Nonempty := by
          have le := card_le_card (show D ∩ A ⊆ A from inter_subset_right)
          exact card_pos.mp (by omega)
        have z := resid p (by omega) ae
        have d := slow_color_neighbor_budget_drop D A I f g p many sum (fun y _ => wk y) strict
        change (p+1)*(p+1+1) ≤ ∑ y ∈ D, (1 + min (p+1) (f y))
        nlinarith only [z,d]
      · have eq : A = M := erase_eq_of_notMem xm
        have z := resid (p+1) (by rw [eq]) (by rwa [eq])
        refine z.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show D \ I ⊆ D from sdiff_subset)
          (f := fun y => 1 + min (p+1) (f y)) (fun _ _ _ => Nat.zero_le _)))
        apply sum_le_sum
        intro y _
        have := wk y
        omega
