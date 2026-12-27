import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SlowColorTwelveScores
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorBlock12
import AFTD.Kb.GameTheoryEconomics.SlowColorBlock36
import AFTD.Kb.GameTheoryEconomics.SumColorCostDegenerateThreeBlockCounterexample
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper

/-!
# not_sum_color_cost_degenerate_sharp

Topic: combinatorial_games   Node: 99eaefdfcde8

Provenance: original. Related work: refutes `sum_color_cost_degenerate_sharp`

The statement `sum_color_cost_degenerate_sharp` is false: The statement is false. Counterexample: 36 vertices, k=2. Take three copies of the 12-vertex graph with adjacency bitmasks A=[1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66], and add edges only among the three copies of vertex 11, forming a triangle there. This graph is 2-degenerate: the elimination order [3,4,5,0,7,2,8,9,10,1,6,11] leaves at most 2 later neighbors for every vertex (vertices 1 and 6 also connect to the three-copy triangle roots, still within 2). Exhaustive computation of the slow-coloring recurrence (validated in experiments 81788 and 81790, and independently by the 141-node Lister lower-bound certificate of experiment 81782) gives: the 12-vertex block has sum-color cost 24, and the induced block after deleting vertex 11 has cost 22. Lister opens by marking the three copies of vertex 11; these form a triangle, so Painter can remove only one of them, and the round scores 3. The residual graph consists of one root-deleted 11-vertex block (cost 22) and two full 12-vertex blocks (cost 24 each), with one extra edge between the two surviving roots that only reduces Painter's legal independent replies. Slow-coloring cost is additive on disjoint unions and monotone under edge addition, so the residual cost is at least 22+24+24=70. Hence s(G) >= 3+70 = 73. The claimed inequality at k=2, n=36 would require 2*s(G) <= (2+2)*36 = 144, i.e. s(G) <= 72, contradicting s(G) >= 73 (2*s(G) >= 146).
-/

theorem not_sum_color_cost_degenerate_sharp : ¬ (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : simple_graph_is_degenerate G k), 2 * sumColorCost G ≤ (k + 2) * Fintype.card V) := by
  classical
  intro claimed
  obtain ⟨G,hg,_,gt⟩ := sum_color_cost_degenerate_three_block_counterexample
  let e : ULift (Fin 3 × Fin 12) ≃ (Fin 3 × Fin 12) := Equiv.ulift
  let H := G.comap e
  have useH := claimed H 2
  have hd : simple_graph_is_degenerate H 2 := by
    intro S hs
    obtain ⟨x,⟨y,hy,rfl⟩,d⟩ := hg (e '' S) (hs.image e)
    refine ⟨y,hy,?_⟩
    rw [← e.injective.encard_image]
    apply le_trans _ d
    apply Set.encard_le_encard
    rintro _ ⟨b,⟨hb,ad⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,ad⟩
  have lower (n l : ℕ) (S : Finset (Fin 3 × Fin 12)) (T : Finset (ULift (Fin 3 × Fin 12)))
      (sub : ∀ x ∈ S, e.symm x ∈ T)
      (hn : S.card ≤ n) (hl : T.card ≤ l) :
      sumColorCost.aux G n S hn ≤ sumColorCost.aux H l T hl := by
    induction n generalizing S T l with
    | zero => simp [sumColorCost.aux]
    | succ n ih =>
      by_cases z : S = ∅
      · subst S; simp [sumColorCost.aux]
      obtain ⟨M,ms,me,top⟩ := slow_color_aux_upper G S n hn (Finset.nonempty_iff_ne_empty.mpr z)
      have mt : M.image e.symm ⊆ T := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact sub x (ms hx)
      obtain ⟨I,u,hu,im,ine,ii,dn⟩ := slow_color_aux_reply H T _ mt l hl
      have jm : I.image e ⊆ M := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (im hy)
        rw [← eq,e.apply_symm_apply]
        exact ha
      have ji : G.IsIndepSet (I.image e : Finset (Fin 3 × Fin 12)) := by
        intro x hx y hy ne
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
        exact ii ha hb (fun eq => ne (congrArg e eq))
      have je := (ine (me.image e.symm)).image e
      have sm : (S \ I.image e).card ≤ n := by
        have lt := Finset.card_lt_card (Finset.sdiff_ssubset (jm.trans ms) je)
        omega
      have sa : ∀ x ∈ S \ I.image e, e.symm x ∈ T \ I := by
        intro x hx
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨sub x a,fun h => b
          (Finset.mem_image.mpr ⟨_,h,e.apply_symm_apply _⟩)⟩
      rw [Finset.card_image_of_injective _ e.symm.injective] at dn
      exact (top _ jm je ji sm).trans ((Nat.add_le_add_left (ih u _ _ sa sm hu) _).trans dn)
  have cmp : sumColorCost G ≤ sumColorCost H :=
    lower _ _ Finset.univ Finset.univ (fun _ _ => Finset.mem_univ _) (by simp) (by simp)
  have bound := useH hd
  rw [Fintype.card_congr e] at bound
  exact (not_le_of_gt gt) ((Nat.mul_le_mul_left _ cmp).trans bound)
