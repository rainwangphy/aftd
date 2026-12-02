import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.C

/-!
# two_immune_five_cubic_neighbors_force_large_partner_or_complete_block

Topic: graphs   Node: 9590f682cf2e

Provenance: helper lemma. OP-2092, Question 1 of https://arxiv.org/html/2611.26556v1; campaign IN-1384.

In a finite 2-immune graph, if all five neighbors of a degree-five vertex v are cubic and independent, some different vertex w shares all those neighbors. It either has degree at least six or has exactly those same five neighbors, and a third distinct vertex z completes the neighborhood of every one of the five to {v,w,z}.
-/

open Finset
open scoped Classical
namespace ImmunePartner2092

theorem meet {I A : Type*} [DecidableEq I] [DecidableEq A] (S : Finset I)
    (F : I → Finset A) (hs : 3 ≤ S.card) (small : ∀ i ∈ S, (F i).card ≤ 2)
    (triples : ∀ T ⊆ S, T.card = 3 → ∃ x, ∀ i ∈ T, x ∈ F i) :
    ∃ x, ∀ i ∈ S, x ∈ F i := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_contra! h
  choose k hk hbad using h
  let K := insert i ((F i).image k)
  have hK : K ⊆ S := by
    intro s hu
    rcases Finset.mem_insert.mp hu with rfl | him
    · exact hi
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp him
      exact hk z
  have hk3 : K.card ≤ 3 := by
    have a := Finset.card_insert_le i ((F i).image k)
    have b := Finset.card_image_le (s := F i) (f := k)
    have c := small i hi
    change (insert i ((F i).image k)).card ≤ 3
    omega
  obtain ⟨T,kt,ts,ht⟩ := Finset.exists_subsuperset_card_eq hK hk3 hs
  obtain ⟨z,hz⟩ := triples T ts ht
  have zi := hz i (kt (Finset.mem_insert_self _ _))
  exact hbad z (hz (k z) (kt (Finset.mem_insert_of_mem (Finset.mem_image_of_mem k zi))))

theorem extend_centers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (v : V)
    (deg : G.degree v = 5) (cubic : ∀ u, G.Adj v u → G.degree u = 3)
    (indep : ∀ u z, G.Adj v u → G.Adj v z → ¬ G.Adj u z)
    (C : Finset V) (vc : v ∈ C) (size : C.card ≤ 2)
    (same : ∀ w ∈ C, G.neighborFinset w = G.neighborFinset v) :
    ∃ x ∉ C, ∀ u, G.Adj v u → G.Adj x u := by
  classical
  let N := G.neighborFinset v
  have hN : N.card = 5 := (G.card_neighborFinset_eq_degree _).trans deg
  have hn := G.degree_lt_card_verts v
  have adj (w : V) (hw : w ∈ C) (u : V) : G.Adj w u ↔ u ∈ N := by
    rw [← G.mem_neighborFinset, same w hw]
  let F := fun u => (G.neighborFinset u) \ C
  have small (u : V) (hu : u ∈ N) : (F u).card ≤ 2 := by
    have uv := ((G.mem_neighborFinset _ _).mp hu).symm
    have one : (G.neighborFinset u ∩ C).Nonempty := ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vc⟩⟩
    have := Finset.card_pos.mpr one
    have e := Finset.card_sdiff_add_card_inter (G.neighborFinset u) C
    rw [G.card_neighborFinset_eq_degree, cubic u uv.symm] at e
    dsimp [F]; omega
  have triple (T : Finset V) (tN : T ⊆ N) (ht : T.card = 3) :
      ∃ z, ∀ u ∈ T, z ∈ F u := by
    by_contra! fail
    apply imm
    refine ⟨C ∪ T, ImmuneShore2092.small_side G ⟨v,Finset.mem_union_left _ vc⟩ ?_ ?_ ?_⟩
    · have := Finset.card_union_le C T; omega
    · intro u hu
      rcases Finset.mem_union.mp hu with uc | ut
      · have x : T ⊆ G.neighborFinset u ∩ (C ∪ T) := by
          intro j hj
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((adj u uc j).mpr (tN hj)),Finset.mem_union_right _ hj⟩
        have d : G.degree u = 5 := by rw [← G.card_neighborFinset_eq_degree, same u uc]; exact hN
        have := Finset.card_le_card x
        omega
      · have vu := (G.mem_neighborFinset v u).mp (tN ut)
        have one : (G.neighborFinset u ∩ (C ∪ T)).Nonempty :=
          ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vu.symm,Finset.mem_union_left _ vc⟩⟩
        have := Finset.card_pos.mpr one; have := cubic u vu; omega
    · intro w hout
      have wc : w ∉ C := fun hw => hout (Finset.mem_union_left _ hw)
      by_cases wn : w ∈ N
      · have sub : G.neighborFinset w ∩ (C ∪ T) ⊆ C := by
          intro j hj
          rcases Finset.mem_inter.mp hj with ⟨aw,cj⟩
          rcases Finset.mem_union.mp cj with ok | jt
          · exact ok
          · exact False.elim (indep _ _ ((G.mem_neighborFinset _ _).mp wn)
              ((G.mem_neighborFinset _ _).mp (tN jt)) ((G.mem_neighborFinset _ _).mp aw))
        exact (Finset.card_le_card sub).trans size
      · have sub : G.neighborFinset w ∩ (C ∪ T) ⊆ T := by
          intro j hj
          rcases Finset.mem_inter.mp hj with ⟨aw,cj⟩
          rcases Finset.mem_union.mp cj with jc | ok
          · exact False.elim (wn ((adj j jc w).mp ((G.mem_neighborFinset _ _).mp aw).symm))
          · exact ok
        obtain ⟨i,it,bad⟩ := fail w
        have notall : G.neighborFinset w ∩ (C ∪ T) ≠ T := by
          intro eq
          have j := Finset.mem_inter.mp (eq.symm ▸ it : i ∈ G.neighborFinset w ∩ (C ∪ T))
          exact bad (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp j.1).symm,wc⟩)
        have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,notall⟩)
        omega
  obtain ⟨w,hw⟩ := meet N F (by omega) small triple
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  exact ⟨w,(Finset.mem_sdiff.mp (hw u hu)).2,fun z hz =>
    ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hw z ((G.mem_neighborFinset _ _).mpr hz))).1).symm⟩
end ImmunePartner2092

open scoped Classical in
theorem two_immune_five_cubic_neighbors_force_large_partner_or_complete_block
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (v : V)
    (deg : G.degree v = 5) (cubic : ∀ u, G.Adj v u → G.degree u = 3)
    (indep : ∀ u z, G.Adj v u → G.Adj v z → ¬ G.Adj u z) :
    ∃ w ≠ v, (∀ u, G.Adj v u → G.Adj w u) ∧
      (6 ≤ G.degree w ∨ ∃ z, z ≠ v ∧ z ≠ w ∧ G.neighborFinset w = G.neighborFinset v ∧
        ∀ u, G.Adj v u → G.neighborFinset u = {v,w,z}) := by
  classical
  obtain ⟨w,hw,shared⟩ := ImmunePartner2092.extend_centers G imm v deg cubic indep {v} (by simp) (by simp) (by simp)
  have wv : w ≠ v := by simpa using hw
  refine ⟨w,wv,shared,?_⟩
  by_cases rich : 6 ≤ G.degree w
  · exact Or.inl rich
  right
  have sub : G.neighborFinset v ⊆ G.neighborFinset w := fun u hu =>
    (G.mem_neighborFinset _ _).mpr (shared u ((G.mem_neighborFinset _ _).mp hu))
  have eq : G.neighborFinset v = G.neighborFinset w := Finset.eq_of_subset_of_card_le sub (by
    simp only [SimpleGraph.card_neighborFinset_eq_degree]; omega)
  obtain ⟨z,hz,allz⟩ := ImmunePartner2092.extend_centers G imm v deg cubic indep {v,w} (by simp)
    (by simp [Ne.symm wv]) (by intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht; rcases ht with rfl|rfl <;> simp_all)
  have zneq : z ≠ v ∧ z ≠ w := by simpa using hz
  refine ⟨z,zneq.1,zneq.2,eq.symm,fun u hu => Eq.symm ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr hu.symm
    · exact (G.mem_neighborFinset _ _).mpr (shared _ hu).symm
    · exact (G.mem_neighborFinset _ _).mpr (allz _ hu).symm
  · simp [G.card_neighborFinset_eq_degree,cubic _ hu,Ne.symm wv,Ne.symm zneq.1,Ne.symm zneq.2]
