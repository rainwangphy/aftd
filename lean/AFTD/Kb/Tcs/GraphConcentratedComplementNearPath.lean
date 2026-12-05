import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphExistsGeodesicVertexFamily

/-!
# graph_concentrated_complement_near_path

Topic: graphs   Node: 0a67c500d147

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

If every vertex outside a path belongs to a diameter-two set or to a set of b exceptions, then some path vertex lies within b+5 of the whole diameter-two set. The distance moved on projecting the complement there sums to at most n(2b+5).
-/

open Finset

theorem graph_concentrated_complement_near_path (n d : ℕ) (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (v : Fin (d+1) → Fin n) (K B : Finset (Fin n))
    (hcover : ∀ x, x∉univ.image v → x∈K ∨ x∈B)
    (hclose : ∀ x∈K, ∀ y∈K, G.dist x y≤2) :
    ∃ j : Fin (d+1), (∀ x∈K,G.dist x (v j)≤B.card+5) ∧
      (∑ x∈(univ.image v)ᶜ, (G.dist x (v j):ℚ)) ≤ (n:ℚ)*(2*B.card+5) := by
  classical
  let P := univ.image v
  let C := Pᶜ
  have anchor : ∃ j : Fin (d+1), ∀ x∈K,G.dist x (v j)≤B.card+5 := by
    by_cases hem : K.Nonempty
    · obtain ⟨q,hq⟩ := hem
      obtain ⟨j,_,hmin⟩ := univ.exists_min_image (fun j => G.dist q (v j)) univ_nonempty
      let L := G.dist q (v j)
      obtain ⟨w,hstart,_,hgeo⟩ := simple_graph_exists_geodesic_vertex_family G (rfl : G.dist q (v j)=L) (hc q (v j))
      have hr (i : ℕ) (hi : i≤L) : G.dist q (w i)=i := by
        have h := hgeo 0 i (Nat.zero_le _) hi
        simpa only [hstart,Nat.dist_zero_left] using h
      let I := Ico 3 L
      have subset : I.image w ⊆ B := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨h3,hL⟩ := mem_Ico.mp hi
        have hnot : w i∉univ.image v := by
          intro hh
          obtain ⟨k,_,hk⟩ := mem_image.mp hh
          have low := hmin k (mem_univ _)
          rw [hk,hr i hL.le] at low
          exact hL.not_ge low
        obtain h|h := hcover (w i) hnot
        · have hsmall := hclose q hq (w i) h
          rw [hr i hL.le] at hsmall
          omega
        · exact h
      have inj : Set.InjOn w (I:Set ℕ) := by
        intro a ha b hb hab
        have h := congrArg (G.dist q) hab
        rw [hr _ (mem_Ico.mp ha).2.le,hr _ (mem_Ico.mp hb).2.le] at h
        exact h
      have hsize := card_le_card subset
      rw [card_image_of_injOn inj] at hsize
      change (Ico 3 L).card≤B.card at hsize
      rw [Nat.card_Ico] at hsize
      refine ⟨j,fun x hx => ?_⟩
      have h := hc.dist_triangle (u:=x) (v:=q) (w:=v j)
      change G.dist x (v j)≤G.dist x q+L at h
      have hh := hclose x hx q hq
      omega
    · exact ⟨0,fun x hx => (hem ⟨x,hx⟩).elim⟩
  obtain ⟨j,hK⟩ := anchor
  refine ⟨j,hK,?_⟩
  have hdist (x : Fin n) : G.dist x (v j)≤n := by
    obtain ⟨p,hp,plen⟩ := hc.exists_path_of_dist x (v j)
    have h := hp.length_lt
    simpa only [plen,Fintype.card_fin] using h.le
  have hrow (x : Fin n) (hx : x∈C) : (G.dist x (v j):ℚ) ≤
      ((B.card:ℚ)+5)+(if x∈B then (n:ℚ) else 0) := by
    by_cases h : x∈B
    · rw [if_pos h]; have hh : (G.dist x (v j):ℚ)≤n := by exact_mod_cast hdist x
      linarith only [hh,show 0≤(B.card:ℚ) by positivity]
    · rw [if_neg h,add_zero]
      exact_mod_cast hK x ((hcover x (mem_compl.mp hx)).resolve_right h)
  have cap := sum_le_sum hrow
  have hupper := sum_le_sum_of_subset_of_nonneg (f:=fun x : Fin n => if x∈B then (n:ℚ) else 0)
    (subset_univ C) (fun x _ _ => by split_ifs <;> positivity)
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at hupper
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at cap
  have hcard : C.card≤n := by simpa only [Fintype.card_fin] using C.card_le_univ
  have hh := mul_le_mul_of_nonneg_right (show (C.card:ℚ)≤n by exact_mod_cast hcard)
    (show 0≤(B.card:ℚ)+5 by positivity)
  simp only [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at cap
  change (∑ x∈C,(G.dist x (v j):ℚ))≤_
  linarith only [cap,hupper,hh]
