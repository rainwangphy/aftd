import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.PlanarTriangleCoarseningHasWeightedPair
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# near_corner_triangle_coarsening_has_weighted_pair

Topic: elementary_number_theory   Node: a1a0b42dca1c

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

In the displayed normalized near-extreme corner triangle, assume primitive cofactors. A coarsening into square vectors retaining length at least four times the square of the radius minus twice the radius retains both top anchors and their determinant covers the outsider multiplicities weighted by the individual triangle cofactor gcds.
-/

private theorem two_top_edge_block_is_singleton (m s u v : ℤ) (hm : 0 < m) (hs : s < m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : 0 < u+v)
    (hx : -m ≤ u*m-v*m) (hy : u*m+v*(m-s) ≤ m) :
    (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by
  by_cases h : u=0
  · right
    refine ⟨h,?_⟩
    rw [h,zero_mul,zero_sub] at hx
    have hh : v* m ≤ 1*m := by linarith
    have vv := (mul_le_mul_iff_left₀ hm).mp hh
    omega
  · left
    have h1 : 1 ≤ u := by omega
    have a := mul_le_mul_of_nonneg_right h1 hm.le
    have b := mul_nonneg hv (show 0 ≤ m-s by omega)
    have zero : v=0 := by
      by_contra ne
      have pos := mul_pos (show 0 < v by omega) (show 0 < m-s by omega)
      linarith
    have hh : u*m ≤ 1*m := by linarith
    have uu := (mul_le_mul_iff_left₀ hm).mp hh
    exact ⟨by omega,zero⟩

theorem near_corner_triangle_coarsening_has_weighted_pair
    (m s t : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : t < 2*m) (hsum : 2 < s+t)
    (a b c : ℤ×ℤ) (ha : a=(m,m)) (hb : b=(-m,m-s)) (hc : c=(m-t,-m))
    (hw : davenport_triangle_weight a b c=1)
    (n : ℕ) (P : Fin n → ℤ×ℤ) (x u v g : Fin n → ℤ)
    (hx : ∀ i,0 < x i) (hu : ∀ i,0 ≤ u i) (hv : ∀ i,0 ≤ v i) (hg : ∀ i,0 ≤ g i)
    (hne : ∀ i,0 < u i+v i+g i)
    (hX : ∀ i,(P i).1=u i*a.1+v i*b.1+g i*c.1)
    (hY : ∀ i,(P i).2=u i*a.2+v i*b.2+g i*c.2)
    (hbox : ∀ i,-m ≤ (P i).1 ∧ (P i).2 ≤ m)
    (hA : (∑ i,x i*u i)=m*(s+t)-s*t) (hB : (∑ i,x i*v i)=m*(2*m-t))
    (hC : (∑ i,x i*g i)=m*(2*m-s)) (hnear : 4*m^2-2*m ≤ ∑ i,x i) :
    (∃ i,P i=a) ∧ (∃ j,P j=b) ∧ 0 < davenport_det a b ∧
    (∑ i ∈ Finset.univ.filter (fun i => P i ≠ a ∧ P i ≠ b),
      x i*(davenport_triangle_weight a b (P i):ℤ)) ≤ davenport_det a b := by
  classical
  have hd : davenport_det a b=m*(2*m-s) := by rw [ha,hb]; dsimp [davenport_det]; ring
  have dp : 0 < davenport_det a b := by rw [hd]; exact mul_pos (by omega) (by omega)
  have pure (i) (z : g i=0) : (P i=a ∧ u i=1 ∧ v i=0) ∨ (P i=b ∧ u i=0 ∧ v i=1) := by
    have ex := hX i
    have ey := hY i
    have box := hbox i
    have ne := hne i
    rw [z,zero_mul,add_zero,ha,hb] at ex ey
    dsimp at ex ey
    rw [z,add_zero] at ne
    obtain hh|hh := two_top_edge_block_is_singleton m s (u i) (v i) (by omega) hsm (hu i) (hv i) ne
      (by rw [ex] at box; linarith only [box.1]) (ey ▸ box.2)
    · left
      refine ⟨Prod.ext ?_ ?_,hh⟩ <;> simp [ha,hh.1,hh.2] at ex ey ⊢ <;> assumption
    · right
      refine ⟨Prod.ext ?_ ?_,hh⟩ <;> simp [hb,hh.1,hh.2] at ex ey ⊢ <;> assumption
  have keepA : ∃ i,P i=a := by
    by_contra! bad
    have ne (i) : 1 ≤ v i+g i := by
      by_cases z : g i=0
      · rcases pure i z with h|h
        · exact False.elim (bad i h.1)
        · omega
      · have := hg i; have := hv i; omega
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (ne i) (hx i).le)
    simp only [mul_one,mul_add,Finset.sum_add_distrib,hB,hC] at le
    nlinarith only [le,hnear,mul_pos (show 0 < m by omega) (show 0 < s+t-2 by omega)]
  have keepB : ∃ i,P i=b := by
    by_contra! bad
    have ne (i) : 1 ≤ u i+g i := by
      by_cases z : g i=0
      · rcases pure i z with h|h
        · omega
        · exact False.elim (bad i h.1)
      · have := hg i; have := hu i; omega
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (ne i) (hx i).le)
    simp only [mul_one,mul_add,Finset.sum_add_distrib,hA,hC] at le
    nlinarith only [le,hnear,mul_pos (show 0 < m-s by omega) (show 0 < 2*m-t by omega),
      mul_nonneg (show 0 ≤ 2*m by omega) (show 0 ≤ s-1 by omega)]
  let S := Finset.univ.filter (fun i => P i ≠ a ∧ P i ≠ b)
  refine ⟨keepA,keepB,dp,planar_triangle_coarsening_has_weighted_pair S a b c P x u v g dp
    (fun i _ => (hx i).le) ?_ (fun i _ => hX i) (fun i _ => hY i) ?_⟩
  · intro i hi
    have ho := (Finset.mem_filter.mp hi).2
    by_contra! no
    rcases pure i (le_antisymm no (hg i)) with h|h
    · exact ho.1 h.1
    · exact ho.2 h.1
  · rw [hw,Nat.cast_one,mul_one,hd,←hC]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hx i).le (hg i))
