import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdLtTwice
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.PlanarBoxStrictOfWeightedPairBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_box_strict_of_near_extremal_weighted_pair

Topic: elementary_number_theory   Node: 3f6f22fa1142

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Suppose n≥4 distinct vectors in the radius-m integer square have strictly positive integer multiplicities with both weighted coordinate sums zero and m≥2. If length at least 4m²−2m implies there exist ordered anchors with positive determinant covering the outside multiplicities weighted by their triple cofactor gcds, then the length is strictly less than 4m² minus the least prime not dividing m.
-/

theorem planar_box_strict_of_near_extremal_weighted_pair
    (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ)
    (inj : Function.Injective P) (hx : ∀ k,0 < x k) (hbox : ∀ k,P k ∈ int_box_two m)
    (h1 : (∑ k,x k*(P k).1)=0) (h2 : (∑ k,x k*(P k).2)=0)
    (hpair : 4*(m:ℤ)^2-2*m ≤ (∑ k,x k) →
      ∃ i j, 0 < davenport_det (P i) (P j) ∧
        (∑ k ∈ (Finset.univ.erase i).erase j,
          x k*(davenport_triangle_weight (P i) (P j) (P k):ℤ)) ≤ davenport_det (P i) (P j)) :
    (∑ k,x k) < ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  have q := nat_least_prime_not_dvd_lt_twice m hm
  have bnd : nat_least_prime_not_dvd m ≤ 4*m^2 := by nlinarith
  by_cases near : 4*(m:ℤ)^2-2*m ≤∑ k,x k
  · obtain ⟨i,j,hd,hcap⟩ := hpair near
    have hij : i ≠ j := by rintro rfl; simp [davenport_det,mul_comm] at hd
    let S := (Finset.univ.erase i).erase j
    have big : 1 < S.card := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hij]),Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨w,hw,z,hz,ne⟩ := Finset.one_lt_card.mp big
    simp only [S,Finset.mem_erase,Finset.mem_univ,true_and,and_true] at hw hz
    exact planar_box_strict_of_weighted_pair_bound m n hm P x hx hbox h1 h2 i j hd w z hw.2 hw.1
      hz.2 hz.1 (fun e => ne (inj e)) hcap
  · rw [Nat.cast_sub bnd]; push_cast
    have hq : (nat_least_prime_not_dvd m:ℤ) < 2*(m:ℤ) := by exact_mod_cast q
    omega
