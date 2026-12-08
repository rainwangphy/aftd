import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdLtTwice
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.IntegerBoxPrimitiveParallelChordGap
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTrianglePrimitiveOfWeightOne
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_box_strict_of_weighted_pair_bound

Topic: elementary_number_theory   Node: cbcd089adc7b

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1

For any radius m≥2, let P(i) be n integer vectors in the square [−m,m]² with positive integer multiplicities x(i), satisfying both coordinates of the zero-sum relation. Suppose two indices i,j have positive determinant d=det(P(i),P(j)), and two indices w,z both outside that pair have distinct vector values. If the sum over k outside the pair of x(k) times gcd(d,|det(P(j),P(k))|,|det(P(k),P(i))|) is at most d, the total of all multiplicities is strictly less than 4m² minus the least prime not dividing m.
-/

theorem planar_box_strict_of_weighted_pair_bound
    (m n : ℕ) (hm : 2 ≤ m) (P : Fin n → ℤ × ℤ) (x : Fin n → ℤ)
    (hx : ∀ k, 0 < x k) (hbox : ∀ k, P k ∈ int_box_two m)
    (h1 : (∑ k,x k*(P k).1)=0) (h2 : (∑ k,x k*(P k).2)=0)
    (i j : Fin n) (hd : 0 < davenport_det (P i) (P j))
    (w z : Fin n) (hwi : w ≠ i) (hwj : w ≠ j) (hzi : z ≠ i) (hzj : z ≠ j) (hwz : P w ≠ P z)
    (hcap : (∑ k ∈ (Finset.univ.erase i).erase j, x k*(davenport_triangle_weight (P i) (P j) (P k):ℤ))
      ≤ davenport_det (P i) (P j)) : (∑ k, x k) < ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  classical
  let S := (Finset.univ.erase i).erase j
  let a := P i
  let b := P j
  let D := davenport_det a b
  let W := fun k => (davenport_triangle_weight a b (P k):ℤ)
  let A := fun k => (b.1-a.1)*((P k).2-a.2)-(b.2-a.2)*((P k).1-a.1)
  let B : ℤ := (4*m^2-nat_least_prime_not_dvd m : ℕ)
  let L := ∑ k,x k
  have hD : 0 < D := hd
  have hij : i ≠ j := by intro e; subst j; simp [davenport_det,mul_comm] at hd
  have hq := nat_least_prime_not_dvd_lt_twice m hm
  have hq2 := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.2
  have h4 : 2*m ≤ 4*m^2 := by nlinarith
  have heB : B = 4*(m:ℤ)^2-(nat_least_prime_not_dvd m:ℤ) := by
    dsimp [B]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hA2 : 4*(m:ℤ)^2 < 2*B := by
    have := (Nat.cast_le (α := ℤ)).mpr hq2
    push_cast at this
    rw [heB]
    nlinarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have Wpos (k) : 0 < W k := by
    have H : (davenport_det a b).natAbs ≠ 0 := by simpa using ne_of_gt hD
    dsimp only [W]
    exact_mod_cast (show 0 < davenport_triangle_weight a b (P k) from Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero H))
  have box (k) : -(m:ℤ) ≤ (P k).1 ∧ (P k).1 ≤ m ∧ -(m:ℤ) ≤ (P k).2 ∧ (P k).2 ≤ m := by
    simpa [int_box_two,Finset.mem_product,Finset.mem_Icc,and_assoc] using hbox k
  have area_upper (k) : A k ≤ 4*(m:ℤ)^2 := le_trans (le_abs_self _) <|
    integer_square_triangle_determinant_bound _ (by positivity) _ _ _ (box i) (box j) (box k)
  have each (k) : A k ≤ W k*B := by
    by_cases H : W k=1
    · rw [H,one_mul]
      have H' : davenport_triangle_weight a b (P k)=1 := by dsimp only [W] at H; exact_mod_cast H
      have hh := primitive_signed_box_triangle_bound m hm a b (P k) (hbox i) (hbox j) (hbox k) H'
      have h := (Nat.cast_le (α:=ℤ)).mpr hh
      rw [Int.natCast_natAbs] at h
      exact (le_abs_self _).trans h
    · have hw : 2 ≤ W k := by have := Wpos k; omega
      exact (area_upper k).trans (hA2.le.trans (mul_le_mul_of_nonneg_right hw hB))
  have ident : (∑ k ∈ S, x k*A k) = L*D := by
    have hi : A i=0 := by simp [A,a]
    have hj : A j=0 := by dsimp [A,b]; ring
    have er := Finset.sum_erase_add (Finset.univ.erase i) (f := fun k => x k*A k)
      (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])
    have er' := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (f := fun k => x k*A k) (Finset.mem_univ i)
    rw [hj,mul_zero,add_zero] at er
    rw [hi,mul_zero,add_zero] at er'
    calc
      _ = ∑ k, x k*A k := er.trans er'
      _ = ∑ k, ((x k*(P k).2)*(b.1-a.1)-(x k*(P k).1)*(b.2-a.2)+x k*D) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [A,D,davenport_det]
        ring
      _ = L*D := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,h1,h2]
        simp [L]
  by_contra! hL
  change B ≤ L at hL
  have upper : (∑ k ∈ S, x k*(W k*B)) ≤ D*B := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hcap hB
  have deficit : (∑ k ∈ S, x k*(W k*B-A k)) = 0 := by
    have hnon := Finset.sum_nonneg (s := S) (fun k _ => mul_nonneg (hx k).le (sub_nonneg.mpr (each k)))
    have hprod := mul_le_mul_of_nonneg_right hL hD.le
    simp_rw [mul_sub,Finset.sum_sub_distrib,ident] at hnon ⊢
    nlinarith
  have hit (k) (hk : k ∈ S) : W k=1 ∧ A k=B := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ S) => mul_nonneg (hx k).le
      (sub_nonneg.mpr (each k)))).mp deficit k hk
    have e := (mul_eq_zero.mp H).resolve_left (ne_of_gt (hx k))
    have lone : W k=1 := by
      by_contra h
      have hW : 2 ≤ W k := by have := Wpos k; omega
      have hmore := mul_le_mul_of_nonneg_right hW hB
      have hmax := area_upper k
      omega
    exact ⟨lone,by rw [lone,one_mul] at e; omega⟩
  obtain ⟨hw',hAw⟩ := hit w (by simp [S,hwi,hwj])
  obtain ⟨_,hAz⟩ := hit z (by simp [S,hzi,hzj])
  have hpar : (b.1-a.1)*((P z).2-(P w).2)=(b.2-a.2)*((P z).1-(P w).1) := by
    dsimp [A] at hAw hAz
    nlinarith
  have H := integer_box_primitive_parallel_chord_gap m hm a b (P w) (P z) (hbox i) (hbox j)
    (hbox w) (hbox z) hwz hpar (davenport_triangle_primitive_of_weight_one _ _ _ (by dsimp only [W] at hw'; exact_mod_cast hw'))
  change (A w).natAbs ≤ 4*m^2-2*m at H
  rw [hAw] at H
  have e : B.natAbs = 4*m^2-nat_least_prime_not_dvd m := by simp [B]
  rw [e] at H
  omega
