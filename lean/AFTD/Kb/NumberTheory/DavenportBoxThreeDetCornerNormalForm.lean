import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportThreePointDetSumLeSpread
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NearTriangleAttainsAllSquareSides
import AFTD.Kb.NumberTheory.CanonicalTriangleCornerNormalForm
import AFTD.Kb.NumberTheory.TriangleFourFacesNormalize
import AFTD.Kb.NumberTheory.TriangleDataPermute
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# davenport_box_three_det_corner_normal_form

Topic: elementary_number_theory   Node: f141894d29ce

Provenance: helper lemma. step towards davenport_box_minimal_zero_sum_card_le_of_support_three

If a, b, c lie in the box [-m,m]^2, their three determinants are nonzero with a common sign, and the sum of absolute determinants exceeds 4m squared minus 2m, then that sum has the corner form 2m(s+t) - st for integers s, t with 1 <= s, t <= 2m, and the gcd of (2m(s+t)-st, mt, ms) equals the gcd of the three absolute determinants.
-/

/-- Above the 4m^2-2m threshold a same-sign box triangle has the corner normal form: the determinant sum is 2m(s+t)-st with 1 <= s,t <= 2m and matching gcd. -/
theorem davenport_box_three_det_corner_normal_form (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (hc : c ∈ int_box_two m)
    (hsign : (0 < davenport_det b c ∧ 0 < davenport_det c a ∧ 0 < davenport_det a b) ∨
      (davenport_det b c < 0 ∧ davenport_det c a < 0 ∧ davenport_det a b < 0))
    (hbig : 4*m^2 - 2*m < (davenport_det b c).natAbs + (davenport_det c a).natAbs +
      (davenport_det a b).natAbs) :
    ∃ s t : ℕ, 1 ≤ s ∧ s ≤ 2*m ∧ 1 ≤ t ∧ t ≤ 2*m ∧
      (davenport_det b c).natAbs + (davenport_det c a).natAbs + (davenport_det a b).natAbs =
        2*m*(s + t) - s*t ∧
      ((m*(s + t) - s*t).gcd (m*t)).gcd (m*s) =
        ((davenport_det b c).natAbs.gcd (davenport_det c a).natAbs).gcd
          (davenport_det a b).natAbs := by
  obtain ⟨hxp,hxn,hyp,hyn⟩ := near_triangle_attains_all_square_sides m hm a b c ha hb hc hsign hbig
  have hab : davenport_det a b ≠ 0 := by rcases hsign with h | h <;> omega
  have hbc : davenport_det b c ≠ 0 := by rcases hsign with h | h <;> omega
  have hca : davenport_det c a ≠ 0 := by rcases hsign with h | h <;> omega
  let P : Fin 3 → ℤ × ℤ := ![a,b,c]
  obtain ⟨i,j,k,sx,sy,hij,hik,hjk,hsx,hsy,hi1,hi2,hj1,hk2⟩ :=
    triangle_four_faces_normalize m hm a b c hxp hxn hyp hyn hab hbc hca
  let f (p : ℤ × ℤ) : ℤ × ℤ := (sx*p.1,sy*p.2)
  let A := f (P i)
  let B := f (P j)
  let C := f (P k)
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hPbox (z : Fin 3) : P z ∈ int_box_two m := by
    fin_cases z <;> simp [P,Matrix.cons_val,ha,hb,hc]
  have hfbox (z : Fin 3) : f (P z) ∈ int_box_two m := by
    have h := hPbox z
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h ⊢
    dsimp [f]
    rcases hsx with h1 | h1 <;> rcases hsy with h2 | h2 <;> simp [h1,h2] <;> omega
  have hA1 : A.1=-(m:ℤ) := hi1
  have hA2 : A.2=-(m:ℤ) := hi2
  have hB1 : B.1=(m:ℤ) := hj1
  have hC2 : C.2=(m:ℤ) := hk2
  have hAeq : A=(-(m:ℤ),-(m:ℤ)) := by apply Prod.ext <;> assumption
  have hswap (p q : ℤ × ℤ) : davenport_det p q = -davenport_det q p := by
    dsimp [davenport_det]; ring
  have hba : davenport_det b a ≠0 := by rw [hswap]; exact neg_ne_zero.mpr hab
  have hac : davenport_det a c ≠0 := by rw [hswap]; exact neg_ne_zero.mpr hca
  have hcb : davenport_det c b ≠0 := by rw [hswap]; exact neg_ne_zero.mpr hbc
  have hpairs : ∀ z w : Fin 3, z≠w → davenport_det (P z) (P w) ≠0 := by
    intro z w hzw
    fin_cases z <;> fin_cases w <;> norm_num at hzw <;>
      simp only [P,Matrix.cons_val] <;>
      first | exact hab | exact hbc | exact hca | exact hba | exact hac | exact hcb
  have hRef (z w : Fin 3) : triangle_abs_det (f (P z)) (f (P w)) = triangle_abs_det (P z) (P w) := by
    exact triangle_data_reflect (P z) (P w) sx sy hsx hsy
  have hAB : davenport_det A B ≠0 := by
    have hn := hpairs i j hij
    have he := hRef i j
    have hn' : triangle_abs_det (P i) (P j) ≠0 := by simpa [triangle_abs_det] using hn
    have : triangle_abs_det A B ≠0 := by
      change triangle_abs_det (f (P i)) (f (P j)) ≠0
      rw [he]
      exact hn'
    simpa [triangle_abs_det] using this
  have hCA : davenport_det C A ≠0 := by
    have hn := hpairs k i hik.symm
    have he := hRef k i
    have hn' : triangle_abs_det (P k) (P i) ≠0 := by simpa [triangle_abs_det] using hn
    have : triangle_abs_det C A ≠0 := by
      change triangle_abs_det (f (P k)) (f (P i)) ≠0
      rw [he]
      exact hn'
    simpa [triangle_abs_det] using this
  have hBC : davenport_det B C ≠0 := by
    have hn := hpairs j k hjk
    have he := hRef j k
    have hn' : triangle_abs_det (P j) (P k) ≠0 := by simpa [triangle_abs_det] using hn
    have : triangle_abs_det B C ≠0 := by
      change triangle_abs_det (f (P j)) (f (P k)) ≠0
      rw [he]
      exact hn'
    simpa [triangle_abs_det] using this
  have hBbox := hfbox j
  have hCbox := hfbox k
  change B ∈ int_box_two m at hBbox
  change C ∈ int_box_two m at hCbox
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hBbox hCbox
  have hB2ne : B.2 ≠ (m:ℤ) := by
    intro h
    apply hAB
    dsimp [davenport_det]
    rw [hA1,hA2,hB1,h]
    ring
  have hC1ne : C.1 ≠ (m:ℤ) := by
    intro h
    apply hCA
    dsimp [davenport_det]
    rw [hA1,hA2,hC2,h]
    ring
  have hB2 : -(m:ℤ) ≤ B.2 ∧ B.2 < m := by omega
  have hC1 : -(m:ℤ) ≤ C.1 ∧ C.1 < m := by omega
  have hprod1 : 0 ≤ ((m:ℤ)-C.1)*((m:ℤ)+B.2) := mul_nonneg (by omega) (by omega)
  have hprod2 : 0 ≤ ((m:ℤ)+C.1)*((m:ℤ)-B.2) := mul_nonneg (by omega) (by omega)
  have hBCnonneg : 0 ≤ davenport_det B C := by
    dsimp [davenport_det]
    rw [hB1,hC2]
    nlinarith
  have hBCpos : 0 < davenport_det B C := by omega
  obtain ⟨s,t,hs1,hs2,ht1,ht2,hS,hG⟩ := canonical_triangle_corner_normal_form m hm B C hB1 hC2 hB2 hC1 hBCpos
  have hdata := triangle_data_permute P i j k hij hik hjk
  have hsum : triangle_det_sum A B C=triangle_det_sum a b c := by
    calc
      _ = triangle_det_sum (P i) (P j) (P k) := by simp [triangle_det_sum,A,B,C,hRef]
      _ = triangle_det_sum (P 0) (P 1) (P 2) := hdata.1
      _ = _ := by simp [P,Matrix.cons_val]
  have hgcd : triangle_det_gcd A B C=triangle_det_gcd a b c := by
    calc
      _ = triangle_det_gcd (P i) (P j) (P k) := by simp [triangle_det_gcd,A,B,C,hRef]
      _ = triangle_det_gcd (P 0) (P 1) (P 2) := hdata.2
      _ = _ := by simp [P,Matrix.cons_val]
  refine ⟨s,t,hs1,hs2,ht1,ht2,?_,?_⟩
  · have hh : triangle_det_sum A B C=2*m*(s+t)-s*t := by
      simpa [triangle_det_sum,triangle_abs_det,hAeq] using hS
    rw [hsum] at hh
    simpa [triangle_det_sum,triangle_abs_det] using hh
  · have hh : ((m*(s+t)-s*t).gcd (m*t)).gcd (m*s)=triangle_det_gcd A B C := by
      simpa [triangle_det_gcd,triangle_abs_det,hAeq] using hG
    rw [hgcd] at hh
    simpa [triangle_det_gcd,triangle_abs_det] using hh
