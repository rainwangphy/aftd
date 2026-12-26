import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op4040_matched_power_failure

Topic: combinatorics   Node: 9374f8f69454

Provenance: helper lemma. OP-4040, IN-2827. Exact witness for the matched powers angular test proposed in experiment 73111 for the radial extension of arXiv:2612.17520. The design program is as in arXiv:2612.00830. Experiments 80099, 80107 and 80124 recover and certify the example.

At dimension 100, strength six and radii 2 and 9/4, the matched powers prescription can destroy angular nonnegativity. Put A(t)=(t+1/t)/2. Let Rⱼ be the ratio of the index j radial polynomials at A(9/4) and A(2), and put Hⱼ=A(Rⱼ^(6/j))^(j/6). Multiply mode zero by A((9/8)⁶), modes k from one to five by H_{6−k}, and the remaining modes by H₁^(6−k). A mean-one nonnegative zonal polynomial of degree eight with all coefficients through six nonnegative and its remaining coefficients nonpositive becomes negative at −1. This concerns the proposed transport only.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 3600
open Finset
namespace MatchedFailure

noncomputable def coef : ℕ → ℝ
  | 0 => 1
  | 1 => 424000 / 36217
  | 2 => 7318058 / 36217
  | 3 => 27456000 / 36217
  | 4 => 404419150 / 108651
  | 5 => 271972800 / 36217
  | 6 => 1118582575 / 217302
  | 8 => -57476575 / 72434
  | _ => 0

lemma recZ (x : ℝ) (k : ℕ) : spherical_zonal_term 100 (k+2) x =
    ((2*(k:ℝ)+100)*x*spherical_zonal_term 100 (k+1) x -
      (k+1)*spherical_zonal_term 100 k x)/(k+99) := by
  have h := (op4040_zonal_lowering 100 (by decide) (k+1) x).2
  norm_num at h
  apply (eq_div_iff (by positivity)).mpr
  linear_combination h

lemma expansion (x : ℝ) :
    spherical_zonal_series 100 8 coef x =
      (37481600 / 36217) * x^4 * (1+x)^3 * (3-x) := by
  have z0 : spherical_zonal_term 100 0 x = 1 :=
    congrFun (spherical_zonal_term_one 100 0 (by decide)).2 x
  have z1 : spherical_zonal_term 100 1 x = x := by
    have h := (op4040_zonal_lowering 100 (by decide) 0 x).2
    norm_num [z0] at h
    linarith
  have z2 : spherical_zonal_term 100 2 x =
      100*x^2/99 - 1/99 := by
    have h := recZ x 0
    norm_num at h
    rw [h,z1,z0]
    ring1
  have z3 : spherical_zonal_term 100 3 x =
      34*x^3/33 - x/33 := by
    have h := recZ x 1
    norm_num at h
    rw [h,z2,z1]
    ring1
  have z4 : spherical_zonal_term 100 4 x =
      3536*x^4/3333 - 68*x^2/1111 + 1/3333 := by
    have h := recZ x 2
    norm_num at h
    rw [h,z3,z2]
    ring1
  have z5 : spherical_zonal_term 100 5 x =
      11024*x^5/9999 - 1040*x^3/9999 + 5*x/3333 := by
    have h := recZ x 3
    norm_num at h
    rw [h,z4,z3]
    ring1
  have z6 : spherical_zonal_term 100 6 x =
      132288*x^6/114433 - 55120*x^4/343299 + 520*x^2/114433 - 5/343299 := by
    have h := recZ x 4
    norm_num at h
    rw [h,z5,z4]
    ring1
  have z7 : spherical_zonal_term 100 7 x =
      12720*x^7/10403 - 26712*x^5/114433 + 3710*x^3/343299 - 35*x/343299 := by
    have h := recZ x 5
    norm_num at h
    rw [h,z6,z5]
    ring1
  have z8 : spherical_zonal_term 100 8 x =
      13568*x^8/10403 - 3392*x^6/10403 + 2544*x^4/114433 - 424*x^2/1029897 + 1/1029897 := by
    have h := recZ x 6
    norm_num at h
    rw [h,z7,z6]
    ring1
  rw [spherical_zonal_series_eq_sum_term]
  norm_num [sum_range_succ,coef,z0,z1,z2,z3,z4,z5,z6,z8]
  ring1

noncomputable def avg (t : ℝ) := (t + t⁻¹) / 2
noncomputable def ratio (j : ℕ) :=
  op3583_radial_term 100 6 j (avg (9/4)) / op3583_radial_term 100 6 j (avg 2)
noncomputable def matched (j : ℕ) :=
  (avg ((ratio j) ^ ((6:ℝ)/j))) ^ ((j:ℝ)/6)

lemma avgMono {x y : ℝ} (a : 1 ≤ x) (h : x ≤ y) : avg x ≤ avg y := by
  have b : 0 < x := by linarith
  have c := b.trans_le h
  have e := one_le_mul_of_one_le_of_one_le a (a.trans h)
  unfold avg
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

lemma positive {x : ℝ} (h : 1 ≤ x) : 0 ≤ avg x := by
  have : 0 < x := by linarith
  unfold avg
  positivity

lemma powers (m n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((m:ℝ)/n)) ^ n = x ^ m := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx,div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]

lemma bounds (m : ℕ) (q l h a b : ℝ)
    (eq : ratio m = q) (hm : 0 < m) (hq : 1 ≤ q) (hl : 1 ≤ l)
    (hb : 0 ≤ b) (low : l^m ≤ q^6) (high : q^6 ≤ h^m) (hh : 0 ≤ h)
    (al : a^6 ≤ (avg l)^m) (bh : (avg h)^m ≤ b^6) :
    a ≤ matched m ∧ matched m ≤ b := by
  let t := q ^ ((6:ℝ)/m)
  have ht : 1 ≤ t := Real.one_le_rpow hq (by positivity)
  have t0 : 0 ≤ t := by linarith
  have te : t^m = q^6 := by simpa [t] using powers 6 m hm (show 0 ≤ q by linarith)
  have lt' : l ≤ t := le_of_pow_le_pow_left₀ hm.ne' t0 (low.trans_eq te.symm)
  have th : t ≤ h := le_of_pow_le_pow_left₀ hm.ne' hh (te.trans_le high)
  have eq' : matched m = (avg t) ^ ((m:ℝ)/6) := by simp only [matched,eq,t]
  have val : (matched m)^6 = (avg t)^m := by
    rw [eq']
    simpa using powers m 6 (by decide) (positive ht)
  have nn : 0 ≤ matched m := by rw [eq']; exact Real.rpow_nonneg (positive ht) _
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) nn
    rw [val]
    exact al.trans (pow_le_pow_left₀ (positive hl) (avgMono hl lt') _)
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) hb
  rw [val]
  exact (pow_le_pow_left₀ (positive ht) (avgMono ht th) _).trans bh

lemma radial0 (b t : ℝ) : op3583_radial_rec 0 b t = (1,0) := rfl
lemma radial1 (b t : ℝ) : op3583_radial_rec 1 b t =
    let F := op3583_radial_rec 0 (b-2) t
    ((b*t*F.1-(t^2-1)*F.2)/(b-((0:ℕ):ℝ)),(((0:ℕ):ℝ)+1)*F.1) := rfl
lemma radial2 (b t : ℝ) : op3583_radial_rec 2 b t =
    let F := op3583_radial_rec 1 (b-2) t
    ((b*t*F.1-(t^2-1)*F.2)/(b-((1:ℕ):ℝ)),(((1:ℕ):ℝ)+1)*F.1) := rfl
lemma radial3 (b t : ℝ) : op3583_radial_rec 3 b t =
    let F := op3583_radial_rec 2 (b-2) t
    ((b*t*F.1-(t^2-1)*F.2)/(b-((2:ℕ):ℝ)),(((2:ℕ):ℝ)+1)*F.1) := rfl
lemma radial4 (b t : ℝ) : op3583_radial_rec 4 b t =
    let F := op3583_radial_rec 3 (b-2) t
    ((b*t*F.1-(t^2-1)*F.2)/(b-((3:ℕ):ℝ)),(((3:ℕ):ℝ)+1)*F.1) := rfl
lemma radial5 (b t : ℝ) : op3583_radial_rec 5 b t =
    let F := op3583_radial_rec 4 (b-2) t
    ((b*t*F.1-(t^2-1)*F.2)/(b-((4:ℕ):ℝ)),(((4:ℕ):ℝ)+1)*F.1) := rfl

lemma weight5 : 216217/200000 ≤ matched 5 ∧ matched 5 ≤ 2702713/2500000 := by
  apply bounds 5 (285875463131/198231429600) (1551691/1000000) (15516911/10000000) <;>
    norm_num [ratio,op3583_radial_term,avg,radial5,radial4,radial3,radial2,radial1,radial0]
lemma weight4 : 2130229/2000000 ≤ matched 4 ∧ matched 4 ≤ 5325573/5000000 := by
  apply bounds 4 (3702386449/2757614544) (1944609/1250000) (15556873/10000000) <;>
    norm_num [ratio,op3583_radial_term,avg,radial5,radial4,radial3,radial2,radial1,radial0]
lemma weight3 : 10490019/10000000 ≤ matched 3 ∧ matched 3 ≤ 524501/500000 := by
  apply bounds 3 (49125941/39336840) (1949543/1250000) (3119269/2000000) <;>
    norm_num [ratio,op3583_radial_term,avg,radial5,radial4,radial3,radial2,radial1,radial0]
lemma weight2 : 10327663/10000000 ≤ matched 2 ∧ matched 2 ≤ 645479/625000 := by
  apply bounds 2 (1351/1164) (15635331/10000000) (3908833/2500000) <;>
    norm_num [ratio,op3583_radial_term,avg,radial5,radial4,radial3,radial2,radial1,radial0]
lemma weight1 : 5082131/5000000 ≤ matched 1 ∧ matched 1 ≤ 10164263/10000000 := by
  apply bounds 1 (97/90) (15673837/10000000) (7836919/5000000) <;>
    norm_num [ratio,op3583_radial_term,avg,radial5,radial4,radial3,radial2,radial1,radial0]

lemma neg (k : ℕ) : spherical_zonal_term 100 k (-1) =
    (if k%2=0 then 1 else (-1:ℝ)) := by
  rw [ZonalShift.parity 100 k (by decide) 1,(spherical_zonal_term_one 100 k (by decide)).1,mul_one]

lemma negative :
    let W (k : ℕ) := if k = 0 then avg ((9/8)^6) else
      if k < 6 then matched (6-k) else ((matched 1)^(k-6))⁻¹
    spherical_zonal_series 100 8 (fun k => coef k * W k) (-1) < 0 := by
  intro W
  have h : 100000000000000 / 103312242333169 ≤ ((matched 1)^2)⁻¹ := by
    have p : 0 < matched 1 := lt_of_lt_of_le (by norm_num) weight1.1
    have c := one_div_le_one_div_of_le (pow_pos p 2)
      (pow_le_pow_left₀ p.le weight1.2 2)
    norm_num [one_div] at c
    exact c
  rw [spherical_zonal_series_eq_sum_term]
  norm_num [sum_range_succ,coef,W,neg,avg]
  linarith only [weight5.1,weight4.2,weight3.1,weight2.2,weight1.1,h]

end MatchedFailure

open MatchedFailure

theorem op4040_matched_power_failure :
    let A (t : ℝ) := (t+t⁻¹)/2
    let R (j : ℕ) := op3583_radial_term 100 6 j (A (9/4)) /
      op3583_radial_term 100 6 j (A 2)
    let H (j : ℕ) := (A ((R j) ^ ((6:ℝ)/j))) ^ ((j:ℝ)/6)
    let W (k : ℕ) := if k = 0 then A ((9/8)^6) else
      if k < 6 then H (6-k) else ((H 1)^(k-6))⁻¹
    ∃ f : ℕ → ℝ, f 0 = 1 ∧
      (∀ k : ℕ, k ≤ 6 → 0 ≤ f k) ∧ (∀ k : ℕ, 6 < k → k ≤ 8 → f k ≤ 0) ∧
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 100 8 f x) ∧
      spherical_zonal_series 100 8 (fun k => f k * W k) (-1) < 0 := by
  intro A R H W
  refine ⟨coef,by simp [coef],?_,?_,?_,negative⟩
  · intro k hk
    interval_cases k <;> norm_num [coef]
  · intro k lo hi
    interval_cases k <;> norm_num [coef]
  intro x hx
  obtain ⟨l,r⟩ := abs_le.mp hx
  have a : 0 ≤ 1+x := by linarith
  have b : 0 ≤ 3-x := by linarith
  rw [expansion]
  positivity
