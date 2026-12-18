import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPrimitiveEndpointDegree
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_spine_endpoint_degree

Topic: combinatorics   Node: b82e8928aab9

Provenance: helper lemma. OP-3598 via arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7. Needed for auxiliary weights with a bounded chain of near-full descendant sets. Experiment 66948.

Let B be a polynomial in x with real polynomial coefficients in z, of x degree b, with B(1,z) monic integral, B(x,0) a nonzero constant, B(x,−1)=(1−x)^r and leading z coefficient x^b. Let D divide B with D(0,z)=1 and H the x primitive of D starting at zero. If H(1,z) divides (1+z)^d−1 for some positive d, then D(x,−1) equals (1−x) to its full x degree.
-/

namespace BonsaiSpine
open Polynomial BonsaiEndpoint
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)

lemma squeeze (u : ℝ) (i d : ℕ) (l : i ≤ d) (h : IsIntegral ℤ u)
    (e : |u * (1 / ((i:ℝ)+1))| = |1 / ((d:ℝ)+1)|) : i=d := by
  have eq : |u| = (i+1:ℝ) / (d+1:ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/(i+1:ℝ)),
        abs_of_pos (by positivity : (0:ℝ)<1/(d+1:ℝ)),←mul_div_assoc,mul_one] at e
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul] at e
    exact (eq_div_iff (by positivity)).mpr e
  have al : IsIntegral ℤ |u| := by rcases abs_choice u with p|p <;> rw [p]; exact h; exact h.neg
  let r : ℚ := (i+1:ℚ)/(d+1:ℚ)
  have re : algebraMap ℚ ℝ r = |u| := by rw [eq]; simp [r]
  have hi : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp (re.symm ▸ al)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (z:ℚ) = r at hz
  have hp : (0:ℚ) < z := by rw [hz]; unfold r; positivity
  have p : (0:ℤ) < z := by exact_mod_cast hp
  have hz' : 1 ≤ z := by omega
  have lower : 1 ≤ r := by rw [←hz]; exact_mod_cast hz'
  unfold r at lower
  rw [le_div_iff₀ (by positivity),one_mul] at lower
  exact le_antisymm l (by exact_mod_cast (le_of_add_le_add_right lower))

lemma endpoint (B D H : S) (b d r : ℕ) (w : ℝ) (f : Polynomial ℤ)
    (deg : B.natDegree=b) (bt : B.eval 1 = f.map (algebraMap ℤ ℝ)) (mono : f.Monic)
    (bz : B.map (evalRingHom (0:ℝ)) = C w) (wz : w ≠ 0)
    (bm : B.map (evalRingHom (-1:ℝ)) = (1-X)^r)
    (bl : (Bivariate.swap B).leadingCoeff = X^b) (hd : 0 < d)
    (h0 : H.eval 0 = 0) (h1 : D.eval 0 = 1) (dh : derivative H = D)
    (dv : D ∣ B) (unit : H.eval 1 ∣ (1+X)^d-1) :
    D.map (evalRingHom (-1:ℝ)) = (1-X)^D.natDegree := by
  have nd : D ≠ 0 := by intro z; simp [z] at h1
  have nb : B ≠ 0 := by intro z; simp [z] at bz; exact C_ne_zero.mpr wz bz.symm
  have a0 : D.map (evalRingHom (0:ℝ)) = 1 := by
    have div0 := map_dvd (mapRingHom (evalRingHom (0:ℝ))) dv
    change D.map _ ∣ B.map _ at div0
    rw [bz] at div0
    have deg0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit div0 ((isUnit_iff_ne_zero.mpr wz).map C))
    have eq := eq_C_of_natDegree_eq_zero deg0
    rwa [coeff_zero_eq_eval_zero,eval_zero_map,h1,map_one,C_1] at eq
  have ev : (D.eval 1).eval 0 = 1 := by
    change (evalRingHom (0:ℝ)) _ = _
    rw [←eval_one_map,a0,eval_one]
  have one : (D.eval 1).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro z; simp [z] at ev)
  let u := (D.eval 1).leadingCoeff⁻¹
  have un : u ≠ 0 := inv_ne_zero one
  have cu : IsUnit (C (C u) : S) := ((isUnit_iff_ne_zero.mpr un).map C).map C
  let E : S := C (C u) * D
  have en : E ≠ 0 := mul_ne_zero cu.ne_zero nd
  have ed : E.natDegree = D.natDegree := natDegree_C_mul (C_ne_zero.mpr un)
  have em : (E.eval 1).Monic := by
    rw [Monic,show E = C (C u) * D from rfl,eval_mul,eval_C,leadingCoeff_mul,leadingCoeff_C]
    exact inv_mul_cancel₀ one
  have div : E ∣ B := cu.mul_left_dvd.mpr dv
  have al : IsIntegral ℤ u := by
    have c := _root_.map_dvd (evalRingHom 1) div
    change E.eval 1 ∣ B.eval 1 at c
    rw [bt] at c
    have h := isIntegral_coeff_of_dvd f _ mono em c 0
    rwa [coeff_zero_eq_eval_zero,show E = C (C u) * D from rfl,eval_mul,eval_C,
        eval_mul,eval_C,ev,mul_one] at h
  have dl : (Bivariate.swap E).leadingCoeff = X^D.natDegree := by
    obtain ⟨G,g⟩ := div
    rw [g] at nb deg bl
    rw [←ed]
    exact transpose_lead E G b en (right_ne_zero_of_mul nb) deg bl em
  let A := C (C u) * H
  have ah : derivative A = E := by simp [A,E,dh]
  have d1 := BonsaiEndpoint.top A (by simp [A,h0]) D.natDegree (by rw [ah,dl])
  let g := evalRingHom (-1:ℝ)
  have dvd := map_dvd (mapRingHom g) dv
  change D.map g ∣ B.map g at dvd
  rw [bm] at dvd
  have pr : Prime (1-X : R) := by simpa using (prime_X_sub_C (1:ℝ)).neg
  obtain ⟨i,hi⟩ := exact_pow _ _ 0 _ pr dvd (by rw [eval_zero_map,h1,map_one]) (by simp)
  have bot := primitive_bottom (H.map g) i (by rw [eval_zero_map,h0,map_zero])
    (by rw [derivative_map,dh,hi])
  rw [eval_one_map] at bot
  have divA : A.eval 1 ∣ (1+X)^d-1 := by
    rw [show A = C (C u) * H from rfl,eval_mul,eval_C]
    exact ((isUnit_iff_ne_zero.mpr un).map C).mul_left_dvd.mpr unit
  have test := BonsaiEndpoint.divisors _ d hd divA
  rw [d1,show A = C (C u)*H from rfl,eval_mul,eval_C,eval_mul,eval_C] at test
  change |u * g (H.eval 1)| = _ at test
  rw [bot] at test
  have l : i ≤ D.natDegree := by
    have a : (D.map g).natDegree ≤ D.natDegree := natDegree_map_le
    rw [hi,natDegree_pow,show (1-X:R).natDegree = 1 by rw [show (1-X:R) = -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C]] at a
    simpa using a
  rw [←squeeze u i _ l al test]
  exact hi

end
end BonsaiSpine

theorem bonsai_spine_endpoint_degree (B D H : Polynomial (Polynomial ℝ)) (b d r : ℕ)
    (w : ℝ) (f : Polynomial ℤ) (deg : B.natDegree=b)
    (bt : B.eval 1 = f.map (algebraMap ℤ ℝ)) (mono : f.Monic)
    (bz : B.map (Polynomial.evalRingHom (0:ℝ)) = Polynomial.C w) (wz : w ≠ 0)
    (bm : B.map (Polynomial.evalRingHom (-1:ℝ)) = (1-Polynomial.X)^r)
    (bl : (Polynomial.Bivariate.swap B).leadingCoeff = Polynomial.X^b) (hd : 0 < d)
    (h0 : H.eval 0 = 0) (h1 : D.eval 0 = 1) (dh : Polynomial.derivative H = D)
    (dv : D ∣ B) (unit : H.eval 1 ∣ (1+Polynomial.X)^d-1) :
    D.map (Polynomial.evalRingHom (-1:ℝ)) = (1-Polynomial.X)^D.natDegree := by
  exact BonsaiSpine.endpoint B D H b d r w f deg bt mono bz wz bm bl hd h0 h1 dh dv unit
