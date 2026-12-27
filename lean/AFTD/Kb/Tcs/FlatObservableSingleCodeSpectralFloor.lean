import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatObservableFamilyPurity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_single_code_spectral_floor

Topic: quantum   Node: 4008c74e6c0f

Provenance: original. Related work: OP-4066. Theorem 2 of arXiv:2610.36076 treats Pauli subsets. Compare the symmetric-tensor condition of arXiv:1102.0948 Corollary 5 and the scalar compression results flat_observable_compression_columns and flat_observable_single_code_square_root_gap. This bound concerns the entire spectrum without a condition on the kernel.

Let k, r, m be natural numbers, k ≥ 64 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Let B be k times the trace-orthogonal projection of P onto the complex span of the A i. Then B + (1 + 16/k)I is positive semidefinite.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction Matrix Finset
namespace FlatFloor
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def psi (A : Fam r m) (T : Mat m) : Mat r := ∑ j, (∑ i, T i j • A i) * A j

lemma psi_herm (ha : ∀ i, (A i).IsHermitian) {T : Mat m} (th : T.IsHermitian) :
    (psi A T).IsHermitian := by
  show (psi A T)ᴴ = psi A T
  simp only [psi, Matrix.sum_mul, Matrix.smul_mul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, fun i => (ha i).eq]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [th.apply]

lemma psi_trace (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) (T : Mat m) :
    (psi A T).trace = T.trace := by
  change (psi A T).trace = ∑ j, T j j
  simp [psi, Matrix.sum_mul, Matrix.trace_sum, hg]

lemma psi_pos (ha : ∀ i, (A i).IsHermitian) {T : Mat m} (th : T.PosSemidef) :
    (psi A T).PosSemidef := by
  obtain ⟨B, hB⟩ := FlatCov.factor th
  let Y : Fam r m := fun l => ∑ i, B i l • A i
  have col (j : Fin m) : (∑ i, (B*Bᴴ) i j • A i) = ∑ l, star (B j l) • Y l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, Y,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by rw [mul_comm (B i l)]
  have adj (l : Fin m) : (Y l)ᴴ = ∑ j, star (B j l) • A j := by
    simp only [Y, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun i => (ha i).eq]
  have decomp : psi A T = ∑ l, Y l * (Y l)ᴴ := by
    rw [← hB]
    unfold psi
    simp_rw [col, Matrix.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => by rw [adj, Matrix.mul_sum]; simp only [Matrix.mul_smul]
  rw [decomp]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_self_mul_conjTranspose _

lemma psi_bound (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (hr : 0 < (r:ℝ))
    (hc : 0 < c) (hc2 : c ≤ 1/2) (T : Mat m) (th : T.IsHermitian) :
    (psi A T).IsHermitian ∧ (psi A T).trace = T.trace ∧
    energy (psi A T - (T.trace/(r:ℂ)) • (1:Mat r)) ≤ c*(c*r+1)*energy T := by
  refine ⟨psi_herm ha th, psi_trace hg T, ?_⟩
  let Z := psi A T - (T.trace/(r:ℂ)) • (1:Mat r)
  let Y : Fam r m := fun j => ∑ i, T i j • A i
  have ztr : Z.trace = 0 := by
    have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold Z
    rw [Matrix.trace_sub, psi_trace hg T, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ rn, sub_self]
  have col (j i : Fin m) : (A i * Y j).trace = T i j := by
    simp [Y, Matrix.mul_sum, Matrix.trace_sum, hg]
  have fixed (j : Fin m) : part A (Y j) = Y j := by
    change (∑ i, (A i * Y j).trace • A i) = ∑ i, T i j • A i
    simp only [col]
  have adj (j : Fin m) : (Y j)ᴴ = ∑ i, star (T i j) • A i := by
    simp only [Y, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun i => (ha i).eq]
  have total : ∑ j, energy (Y j) = energy T := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ec]
    change (∑ j, ((Y j)ᴴ * Y j).trace) = ∑ j, (Tᴴ * T) j j
    refine sum_congr rfl fun j _ => ?_
    rw [adj, Matrix.mul_apply]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, col, Matrix.conjTranspose_apply]
  have per (j : Fin m) : ((part A (Z * A j))ᴴ * Y j).trace =
      (Zᴴ * (Y j * A j)).trace := by
    rw [part_star ha, FlatAction.self, fixed, Matrix.conjTranspose_mul, (ha j).eq,
      Matrix.mul_assoc, Matrix.trace_mul_comm (A j), Matrix.mul_assoc]
  have pairing : ∑ j, ((part A (Z * A j))ᴴ * Y j).trace = (energy Z : ℂ) := by
    have drop (s : ℂ) : (Zᴴ * (psi A T - s • (1:Mat r))).trace = (Zᴴ * psi A T).trace := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_conjTranspose, ztr, star_zero, smul_zero, sub_zero]
    simp_rw [per]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, ec]
    exact (drop (T.trace/(r:ℂ))).symm
  have bd := FlatAction.cs (fun j => part A (Z * A j)) Y
  rw [pairing, Complex.normSq_ofReal, total, genR h ha ht hg Z, ztr, map_zero,
    mul_zero, add_zero] at bd
  change energy Z ≤ c*(c*r+1)*energy T
  rcases (ep Z).eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg (by positivity) (ep T)
  have neg : (2*c-1)*energy (part A Z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc2]) (ep _)
  apply le_of_mul_le_mul_left _ hz
  linarith only [bd, mul_nonpos_of_nonpos_of_nonneg neg (ep T)]

end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFloor
noncomputable section
open QUniform FlatAction FlatPair
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {P X L : Mat r} {c : ℝ}

def J (A : Fam r m) (P X : Mat r) : Mat m :=
  Matrix.of fun i j => (A i * P * A j * X).trace

lemma J_trace (A : Fam r m) (P X : Mat r) :
    (J A P X).trace = (avg A P * X).trace := by
  change ∑ i, (A i * P * A i * X).trace = _
  simp only [avg, Matrix.sum_mul, trace_sum]

lemma J_herm (ha : ∀ i, (A i).IsHermitian) (ph : P.IsHermitian) (xh : X.IsHermitian) :
    (J A P X).IsHermitian := by
  change (J A P X)ᴴ = J A P X
  ext i j
  rw [conjTranspose_apply, J, of_apply, of_apply, ← trace_conjTranspose,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, ph.eq, xh.eq,
    (ha i).eq, (ha j).eq, trace_mul_comm X]
  simp only [Matrix.mul_assoc]

lemma J_pos (ha : ∀ i, (A i).IsHermitian) (ph : P.IsHermitian) (pp : P*P=P)
    {X : Mat r} (xh : X.PosSemidef) : (J A P X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (J_herm ha ph xh.1) ?_
  intro x
  let U := ∑ i, x i • A i
  have uh : Uᴴ = ∑ i, star (x i) • A i := by
    simp only [U, conjTranspose_sum, conjTranspose_smul, fun i => (ha i).eq]
  have lin (Y : Mat r) : (Y * U * X).trace = ∑ j, (Y * A j * X).trace * x j := by
    simp only [U, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have eq : star x ⬝ᵥ (J A P X *ᵥ x) = (Uᴴ * P * U * X).trace := by
    change ∑ i, star (x i) * (∑ j, (A i * P * A j * X).trace * x j) = _
    rw [uh]
    simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, lin]
  rw [eq]
  have h := (xh.mul_mul_conjTranspose_same (P * U)).trace_nonneg
  rw [trace_mul_cycle, conjTranspose_mul, ph.eq, ← Matrix.mul_assoc (Uᴴ * P) P U,
    Matrix.mul_assoc Uᴴ P P, pp] at h
  exact h

lemma J_sq (pp : P*P=P) (xp : X*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P) :
    J A P X * J A P X = J A P (X * L * X) := by
  have co (j : Fin m) : P * part A (P * (A j * X)) = P * (A j * X) * L := by
    have zt : (P * (A j * X)).trace = 0 := by
      calc
        _ = (P * (A j * X) * P).trace := by rw [trace_mul_cycle, pp]
        _ = 0 := by
          rw [Matrix.mul_assoc P, Matrix.mul_assoc (A j), xp, Matrix.mul_zero,
            Matrix.mul_zero, trace_zero]
    rw [col, zt, mul_zero, zero_smul, add_zero]
  ext i j
  calc
    _ = (A i * (P * part A (P * (A j * X))) * X).trace := by
      rw [Matrix.mul_apply]
      simp only [J, of_apply, part, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [co]; simp only [J, of_apply, Matrix.mul_assoc]

lemma J_energy (ha : ∀ i, (A i).IsHermitian) (ph : P.IsHermitian) (pp : P*P=P)
    (xh : X.IsHermitian) (xp : X*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (av : avg A P = (k:ℂ) • L + (c:ℂ) • P) :
    energy (J A P X) = k*(X*L*X*L).trace.re := by
  have zt : (P * (X * L * X)).trace = 0 := by
    rw [trace_mul_comm, Matrix.mul_assoc (X * L) X P, xp, Matrix.mul_zero, trace_zero]
  rw [energy, (J_herm ha ph xh).eq, J_sq pp xp col, J_trace, av, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, zt, smul_zero,
    add_zero, trace_mul_comm L, smul_eq_mul, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]

end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction Matrix Finset
namespace FlatFloor
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

lemma floor_psd_of_energy {r : ℕ} (Z : Mat r) (zh : Z.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (he : energy Z ≤ t^2) :
    (Z + (t:ℂ) • (1:Mat r)).PosSemidef := by
  let U : Mat r := zh.eigenvectorUnitary
  let v := zh.eigenvalues
  let T := fun f : Fin r → ℝ => U * diagonal (fun i => (f i : ℂ)) * Uᴴ
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self zh.eigenvectorUnitary
  have ev : Z = T v := by
    simpa [T,U,v,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using zh.spectral_theorem
  have prod (f g : Fin r → ℝ) : T f * T g = T (fun i => f i*g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
    simp
  have tr (f : Fin r → ℝ) : (T f).trace = ((∑ i, f i : ℝ) : ℂ) := by
    unfold T
    rw [trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal,Complex.ofReal_sum]
  have en : energy Z = ∑ i, v i*v i := by
    rw [energy,zh.eq,ev,prod,tr,Complex.ofReal_re]
  have lb (i : Fin r) : 0 ≤ v i + t := by
    have hi : v i * v i ≤ t^2 := by
      rw [en] at he
      exact (single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg _) (mem_univ i)).trans he
    by_contra! bad
    have h : 0 < (-v i-t)*(-v i+t) :=
      mul_pos (by linarith only [bad]) (by linarith only [bad,ht])
    linarith only [h,hi]
  have z : (diagonal fun j => ((v j+t:ℝ):ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun j => by exact ⟨lb j,rfl⟩)
  have zz := z.mul_mul_conjTranspose_same U
  have deq : diagonal (fun j => ((v j+t:ℝ):ℂ)) =
      diagonal (fun i => (v i:ℂ)) + (t:ℂ) • (1:Mat r) := by
    ext i j
    by_cases h : i = j <;> simp [h,diagonal_apply,Matrix.one_apply]
  unfold T at ev
  rw [deq,Matrix.mul_add,Matrix.add_mul,← ev,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,mul_eq_one_comm.mp hu] at zz
  exact zz

private lemma floor_slack {b d : ℝ} (hb : 31/32 ≤ b) (hd : 0 ≤ d) :
    0 ≤ (b*b*b)*(15*d) - ((b*b*(5/2*d) + 9/8*(b*(5/2*d)+9/8*(5/2*d)+2*d) + d) + 2*d) := by
  have bp : 0 < b := by linarith
  have h : b*b*(5/2) + 9/8*(b*(5/2)+9/8*(5/2)+2) + 1 + 2 ≤ 15*b^3 := by
    linarith only [hb, mul_le_mul_of_nonneg_right hb bp.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  linarith only [mul_le_mul_of_nonneg_right h hd]

lemma iterate {k r : ℕ} (hk : 64 ≤ (k:ℝ)) (b : ℝ) (hb : 31/32 ≤ b)
    (Q s : Mat r) (qh : Q.IsHermitian) (qp : Q*Q=Q) (sh : s.IsHermitian)
    (en : energy s ≤ 9/8*k) (L : Mat r → Mat r)
    (mono : ∀ Z W : Mat r, (Z-W).PosSemidef → (L Z - L W).PosSemidef)
    (lin : ∀ (x y : ℝ) (Z W : Mat r),
      L ((x:ℂ) • Z - (y:ℂ) • W) = (x:ℂ) • L Z - (y:ℂ) • L W)
    (mass : ((9/8:ℂ) • Q - L Q).PosSemidef)
    (decomp : ∀ Z : Mat r, Z.IsHermitian → ∃ (a : ℝ) (H : Mat r),
      L Z = (a:ℂ) • Q + H ∧ H.IsHermitian ∧ a^2 ≤ ((4/3)/(k:ℝ)^2)*energy Z ∧
      energy H ≤ ((4/3)/(k:ℝ))*energy Z)
    (first : ∃ (a : ℝ) (H : Mat r), L s = (a:ℂ) • Q + H ∧ 0 ≤ a ∧
      H.IsHermitian ∧ energy H ≤ ((4/3)/(k:ℝ))*energy s)
    (low : ((b:ℂ) • s + (((5/2)/k:ℝ):ℂ) • Q - L s).PosSemidef) :
    (s + (((15:ℝ)/k:ℝ):ℂ) • (1:Mat r)).PosSemidef := by
  have kp : 0 < (k:ℝ) := by linarith only [hk]
  have bp : 0 < b := by linarith only [hb]
  let d : ℝ := 1/k
  have dp : 0 < d := by unfold d; positivity
  rw [show (5/2)/(k:ℝ) = 5/2*d by unfold d; ring] at low
  have qpos : Q.PosSemidef := by
    simpa only [qh.eq,qp] using posSemidef_conjTranspose_mul_self Q
  have qle : ((1:Mat r)-Q).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ((1:Mat r)-Q)
    rw [conjTranspose_sub,conjTranspose_one,qh.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,qp,sub_self,sub_zero] at h
    exact h
  have nn {x : ℝ} (hx : 0 ≤ x) : (0:ℂ) ≤ (x:ℂ) := ⟨hx,rfl⟩
  have advance (j c : ℝ) (hj : 0 ≤ j) (hc : 0 ≤ c) (H : Mat r)
      (h : ((j:ℂ) • s + (c:ℂ) • Q - H).PosSemidef) :
      ((((j*b:ℝ):ℂ) • s + ((j*(5/2*d)+9/8*c:ℝ):ℂ) • Q) - L H).PosSemidef := by
    have h1 := mono _ _ h
    have la : L ((j:ℂ) • s + (c:ℂ) • Q) = (j:ℂ) • L s + (c:ℂ) • L Q := by
      simpa only [Complex.ofReal_neg,neg_smul,sub_neg_eq_add] using lin j (-c) s Q
    rw [la] at h1
    have h2 := (h1.add (low.smul (nn hj))).add (mass.smul (nn hc))
    convert h2 using 1
    push_cast
    module
  have peel (j c a w : ℝ) (H V : Mat r)
      (h : ((j:ℂ) • s + (c:ℂ) • Q - L V).PosSemidef)
      (eq : L V = (a:ℂ) • Q + H) (ha : 0 ≤ a+w) :
      ((j:ℂ) • s + ((c+w:ℝ):ℂ) • Q - H).PosSemidef := by
    rw [eq] at h
    convert h.add (qpos.smul (nn ha)) using 1
    push_cast
    module
  obtain ⟨a₁,H₁,eq₁,ha₁,hh₁,e₁⟩ := first
  obtain ⟨a₂,H₂,eq₂,hh₂,ha₂,e₂⟩ := decomp H₁ hh₁
  obtain ⟨a₃,H₃,eq₃,hh₃,ha₃,e₃⟩ := decomp H₂ hh₂
  have bound₁ : energy H₁ ≤ 3/2 := by
    apply e₁.trans
    calc
      _ ≤ (4/3)/(k:ℝ)*(9/8*k) := mul_le_mul_of_nonneg_left en (by positivity)
      _ = 3/2 := by field_simp <;> ring
  have bound₂ : energy H₂ ≤ 2/(k:ℝ) := by
    apply e₂.trans
    calc
      _ ≤ (4/3)/(k:ℝ)*(3/2) := mul_le_mul_of_nonneg_left bound₁ (by positivity)
      _ = _ := by ring
  have small₂ : energy H₂ ≤ 1/2 :=
    bound₂.trans ((div_le_iff₀ kp).mpr (by linarith only [hk]))
  have bound₃ : energy H₃ ≤ (2*d)^2 := by
    apply e₃.trans
    calc
      _ ≤ (4/3)/(k:ℝ)*(2/k) := mul_le_mul_of_nonneg_left bound₂ (by positivity)
      _ = (8/3)/(k:ℝ)^2 := by ring
      _ ≤ 4/(k:ℝ)^2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by unfold d; ring
  have p₁ : ((b:ℂ) • s + (((5/2*d:ℝ)):ℂ) • Q - H₁).PosSemidef := by
    rw [eq₁] at low
    convert low.add (qpos.smul (nn ha₁)) using 1
    module
  have loss₂ : 0 ≤ a₂ + 2*d := by
    have f : a₂^2 ≤ 2*d^2 := ha₂.trans (by
      apply (mul_le_mul_of_nonneg_left bound₁ (by positivity : 0 ≤ (4/3)/(k:ℝ)^2)).trans
      unfold d
      exact le_of_eq (by ring))
    nlinarith
  have loss₃ : 0 ≤ a₃ + d := by
    have f : a₃^2 ≤ d^2 := ha₃.trans (by
      apply (mul_le_mul_of_nonneg_left small₂ (by positivity : 0 ≤ (4/3)/(k:ℝ)^2)).trans
      unfold d
      field_simp
      <;> norm_num)
    nlinarith
  have p₂ := peel _ _ _ _ _ _ (advance b (5/2*d) bp.le (by positivity) H₁ p₁) eq₂ loss₂
  have p₃ := peel _ _ _ _ _ _ (advance (b*b) (b*(5/2*d)+9/8*(5/2*d)+2*d) (by positivity)
    (by positivity) H₂ p₂) eq₃ loss₃
  let w := b*b*(5/2*d)+9/8*(b*(5/2*d)+9/8*(5/2*d)+2*d)+d
  change ((((b*b*b:ℝ):ℂ) • s + (w:ℂ) • Q) - H₃).PosSemidef at p₃
  have tail := floor_psd_of_energy H₃ hh₃ (2*d) (by positivity) bound₃
  have wp : 0 ≤ w := by unfold w; positivity
  have slack : 0 ≤ (b*b*b)*(15*d) - (w+2*d) := floor_slack hb dp.le
  have idp : (1:Mat r).PosSemidef := Matrix.PosSemidef.one
  have final : (((b*b*b:ℝ):ℂ) • (s + (((15:ℝ)/k:ℝ):ℂ) • (1:Mat r))).PosSemidef := by
    have hw := ((p₃.add tail).add (qle.smul (nn wp))).add (idp.smul (nn slack))
    rw [show (15:ℝ)/k = 15*d by unfold d; ring]
    convert hw using 1
    push_cast
    module
  have bz : b*b*b ≠ 0 := by positivity
  have nz : ((b*b*b:ℝ):ℂ) ≠ 0 := by exact_mod_cast bz
  have h := final.smul (inv_nonneg.mpr (nn (show 0 ≤ b*b*b by positivity)))
  rwa [inv_smul_smul₀ nz] at h

end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFloor
noncomputable section
open QUniform FlatCode FlatAction FlatPair
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S : Mat r}


lemma prod_nonneg (p : P.PosSemidef) (q : Q.PosSemidef) : 0 ≤ (P*Q).trace.re := by
  obtain ⟨Z,h⟩ := FlatCov.factor p
  rw [← h, trace_mul_cycle,trace_mul_cycle]
  simpa only [Complex.zero_re, Matrix.mul_assoc] using (q.conjTranspose_mul_mul_same Z).trace_nonneg.1

lemma prod_bound (p : X.PosSemidef) (h : ((t:ℂ) • (1:Mat r) - L).PosSemidef) :
    (X*L).trace.re ≤ t*X.trace.re := by
  have u := prod_nonneg p h
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im] at u
  linarith

lemma norm_bound (xh : X.IsHermitian) (lp : L.PosSemidef)
    (h : ((t:ℂ) • (1:Mat r) - L).PosSemidef) (tp : 0 ≤ t) :
    (X*L*X*L).trace.re ≤ t^2*energy X := by
  have a : (X * L * X).PosSemidef := by
    simpa only [xh.eq] using lp.conjTranspose_mul_mul_same X
  have b : (X * X).PosSemidef := by
    simpa only [xh.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  apply (prod_bound a h).trans
  rw [energy,xh.eq,trace_mul_cycle,sq,_root_.mul_assoc t t]
  exact mul_le_mul_of_nonneg_left (prod_bound b h) tp

lemma corner_le (qh : Q.IsHermitian) (qp : Q*Q=Q) (X : Mat r) :
    energy (Q*X*Q) ≤ energy X := by
  have a (Z : Mat r) : energy (Q*Z) ≤ energy Z := by
    have u := ep (Z-Q*Z)
    rw [minus] at u
    have e : energy (Q*Z) = (Zᴴ * (Q*Z)).trace.re := by
      simp only [energy,conjTranspose_mul,qh.eq,Matrix.mul_assoc,
        ← Matrix.mul_assoc Q Q,qp]
    linarith only [e,u]
  refine le_trans ?_ (a X)
  rw [← es (Q*X*Q),conjTranspose_mul,qh.eq]
  exact (a _).trans_eq (es _)

lemma trace_bound (Z : Mat r) : Z.trace.re^2 ≤ r*energy Z := by
  have g := FlatAction.cs (fun _ : Fin 1 => (1:Mat r)) (fun _ : Fin 1 => Z)
  have h : Complex.normSq Z.trace ≤ (r:ℝ)*energy Z := by
    simpa [energy] using g
  rw [sq]
  exact (Complex.re_sq_le_normSq _).trans h


def transfer (A : Fam r m) (P Q X : Mat r) : Mat r :=
    Q * psi A (J A P (Q*X*Q)) * Q

lemma psi_J (A : Fam r m) (P X : Mat r) :
    psi A (J A P X) = ∑ i, part A (P*A i*X)*A i := by
  simp only [psi,J,Matrix.of_apply,part,Matrix.mul_assoc]

lemma Tlin (A : Fam r m) (P Q : Mat r) (x y : ℝ) (Z W : Mat r) :
    transfer A P Q ((x:ℂ) • Z - (y:ℂ) • W) =
      (x:ℂ) • transfer A P Q Z - (y:ℂ) • transfer A P Q W := by
  simp only [transfer,psi_J, Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul, Matrix.mul_smul,
    part_sub,part_scale,sum_sub_distrib,← smul_sum]

lemma Tpos (ha : ∀ i, (A i).IsHermitian) (ph : P.IsHermitian) (pp : P*P=P)
    (qh : Q.IsHermitian) (Z W : Mat r) (h : (Z-W).PosSemidef) :
    (transfer A P Q Z - transfer A P Q W).PosSemidef := by
  have a := Tlin A P Q 1 1 Z W
  simp only [Complex.ofReal_one, one_smul] at a
  rw [← a]
  have f := h.conjTranspose_mul_mul_same Q
  rw [qh.eq] at f
  simpa only [transfer,qh.eq] using (psi_pos ha (J_pos ha ph pp f)).conjTranspose_mul_mul_same Q


lemma transfer_bound (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hr : (r:ℝ) = (k:ℝ)^2) (hk : 64 ≤ (k:ℝ)) (hm : (m:ℝ) ≤ (k:ℝ)^3)
    (hc : 0 < c) (hc1 : c*(c*r+1) ≤ 1) (hc2 : c*k ≤ 1)
    (ph : P.IsHermitian) (pp : P*P=P)
    (qh : Q.IsHermitian) (qp : Q*Q=Q) (qz : Q*P=0)
    (lp : L.PosSemidef) {u : ℝ} (upos : 0 ≤ u) (um : u*k ≤ 9/8)
    (lh : ((u:ℂ) • (1:Mat r) - L).PosSemidef)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (av : avg A P = (k:ℂ) • L + (c:ℂ) • P)
    (Z : Mat r) (zh : Z.IsHermitian) :
    ∃ H : Mat r, let a := (J A P (Q*Z*Q)).trace.re / r
                 transfer A P Q Z = (a:ℂ) • Q + H ∧ H.IsHermitian ∧
                 a^2 ≤ ((4/3)/(k:ℝ)^2)*energy Z ∧ energy H ≤ ((4/3)/(k:ℝ))*energy Z := by
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr];positivity
  let U := Q*Z*Q
  have uh : U.IsHermitian := by
    change Uᴴ=U
    simp only [U,conjTranspose_mul,qh.eq,zh.eq,Matrix.mul_assoc]
  have up : U*P=0 := by simp [U,Matrix.mul_assoc,qz]
  let T := J A P U
  have th : T.IsHermitian := J_herm ha ph uh
  have ub : energy T ≤ ((4/3)/(k:ℝ))*energy Z := by
    have cp : (k:ℝ)*u^2 ≤ (4/3)/(k:ℝ) := by
      rw [le_div_iff₀ kp]
      linarith only [pow_le_pow_left₀ (by positivity) um 2]
    rw [show T=J A P U by rfl,J_energy ha ph pp uh up col av]
    calc
      _ ≤ (k:ℝ)*(u^2*energy U) :=
        mul_le_mul_of_nonneg_left (norm_bound uh lp lh upos) kp.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul cp (corner_le qh qp Z) (ep U) (by positivity)
  have hc0 : c ≤ 1/2 := by nlinarith only [hc,hc2,hk]
  obtain ⟨sh,_,bd⟩ := psi_bound h ha ht hg rp hc hc0 T th
  let a := T.trace.re/(r:ℝ)
  have et : (a:ℂ)=T.trace/(r:ℂ) := by
    have tr : (T.trace.re:ℂ)=T.trace := by
      simpa only [Matrix.one_mul] using hermreal (Matrix.isHermitian_one (n:=Fin m) (α:=ℂ)) th
    simp only [a,Complex.ofReal_div,Complex.ofReal_natCast,tr]
  let Y := psi A T - (a:ℂ) • (1:Mat r)
  have yh : Y.IsHermitian := by
    change Yᴴ=Y
    simp [Y,sh.eq]
  refine ⟨Q*Y*Q, ?_, ?_, ?_, ?_⟩
  · change Q * psi A T * Q = (a:ℂ) • Q + Q * Y * Q
    simp only [Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,qp]
    abel
  · change (Q*Y*Q)ᴴ=Q*Y*Q
    simp [qh.eq,yh.eq,Matrix.mul_assoc]
  · change (T.trace.re/(r:ℝ))^2 ≤ _
    rw [div_pow,div_le_iff₀ (by positivity : (0:ℝ)<(r:ℝ)^2),hr]
    calc
      _ ≤ (m:ℝ)*energy T := trace_bound T
      _ ≤ (k:ℝ)^3*(((4/3)/k)*energy Z) := mul_le_mul hm ub (ep _) (by positivity)
      _ = _ := by field_simp
  · apply (corner_le qh qp Y).trans
    unfold Y
    rw [et]
    exact bd.trans ((mul_le_of_le_one_left (ep T) hc1).trans ub)
end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFloor
noncomputable section
open QUniform FlatCode FlatAction FlatPair
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S : Mat r}

lemma square_bound {r : ℕ} (Z : Mat r) (zh : Z.IsHermitian)
    (t : ℝ) (he : energy Z ≤ t) :
    ((t:ℂ) • (1:Mat r) - Z*Z).PosSemidef := by
  let U : Mat r := zh.eigenvectorUnitary
  let v := zh.eigenvalues
  let T := fun f : Fin r → ℝ => U * diagonal (fun i => (f i : ℂ)) * Uᴴ
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self zh.eigenvectorUnitary
  have ev : Z = T v := by
    simpa [T,U,v,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using zh.spectral_theorem
  have prod (f g : Fin r → ℝ) : T f * T g = T (fun i => f i*g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
    simp
  have tr (f : Fin r → ℝ) : (T f).trace = ((∑ i, f i : ℝ) : ℂ) := by
    unfold T
    rw [trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal,Complex.ofReal_sum]
  have en : energy Z = ∑ i, v i*v i := by
    rw [energy,zh.eq,ev,prod,tr,Complex.ofReal_re]
  have lb (i : Fin r) : 0 ≤ t - v i*v i := by
    rw [en] at he
    exact sub_nonneg.mpr ((single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg _) (mem_univ i)).trans he)
  have z : (diagonal fun j => ((t-v j*v j:ℝ):ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun j => by exact ⟨lb j,rfl⟩)
  have zz := z.mul_mul_conjTranspose_same U
  have deq : diagonal (fun j => ((t-v j*v j:ℝ):ℂ)) =
      (t:ℂ) • (1:Mat r) - diagonal (fun i => ((v i*v i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h,diagonal_apply,Matrix.one_apply]
  rw [ev,prod]
  rw [deq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,mul_eq_one_comm.mp hu] at zz
  exact zz

lemma J_id (h : flat A c) (ht : ∀ i,(A i).trace=0)
    (ha : ∀ i, (A i).IsHermitian) (ph : P.IsHermitian) (pp : P*P=P)
    (qh : Q.IsHermitian) (qp : Q*Q=Q) (qz : Q*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (eq : (k:ℂ)^2 • (Q*L*Q)=(k:ℂ) • Q - S) :
    (((c:ℂ)*((r:ℂ)+1)) • (1:Mat r) - (k:ℂ) • psi A (J A P Q) -
      psi A (J A P S)).PosSemidef := by
  let T := J A P Q
  have th : T.IsHermitian := J_herm ha ph qh
  have sq : (k:ℂ)^2 • (T*T) = (k:ℂ) • T - J A P S := by
    unfold T
    rw [J_sq pp qz col]
    have g : (k:ℂ)^2 • J A P (Q*L*Q) = J A P ((k:ℂ)^2 • (Q*L*Q)) := by
      ext i j
      simp only [J,Matrix.of_apply,Matrix.smul_apply,Matrix.mul_smul,trace_smul]
    rw [g,eq]
    ext i j
    simp only [J,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_sub,
      Matrix.mul_smul,trace_smul,trace_sub]
  let V := 1-(k:ℂ) • T
  have vv : Vᴴ*V = 1-(k:ℂ) • T - J A P S := by
    rw [show V=1-(k:ℂ) • T from rfl,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
      th.eq,Complex.star_def,map_natCast,Matrix.sub_mul,Matrix.mul_sub ((k:ℂ) • T),
      Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,sq]
    abel
  have u := psi_pos ha (Matrix.posSemidef_conjTranspose_mul_self V)
  have e1 : psi A (1:Mat m) = ((c:ℂ)*((r:ℂ)+1)) • (1:Mat r) := by
    rw [← QUniform.size h ht]
    simp [psi,Matrix.one_apply]
  have w : psi A (1-(k:ℂ) • T - J A P S) =
      psi A 1 - (k:ℂ) • psi A T - psi A (J A P S) := by
    simp only [psi,Matrix.sub_apply,Matrix.smul_apply,sub_smul,smul_eq_mul,mul_smul,
      sum_sub_distrib,← smul_sum,Matrix.sub_mul,Matrix.smul_mul]
  rwa [vv,w,e1] at u


lemma psi_all (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (ph : P.IsHermitian)
    (pk : P.trace=k) :
    psi A (J A P 1) = ((c:ℂ)*(c*r+1)) • P +
      (2*(c:ℂ)-1) • part A P + ((c:ℂ)*(1-c)*k) • (1:Mat r) := by
  have g := congrArg Matrix.conjTranspose (collapse_all h ht hg P)
  rw [psi_J]
  simpa only [conjTranspose_sum,conjTranspose_mul,fun i => (ha i).eq,part_star ha,
    ph.eq,conjTranspose_add,conjTranspose_smul,Complex.star_def,map_mul,map_sub,map_add,
    map_natCast,Complex.conj_ofReal,map_ofNat,map_one,conjTranspose_one,pk,Matrix.mul_one] using g

lemma psi_P (z : Mark A k t P B) {a : Fin m → ℂ}
    (ac : ∀ i, P*A i*P=a i • P) :
    (k:ℂ)^3 • psi A (J A P P) = B*B := by
  have e : psi A (J A P P) = part A P * ∑ i, a i • A i := by
    rw [psi_J,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => by rw [ac,part_scale,Matrix.smul_mul,Matrix.mul_smul]
  rw [e,z.link,Matrix.smul_mul,Matrix.mul_smul]
  rw [FlatFiber.coeffs z.pp z.pk ac]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

lemma psi_sum (A : Fam r m) (P : Mat r) :
    psi A (J A P (1-P)) = psi A (J A P 1) - psi A (J A P P) := by
  simp only [psi_J,Matrix.mul_sub,part_sub,Matrix.sub_mul,sum_sub_distrib]

lemma mass_upper (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (qh : Q.IsHermitian) (qp : Q*Q=Q) (qz : Q*P=0)
    (qe : Q=1-P) (kp : 0 < (k:ℝ)) (bp : 0 ≤ 1-2*c)
    (lb : (B+(((1+(k:ℝ)/8):ℝ):ℂ) • (1:Mat r)).PosSemidef)
    (num : 0 ≤ 9/8*k - c*(1-c)*k^2 - (1-2*c)*(1+k/8)) :
    ((9/8:ℂ) • Q - transfer A P Q Q).PosSemidef := by
  have ppos : P.PosSemidef := by
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have qpos : Q.PosSemidef := by
    simpa only [qh.eq,qp] using Matrix.posSemidef_conjTranspose_mul_self Q
  have nn (x : ℝ) (hx : 0 ≤ x) : (0:ℂ) ≤ x := ⟨hx,rfl⟩
  have p := (qpos.smul (nn _ num)).add
    ((lb.conjTranspose_mul_mul_same Q).smul (nn _ bp))
  have a : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by exact_mod_cast kp.ne')
  have f : ((k:ℂ) • ((9/8:ℂ) • Q - Q * psi A (J A P 1) * Q)).PosSemidef := by
    rw [psi_all h ha ht hg z.ph z.pk]
    rw [qh.eq] at p
    convert p using 1
    rw [z.link]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,qz,Matrix.zero_mul,qp,smul_zero]
    push_cast
    module
  have f' := f.smul (inv_nonneg.mpr (nn _ kp.le))
  rw [Complex.ofReal_natCast,inv_smul_smul₀ a] at f'
  have g := (psi_pos ha (J_pos ha z.ph z.pp ppos)).conjTranspose_mul_mul_same Q
  rw [qh.eq] at g
  unfold transfer
  rw [qp,qp,qe,psi_sum]
  rw [← qe]
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_eq_add_sub,add_sub_right_comm]
  exact f'.add g


lemma low_matrix (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (qh : Q.IsHermitian) (qp : Q*Q=Q) (qz : Q*P=0)
    (qe : Q=1-P) (kp : 0 < (k:ℝ)) {a : Fin m → ℂ}
    (ac : ∀ i, P*A i*P=a i • P)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (eq : (k:ℂ)^2 • (Q*L*Q)=(k:ℂ) • Q - S)
    (ss : Q*S*Q=S)
    (se : S = Q*B*Q + ((1:ℂ)+d) • Q)
    (ub : ((3/2*(k:ℂ)) • Q - Q*(B*B)*Q).PosSemidef)
    (num : c*(r+1) - c*(1-c)*k^2 - (1-2*c)*(1+d) ≤ 1/(k:ℝ)) :
    ((((1-2*c:ℝ):ℂ) • S + ((((5/2)/k:ℝ)):ℂ) • Q - transfer A P Q S)).PosSemidef := by
  have p := (J_id h ht ha z.ph z.pp qh qp qz col eq).conjTranspose_mul_mul_same Q
  have qpos : Q.PosSemidef := by
    simpa only [qh.eq,qp] using Matrix.posSemidef_conjTranspose_mul_self Q
  have nn (x : ℝ) (hx : 0 ≤ x) : (0:ℂ) ≤ x := ⟨hx,rfl⟩
  have kc : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by exact_mod_cast kp.ne')
  have e : (k:ℂ) • psi A (J A P P) = ((k:ℂ)^2)⁻¹ • (B*B) := by
    rw [← psi_P z ac,smul_smul]
    congr 1
    field_simp
  have eq1 : psi A (J A P Q) = psi A (J A P 1) - psi A (J A P P) := by
    rw [qe,psi_sum]
  rw [qh.eq,eq1,smul_sub,e,psi_all h ha ht hg z.ph z.pk] at p
  have b := ub.smul (inv_nonneg.mpr (pow_nonneg (nn _ kp.le) 2))
  rw [Complex.ofReal_natCast,smul_sub,smul_smul,
    show ((k:ℂ)^2)⁻¹*(3/2*k)=(3/2)/(k:ℂ) by field_simp] at b
  have g := (p.add b).add (qpos.smul (nn _ (sub_nonneg.mpr num)))
  unfold transfer
  rw [ss]
  rw [se, z.link] at ⊢
  -- Unfold only the first copy of S.
  convert g using 1
  rw [se, z.link]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,qz,Matrix.zero_mul,smul_zero,qp]
  push_cast
  module

lemma corner_square (z : Mark A k t P B) (qh : Q.IsHermitian) (qp : Q*Q=Q)
    (qz : Q*P=0) (hk : 64 ≤ (k:ℝ))
    (e : energy (1+B-(k:ℂ) • P) ≤ k) :
    ((3/2*(k:ℂ)) • Q - Q*(B*B)*Q).PosSemidef := by
  let M := 1+B-(k:ℂ) • P
  have mh : M.IsHermitian := by
    change Mᴴ=M
    simp [M,z.bh.eq,z.ph.eq]
  have p := (square_bound M mh k e).conjTranspose_mul_mul_same Q
  have g := (Matrix.posSemidef_conjTranspose_mul_self ((4:ℂ) • (1:Mat r) + B)).conjTranspose_mul_mul_same Q
  have qpos : Q.PosSemidef := by
    simpa only [qh.eq,qp] using Matrix.posSemidef_conjTranspose_mul_self Q
  have d : 0 ≤ (k:ℂ)/6-4 := by
    have l : 0 ≤ (k:ℝ)/6-4 := by linarith
    simpa only [Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_div] using
      (show (0:ℂ)≤((k:ℝ)/6-4:ℝ) from ⟨l,rfl⟩)
  have e0 := ((p.smul (div_nonneg (show (0:ℂ) ≤ 4 by norm_num) (show (0:ℂ) ≤ 3 by norm_num))).add
    (g.smul (div_nonneg (show (0:ℂ) ≤ 1 by norm_num) (show (0:ℂ) ≤ 3 by norm_num)))).add (qpos.smul d)
  have pz : P*Q=0 := by
    simpa only [conjTranspose_mul,z.ph.eq,qh.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose qz
  have pz' : P * (B * Q) = 0 := by
    have l : P * B = (t:ℂ) • P := by simpa [z.bh.eq,z.ph.eq] using congrArg Matrix.conjTranspose z.be
    rw [← Matrix.mul_assoc,l,Matrix.smul_mul,pz,smul_zero]
  simp only [M,conjTranspose_add,conjTranspose_smul,conjTranspose_one,qh.eq,z.bh.eq,
    Complex.star_def,map_ofNat,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc,pz,pz',
    Matrix.mul_zero,smul_zero,qp] at e0
  convert e0 using 1
  simp only [Matrix.mul_assoc]
  module
end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFloor
noncomputable section
open QUniform FlatCode FlatAction FlatPair
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S : Mat r}


lemma column_real (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (hr : (r:ℝ)=(k:ℝ)^2) (rp : 0 < (r:ℝ)) (et : t=c*r)
    (el : L=(r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B)) :
    (∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P) ∧
    avg A P = (k:ℂ) • L + (c:ℂ) • P ∧ L.PosSemidef ∧
    (((2*c:ℝ):ℂ) • (1:Mat r) - L).PosSemidef := by
  let Z := ∑ i, a i • A i
  have re : (r:ℂ) = (k:ℂ)^2 := by exact_mod_cast hr
  have rc : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by exact_mod_cast rp.ne')
  have be : B=(r:ℂ) • Z := by
    rw [z.link,FlatFiber.coeffs z.pp z.pk ac,smul_smul,re,pow_two]
  have he : L=(c:ℂ) • (1:Mat r)-Z := by
    rw [el,be,et,Complex.ofReal_mul,Complex.ofReal_natCast,smul_sub,inv_smul_smul₀ rc,smul_smul,
      mul_comm (c:ℂ),inv_mul_cancel_left₀ rc]
  have lh : L.IsHermitian := by
    change Lᴴ=L
    simp only [el,conjTranspose_smul,conjTranspose_sub,conjTranspose_one,z.bh.eq,
      Complex.star_def,map_inv₀,map_natCast,Complex.conj_ofReal]
  have rn : (0:ℂ) ≤ (r:ℂ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · intro Y
    have g := FlatFiber.column h z.pp ac (Z:=Z) rfl Yᴴ
    rw [← he] at g
    have u := congrArg Matrix.conjTranspose g
    rw [conjTranspose_add,conjTranspose_smul,star_mul',← trace_conjTranspose] at u
    simpa only [conjTranspose_mul,part_star ha,z.ph.eq,conjTranspose_conjTranspose,
      conjTranspose_add,conjTranspose_smul,Complex.star_def,map_mul,Complex.conj_ofReal,
      lh.eq] using u
  · rw [eq_sub_of_add_eq (channel h P),z.pk,he,FlatFiber.coeffs z.pp z.pk ac]
    unfold Z
    module
  · rw [el,sub_eq_neg_add]
    exact z.neg.smul rn
  · have v := z.pos.smul rn
    rw [el,et]
    rw [et] at v
    convert v using 1
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,
      smul_sub,smul_add,smul_smul,mul_comm (c:ℂ) (r:ℂ),inv_mul_cancel_left₀ rc]
    module

lemma supported (z : Mark A k t P B) (hr : (r:ℝ)=(k:ℝ)^2) (et : d=(k:ℝ)-1-t)
    (eq : Q = 1-P) (es : S = 1+B-(k:ℂ) • P+(d:ℂ) • (1:Mat r)) :
    S.IsHermitian ∧ S * P = 0 ∧ Q*S*Q=S ∧ S=Q*B*Q+((1:ℂ)+d) • Q ∧
    S.trace=(r:ℂ)*d ∧ part A S = ((1:ℂ)+d) • part A 1 := by
  have ph : P*B=(t:ℂ) • P := by
    simpa [z.bh.eq,z.ph.eq] using congrArg Matrix.conjTranspose z.be
  have sh : S.IsHermitian := by
    change Sᴴ=S
    simp [es,z.ph.eq,z.bh.eq]
  have sp : S*P=0 := by
    rw [es]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,z.be,z.pp,et]
    push_cast
    module
  have ps : P*S=0 := by
    simpa only [conjTranspose_mul,z.ph.eq,sh.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose sp
  have ss : Q*S*Q=S := by
    rw [eq,Matrix.sub_mul,Matrix.one_mul,ps,sub_zero,Matrix.mul_sub,Matrix.mul_one,sp,sub_zero]
  refine ⟨sh,sp,ss,?_,?_,?_⟩
  · rw [es,eq,et]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
      z.be,ph,Matrix.mul_smul,Matrix.smul_mul,z.pp]
    push_cast
    module
  · simp only [es,trace_add,trace_sub,z.bt,trace_one,Fintype.card_fin,trace_smul,
      smul_eq_mul,z.pk]
    rw [show (r:ℂ)=(k:ℂ)^2 by exact_mod_cast hr]
    ring
  · rw [es,part_add,part_sub,part_add,z.bp,part_scale,part_scale,← z.link]
    module


lemma supported_trace (h : flat A c) (ht : ∀ i,(A i).trace=0) (hc : 0 < c)
    (pk : P.trace=k) (sp : S*P=0) (st : S.trace=(r:ℂ)*d)
    (vis : part A S = ((1:ℂ)+d) • part A 1) (dp : 0 ≤ d) :
    0 ≤ (J A P S).trace.re := by
  have p0 : part A 1 = 0 := by simp [part,ht]
  rw [p0,smul_zero] at vis
  have g : (part A P*S).trace=0 := by
    rw [FlatAction.self,vis,Matrix.mul_zero,trace_zero]
  rw [J_trace,eq_sub_of_add_eq (channel h P),pk,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,g,trace_add,
    trace_mul_comm P,sp,trace_zero,trace_smul,st]
  simp only [smul_eq_mul,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
    Complex.zero_re,Complex.zero_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  positivity

lemma shift_energy (z : Mark A k t P B) (hr : (r:ℝ)=(k:ℝ)^2)
    (ed : d=(k:ℝ)-1-t) (hd : 0 ≤ d) (dk : d*k ≤ 1) (hk : 64 ≤ (k:ℝ))
    (es : S=1+B-(k:ℂ) • P+(d:ℂ) • (1:Mat r)) :
    energy (1+B-(k:ℂ) • P) ≤ k ∧ energy S ≤ 9/8*k := by
  have kp : 0 < (k:ℝ) := by linarith
  have g := FlatDeficit.residual_energy z hr
  rw [← ed,hr] at g
  have up : (k:ℝ)^2*d ≤ k := by linarith only [mul_le_mul_of_nonneg_left dk kp.le]
  have u : (1+B-(k:ℂ) • P).trace=0 := by
    rw [trace_sub,trace_add,z.bt,trace_smul,z.pk,trace_one,Fintype.card_fin,
      show (r:ℂ)=(k:ℂ)^2 from by exact_mod_cast hr,smul_eq_mul];ring
  have ei : energy (1:Mat r) = r := by simp [energy]
  constructor
  · exact g.trans_le up
  · rw [es,diag_cross,g,esc,ei,hr,Complex.normSq_ofReal]
    simp only [conjTranspose_smul,conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,trace_smul,u,trace_conjTranspose,star_zero,smul_zero,
      Complex.zero_re,add_zero]
    linarith only [up,hk,pow_le_pow_left₀ (show 0 ≤ d*(k:ℝ) by positivity) dk 2]

lemma real_limits {x t c : ℝ} (hx : 64 ≤ x) (hc : 0 < c)
    (et : t=c*x^2) (up : t+1 ≤ x)  :
    c*(c*x^2+1) ≤ 1 ∧ c*x ≤ 1 ∧ 31/32 ≤ 1-2*c ∧
    0 ≤ 9/8*x - c*(1-c)*x^2 - (1-2*c)*(1+x/8) ∧
    c*(x^2+1) - c*(1-c)*x^2 - (1-2*c)*(1+(x-1-t)) ≤ 1/x := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by rw [et];positivity
  have a : c*x ≤ 1 := by
    apply le_of_mul_le_mul_right _ xp
    linarith only [et,up]
  have b : c*(c*x^2+1) ≤ 1 := by
    rw [← et]
    exact (mul_le_mul_of_nonneg_left up hc.le).trans a
  have p : 31/32 ≤ 1-2*c := by nlinarith only [a,hx,hc]
  refine ⟨b,a,p,?_,?_⟩
  · linarith only [et,up,hc,mul_pos hc xp,mul_pos hc (show 0<c*x^2 by positivity)]
  · have e := mul_nonneg (show 0 ≤ 1-2*c by linarith) (show 0 ≤ x-1-t by linarith)
    have f : c*(x^2+1) - c*(1-c)*x^2 - (1-2*c)*(1+(x-1-t)) ≤ 1/x := by
      rw [le_div_iff₀ xp]
      have h : t*(t+3) ≤ (x-1)*(x+2) := by
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      apply le_of_mul_le_mul_right _ xp
      rw [et] at h
      linarith only [h, mul_nonneg e (sq_nonneg x)]
    exact f
end
end FlatFloor

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFloor
noncomputable section
open QUniform FlatCode FlatAction FlatPair
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S : Mat r}


lemma floor_result (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 64 ≤ (k:ℝ))
    (hm : (m:ℝ) ≤ (k:ℝ)^3)
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : (k-1-t)*(k:ℝ) ≤ 1) :
    (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef := by
  let Q := 1-P
  let L := (r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B)
  let d := (k:ℝ)-1-t
  let S := 1+B-(k:ℂ) • P+(d:ℂ) • (1:Mat r)
  have dp : 0 ≤ d := by unfold d;linarith
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr];positivity
  have qh : Q.IsHermitian := by
    change Qᴴ=Q
    simp only [Q,conjTranspose_sub,conjTranspose_one,z.ph.eq]
  have qz : Q*P=0 := by rw [show Q=1-P from rfl,Matrix.sub_mul,Matrix.one_mul,z.pp,sub_self]
  have qp : Q*Q=Q := by
    change Q*(1-P)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,qz,sub_zero]
  obtain ⟨sh,sp,ss,se,st,vis⟩ := supported (S:=S) (Q:=Q) (d:=d) z hr rfl rfl rfl
  obtain ⟨e,en⟩ := shift_energy (S:=S) (d:=d) z hr rfl dp dk hk rfl
  obtain ⟨col,av,lp,lh⟩ := column_real (L:=L) h ha z ac hr rp et rfl
  have u := real_limits hk hc (t:=t) (by rw [et,hr]) up
  rw [← hr] at u
  obtain ⟨a1,a2,bp,mass,slack⟩ := u
  have m0 : 0 ≤ 9/8*(k:ℝ) - c*(1-c)*k^2 - (1-2*c)*(1+k/8) := by rw [← hr];exact mass
  have s0 : c*(r+1) - c*(1-c)*k^2 - (1-2*c)*(1+d) ≤ 1/(k:ℝ) := by
    rw [← hr];exact slack
  have pp0 : P.PosSemidef := by
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have nn0 {x : ℝ} (hx : 0 ≤ x) : (0:ℂ) ≤ (x:ℂ) := ⟨hx,rfl⟩
  have lb : (B+(((1+(k:ℝ)/8):ℝ):ℂ) • (1:Mat r)).PosSemidef := by
    have mh : (1+B-(k:ℂ) • P).IsHermitian := by
      change (1+B-(k:ℂ) • P)ᴴ=_
      simp [z.ph.eq,z.bh.eq]
    have v := floor_psd_of_energy _ mh (k/8) (by positivity)
      (e.trans (by nlinarith))
    convert v.add (pp0.smul (nn0 kp.le)) using 1
    push_cast
    module
  let u : ℝ := (t+(1+k/8))/r
  have tp : 0 < t := by rw [et]; positivity
  have um : u*k ≤ 9/8 := by
    unfold u
    rw [div_mul_eq_mul_div,div_le_iff₀ rp,hr]
    linarith only [mul_le_mul_of_nonneg_right up kp.le]
  have ul : ((u:ℂ) • (1:Mat r) - L).PosSemidef := by
    convert lb.smul (inv_nonneg.mpr (nn0 rp.le)) using 1
    unfold L u
    push_cast
    module
  have mu := mass_upper h ha ht hg z qh qp qz rfl kp (by linarith) lb m0
  have au := corner_square z qh qp qz hk e
  have equation : (k:ℂ)^2 • (Q*L*Q)=(k:ℂ) • Q - S := by
    rw [show (k:ℂ)^2=(r:ℂ) by exact_mod_cast hr.symm]
    have rc : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by exact_mod_cast rp.ne')
    rw [se,show L=(r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B) from rfl,Matrix.mul_smul,
      Matrix.smul_mul,smul_inv_smul₀ rc]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,qp]
    unfold d
    push_cast
    module
  have low := low_matrix h ha ht hg z qh qp qz rfl kp ac col equation ss se au s0
  have dec := transfer_bound h ha ht hg hr hk hm hc a1 a2 z.ph z.pp qh qp qz lp (by unfold u; positivity) um ul col av
  have lower : (S + (((15:ℝ)/k:ℝ):ℂ) • (1:Mat r)).PosSemidef := by
    refine iterate hk _ bp Q S qh qp sh en (transfer A P Q) (Tpos ha z.ph z.pp qh)
      (Tlin A P Q) mu ?_ ?_ low
    · intro W hw
      obtain ⟨V,hV⟩ := dec W hw
      exact ⟨_,V,hV⟩
    · obtain ⟨V,f,vh,_,vhb⟩ := dec S sh
      refine ⟨(J A P (Q*S*Q)).trace.re / r,V,f,?_,vh,vhb⟩
      rw [ss]
      exact div_nonneg (supported_trace h ht hc z.pk sp st vis dp) rp.le
  have pp : P.PosSemidef := by
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have v : 0 ≤ 16/(k:ℝ) - d - 15/(k:ℝ) := by
    have v : d ≤ 1/(k:ℝ) := (le_div_iff₀ kp).mpr dk
    rw [show 16/(k:ℝ) = 1/k+15/k by ring]
    linarith only [v]
  have nn {x : ℝ} (hx : 0 ≤ x) : (0:ℂ) ≤ (x:ℂ) := ⟨hx,rfl⟩
  have x := (lower.add (pp.smul (nn kp.le))).add
    ((Matrix.PosSemidef.one (n:=Fin r) (R:=ℂ)).smul (nn v))
  convert x using 1
  unfold S
  push_cast
  module
end
end FlatFloor

theorem flat_observable_single_code_spectral_floor {r m k : ℕ} (hr : r=k^2) (hk : 64 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    let B := (k:ℂ) • ∑ i, (A i * P).trace • A i
    (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Matrix (Fin r) (Fin r) ℂ)).PosSemidef := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hr' : 2 ≤ r := by rw [hr]; nlinarith
  have kp : 0 < k := by omega
  have lower := flat_observable_compression_columns hr' kp A c hc ha ht hg hf P ph pp pk hp
  have upper := (flat_observable_scalar_compression_bound hr' kp A c hc ha ht hg hf P ph pp pk hp).2
  have up : m+r+1 ≤ k*(r+1) := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rwa [← Nat.mul_assoc,← sq,← hr]
  let g := k*(r+1)-(m+r+1)
  have gs : m+r+1+g=k*(r+1) := Nat.add_sub_of_le up
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have ng : n+g+2=k := by
    rw [pow_two] at hr
    rw [Nat.mul_add,Nat.mul_one] at gs
    omega
  let t := c*(r:ℝ)
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have eg : (g:ℝ) = (r+1)*((k:ℝ)-1-t) := by
    have gr : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [st,gr]
  have hk' : 64 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have q : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    linarith only [eg, show 0 ≤ (g:ℝ) by positivity]
  have dk : ((k:ℝ)-1-t)*k ≤ 1 := by
    apply le_of_mul_le_mul_right _ kp'
    rw [er] at eg
    have gg : (g:ℝ) ≤ k := by exact_mod_cast (by omega : g ≤ k)
    linarith only [eg,q,gg]
  have hm : (m:ℝ) ≤ (k:ℝ)^3 := by
    rw [st,er]
    have u := mul_le_mul_of_nonneg_right q (sq_nonneg (k:ℝ))
    nlinarith only [u,q,kp']
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  choose a ac using hp
  have f := FlatFloor.floor_result h ha ht hg hc er hk' hm z ac rfl q dk
  rw [z.link] at f
  exact f
