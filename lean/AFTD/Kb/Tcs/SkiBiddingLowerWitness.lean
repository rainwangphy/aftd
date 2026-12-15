import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.Tcs.SkiBiddingRadiusBounds
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ski_bidding_lower_witness

Topic: online_algorithms   Node: 3d8d5d18e933

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

On any admissible table of length n, take positive D and, for ski, nonnegative H. Suppose A starts at zero and is bounded above by its history recurrence and the two outputs dominate r times their respective input coordinates for r positive. Then the fixed-length spectral maximum is at least r.
-/

namespace SkiWin
noncomputable section
open Filter Topology
set_option maxHeartbeats 1200000

lemma growth {ι : Type} [Fintype ι] [Nonempty ι]
    (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) {r : ℝ} (hr : 0 < r)
    (step : ∀ (k : ℝ), 0 ≤ k → ∀ v : ι → ℂ, (∀ i, k*w i ≤ (v i).re) →
      ∀ i, r*k*w i ≤ (M v i).re) :
    ∃ (z : ℂ) (v : ι → ℂ), r ≤ ‖z‖ ∧ M v = z • v ∧ v ≠ 0 := by
  let u : ι → ℂ := fun i => w i
  have un : u ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    intro h
    have := congrFun h i
    simp [u,hi.ne'] at this
  have bound (n : ℕ) (i : ι) : r^n*w i ≤ ((M^n) u i).re := by
    induction n generalizing i with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact step _ (pow_nonneg hr.le n) _ ih i
  have bn (n : ℕ) : r^n ≤ ‖M^n‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr un)
    refine le_trans ?_ ((M^n).le_opNorm u)
    rw [← Real.norm_of_nonneg (show 0 ≤ r^n by positivity), ← norm_smul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Pi.smul_apply, norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r^n)]
    change _ * ‖(w i : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (hw i)]
    exact (bound n i).trans ((Complex.re_le_norm _).trans (norm_le_pi_norm _ i))
  have rg : ENNReal.ofReal r ≤ spectralRadius ℂ M := by
    apply ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ENNReal.ofReal_le_ofReal
    rw [one_div]
    exact (Real.pow_rpow_inv_natCast hr.le hn.ne').symm.le.trans
      (Real.rpow_le_rpow (by positivity) (bn n) (by positivity))
  obtain ⟨z,hz,ez⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  rw [← ez, ← ENNReal.ofReal_coe_nnreal] at rg
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  exact ⟨z,v,(ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp rg,hv.apply_eq_smul,hv.2⟩

abbrev Ix (n : ℕ) := Bool × Fin (n+1)
abbrev Vec (n : ℕ) := Ix n → ℂ
abbrev Form (n : ℕ) := Vec n →L[ℂ] ℂ
def coord (n : ℕ) (b : Bool) (i : ℕ) : Form n :=
  ContinuousLinearMap.proj (b,⟨min i n,by omega⟩)
lemma coord_val {n i : ℕ} (hi : i ≤ n) (v : Vec n) (b : Bool) :
    coord n b i v = v (b,⟨i, by omega⟩) := by
  simp [coord,min_eq_left hi]

def accumForm (n : ℕ) (b : Bool) (p : ℕ → ℕ) (j : ℕ) : Form n :=
  if _hj : p j < j then accumForm n b p (p j) + coord n b j else 0
  termination_by j

lemma accum (n : ℕ) (b : Bool) (p : ℕ → ℕ) (h : ∀ j, 0 < j → j < n → p j < j) :
    ∃ A : ℕ → Form n, A 0 = 0 ∧ ∀ j, 1 ≤ j → j < n → A j = A (p j) + coord n b j := by
  refine ⟨accumForm n b p,?_,?_⟩
  · rw [accumForm];simp
  · intro j hj jn
    rw [accumForm];simp [h j hj jn]

end
end SkiWin

set_option maxHeartbeats 1800000

open SkiWin in
theorem ski_bidding_lower_witness {ski : Bool} {n : ℕ} {p q : ℕ → ℕ}
    {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (p0 : p 0 = 0) (pn : p n = n)
    (plt : ∀ j, 0 < j → j < n → p j < j)
    (pm : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j)
    (hq : ∀ i, i < n → 1 ≤ q i ∧ q i ≤ n ∧ i < p (q i) ∧
      ∀ j, 1 ≤ j → j < q i → p j ≤ i)
    (D H A : ℕ → ℝ)
    (hd : ∀ j, 1 ≤ j → j ≤ n → 0 < D j)
    (hh : ski = true → ∀ j, 1 ≤ j → j < n → 0 ≤ H j)
    (a0 : A 0 = 0)
    (ha : ∀ j, 1 ≤ j → j < n → A j ≤ A (p j) + (if ski then H j else D j))
    (out : ∀ i, i < n → r*D (i+1) ≤ A i + D (q i))
    (hist : ski = true → ∀ j, 1 ≤ j → j < n → r*H j ≤ A (p j) + D j) :
    r ≤ ski_bidding_max_radius ski n := by
  classical
  obtain ⟨F,f0,ff⟩ := accum n ski p plt
  let G : Ix n → Form n := fun (b,j) =>
    if b then
      if ski = true ∧ 1 ≤ j.val ∧ j.val < n then F (p j.val) + coord n false j.val else 0
    else
      if 1 ≤ j.val then F (j.val-1) + coord n false (q (j.val-1)) else 0
  let M : Vec n →L[ℂ] Vec n := ContinuousLinearMap.pi G
  let w : Ix n → ℝ := fun (b,j) =>
    if b then
      if ski = true ∧ 1 ≤ j.val ∧ j.val < n then H j.val else 0
    else
      if 1 ≤ j.val then D j.val else 0
  have wp : ∀ i, 0 ≤ w i := by
    rintro ⟨b,⟨j,hj⟩⟩
    cases b
    · simp only [w,Bool.false_eq_true,↓reduceIte]
      split
      · exact (hd j (by assumption) (by omega)).le
      · exact le_rfl
    · simp only [w,↓reduceIte]
      split
      · next h => exact hh h.1 j h.2.1 h.2.2
      · exact le_rfl
  have we : ∃ i, 0 < w i := by
    exact ⟨(false,⟨1,by omega⟩),by simpa [w] using hd 1 le_rfl hn⟩
  have step (k : ℝ) (hk : 0 ≤ k) (v : Vec n) (hv : ∀ i, k*w i ≤ (v i).re) :
      ∀ i, r*k*w i ≤ (M v i).re := by
    have vd (j : ℕ) (hj : 1 ≤ j) (jn : j ≤ n) : k*D j ≤ (coord n false j v).re := by
      rw [coord_val jn]
      simpa [w,hj] using hv (false,⟨j,by omega⟩)
    have va (j : ℕ) (hj : j < n) : k*A j ≤ (F j v).re := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases zj : j = 0
        · simp [zj,a0,f0]
        have jl : 1 ≤ j := by omega
        have base := ih (p j) (plt j jl hj) ((plt j jl hj).trans hj)
        rw [ff j jl hj,add_apply,Complex.add_re]
        apply (mul_le_mul_of_nonneg_left (ha j jl hj) hk).trans
        rw [mul_add]
        refine add_le_add base ?_
        cases ski
        · exact vd j jl hj.le
        · rw [coord_val hj.le]
          simpa [w,jl,hj] using hv (true,⟨j,by omega⟩)
    rintro ⟨b,⟨j,hj⟩⟩
    change _ ≤ (G (b,⟨j,hj⟩) v).re
    cases b
    · simp only [w,G,Bool.false_eq_true,↓reduceIte]
      split
      · next l =>
          have u : j-1 < n := by omega
          have h := out (j-1) u
          rw [Nat.sub_add_cancel l] at h
          rw [add_apply,Complex.add_re]
          nlinarith only [mul_le_mul_of_nonneg_left h hk,va _ u,vd _ (hq _ u).1 (hq _ u).2.1]
      · simp
    · simp only [w,G,↓reduceIte]
      split
      · next h =>
          rw [add_apply,Complex.add_re]
          have jl := plt j h.2.1 h.2.2
          nlinarith only [mul_le_mul_of_nonneg_left (hist h.1 j h.2.1 h.2.2) hk,
            va _ (jl.trans h.2.2),vd j h.2.1 h.2.2.le]
      · simp
  obtain ⟨z,v,zr,ev,vn⟩ := growth M w wp we hr step
  have zn : z ≠ 0 := norm_pos_iff.mp (hr.trans_le zr)
  have eq (i : Ix n) : z*v i = G i v := (congrFun ev i).symm
  let d := fun j => coord n false j v
  let h := fun j => coord n true j v
  let a := fun j => F j v
  have mode : ski_bidding_mode ski n p q z d h a := by
    refine ⟨hn,p0,pn,plt,pm,hq,by simp [a,f0],?_,?_,?_,?_⟩
    · intro j jl jn
      unfold a d h
      rw [ff j jl jn,add_apply]
      cases ski <;> rfl
    · intro i hi
      unfold d a
      rw [coord_val hi,eq]
      simp [G]
    · intro s j jl jn
      unfold h d a
      rw [coord_val jn.le,eq]
      simp [G,s,jl,jn]
    · by_contra! e
      apply vn
      funext i
      rcases i with ⟨b,⟨j,hj⟩⟩
      change _ = 0
      cases b
      · by_cases l : 1 ≤ j
        · simpa [d,coord_val (by omega : j ≤ n)] using e.1 j l (by omega)
        · exact (mul_eq_zero.mp ((eq (false,⟨j,hj⟩)).trans (by simp [G,l]))).resolve_left zn
      · by_cases l : ski = true ∧ 1 ≤ j ∧ j < n
        · simpa [h,coord_val (by omega : j ≤ n)] using e.2 l.1 j l.2.1 l.2.2
        · exact (mul_eq_zero.mp ((eq (true,⟨j,hj⟩)).trans (by simp [G,l]))).resolve_left zn
  refine zr.trans ?_
  unfold ski_bidding_max_radius
  refine le_csSup ?_ ⟨p,q,z,d,h,a,mode,rfl⟩
  refine ⟨n,?_⟩
  rintro _ ⟨p',q',z',d',h',a',m,rfl⟩
  exact (ski_bidding_radius_bounds ski n).1 _ _ _ _ _ _ m
