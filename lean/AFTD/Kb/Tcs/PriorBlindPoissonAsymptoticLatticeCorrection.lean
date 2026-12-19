import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonStandardizedMomentTargets
import AFTD.Kb.Tcs.EvenNormalQuadratureSingleMomentDefect
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax
import AFTD.Kb.Tcs.FinitePositiveMomentAdjustment
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.PriorBlindPoissonLosses

/-!
# prior_blind_poisson_asymptotic_lattice_correction

Topic: online_algorithms   Node: c9baa84852f1

Provenance: helper lemma. Helper for OP-3053, using AFTD's exact Poisson reduction for OP-3532 and standard normal quadrature (DLMF §3.5(v)).

For fixed order t at least two, suppose a finite nonnegative count rule depending on capacity k has all standardized moments below t tending to the standard normal values. For any fixed c strictly between zero and one, eventually its scaled loss multiplied by c is at most the scaled shortfall of the prior-blind selector.
-/

open Finset Filter Matrix
open scoped Topology Matrix
set_option maxHeartbeats 2000000
namespace PB2292
noncomputable section

def rad (k : ℕ) := Real.sqrt (k:ℝ)
def std (k a : ℕ) := ((a:ℝ)-k)/rad k
def grid (x : ℝ) (k : ℕ) := ⌊(k:ℝ)+x*rad k⌋₊
def fee (k a : ℕ) := rad k * (max 0 ((a:ℝ)+1-k)/((a:ℝ)+1))

theorem big : Tendsto rad atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem sq (k : ℕ) : (rad k)^2 = k := Real.sq_sqrt (by positivity)
theorem pos (k : ℕ) (hk : 1 ≤ k) : 0 < rad k := by unfold rad; positivity

theorem nearby (x : ℝ) : Tendsto (fun k => std k (grid x k)) atTop (𝓝 x) := by
  have small : Tendsto (fun k => (rad k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp big
  have low := (tendsto_const_nhds (x:=x)).sub small
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have p := pos k hk
    have h := Nat.lt_floor_add_one ((k:ℝ)+x*rad k)
    change x - (rad k)⁻¹ ≤ ((grid x k:ℝ)-k)/rad k
    rw [le_div_iff₀ p,sub_mul,inv_mul_cancel₀ p.ne']
    unfold grid
    linarith
  · filter_upwards [big.eventually (eventually_ge_atTop (-x)),eventually_ge_atTop 1] with k h hk
    have p := pos k hk
    have u : 0 ≤ (k:ℝ)+x*rad k := by nlinarith [sq k,mul_nonneg (show 0 ≤ rad k+x by linarith) p.le]
    change ((grid x k:ℝ)-k)/rad k ≤ x
    rw [div_le_iff₀ p]
    unfold grid
    linarith [Nat.floor_le u]

theorem reward (x : ℝ) : Tendsto (fun k => fee k (grid x k)) atTop (𝓝 (max 0 x)) := by
  let y k := std k (grid x k) + (rad k)⁻¹
  have inv : Tendsto (fun k => (rad k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp big
  have yl : Tendsto y atTop (𝓝 x) := by simpa [y] using (nearby x).add inv
  have den : Tendsto (fun k => 1 + y k * (rad k)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (yl.mul inv)
  have num := (tendsto_const_nhds (x := (0:ℝ))).max yl
  have lim := num.div den (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have p := pos k hk
  let a : ℝ := grid x k
  have dif : y k = (a+1-k)/rad k := by dsimp [y,std,a]; ring
  have dn : 1+y k*(rad k)⁻¹ = (a+1)/(k:ℝ) := by
    rw [dif,← sq k]
    field_simp; ring
  change max 0 (y k) / (1+y k*(rad k)⁻¹) = rad k * (max 0 (a+1-k)/(a+1))
  rw [dn,dif]
  by_cases h : 0 ≤ a+1-k
  · rw [max_eq_right h,max_eq_right (div_nonneg h p.le),← sq k]
    have ha : 0 < a+1 := by unfold a; positivity
    field_simp
  · rw [max_eq_left (not_le.mp h).le,max_eq_left (div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le p.le)]
    simp

def edge (k : ℕ) (b : Bool) := if b then 2*k else 0
def ew (r : ℕ) (D : ℝ) (k : ℕ) := D / 2 * ((rad k)⁻¹)^(4*r)

theorem edge_lim (r : ℕ) (D : ℝ) (j : ℕ) (hj : j ≤ 4*r+1) :
    Tendsto (fun k => ∑ b : Bool, ew r D k * std k (edge k b)^j)
      atTop (𝓝 (if j = 4*r then D else 0)) := by
  have pair (k : ℕ) (hk : 1 ≤ k) :
      (∑ b : Bool, ew r D k * std k (edge k b)^j) =
      ew r D k * ((rad k)^j+(-rad k)^j) := by
    have p := pos k hk
    have e1 : std k (edge k true) = rad k := by
      simp only [std,edge,if_true,Nat.cast_mul,Nat.cast_ofNat]
      rw [← sq k]
      field_simp; ring
    have e0 : std k (edge k false) = -rad k := by
      simp only [std,edge,if_false,Bool.false_eq_true,Nat.cast_zero]
      rw [← sq k]
      field_simp; ring
    rw [Fintype.sum_bool,e1,e0,mul_add]
  by_cases hj' : j < 4*r
  · have v := (tendsto_inv_atTop_zero.comp big).pow (4*r-j)
    rw [zero_pow (by omega : 4*r-j ≠ 0)] at v
    have u := v.const_mul (D/2 * (1+(-1:ℝ)^j))
    rw [mul_zero] at u
    rw [if_neg (by omega : j ≠ 4*r)]
    apply u.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have p := pos k hk
    rw [pair k hk]
    unfold ew
    rw [show ((rad k)⁻¹)^(4*r) = ((rad k)⁻¹)^(4*r-j) * ((rad k)⁻¹)^j by rw [←pow_add, Nat.sub_add_cancel (by omega)],neg_eq_neg_one_mul (rad k),mul_pow]
    have id : (rad k)⁻¹ ^ j * rad k ^ j = 1 := by
      rw [← mul_pow,inv_mul_cancel₀ p.ne',one_pow]
    simp only [Function.comp_apply]
    linear_combination - D/2 * ((rad k)⁻¹)^(4*r-j) * (1+(-1:ℝ)^j) * id
  split_ifs with e
  · subst j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [pair k hk,(show Even (4*r) from ⟨2*r,by omega⟩).neg_pow]
    have p := pos k hk
    unfold ew
    rw [inv_pow]
    field_simp; ring
  · have odd : Odd j := ⟨2*r,by omega⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [pair k hk,odd.neg_pow,add_neg_cancel,mul_zero]

end
end PB2292

open Finset Filter Matrix
open scoped Topology Matrix
set_option maxHeartbeats 2200000

namespace PB2292

theorem realize (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k)
    {I : Type} [Fintype I] (a : I → ℕ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ j : Fin t, ∑ i,w i*((a i).choose j.val:ℝ) = (k:ℝ)^j.val/j.val.factorial) :
    ∑ i,w i * fee k (a i) ≤ rad k * (1-prior_blind_uniform_contention_value t k) := by
  classical
  have h : ∑ i,w i * (max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1)) ∈ prior_blind_poisson_losses t k := by
    let T := {i // 0 < w i}
    let e := (Fintype.equivFin T).symm
    have cut (f : I → ℝ) : ∑ j, w (e j).val * f (e j).val = ∑ i, w i * f i := by
      rw [e.sum_comp (fun i => w i.val * f i.val)]
      rw [← sum_subtype (univ.filter (fun i => 0 < w i))
        (show ∀ i, i ∈ univ.filter (fun j => 0 < w j) ↔ 0 < w i from fun i => by simp) (fun i => w i * f i)]
      refine sum_subset (filter_subset _ _) fun i _ hi => ?_
      simp at hi
      rw [le_antisymm hi (hw i),zero_mul]
    refine ⟨Fintype.card T,fun j => a (e j).val,fun j => w (e j).val,
      fun j => (e j).property,fun j => ?_,?_⟩
    · exact (cut fun i => ((a i).choose j.val:ℝ)).trans (hm j)
    · exact (cut (fun i => max 0 ((a i:ℝ)+1-k)/((a i:ℝ)+1))).symm
  apply le_trans _ (mul_le_mul_of_nonneg_left ((prior_blind_exact_poisson_minimax t k ht hk).1 h) (pos k hk).le)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)

end PB2292

open PB2292

theorem prior_blind_poisson_asymptotic_lattice_correction (t : ℕ) (ht : 2 ≤ t)
    {I : Type} [Fintype I] (a : ℕ → I → ℕ) (w : ℕ → I → ℝ)
    (hw : ∀ k i, 0 ≤ w k i)
    (hm : ∀ j : Fin t, Tendsto (fun k => ∑ i, w k i * (((a k i:ℝ)-k)/Real.sqrt (k:ℝ))^j.val)
      atTop (𝓝 (in1545_mom j.val))) (c : ℝ) (cp : 0 < c) (cs : c < 1) :
    ∀ᶠ k : ℕ in atTop,
      c * (∑ i, w k i * (Real.sqrt (k:ℝ) * (max 0 ((a k i:ℝ)+1-k)/((a k i:ℝ)+1)))) ≤
        Real.sqrt (k:ℝ) * (1-prior_blind_uniform_contention_value t k) := by
  classical
  obtain ⟨M,lim,iffM⟩ := prior_blind_poisson_standardized_moment_targets
  obtain ⟨x,u,inj,up,exactness⟩ := PB2292.high t (by omega)
  let A k := vandermonde (fun i => std k (grid (x i) k))
  let v i := (1-c)*u i
  let d (k : ℕ) (j : Fin t) := M k j.val - c * ∑ i, w k i * std k (a k i)^j.val
  have hm0 : IsUnit (vandermonde x).det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj)
  have hv (i) : 0 < v i := mul_pos (by linarith) (up i)
  have ha (i j : Fin t) : Tendsto (fun k => A k i j) atTop (𝓝 (vandermonde x i j)) := by
    simp only [A,vandermonde_apply]
    exact (nearby (x i)).pow j.val
  have hd (j : Fin t) : Tendsto (fun k => d k j) atTop (𝓝 ((v ᵥ* vandermonde x) j)) := by
    have e : (v ᵥ* vandermonde x) j = in1545_mom j.val - c*in1545_mom j.val := by
      simp only [vecMul,dotProduct,v,vandermonde_apply,mul_assoc,← mul_sum,exactness]
      ring
    rw [e]
    exact (lim _).sub ((hm j).const_mul c)
  obtain ⟨b,_,event⟩ := finite_positive_moment_adjustment hm0 hv ha hd
  filter_upwards [event,eventually_ge_atTop 1] with k h hk
  let f : I ⊕ Fin t → ℕ := Sum.elim (a k) (fun i => grid (x i) k)
  let p : I ⊕ Fin t → ℝ := Sum.elim (fun i => c*w k i) (b k)
  have hp (i) : 0 ≤ p i := by
    cases i with
    | inl i => exact mul_nonneg cp.le (hw k i)
    | inr i => exact (h.1 i).le
  have matchM : ∀ j : Fin t, ∑ i,p i*((f i).choose j.val:ℝ) = (k:ℝ)^j.val/j.val.factorial := by
    apply (iffM t k ht hk f p).mpr
    intro j
    have e : (∑ i,b k i * std k (grid (x i) k)^j.val) = d k j := by
      simpa only [vecMul,dotProduct,A,vandermonde_apply] using congrFun h.2 j
    change ∑ i,p i * std k (f i)^j.val = M k j.val
    simp only [Fintype.sum_sum_type,f,p,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,e,d]
    ring
  refine le_trans ?_ (PB2292.realize t k ht hk f p hp matchM)
  change c * (∑ i,w k i * fee k (a k i)) ≤ _
  simp only [Fintype.sum_sum_type,f,p,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun i _ => mul_nonneg (h.1 i).le (by unfold fee rad; positivity)
