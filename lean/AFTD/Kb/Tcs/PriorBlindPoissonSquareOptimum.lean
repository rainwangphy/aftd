import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# prior_blind_poisson_square_optimum

Topic: online_algorithms   Node: 465be02c2424

Provenance: original. Related work: OP-3532, proposed here. The finite Poisson certificate for OP-3053 gives a one-sided bound on the contention value. This evaluates the moment optimization at square capacities and order three.

For every natural number m ≥ 3, the set prior_blind_poisson_losses 3 (m²) has greatest element (m−2)(m−1)/(2m(m²+m−1)) + 4/((2m+1)(m+1)). Thus this exact value is attained by a finite law with the prescribed moments and bounds the loss of every such law.
-/

theorem prior_blind_poisson_le_shortfall (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    1 - prior_blind_uniform_contention_value t k ∈ upperBounds (prior_blind_poisson_losses t k) := by
  rintro _ ⟨n,a,w,hw,hm,rfl⟩
  have h := prior_blind_contention_finite_poisson_certificate k t hk ht a w hw hm
  have he := hm ⟨0,ht⟩
  simp at he
  rw [le_sub_iff_add_le]
  apply le_trans (add_le_add (le_refl _) h)
  rw [← Finset.sum_add_distrib]
  refine le_of_eq (Eq.trans ?_ he)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < (a i:ℝ)+1 := by positivity
  rw [← mul_add,← add_div,Nat.cast_min,Nat.cast_add,Nat.cast_one]
  have hv : max 0 ((a i:ℝ)+1-k)+min (k:ℝ) (a i+1) = (a i:ℝ)+1 := by
    rcases le_total ((a i:ℝ)+1) k with hle | hle
    · rw [max_eq_left (sub_nonpos.mpr hle),min_eq_right hle,zero_add]
    · rw [max_eq_right (sub_nonneg.mpr hle),min_eq_left hle,sub_add_cancel]
  rw [hv,div_self hp.ne',mul_one]

namespace PBThree
noncomputable section

def num (m z : ℝ) := (m^2+1)*z^2 + (m^2-4*m-1)*z
def den (m : ℝ) := 2*m*(m+1)*(2*m+1)*(m^2+m-1)

lemma den_pos {m : ℝ} (hm : 3 ≤ m) : 0 < den m := by
  have : 0 < m^2+m-1 := by nlinarith
  unfold den
  positivity

lemma pointwise (m h : ℕ) (hm : 3 ≤ m) :
    max 0 ((h:ℝ)+1-(m:ℝ)^2) / ((h:ℝ)+1) ≤
      num m ((h:ℝ)-(m:ℝ)^2+m+2) / den m := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  let z := (h:ℝ)-(m:ℝ)^2+m+2
  have hi : z ≤ -1 ∨ z = 0 ∨ 1 ≤ z := by
    rcases lt_trichotomy (h+m+2) (m^2) with hl|he|hg
    · have hl' : (h:ℝ)+m+2+1 ≤ (m:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt hl
      left;dsimp [z];linarith
    · have he' : (h:ℝ)+m+2 = (m:ℝ)^2 := by exact_mod_cast he
      right;left;dsimp [z];linarith
    · have hg' : (m:ℝ)^2+1 ≤ (h:ℝ)+m+2 := by exact_mod_cast Nat.succ_le_of_lt hg
      right;right;dsimp [z];linarith
  have hn : 0 ≤ num m z := by
    unfold num
    rcases hi with hl|he|hg
    · have hv : 0 ≤ ((m:ℝ)^2+1)*(z^2+z) := mul_nonneg (by positivity) (by nlinarith)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4*m+2 by positivity)
        (show z ≤ 0 by linarith)]
    · simp [he]
    · have hv : 0 ≤ ((m:ℝ)^2+1)*(z^2-z) := mul_nonneg (by positivity) (by nlinarith)
      nlinarith [mul_nonneg (show 0 ≤ 2*(m:ℝ)^2-4*m by nlinarith) (show 0 ≤ z by linarith)]
  have ht : 0 ≤ (z-2*m)*(z-2*m-1) := by
    rcases le_or_gt (h+2) (m^2+m) with hl|hg
    · have hl' : (h:ℝ)+2 ≤ (m:ℝ)^2+m := by exact_mod_cast hl
      apply mul_nonneg_of_nonpos_of_nonpos <;> dsimp [z] <;> linarith
    · have hg' : (m:ℝ)^2+m+1 ≤ (h:ℝ)+2 := by exact_mod_cast Nat.succ_le_of_lt hg
      apply mul_nonneg <;> dsimp [z] <;> linarith
  rw [← max_div_div_right (show (0:ℝ) ≤ h+1 by positivity),zero_div]
  refine max_le (div_nonneg hn (den_pos hm').le) ?_
  rw [div_le_div_iff₀ (by positivity) (den_pos hm')]
  apply sub_nonneg.mp
  have he : num m z * ((h:ℝ)+1) - ((h:ℝ)+1-(m:ℝ)^2)*den m =
      (z-2*m)*(z-2*m-1)*(((m:ℝ)^2+1)*h+4*(m:ℝ)^3+3*(m:ℝ)^2+1) := by
    unfold num den z
    ring
  rw [he]
  exact mul_nonneg ht (by positivity)
end
end PBThree

namespace PBThree
noncomputable section

def optimum (m : ℝ) :=
  (m-2)*(m-1)/(2*m*(m^2+m-1)) + 4/((2*m+1)*(m+1))

lemma witness (m : ℕ) (hm : 3 ≤ m) : optimum m ∈ prior_blind_poisson_losses 3 (m^2) := by
  let x := (m : ℝ)
  have hx : 3 ≤ x := by unfold x; exact_mod_cast hm
  have hpos : 0 < x := by linarith
  have hv : 0 < x^2+x-1 := by nlinarith
  let a : Fin 3 → ℕ := ![m^2-(m+2),m^2+m-2,m^2+m-1]
  let w : Fin 3 → ℝ := ![(2*x^2-3*x+2)/(2*x*(2*x+1)),(x-2)/(2*x),4/(2*x+1)]
  have h0 : (a 0:ℝ) = x^2-x-2 := by
    change ((m^2-(m+2) : ℕ):ℝ)=_
    rw [Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    unfold x;ring
  have h1 : (a 1:ℝ) = x^2+x-2 := by
    change ((m^2+m-2 : ℕ):ℝ)=_
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have h2 : (a 2:ℝ) = x^2+x-1 := by
    change ((m^2+m-1 : ℕ):ℝ)=_
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  have hk : ((m^2:ℕ):ℝ)=x^2 := by rw [Nat.cast_pow]
  refine ⟨3,a,w,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [w]
    · exact div_pos (by nlinarith) (by positivity)
    · exact div_pos (by linarith) (by positivity)
    · positivity
  · intro j
    fin_cases j <;> rw [Fin.sum_univ_three] <;>
      simp [w,Nat.cast_choose_two,h0,h1,h2,hk,Nat.factorial] <;> field_simp <;> ring
  · rw [Fin.sum_univ_three,h0,h1,h2,hk,max_eq_left (by linarith : x^2-x-2+1-x^2 ≤ 0),
      max_eq_right (by linarith : 0 ≤ x^2+x-2+1-x^2),
      max_eq_right (by linarith : 0 ≤ x^2+x-1+1-x^2),
      show x^2+x-2+1=x^2+x-1 by ring,show x^2+x-1+1=x*(x+1) by ring]
    change optimum x = _
    simp [optimum,w]
    field_simp
    ring

end
end PBThree

namespace PBThree
open Finset
lemma total {m : ℝ} (hm : 3 ≤ m) {n : ℕ} (w x : Fin n → ℝ)
    (h0 : ∑ i, w i = 1) (h1 : ∑ i, w i*x i = m^2)
    (h2 : ∑ i, w i*(x i*(x i-1)/2) = (m^2)^2/2) :
    ∑ i, w i * (num m (x i - m^2+m+2) / den m) = optimum m := by
  let B := 2*(m^2+1)*(-m^2+m+2) + (m^2-4*m-1) + (m^2+1)
  have he (i : Fin n) : w i*num m (x i-m^2+m+2) =
      (2*(m^2+1))*(w i*(x i*(x i-1)/2)) + B*(w i*x i) + num m (-m^2+m+2)*w i := by
    unfold B num
    ring
  simp only [← mul_div_assoc,← sum_div]
  simp only [he,sum_add_distrib,← mul_sum,h0,h1,h2]
  have hv : 0 < m^2+m-1 := by nlinarith
  unfold B num den optimum
  generalize hu : m^2+m-1 = u at hv ⊢
  field_simp
  rw [← hu]
  ring

lemma upper (m : ℕ) (hm : 3 ≤ m) :
    optimum m ∈ upperBounds (prior_blind_poisson_losses 3 (m^2)) := by
  rintro _ ⟨n,a,w,hw,hh,rfl⟩
  have hz := hh 0
  have ho := hh 1
  have ht := hh 2
  simp [Nat.factorial,Nat.cast_choose_two] at hz ho ht
  have he := total (m:=(m:ℝ)) (by exact_mod_cast hm) w (fun i => a i) hz ho ht
  rw [← he,Nat.cast_pow]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pointwise m (a i) hm) (hw i).le
end PBThree

theorem prior_blind_poisson_square_optimum (m : ℕ) (hm : 3 ≤ m) :
    IsGreatest (prior_blind_poisson_losses 3 (m^2))
      (((m:ℝ)-2)*(m-1)/(2*m*((m:ℝ)^2+m-1)) + 4/((2*m+1)*(m+1))) := by
  exact ⟨PBThree.witness m hm, PBThree.upper m hm⟩
