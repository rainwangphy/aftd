import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.Op3583PositiveTransport
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op3853_even_fisher_test

Topic: combinatorics   Node: bd0d49dc5036

Provenance: helper lemma. Helper for antipodal_distance_potential_projective_rigidity (OP-3853), an antipodal extension of the distance potential bound in arXiv:2612.17520 §4.4. This proof uses the AFTD OP-3583 radial transport technique of 2026-12-17.

Let d,p≥2 and s=2⌊p/2⌋+1. Suppose H supplies the angular eigenbasis, expansion of shifted powers and parity through degree s. For V obtained by retaining the even modes and zeroing the odd ones there is a test 1+Σⱼ bⱼ Vₚ₋ⱼ of degree at most p with value binomial(d+⌊p/2⌋−1,⌊p/2⌋) at one. The test is nonnegative on the interval, stays nonnegative under the order-p radial transport and has finite Gram factorizations for each nonconstant summand on every finite list of unit vectors.
-/

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace PairSweep

def keep (H : ℕ → ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := if Even k then H k z else 0

lemma evenPart (s : ℕ) (H : ℕ → ℝ → ℝ)
    (par : ∀ m ≤ s, ∀ z : ℝ, H m (-z) = (-1:ℝ)^m * H m z)
    (b : ℕ → ℝ) (z : ℝ) :
    1 + (∑ j ∈ range s, b j * keep H (s-j) z) =
      ((1 + ∑ j ∈ range s, b j * H (s-j) z) + (1 + ∑ j ∈ range s, b j * H (s-j) (-z)))/2 := by
  have e : (∑ j ∈ range s, b j * keep H (s-j) z) * 2 =
      (∑ j ∈ range s, b j * H (s-j) z) + (∑ j ∈ range s, b j * H (s-j) (-z)) := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [par _ (Nat.sub_le s j),keep]
    split
    · next h => rw [h.neg_one_pow]; ring
    · next h => rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  linarith only [e]

lemma shorten {s p : ℕ} (lo : p ≤ s) (hi : s ≤ p+1) (ho : ¬Even s)
    (H : ℕ → ℝ → ℝ) (b : ℕ → ℝ) (z : ℝ) :
    (∑ j ∈ range p, b (j+(s-p)) * keep H (p-j) z) =
    ∑ j ∈ range s, b j * keep H (s-j) z := by
  rcases (show s = p ∨ s = p+1 by omega) with e|e
  · simp [e]
  subst s
  rw [sum_range_succ']
  simp only [Nat.sub_zero,show p+1-p=1 by omega, Nat.add_sub_add_right,
    show keep H (p+1) z = 0 by simp [keep, ho], mul_zero,add_zero]

lemma calibrate {D : ℕ} {x : ℝ} (pos : 0 < D) (hx : (D:ℝ) ≤ 1+x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 1+t*x = D := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast pos
  rcases lt_or_eq_of_le hd with lt|eq
  · have px : 0 < x := by linarith
    refine ⟨(D-1)/x, div_nonneg (by linarith) px.le,
      (div_le_iff₀ px).mpr (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ px.ne']
    ring
  exact ⟨0,le_rfl,zero_le_one,by simpa using eq⟩

end PairSweep

theorem op3853_even_fisher_test (d p s : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (hs : s = 2*(p/2)+1)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ s, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ s, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u)
    (par : ∀ m ≤ s, ∀ z : ℝ, H m (-z) = (-1:ℝ)^m * H m z) :
    let D := Nat.choose (d+p/2-1) (p/2)
    let V := PairSweep.keep H
    ∃ b : ℕ → ℝ, 1 + (∑ j ∈ range p, b j * V (p-j) 1) = (D:ℝ) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * V (p-j) z) ∧
      (∀ z : ℝ, |z| ≤ 1 → ∀ x t : ℝ, 0 ≤ x → x ≤ t →
      0 ≤ Real.exp t/Real.exp x + ∑ j ∈ range p, b j * V (p-j) z *
        (op3583_radial_term d p j (Real.exp (t/p))/op3583_radial_term d p j (Real.exp (x/p)))) ∧
      ∀ {ι : Type} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → ∀ j < p, ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k,
      b j * V (p-j) (inner ℝ (v k) (v i)) = ∑ l, A l i * A l k := by
  intro D V
  have ps : p ≤ s := by omega
  have sp : s ≤ p+1 := by omega
  have odd : ¬Even s := by rw [Nat.even_iff]; omega
  have pd : 0 < D := Nat.choose_pos (by omega)
  obtain ⟨a,ha,h,g⟩ := op3583_fisher_gram d s hd (hp.trans ps) H h0 hact hexp
  have ds : spherical_design_fisher_number d s = 2*D := by
    simp only [spherical_design_fisher_number, if_neg odd,show s/2 = p/2 by omega,D]
  rw [ds,Nat.cast_mul,Nat.cast_ofNat] at ha
  let T := fun z => ∑ j ∈ range p, a (j+(s-p)) * V (p-j) z
  have value (z : ℝ) : 1 + T z =
      ((1 + ∑ j ∈ range s, a j * H (s-j) z) + (1 + ∑ j ∈ range s, a j * H (s-j) (-z)))/2 := by
    unfold T V
    rw [PairSweep.shorten ps sp odd,PairSweep.evenPart s H par]
  have bound : (D:ℝ) ≤ 1 + T 1 := by
    rw [value,ha]
    linarith only [h (-1) (by norm_num)]
  obtain ⟨t,pt,ut,hit⟩ := PairSweep.calibrate pd bound
  let b := fun j => t*a (j+(s-p))
  have sc (z : ℝ) : (∑ j ∈ range p, b j * V (p-j) z) = t*T z := by
    unfold T b
    simp_rw [mul_assoc, mul_sum]
  have pos (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1 + ∑ j ∈ range p, b j * V (p-j) z := by
    rw [sc]
    have z' : 0 ≤ 1 + T z := by
      rw [value]
      exact div_nonneg (add_nonneg (h z hz) (h (-z) (by rwa [abs_neg]))) (by norm_num)
    linarith only [ut,mul_nonneg pt z']
  refine ⟨b, by rw [sc,hit],pos,?_,?_⟩
  · let c := fun j => if Even (p-j) then b j else 0
    have ce (j : ℕ) (z : ℝ) : c j * H (p-j) z = b j * V (p-j) z := by
      unfold c V PairSweep.keep
      split <;> simp
    have cp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1 + ∑ j ∈ range p, c j * H (p-j) z := by
      simp_rw [ce]
      exact pos z hz
    have tr := op3583_positive_transport d p hd hp H h0 (fun m hm => hact m (hm.trans ps))
      (fun m hm => hexp m (hm.trans ps)) c cp
    simp_rw [ce] at tr
    exact tr
  intro ι inst v hv j hj
  by_cases k : Even (p-j)
  · obtain ⟨n,A,eq⟩ := g v hv (j+(s-p)) (by omega)
    rw [show s-(j+(s-p))=p-j by omega] at eq
    refine ⟨n,fun l i => Real.sqrt t * A l i,fun i r => ?_⟩
    simp only [V,PairSweep.keep,if_pos k,b,mul_assoc,eq,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    nth_rw 1 [← Real.sq_sqrt pt]
    ring
  exact ⟨0,fun _ _ => 0,fun i r => by simp [V,PairSweep.keep,k]⟩
