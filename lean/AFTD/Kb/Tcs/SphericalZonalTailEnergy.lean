import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# spherical_zonal_tail_energy

Topic: combinatorics   Node: f913e65231a0

Provenance: helper lemma. OP-4252, IN-2597. Finite verification of the infinite tail in the design LP of Hexagon 2612.00434v1, Section 1. Uses the adjacent-mode estimate from op4040_optimizer_low_band and the fixed-cutoff duality in op4040_contact_quadrature.

For d ≥ 3 and a fixed interior point x, write Z_j for the normalized spherical zonal term at x. For each b > 0 the inequality (1−x²) Z_(k+1)² + (Z_k−x Z_(k+1))² ≤ (1−x²)b² holds for every sufficiently large k. Whenever it holds, all Z_j with j>k have absolute value at most b.
-/

open Finset Filter
set_option maxHeartbeats 2600000
namespace DesignTail

noncomputable def E (d : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (1-x^2)*spherical_zonal_term d (k+1) x ^ 2 +
    (spherical_zonal_term d k x - x*spherical_zonal_term d (k+1) x)^2

lemma epos (d : ℕ) (x : ℝ) (hx : 0 < 1-x^2) (k : ℕ) : 0 ≤ E d x k := by
  unfold E
  exact add_nonneg (mul_nonneg hx.le (sq_nonneg _)) (sq_nonneg _)

lemma step (d : ℕ) (hd : 3 ≤ d) (x : ℝ) (k : ℕ) :
    let Z := fun j => spherical_zonal_term d j x
    (Z k - x*Z (k+1))^2 ≤ ((k:ℝ)+2)*(E d x k - E d x (k+1)) := by
  intro Z
  let a := Z k-x*Z (k+1)
  let b := Z (k+2)-x*Z (k+1)
  have recu : ((k:ℝ)+d-1)*b = -((k:ℝ)+1)*a := by
    have h := (op4040_zonal_lowering d (by omega) (k+1) x).2
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    unfold b a Z
    linear_combination h
  have kd : (3:ℝ) ≤ d := by exact_mod_cast hd
  have kk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hab : ((k:ℝ)+2)*|b| ≤ ((k:ℝ)+1)*|a| := by
    have h := congrArg abs recu
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<k+d-1 by linarith),
      abs_of_pos (show (0:ℝ)<k+1 by linarith)] at h
    exact (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ)+2 ≤ k+d-1) (abs_nonneg b)).trans h.le
  have ba : |b| ≤ |a| := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+2 by positivity)
    exact hab.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h := mul_le_mul hab ba (abs_nonneg _) (by positivity)
  rw [mul_assoc,mul_assoc,←sq,←sq,sq_abs,sq_abs] at h
  have ee : E d x k - E d x (k+1) = a^2-b^2 := by unfold E a b Z; ring
  rw [ee]
  change a^2 ≤ _
  linarith only [h]

lemma dec (d : ℕ) (hd : 3 ≤ d) (x : ℝ) : Antitone (E d x) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := step d hd x k
  dsimp only at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by positivity))

lemma loss (d : ℕ) (hd : 3 ≤ d) (x : ℝ) (hx : 0 < 1-x^2) (k : ℕ) :
    (1-x^2)*E d x (k+1) ≤ 2*((k:ℝ)+3)*(E d x k - E d x (k+2)) := by
  let Z := fun j => spherical_zonal_term d j x
  let a := Z (k+1)-x*Z (k+2)
  let b := Z (k+2)-x*Z (k+1)
  have e : (1-x^2)*E d x (k+1) = a^2+b^2+2*x*a*b := by unfold E a b Z;ring
  have bdiff : b^2 + E d x k = E d x (k+1) + (Z k - x*Z (k+1))^2 := by
    unfold E b Z
    ring
  have de := dec d hd x (Nat.le_succ k)
  have fst := step d hd x k
  change (Z k - x*Z (k+1))^2 ≤ _ at fst
  have snd := step d hd x (k+1)
  change a^2 ≤ _ at snd
  push_cast at snd
  rw [e]
  linarith only [fst,snd,bdiff,de,sq_nonneg (a-x*b),mul_nonneg hx.le (sq_nonneg b)]

lemma tends (d : ℕ) (hd : 3 ≤ d) (x : ℝ) (hx : 0 < 1-x^2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, E d x k ≤ ε := by
  suffices ∃ k, E d x k ≤ ε by
    obtain ⟨k,hk⟩ := this
    exact (eventually_ge_atTop k).mono fun i hi => (dec d hd x hi).trans hk
  by_contra! h
  let c := (1-x^2)*ε
  have cp : 0 < c := mul_pos hx he
  have one (k : ℕ) : c*(1/((↑(k+3) : ℝ))) ≤ 2*(E d x k - E d x (k+2)) := by
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ↑(k+3))).mpr
    push_cast
    exact (mul_le_mul_of_nonneg_left (h (k+1)).le hx.le).trans
      (by linarith only [loss d hd x hx k])
  have finite : Summable (fun k : ℕ => 1 / (↑(k+3) : ℝ)) := by
    apply summable_of_sum_range_le (c := (2*(E d x 0+E d x 1))/c) (fun k => by positivity)
    intro n
    apply (le_div_iff₀ cp).mpr
    rw [mul_comm,mul_sum]
    refine (sum_le_sum (s := range n) (fun i _ => one i)).trans ?_
    have s : ∑ i ∈ range n, 2*(E d x i - E d x (i+2)) =
        2*(E d x 0+E d x 1) - 2*(E d x n+E d x (n+1)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        ring
    rw [s]
    exact sub_le_self _ (mul_nonneg (by norm_num) (add_nonneg (epos _ _ hx _) (epos _ _ hx _)))
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) 3).mp finite)

end DesignTail

theorem spherical_zonal_tail_energy (d : ℕ) (hd : 3 ≤ d) (x : ℝ) (hx : |x| < 1)
    (b : ℝ) (hb : 0 < b) :
    let Z := fun k => spherical_zonal_term d k x
    let test := fun k => (1-x^2)*(Z (k+1))^2 + (Z k-x*Z (k+1))^2 ≤ (1-x^2)*b^2
    (∀ᶠ k in atTop, test k) ∧ (∀ k, test k → ∀ l : ℕ, k < l → |Z l| ≤ b) := by
  intro Z test
  have h : 0 < 1-x^2 := by nlinarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  refine ⟨DesignTail.tends d hd x h _ (mul_pos h (sq_pos_of_pos hb)),?_⟩
  rintro k hk (_|l) lt
  · omega
  have e := (DesignTail.dec d hd x (show k ≤ l by omega)).trans
    (show DesignTail.E d x k ≤ (1-x^2)*b^2 from hk)
  have le : Z (l+1) ^ 2 ≤ b^2 := by
    apply le_of_mul_le_mul_left _ h
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans e
  exact (sq_le_sq.mp le).trans (abs_of_pos hb).le
