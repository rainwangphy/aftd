import AFTD.Prelude
import AFTD.Kb.Tcs.UlamResidualCoupling

/-!
# ulam_sparse_shifts

Topic: combinatorics   Node: 4f1fac0ae84a

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Proposed extension to t ≥ n^ε, state/campaigns/ulam_anticode_conjecture/coupling.md, Section 2. Compare the random group expander method in Electronic Journal of Combinatorics 11 R62, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1r62.

On N positive cyclic cells take probability vectors p,q with atoms at most 5/N and a mask in [0,1] with each row and column sum at most Nb. If D>0, 0<b≤1/20000 and 12N<exp(Db²/1024), one can choose D shifts and an exact coupling avoiding every mask entry equal to one. Every pair of positive weight sums to one of the shifts modulo N. The maximal correlation is at most 800b.
-/

set_option maxHeartbeats 1200000
section

namespace USparse
open Finset

private lemma tilt {α : Type} [Fintype α] (D : ℕ) (b : ℝ) (hp : 0 < b) (hb : b ≤ 1)
    (f w : α → ℝ) (bd : ∀ x, |f x| ≤ 8) (nw : ∀ x, 0 ≤ w x)
    (zero : ∑ x, w x * f x = 0) :
    (∑ r : Fin D → α, (∏ a, w (r a)) * Real.exp (b/512 * ∑ a, f (r a))) ≤
      (∑ x, w x)^D * Real.exp ((D : ℝ)*b^2/1024) := by
  have point (x : α) :
      Real.exp (b/512 * f x) ≤ Real.exp (b^2/1024) + b/512 * f x := by
    have small : |b/512 * f x| ≤ b/32 := by
      rw [abs_mul,abs_of_pos (show 0 < b/512 by positivity)]
      exact (mul_le_mul_of_nonneg_left (bd x) (by positivity : 0 ≤ b/512)).trans
        (by linarith)
    have sq : (b/512 * f x)^2 ≤ b^2/1024 := by
      calc
        _ = |b/512 * f x|^2 := (sq_abs _).symm
        _ ≤ (b/32)^2 := pow_le_pow_left₀ (abs_nonneg _) small _
        _ = _ := by ring
    have rem := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (small.trans (show b/32 ≤ 1 by linarith)))).2
    linarith only [rem,sq,Real.add_one_le_exp (b^2/1024)]
  have single : (∑ x, w x * Real.exp (b/512 * f x)) ≤
      (∑ x, w x) * Real.exp (b^2/1024) := by
    calc
      _ ≤ ∑ x, (w x * Real.exp (b^2/1024) + b/512 * (w x * f x)) := by
        refine sum_le_sum fun x _ => ?_
        exact (mul_le_mul_of_nonneg_left (point x) (nw x)).trans_eq (by ring)
      _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum,zero,mul_zero,add_zero]
  calc
    _ = ∑ r : Fin D → α, ∏ a, (w (r a) * Real.exp (b/512 * f (r a))) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum,Real.exp_sum,prod_mul_distrib]
    _ = (∑ x, w x * Real.exp (b/512 * f x))^D :=
      (Fintype.sum_pow (fun x => w x * Real.exp (b/512 * f x)) D).symm
    _ ≤ ((∑ x, w x) * Real.exp (b^2/1024))^D :=
      pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (nw x) (Real.exp_pos _).le) single D
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul,mul_div_assoc]

/-- Two-sided tail estimate with arbitrary nonnegative weights. The right hand
side uses the total mass of the product law, so the weights need no normalization. -/
lemma sample_tail {α : Type} [Fintype α] (D : ℕ) (b : ℝ) (hp : 0 < b) (hb : b ≤ 1)
    (f w : α → ℝ) (bd : ∀ x, |f x| ≤ 8) (nw : ∀ x, 0 ≤ w x)
    (zero : ∑ x, w x * f x = 0) (Z : Finset (Fin D → α))
    (bad : ∀ r ∈ Z, (D : ℝ)*b ≤ |∑ a, f (r a)|) :
    (∑ r ∈ Z, ∏ a, w (r a)) * Real.exp ((D : ℝ)*b^2/1024) ≤ 2 * (∑ x, w x)^D := by
  let A := (D : ℝ)*b^2/1024
  let W (r : Fin D → α) := ∏ a, w (r a)
  let z (r : Fin D → α) := ∑ a, f (r a)
  have nn (r : Fin D → α) : 0 ≤ W r := prod_nonneg fun a _ => nw _
  have plus : (∑ r, W r * Real.exp (b/512 * z r)) ≤ (∑ x, w x)^D * Real.exp A :=
    tilt D b hp hb f w bd nw zero
  have minus : (∑ r, W r * Real.exp (b/512 * -z r)) ≤ (∑ x, w x)^D * Real.exp A := by
    have neg_bd (x : α) : |-f x| ≤ 8 := by rw [abs_neg]; exact bd x
    have neg_center : (∑ x, w x * -f x) = 0 := by
      simp only [mul_neg,sum_neg_distrib,zero,neg_zero]
    simpa only [W,z,A,sum_neg_distrib] using tilt D b hp hb (fun x => -f x) w neg_bd nw neg_center
  change (∑ r ∈ Z, W r) * Real.exp A ≤ _
  apply (mul_le_mul_iff_left₀ (Real.exp_pos A)).mp
  calc
    _ = (∑ r ∈ Z, W r) * Real.exp (A+A) := by rw [Real.exp_add,mul_assoc]
    _ ≤ ∑ r ∈ Z, (W r * Real.exp (b/512 * z r) + W r * Real.exp (b/512 * -z r)) := by
      rw [sum_mul]
      refine sum_le_sum fun r hr => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (nn r)
      have gap : A+A ≤ b/512 * |z r| := by
        calc
          _ = b/512 * ((D : ℝ)*b) := by unfold A; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (bad r hr) (by positivity)
      rcases le_total 0 (z r) with h | h
      · rw [abs_of_nonneg h] at gap
        exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr gap) (Real.exp_pos _).le
      · rw [abs_of_nonpos h] at gap
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr gap)
    _ ≤ ∑ r, (W r * Real.exp (b/512 * z r) + W r * Real.exp (b/512 * -z r)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun r _ _ =>
        add_nonneg (mul_nonneg (nn r) (Real.exp_pos _).le)
          (mul_nonneg (nn r) (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [sum_add_distrib,mul_assoc 2,two_mul]
      exact add_le_add plus minus

lemma sample_card {α : Type} [Fintype α] (D : ℕ) (b : ℝ) (hp : 0 < b) (hb : b ≤ 1)
    (f : α → ℝ) (bd : ∀ x, |f x| ≤ 8) (zero : ∑ x, f x = 0)
    (Z : Finset (Fin D → α)) (bad : ∀ r ∈ Z, (D : ℝ)*b ≤ |∑ a, f (r a)|) :
    (Z.card : ℝ) * Real.exp ((D : ℝ)*b^2/1024) ≤ 2 * (Fintype.card α : ℝ)^D := by
  simpa using sample_tail D b hp hb f (fun _ => 1) bd (fun _ => zero_le_one)
    (by simpa using zero) Z bad

lemma sample {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]
    (D : ℕ) (b : ℝ) (hp : 0 < b) (hb : b ≤ 1) (f : ι → α → ℝ)
    (bd : ∀ i x, |f i x| ≤ 8) (zero : ∀ i, ∑ x, f i x = 0)
    (cost : 2*(Fintype.card ι : ℝ) < Real.exp (D*b^2/1024)) :
    ∃ r : Fin D → α, ∀ i, |∑ a, f i (r a)| ≤ (D : ℝ)*b := by
  classical
  by_contra! no
  let Z (i : ι) := univ.filter fun r : Fin D → α => (D : ℝ)*b ≤ |∑ a, f i (r a)|
  have full : (univ : Finset (Fin D → α)) ⊆ univ.biUnion Z := by
    intro r _
    obtain ⟨i,hi⟩ := no r
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi.le⟩⟩
  have cover : (Fintype.card α : ℝ)^D ≤ ∑ i, ((Z i).card : ℝ) := by
    have cnt := (card_le_card full).trans card_biUnion_le
    rw [card_univ,Fintype.card_fun,Fintype.card_fin] at cnt
    exact_mod_cast cnt
  have pos : 0 < (Fintype.card α : ℝ)^D :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := α)) _
  apply lt_irrefl ((Fintype.card α : ℝ)^D * Real.exp ((D : ℝ)*b^2/1024))
  calc
    _ ≤ (∑ i, ((Z i).card : ℝ)) * Real.exp ((D : ℝ)*b^2/1024) :=
      mul_le_mul_of_nonneg_right cover (Real.exp_pos _).le
    _ ≤ ∑ _i : ι, 2 * (Fintype.card α : ℝ)^D := by
      rw [sum_mul]
      exact sum_le_sum fun i _ =>
        sample_card D b hp hb (f i) (bd i) (zero i) (Z i) (fun _ hr => (mem_filter.mp hr).2)
    _ = (2*(Fintype.card ι : ℝ)) * (Fintype.card α : ℝ)^D := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      ring
    _ < Real.exp ((D : ℝ)*b^2/1024) * (Fintype.card α : ℝ)^D :=
      mul_lt_mul_of_pos_right cost pos
    _ = _ := mul_comm _ _

end USparse

end

section

namespace USparse
open Finset
open scoped ComplexConjugate

section
variable {N : ℕ} [NeZero N]

private noncomputable def shiftCoeff (f : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  ∑ i, ZMod.stdAddChar (i * k) * (f i : ℂ)

private lemma shift_orth (a : ZMod N) :
    (∑ k, ZMod.stdAddChar (a * k)) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

private lemma shift_invert (f : ZMod N → ℝ) (i : ZMod N) :
    (∑ k, ZMod.stdAddChar (-(i*k)) * shiftCoeff f k) = (N : ℂ) * (f i : ℂ) := by
  calc
    _ = ∑ k, ∑ j, ZMod.stdAddChar ((j-i)*k) * (f j : ℂ) := by
      apply sum_congr rfl
      intro k _
      rw [shiftCoeff, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg, add_comm (j*k)]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, shift_orth, sub_eq_zero, ite_mul, zero_mul,
        sum_ite_eq', mem_univ, ite_true]

private lemma shift_conj (f : ZMod N → ℝ) (k : ZMod N) :
    conj (shiftCoeff f k) = ∑ i, ZMod.stdAddChar (-(i*k)) * (f i : ℂ) := by
  simp only [shiftCoeff, map_sum, map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj]

private lemma shift_energy (f : ZMod N → ℝ) :
    (∑ k, ‖shiftCoeff f k‖^2) = (N : ℝ) * (∑ i, (f i)^2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  calc
    _ = ∑ k, conj (shiftCoeff f k) * shiftCoeff f k := by
      apply sum_congr rfl
      intro k _
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    _ = ∑ k, ∑ i, (f i : ℂ) * (ZMod.stdAddChar (-(i*k)) * shiftCoeff f k) := by
      apply sum_congr rfl
      intro k _
      rw [shift_conj, sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum, shift_invert, Complex.ofReal_pow]
      ring

private lemma shift_transform (w g : ZMod N → ℝ) (k : ZMod N) :
    shiftCoeff (fun i => ∑ j, w (i+j) * g j) k =
      shiftCoeff w k * conj (shiftCoeff g k) := by
  rw [shift_conj]
  simp only [shiftCoeff, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ ?_
  intro i
  change ZMod.stdAddChar (i*k) * ((w (i+j) : ℂ) * (g j : ℂ)) =
    (ZMod.stdAddChar ((i+j)*k) * (w (i+j) : ℂ)) *
      (ZMod.stdAddChar (-(j*k)) * (g j : ℂ))
  have h : ZMod.stdAddChar ((i+j)*k) * ZMod.stdAddChar (-(j*k)) =
      ZMod.stdAddChar (i*k) := by
    rw [← AddChar.map_add_eq_mul, add_mul, add_neg_cancel_right]
  rw [← h]
  ring

private lemma shift_bound (w g : ZMod N → ℝ) (b : ℝ) (bp : 0 ≤ b)
    (h : ∀ k : ZMod N, ‖shiftCoeff w k‖ ≤ b) :
    (∑ i, (∑ j, w (i+j) * g j)^2) ≤ b^2 * (∑ j, (g j)^2) := by
  have np : 0 < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine le_of_mul_le_mul_left ?_ np
  calc
    _ = ∑ k, ‖shiftCoeff (fun i => ∑ j, w (i+j) * g j) k‖^2 :=
      (shift_energy (fun i => ∑ j, w (i+j) * g j)).symm
    _ ≤ ∑ k, b^2 * ‖shiftCoeff g k‖^2 := by
      apply sum_le_sum
      intro k _
      rw [shift_transform, norm_mul, Complex.norm_conj, mul_pow]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) bp).mpr (h k))
        (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, shift_energy]
      ring

end

lemma spectral {N : ℕ} [NeZero N] (w : ZMod N → ℝ) (b : ℝ) (bp : 0 ≤ b)
    (h : ∀ k : ZMod N, ‖∑ i, ZMod.stdAddChar (i * k) * (w i : ℂ)‖ ≤ b)
    (f g : ZMod N → ℝ) :
    (∑ i, ∑ j, w (i+j) * f i * g j)^2 ≤ b^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2) := by
  let u (i : ZMod N) := ∑ j, w (i+j) * g j
  have eq : (∑ i, ∑ j, w (i+j) * f i * g j) = ∑ i, f i * u i := by
    apply sum_congr rfl
    intro i _
    dsimp only [u]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have ub : (∑ i, (u i)^2) ≤ b^2 * (∑ j, (g j)^2) := shift_bound w g b bp h
  have fn : 0 ≤ ∑ i, (f i)^2 := sum_nonneg fun i _ => sq_nonneg _
  rw [eq]
  calc
    _ ≤ (∑ i, (f i)^2) * (∑ i, (u i)^2) := sum_mul_sq_le_sq_mul_sq univ f u
    _ ≤ (∑ i, (f i)^2) * (b^2 * (∑ j, (g j)^2)) := mul_le_mul_of_nonneg_left ub fn
    _ = _ := by ring

end USparse

end

section

namespace USparse
open Finset

private lemma masked_cs {α β : Type} [Fintype α] [Fintype β]
    (R : α → β → ℝ) (rn : ∀ i j, 0 ≤ R i j) (F : α → ℝ) (G : β → ℝ) :
    (∑ i, ∑ j, R i j * F i * G j)^2 ≤
      (∑ i, ∑ j, R i j * (F i)^2) * (∑ i, ∑ j, R i j * (G j)^2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · exact fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
  · exact fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
  · intro i _
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
    · exact fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
    · exact fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
    · intro j _
      exact le_of_eq (by ring)

private lemma masked_rows {α β : Type} [Fintype α] [Fintype β]
    (R : α → β → ℝ) (F : α → ℝ) (b : ℝ)
    (rb : ∀ i, ∑ j, R i j ≤ 2*b) :
    (∑ i, ∑ j, R i j * (F i)^2) ≤ 2*b*(∑ i, (F i)^2) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (rb i) (sq_nonneg _)

private lemma masked_error {α : Type} [Fintype α] (R : α → α → ℝ) (b : ℝ)
    (bp : 0 ≤ b) (rn : ∀ i j, 0 ≤ R i j)
    (rr : ∀ i, ∑ j, R i j ≤ 2*b) (rc : ∀ j, ∑ i, R i j ≤ 2*b)
    (f g : α → ℝ) :
    (∑ i, ∑ j, R i j * f i * g j)^2 ≤ (2*b)^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2) := by
  have right : (∑ i, ∑ j, R i j * (g j)^2) ≤ 2*b*(∑ j, (g j)^2) := by
    rw [sum_comm]
    exact masked_rows (fun j i => R i j) g b rc
  calc
    _ ≤ (∑ i, ∑ j, R i j * (f i)^2) * (∑ i, ∑ j, R i j * (g j)^2) :=
      masked_cs R rn f g
    _ ≤ (2*b*(∑ i, (f i)^2)) * (2*b*(∑ j, (g j)^2)) := by
      refine mul_le_mul (masked_rows R f b rr) right ?_ ?_
      · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (rn i j) (sq_nonneg _)
      · exact mul_nonneg (mul_nonneg (by norm_num) bp) (sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := by ring

private lemma masked_split {α : Type} [Fintype α] (p q : α → ℝ) (P R : α → α → ℝ)
    (N : ℝ) (hp : 0 < N) (F G : α → ℝ) :
    (∑ i, ∑ j, (N*p i*q j*(P i j - R i j)) * F i * G j) -
      (∑ i, p i * F i) * (∑ j, q j * G j) =
    N * ((∑ i, ∑ j, (P i j - 1/N) * (p i * F i) * (q j * G j)) -
         (∑ i, ∑ j, R i j * (p i * F i) * (q j * G j))) := by
  rw [sum_mul_sum]
  simp only [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp [hp.ne'] <;> ring

private lemma masked_weight {α : Type} [Fintype α] (p F : α → ℝ) (N : ℝ)
    (pn : ∀ i, 0 ≤ p i) (pb : ∀ i, N*p i ≤ 5) :
    N * (∑ i, (p i * F i)^2) ≤ 5 * (∑ i, p i * (F i)^2) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    N * (p i * F i)^2 = N * p i * (p i * (F i)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pb i) (mul_nonneg (pn i) (sq_nonneg _))

private lemma masked_sub {u v b x y : ℝ}
    (hu : u^2 ≤ (2*b)^2*x*y) (hv : v^2 ≤ (2*b)^2*x*y) :
    (u-v)^2 ≤ (4*b)^2*x*y := by
  linarith only [hu, hv, sq_nonneg (u+v)]

lemma masked {α : Type} [Fintype α] (p q : α → ℝ) (P R : α → α → ℝ) (N b : ℝ)
    (hp : 0 < N) (bp : 0 ≤ b) (pn : ∀ i, 0 ≤ p i) (qn : ∀ i, 0 ≤ q i)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (rn : ∀ i j, 0 ≤ R i j)
    (rr : ∀ i, ∑ j, R i j ≤ 2*b) (rc : ∀ j, ∑ i, R i j ≤ 2*b)
    (mix : ∀ f g : α → ℝ, (∑ i, ∑ j, (P i j - 1/N) * f i * g j)^2 ≤
      (2*b)^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2))
    (F G : α → ℝ) :
    ((∑ i, ∑ j, (N*p i*q j*(P i j - R i j)) * F i * G j) -
      (∑ i, p i * F i) * (∑ j, q j * G j))^2 ≤
    (20*b)^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2) := by
  let f (i : α) := p i * F i
  let g (j : α) := q j * G j
  have bound := masked_sub (mix f g) (masked_error R b bp rn rr rc f g)
  have left := masked_weight p F N pn pb
  have right := masked_weight q G N qn qb
  rw [masked_split p q P R N hp F G, mul_pow]
  calc
    _ ≤ N^2 * ((4*b)^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2)) :=
      mul_le_mul_of_nonneg_left bound (sq_nonneg N)
    _ = (4*b)^2 * ((N * (∑ i, (f i)^2)) * (N * (∑ j, (g j)^2))) := by ring
    _ ≤ (4*b)^2 * ((5 * (∑ i, p i * (F i)^2)) * (5 * (∑ j, q j * (G j)^2))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul left right ?_ ?_) (sq_nonneg _)
      · exact mul_nonneg hp.le (sum_nonneg fun j _ => sq_nonneg _)
      · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _))
    _ = _ := by ring

end USparse

end

section
namespace USparse
open Finset
variable {N D : ℕ} [NeZero N] {b : ℝ}

lemma empirical {ι : Type} [Fintype ι]
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1)
    (f : ι → ZMod N → ℝ) (bd : ∀ i x, -1 ≤ f i x ∧ f i x ≤ 5)
    (cost : 2*(Fintype.card ι : ℝ) < Real.exp (D*b^2/1024)) :
    ∃ (r : Fin D → ZMod N) (w : ZMod N → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, (∀ a, r a ≠ i) → w i = 0) ∧
      ∀ i, |∑ x, (w x - 1/N)*f i x| ≤ b := by
  have dn : (0 : ℝ) < D := by exact_mod_cast dp
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let m (i : ι) := (∑ x, f i x)/(N : ℝ)
  have bound (i : ι) : -1 ≤ m i ∧ m i ≤ 5 := by
    constructor
    · apply (le_div_iff₀ nn).mpr
      simpa [ZMod.card,mul_comm] using (sum_le_sum (s := univ) (fun x _ => (bd i x).1))
    · apply (div_le_iff₀ nn).mpr
      simpa [ZMod.card,mul_comm] using (sum_le_sum (s := univ) (fun x _ => (bd i x).2))
  have center (i : ι) : ∑ x, (f i x - m i) = 0 := by
    simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,m]
    field_simp
    <;> ring
  obtain ⟨r,hr⟩ := sample D b bp bs (fun i x => f i x - m i)
    (fun i x => abs_le.mpr (by constructor <;> linarith [bd i x,bound i])) center cost
  let w := fun x => ∑ a, if x = r a then (1 : ℝ)/D else 0
  refine ⟨r,w,fun i => sum_nonneg fun a _ => by split <;> positivity,?_,?_⟩
  · intro i hi
    exact sum_eq_zero fun a _ => if_neg (Ne.symm (hi a))
  intro i
  have dot : ∑ x, w x * f i x = (∑ a, f i (r a))/(D : ℝ) := by
    simp only [w,sum_mul]
    rw [sum_comm,Finset.sum_div]
    refine sum_congr rfl (fun a _ => ?_)
    simp [ite_mul,div_eq_mul_inv,mul_comm]
  have id : (∑ x, (w x - 1/N)*f i x) =
      (∑ a, (f i (r a) - m i))/(D : ℝ) := by
    simp only [sub_mul,sum_sub_distrib,dot,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,m]
    field_simp
    <;> ring
  rw [id,abs_div,abs_of_pos dn,div_le_iff₀ dn,mul_comm]
  exact hr i

lemma components (w : ZMod N → ℝ)
    (re : ∀ k : ZMod N, |∑ x, w x * (ZMod.stdAddChar (x*k)).re| ≤ b)
    (im : ∀ k : ZMod N, |∑ x, w x * (ZMod.stdAddChar (x*k)).im| ≤ b) :
    ∀ k : ZMod N, ‖∑ i, ZMod.stdAddChar (i*k) * (w i : ℂ)‖ ≤ 2*b := by
  intro k
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  apply add_le_add
  · simpa [Complex.re_sum,Complex.mul_re,mul_comm] using re k
  · simpa [Complex.im_sum,Complex.mul_im,mul_comm] using im k

lemma mean_err {g w : ZMod N → ℝ} (err : |∑ x, (w x - 1/N)*g x| ≤ b) :
    |(∑ x, w x * g x) - 1/N*(∑ x, g x)| ≤ b := by
  simpa only [sub_mul,sum_sub_distrib,← mul_sum] using err

lemma right_err (w g : ZMod N → ℝ) (i : ZMod N)
    (err : |∑ x, (w x - 1/N)*g (x-i)| ≤ b) :
    |(∑ j, w (i+j) * g j) - 1/N*(∑ j, g j)| ≤ b := by
  have eq : ∑ x, (w x - 1/N)*g (x-i) = ∑ j, (w (i+j) - 1/N)*g j := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    simp [add_comm i]
  rw [eq] at err
  apply abs_le.mpr
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at err
  exact abs_le.mp err

lemma left_err (w g : ZMod N → ℝ) (j : ZMod N)
    (err : |∑ x, (w x - 1/N)*g (x-j)| ≤ b) :
    |(∑ i, w (i+j) * g i) - 1/N*(∑ i, g i)| ≤ b := by
  simpa only [add_comm j] using right_err w g j err

lemma row_mask {α : Type} [Fintype α] (P R q : α → ℝ) (M : ℝ)
    (nn : 0 < M) (bp : 0 ≤ b) (qp : ∀ j, 0 ≤ q j)
    (qt : ∑ j, q j = 1) (qb : ∀ j, M*q j ≤ 5)
    (rn : ∀ j, 0 ≤ R j) (rs : ∑ j, R j ≤ 2*b)
    (test : |(∑ j, P j * (M*q j)) - 1/M*(∑ j, M*q j)| ≤ b)
    (p : ℝ) (pn : 0 ≤ p) :
    (1-200*b/10)*p ≤ ∑ j, M*p*q j*(P j-R j) ∧
     ∑ j, M*p*q j*(P j-R j) ≤ (1+200*b/10)*p := by
  have rem : ∑ j, R j*(M*q j) ≤ 2*b*5 := calc
    _ ≤ ∑ j, R j*5 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (qb j) (rn j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right rs (by norm_num)
  have rem' : 0 ≤ ∑ j, R j*(M*q j) :=
    sum_nonneg fun j _ => mul_nonneg (rn j) (mul_nonneg nn.le (qp j))
  rw [← mul_sum,qt,mul_one,one_div,inv_mul_cancel₀ nn.ne',abs_le] at test
  have eq : (∑ j, M*p*q j*(P j-R j)) =
      ((∑ j, P j*(M*q j)) - ∑ j, R j*(M*q j))*p := by
    rw [← sum_sub_distrib,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [eq]
  constructor <;> apply mul_le_mul_of_nonneg_right _ pn <;> linarith

end USparse

end

namespace USparse
open Finset
variable {N D : ℕ} [NeZero N] {b : ℝ}

private lemma remove_bound (P g : ZMod N → ℝ)
    (err : |(∑ j, P j*g j) - 1/N*(∑ j, g j)| ≤ b)
    (small : ∑ j, g j ≤ N*b) :
    ∑ j, P j * g j ≤ 2*b := by
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have u := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 1/N by positivity)
  rw [← mul_assoc,one_div,inv_mul_cancel₀ nn.ne',one_mul] at u
  rw [one_div] at err
  linarith [(abs_le.mp err).2]

noncomputable def testFn (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ) : Fin 6 × ZMod N → ZMod N → ℝ := fun a x =>
    ![(ZMod.stdAddChar (x*a.2)).re, (ZMod.stdAddChar (x*a.2)).im,
      (N:ℝ)*q (x-a.2), (N:ℝ)*p (x-a.2), m a.2 (x-a.2), m (x-a.2) a.2] a.1

lemma test_bound (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (a : Fin 6 × ZMod N) (x : ZMod N) : -1 ≤ testFn p q m a x ∧ testFn p q m a x ≤ 5 := by
    obtain ⟨k,i⟩ := a
    have eq : ‖ZMod.stdAddChar (x*i)‖ = 1 := Circle.norm_coe _
    have l := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq eq)
    have u := abs_le.mp ((Complex.abs_im_le_norm _).trans_eq eq)
    have p0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (pn (x-i))
    have q0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (qn (x-i))
    fin_cases k <;> norm_num [testFn] <;>
      constructor <;> linarith only [l,u,p0,q0,pb (x-i),qb (x-i),mb i (x-i),mb (x-i) i]

private lemma choose_kernel
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1)
    (cost : 12*(N : ℝ) < Real.exp (D*b^2/1024))
    (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b) :
    ∃ (r : Fin D → ZMod N) (w : ZMod N → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, (∀ a, r a ≠ i) → w i = 0) ∧
      (∀ i, ∑ j, w (i+j) * m i j ≤ 2*b) ∧
      (∀ j, ∑ i, w (i+j) * m i j ≤ 2*b) ∧
      (∀ i, |(∑ j, w (i+j)*(N*q j)) - 1/N*(∑ j, N*q j)| ≤ b) ∧
      (∀ j, |(∑ i, w (i+j)*(N*p i)) - 1/N*(∑ i, N*p i)| ≤ b) ∧
      (∀ f g : ZMod N → ℝ, (∑ i, ∑ j, (w (i+j)-1/N)*f i*g j)^2 ≤
        (2*b)^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2)) := by
  let F := testFn p q m
  have bd := test_bound p q m pn qn pb qb mb
  have pay : 2*(Fintype.card (Fin 6 × ZMod N) : ℝ) < Real.exp (D*b^2/1024) := by
    rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
    push_cast
    linarith only [cost]
  obtain ⟨r,w,wp,wz,h⟩ := empirical dp bp bs F bd pay
  refine ⟨r,w,wp,wz,?_,?_,?_,?_,?_⟩
  · intro i
    exact remove_bound _ _ (right_err w (m i) i (h (4,i))) (mr i)
  · intro j
    exact remove_bound _ _ (left_err w (fun i => m i j) j (h (5,j))) (mc j)
  · intro i
    exact right_err w (fun j => N*q j) i (h (2,i))
  · intro j
    exact left_err w (fun i => N*p i) j (h (3,j))
  · have re (k : ZMod N) : |∑ x, (w x-1/N)*(ZMod.stdAddChar (x*k)).re| ≤ b :=
      h (0,k)
    have im (k : ZMod N) : |∑ x, (w x-1/N)*(ZMod.stdAddChar (x*k)).im| ≤ b :=
      h (1,k)
    exact spectral (fun x : ZMod N => w x-1/N) (2*b) (by positivity) (components (fun x => w x-1/N) re im)

end USparse

open Finset

theorem ulam_sparse_shifts {N D : ℕ} [NeZero N] {b : ℝ}
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 12*(N : ℝ) < Real.exp (D*b^2/1024))
    (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b) :
    ∃ (r : Fin D → ZMod N) (L : ZMod N → ZMod N → ℝ), (∀ i j, 0 ≤ L i j) ∧
      (∀ i j, L i j ≠ 0 → m i j < 1 ∧ ∃ a, r a = i+j) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧
      ∀ (F G : ZMod N → ℝ), (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, L i j * F i * G j)^2 ≤
        (800*b)^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2) := by
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨r,w,wp,wz,rr,rc,pr,pc,mix⟩ :=
    USparse.choose_kernel dp bp (by linarith) cost p q m pn qn pb qb mb mr mc
  let P := fun i j => w (i+j)
  let R := fun i j => P i j * m i j
  let C := fun i j => (N:ℝ)*p i*q j*(P i j - R i j)
  have rn (i j) : 0 ≤ R i j := mul_nonneg (wp _) (mb i j).1
  have cn (i j) : 0 ≤ C i j := by
    have h : R i j ≤ P i j := mul_le_of_le_one_right (wp _) (mb i j).2
    exact mul_nonneg (mul_nonneg (mul_nonneg nn.le (pn i)) (qn j)) (sub_nonneg.mpr h)
  have row (i) := USparse.row_mask (P i) (R i) q N nn bp.le qn qt qb (rn i)
    (rr i) (pr i) (p i) (pn i)
  have col (j) : (1-200*b/10)*q j ≤ ∑ i, C i j ∧
      ∑ i, C i j ≤ (1+200*b/10)*q j := by
    have h := USparse.row_mask (fun i => P i j) (fun i => R i j) p N nn bp.le pn pt pb
      (fun i => rn i j) (rc j) (pc j) (q j) (qn j)
    have eq : (∑ i, C i j) = ∑ i, (N:ℝ)*q j*p i*(P i j-R i j) :=
      sum_congr rfl fun i _ => by unfold C; ring
    rw [eq]
    exact h
  obtain ⟨L,ln,lz,lr,lc,ml⟩ := ulam_residual_coupling p q C (200*b)
    (by positivity) (by linarith) pn qn pt qt cn (fun i => (row i).1) (fun i => (row i).2)
    (fun j => (col j).1) (fun j => (col j).2) (by
      intro F G
      have h := USparse.masked p q P R N b nn bp.le pn qn pb qb rn rr rc mix F G
      have u : (20*b)^2 ≤ (200*b)^2 := by nlinarith [sq_nonneg b]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right u (sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)))
        (sum_nonneg fun j _ => mul_nonneg (qn j) (sq_nonneg _))))
  refine ⟨r,L,ln,?_,lr,lc,?_⟩
  · intro i j nz
    have nnz := mt (lz i j) nz
    constructor
    · refine lt_of_le_of_ne (mb i j).2 ?_
      intro hm
      exact nnz (by simp [C,R,hm])
    · by_contra! h
      exact nnz (by simp [C,R,P,wz _ h])
  · rw [show (800:ℝ)*b = 4*(200*b) by ring]
    exact ml
