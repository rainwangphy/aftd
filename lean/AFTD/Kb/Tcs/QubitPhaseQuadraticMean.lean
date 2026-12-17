import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.M

/-!
# qubit_phase_quadratic_mean

Topic: quantum   Node: a5360548ece2

Provenance: helper lemma. Helper for OP-3544, on the objective of arXiv:2612.14414 Eq. (3). IN-2187, experiment 65706.

For each n and every complex n by n matrix X with zero diagonal, write Z(p) for the quadratic form pᴴ X p on phase vectors p with coordinates among the four fourth roots of unity. The sum of squared moduli of the entries of X is at most 16 times the square of the uniform mean of the modulus of Z over those phase vectors.
-/

namespace QMoment
open Matrix Complex Finset QAverage
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

lemma centered (X : SqM) (hx : ∀ a, X a a = 0) :
    ∑ p, Z X p = 0 := by
  have vanish : ∀ a b : Fin n, a ≠ b → ∑ p, chi p a b = 0 := by
    intro a b ab
    have e : ∑ p, chi p a b = I * ∑ p, chi p a b := by
      refine (Equiv.sum_comp (Equiv.addRight (Pi.single b 1 : Phs))
        (fun p => chi p a b)).symm.trans ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      change chi (p + Pi.single b 1) a b = _
      simp only [chi,shift,if_neg ab,if_true,one_mul]; ring
    have ne : (1:ℂ) ≠ I := by intro g; have := congrArg Complex.im g; norm_num at this
    exact (mul_eq_mul_right_iff.mp ((one_mul _).trans e)).resolve_left ne
  unfold Z
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  by_cases ab : a=b
  · subst b; simp [hx]
  rw [← sum_mul,vanish a b ab,zero_mul]

lemma interp (N T B C : ℝ) (hn : 0<N) (ht : 0≤T) (hb : 0≤B) (hc : 0≤C)
    (u : (N*T)^2 ≤ B*C) (v : C^2 ≤ N*T*(2*N*T^2)) : N^2*T ≤ 2*B^2 := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,mul_zero]; positivity
  apply le_of_mul_le_mul_left _ (show 0 < N^2*T^3 by positivity)
  calc
    _ = ((N*T)^2)^2 := by ring
    _ ≤ (B*C)^2 := pow_le_pow_left₀ (sq_nonneg _) u _
    _ = B^2*C^2 := mul_pow _ _ _
    _ ≤ B^2*(N*T*(2*N*T^2)) := mul_le_mul_of_nonneg_left v (sq_nonneg _)
    _ = _ := by ring

lemma from_fourth {ι : Type} [Fintype ι] (x : ι → ℝ) (h : ∀ i, 0 ≤ x i)
    (N T : ℝ) (hn : 0<N) (ht : 0≤T)
    (e : ∑ i, x i ^ 2 = N*T) (b : ∑ i, x i ^ 4 ≤ 2*N*T^2) :
    N^2*T ≤ 2*(∑ i, x i)^2 := by
  refine interp N T _ (∑ i, x i ^ 3) hn ht (sum_nonneg fun i _ => h i)
    (sum_nonneg fun i _ => pow_nonneg (h i) _) ?_ ?_
  · have f := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i))
      (fun i => Real.sqrt (x i) * x i)
    simp_rw [← mul_assoc,Real.mul_self_sqrt (h _),mul_pow,Real.sq_sqrt (h _),
      show ∀ i, x i * x i^2 = x i^3 from fun i => by ring,
      ← sq,e] at f
    exact f
  · have f := sum_mul_sq_le_sq_mul_sq univ x (fun i => x i ^ 2)
    simp_rw [show ∀ i, x i * x i^2 = x i^3 from fun i => by ring,
      show ∀ i, (x i^2)^2 = x i^4 from fun i => by ring,e] at f
    exact f.trans (mul_le_mul_of_nonneg_left b (mul_nonneg hn.le ht))

def lin (x : Vec) (p : Phs) := ∑ i, conj (phase p i) * x i
def row (x : Vec) : SqM := Matrix.of fun i j => if i=j then 0 else x i * conj (x j)
lemma lin_split (x : Vec) (p : Phs) :
    (normSq (lin x p) : ℂ) = (∑ i, (normSq (x i):ℂ)) + Z (row x) p := by
  rw [normSq_eq_conj_mul_self,mul_comm]
  unfold lin Z
  simp only [map_sum,sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have en : (normSq (x i):ℂ) = ∑ j : Fin n, if i=j then (normSq (x j):ℂ) else 0 := by simp
  rw [mul_sum,en,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · subst j
    simp only [row,Matrix.of_apply,if_true,chi,mul_zero,add_zero,map_mul,starRingEnd_self_apply,
      normSq_eq_conj_mul_self]
    have t : conj (phase p i) * phase p i = 1 := by
      rw [← normSq_eq_conj_mul_self,phase_one,ofReal_one]
    linear_combination (x i * conj (x i))*t
  · simp only [row,Matrix.of_apply,if_neg ij,if_neg (Ne.symm ij),zero_add,chi,map_mul,
      starRingEnd_self_apply]; ring


lemma lin_small (x : Vec) :
    (num n:ℝ)^2*(∑ i, normSq (x i)) ≤ 2*(∑ p, ‖lin x p‖)^2 := by
  let T := ∑ i, normSq (x i)
  let y := fun p => normSq (lin x p)
  have er : ∀ p, ((y p - T : ℝ) : ℂ) = Z (row x) p := by
    intro p; simp only [y,T,ofReal_sub,ofReal_sum,lin_split,add_sub_cancel_left]
  have hx : ∀ a, row x a a = 0 := by simp [row]
  have e : ∑ p, y p = (num n:ℝ)*T := by
    have s : ∑ p, (y p - T) = 0 := by
      apply Complex.ofReal_injective
      simp only [ofReal_sum,er,centered _ hx,ofReal_zero]
    simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_eq_zero,num] using s
  have b : ∑ p, (y p - T)^2 ≤ (num n:ℝ)*T^2 := by
    have ns : ∀ p, (y p-T)^2 = normSq (Z (row x) p) := by
      intro p; rw [← er,normSq_ofReal,sq]
    simp_rw [ns,parseval _ hx]
    refine mul_le_mul_of_nonneg_left ?_ (num_pos _).le
    unfold T
    rw [sq,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases ij : i=j
    · subst j; simp [row,mul_nonneg,normSq_nonneg]
    · simp [row,ij,normSq_mul]
  apply from_fourth (fun p => ‖lin x p‖) (fun p => norm_nonneg _) (num n:ℝ) T (num_pos _)
    (sum_nonneg fun i _ => normSq_nonneg _)
  · simpa only [y,normSq_eq_norm_sq] using e
  · simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,e,
      sum_const,card_univ,nsmul_eq_mul] at b
    change ∑ p, (y p)^2 - 2*((num n:ℝ)*T)*T + (num n:ℝ)*T^2 ≤ _ at b
    have s : ∑ p, (y p)^2 ≤ 2*(num n:ℝ)*T^2 := by linarith
    simpa only [y,normSq_eq_norm_sq,← pow_mul,show 2*2=4 by decide] using s

def bil (X : SqM) (p q : Phs) :=
  ∑ i, ∑ j, conj (phase p i)*phase q j*X i j

lemma double_sum {α β : Type} [Fintype α] [Fintype β] (x : α → β → ℝ)
    (s : β → ℝ) (h : ∀ j, 0 ≤ s j)
    (g : ∀ j, (∑ i, (x i j)^2) ≤ 2 * s j ^ 2) :
    (∑ i, (∑ j, x i j)^2) ≤ 2*(∑ j, s j)^2 := by
  have t : ∀ j k, ∑ i, x i j * x i k ≤ 2*s j*s k := by
    intro j k
    have z := (sum_mul_sq_le_sq_mul_sq univ (fun i => x i j) (fun i => x i k)).trans
      (mul_le_mul (g j) (g k) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hj := h j
    have hk := h k
    exact le_of_sq_le_sq (z.trans_eq (by ring)) (by positivity)
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  exact (t k j).trans_eq (mul_assoc _ _ _)

lemma bil_small (X : SqM) :
    (num n:ℝ)^4*(∑ i, ∑ j, normSq (X i j)) ≤ 4*(∑ q, ∑ p, ‖bil X p q‖)^2 := by
  let r := fun i q => conj (lin (fun j => conj (X i j)) q)
  have be : ∀ q p, lin (fun i => r i q) p = bil X p q := by
    intro q p
    simp only [r,lin,bil,map_sum,map_mul,starRingEnd_self_apply,mul_sum,mul_assoc]
  let N : ℝ := num n
  let s := fun q => ∑ p, ‖bil X p q‖
  let u := fun i q => N * ‖r i q‖
  have g : ∀ q, (∑ i, u i q ^ 2) ≤ 2 * s q ^ 2 := by
    intro q
    have z := lin_small (fun i => r i q)
    simp only [be,normSq_eq_norm_sq] at z
    simpa only [u,mul_pow,← mul_sum,N,s] using z
  have f := double_sum u s (fun q => sum_nonneg fun _ _ => norm_nonneg _) g
  calc
    _ = ∑ i, N^2*(N^2*∑ j, normSq (X i j)) := by rw [← mul_sum,← mul_sum]; unfold N; ring
    _ ≤ ∑ i, 2*(∑ q, u i q)^2 := by
      refine sum_le_sum fun i _ => ?_
      have z := lin_small (fun j => conj (X i j))
      simp only [normSq_conj] at z
      simp only [u,r,norm_conj,← mul_sum]
      exact (mul_le_mul_of_nonneg_left z (sq_nonneg N)).trans_eq (by unfold N; ring)
    _ ≤ _ := by rw [← mul_sum]; unfold s at f; linarith
end
end QMoment
namespace QMoment
open Matrix Complex Finset QAverage
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {n : ℕ}
local notation "Vec" => Fin n → ℂ
local notation "SqM" => Matrix (Fin n) (Fin n) ℂ
local notation "Phs" => Fin n → Fin 4
local notation "Obs" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ

local notation "Mask" => Fin n → Bool
def part (m : Mask) (X : SqM) : SqM :=
  Matrix.of fun i j => if m i = true ∧ m j = false then X i j else 0
def splice (m : Mask) (p q : Phs) : Phs := fun i => if m i then p i else q i
def spin (m : Mask) (p q : Phs) (k : Fin 4) := splice m p (q + fun _ => k)

def exchange (m : Mask) : (Phs × Phs) ≃ (Phs × Phs) where
  toFun r := (splice m r.2 r.1, splice m r.1 r.2)
  invFun r := (splice m r.2 r.1, splice m r.1 r.2)
  left_inv r := by ext i <;> cases h : m i <;> simp [splice,h]
  right_inv r := by ext i <;> cases h : m i <;> simp [splice,h]

lemma spin_avg (m : Mask) (f : (Fin n → Fin 4) → ℝ) (k : Fin 4) :
    ∑ q, ∑ p, f (spin m p q k) = (num n:ℝ) * ∑ p, f p := by
  have h := Equiv.sum_comp (exchange m) (fun r => f r.2)
  simp only [Fintype.sum_prod_type,exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm] at h
  exact (Equiv.sum_comp (Equiv.addRight (fun _ : Fin n => k))
    (fun r => ∑ p, f (splice m p r))).trans h

lemma spval (m : Mask) (p q : Phs) (k : Fin 4) (i : Fin n) :
    phase (spin m p q k) i = if m i then phase p i else I^k.val * phase q i := by
  cases h : m i
  · simp only [phase,spin,splice,h,Bool.false_eq_true,if_false,Pi.add_apply]
    generalize q i = j
    fin_cases j <;> fin_cases k <;> norm_num [pow_succ,Fin.add_def]
  · simp [phase,spin,splice,h]

lemma spin_proj (m : Mask) (p q : Phs) (X : SqM) :
    4 * bil (part m X) p q =
      Z X (spin m p q 0) - I * Z X (spin m p q 1) -
      Z X (spin m p q 2) + I * Z X (spin m p q 3) := by
  unfold bil Z
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  cases ha : m a <;> cases hb : m b <;>
    norm_num [chi,spval,ha,hb,part,map_mul,pow_succ] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma spin_bound (m : Mask) (p q : Phs) (X : SqM) :
    4 * ‖bil (part m X) p q‖ ≤
      ‖Z X (spin m p q 0)‖ + ‖Z X (spin m p q 1)‖ +
      ‖Z X (spin m p q 2)‖ + ‖Z X (spin m p q 3)‖ := by
  have s := congrArg norm (spin_proj m p q X)
  rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at s
  rw [s]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans ?_) (by simp [norm_mul])
  exact add_le_add ((norm_sub_le _ _).trans (by simp [norm_mul])) le_rfl

lemma mask_bound (m : Mask) (X : SqM) :
    (num n:ℝ)^2 * (∑ i, ∑ j, normSq (part m X i j)) ≤ 4 * (∑ p, ‖Z X p‖)^2 := by
  let N : ℝ := num n
  have avg : ∀ k : Fin 4, (∑ q, ∑ p, ‖Z X (spin m p q k)‖) = N * ∑ p, ‖Z X p‖ :=
    spin_avg m (fun p => ‖Z X p‖)
  have a := sum_le_sum (s:=univ) fun q _ =>
    sum_le_sum (s:=univ) fun p _ => spin_bound m p q X
  simp only [sum_add_distrib,← mul_sum,avg] at a
  have b : (∑ q, ∑ p, ‖bil (part m X) p q‖) ≤ N * ∑ p, ‖Z X p‖ := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos (num_pos n) 2)
  calc
    _ = (num n:ℝ)^4 * (∑ i, ∑ j, normSq (part m X i j)) := by ring
    _ ≤ _ := bil_small (part m X)
    _ ≤ 4*(N * ∑ p, ‖Z X p‖)^2 := by
      gcongr
    _ = _ := by unfold N; ring


def flipAt (a : Fin n) : Mask ≃ Mask where
  toFun m i := if i=a then !(m i) else m i
  invFun m i := if i=a then !(m i) else m i
  left_inv m := by funext i; by_cases h : i=a <;> simp [h]
  right_inv m := by funext i; by_cases h : i=a <;> simp [h]

lemma part_total (X : SqM) (hx : ∀ i, X i i = 0) (a b : Fin n) :
    4*(∑ m : Mask, normSq (part m X a b)) =
      (Fintype.card (Fin n → Bool) : ℝ) * normSq (X a b) := by
  by_cases ab : a=b
  · subst b; simp [hx,part]
  let f := fun m : Mask => normSq (part m X a b)
  have e : ∀ m : Mask, f m + f (flipAt a m) + f (flipAt b m) +
      f (((flipAt a).trans (flipAt b)) m) = normSq (X a b) := by
    intro m
    cases ma : m a <;> cases mb : m b <;> simp [f,part,flipAt,ab,Ne.symm ab,ma,mb]
  have u := sum_congr (s₁:=univ) rfl (fun m _ => e m)
  simp only [sum_add_distrib,Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul] at u
  change 4*∑ m, f m = _
  linarith

lemma moment (X : SqM) (hx : ∀ i, X i i = 0) :
    (num n:ℝ)^2 * (∑ i, ∑ j, normSq (X i j)) ≤ 16*(∑ p, ‖Z X p‖)^2 := by
  let M : ℝ := Fintype.card (Fin n → Bool)
  have pt : 4*(∑ m : Mask, ∑ i, ∑ j, normSq (part m X i j)) =
      M*(∑ i, ∑ j, normSq (X i j)) := by
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl fun b _ => part_total X hx a b
  have t := sum_le_sum (s:=univ) (fun m _ => mask_bound m X)
  simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (show 0<M by unfold M; positivity)
  unfold M at *
  linear_combination 4*t - (num n:ℝ)^2*pt
end
end QMoment

theorem qubit_phase_quadratic_mean (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i, X i i = 0) :
    (QAverage.num n:ℝ)^2 * (∑ i, ∑ j, Complex.normSq (X i j)) ≤
      16 * (∑ p, ‖QAverage.Z X p‖)^2 := by
  exact QMoment.moment X hX
