import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Weight

/-!
# qubit_compression_loss_flat_phase_bound

Topic: quantum   Node: 2439c5a0bfd5

Provenance: helper lemma. Two-row phase estimate for the near-diagonal strict inequality of OP-3544, using the compression objective of arXiv:2612.14414 Eq. (3).

Let n ≥ 3 and let A be n−1 Hermitian n by n complex matrices satisfying trace(A i * A j) = 1 for i = j and 0 otherwise. Suppose qubit_compression_loss A Q ≥ 2/n for every n by 2 matrix Q with Qᴴ Q = I. For any two distinct indices a,b and any complex scalars z_k of modulus one summing to zero, the absolute value of the sum over k of (z_b conjugate(z_k) + conjugate(z_a) z_k) times the sum over i of (A i)_{kk} (A i)_{ab} is at most n squared times the sum of squared moduli of all off-diagonal entries of all the matrices.
-/

namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

def off (X : Mat) (a b : Fin n) : ℂ := if a = b then 0 else X a b
def wt (X : Mat) := ∑ a, ∑ b, normSq (off X a b)
def mass (A : Fam) := ∑ j, wt (A j)
def gram (A : Fam) := ∀ i j, (A i * A j).trace = if i = j then 1 else 0
def herm (A : Fam) := ∀ j, (A j).IsHermitian
def reg (p : V) := ∀ i, ‖p i‖ = 1
def zero (z : V) := ∑ i, z i = 0
def large (A : Fam) := ∀ Q : Matrix (Fin n) (Fin 2) ℂ,
   Qᴴ * Q = 1 → 2/(n:ℝ) ≤ qubit_compression_loss A Q

lemma wt_nn (X : Mat) : 0 ≤ wt X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
lemma mass_nn (A : Fam) : 0 ≤ mass A := sum_nonneg fun _ _ => wt_nn _
lemma off_diag (X : Mat) (a : Fin n) : off X a a = 0 := if_pos rfl
lemma conj_diag (h : herm A) (j : Fin (n-1)) (a : Fin n) :
    conj (A j a a) = A j a a := (h j).apply _ _
lemma off_sym (h : herm A) (j : Fin (n-1)) (a b : Fin n) :
    conj (off (A j) a b) = off (A j) b a := by
  by_cases e : a = b
  · subst b; simp [off]
  rw [off,off,if_neg e,if_neg (Ne.symm e)]
  exact (h j).apply _ _

lemma cs {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    normSq (∑ i, x i * y i) ≤ (∑ i, normSq (x i)) * ∑ i, normSq (y i) := by
  simp only [normSq_eq_norm_sq]
  have e := norm_sum_le (s:=univ) (fun i => x i * y i)
  simp only [norm_mul] at e
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖))

lemma cs_one (f : V) : normSq (∑ i, f i) ≤ n * ∑ i, normSq (f i) := by
  simpa using cs (fun _ : Fin n => (1:ℂ)) f
def comb (A : Fam) (v : Fin (n-1) → ℂ) (a b : Fin n) := ∑ i, v i * A i a b

lemma ortho_sum (h : herm A) (g : gram A) (i j : Fin (n-1)) :
    ∑ a, ∑ b, conj (A i a b) * A j a b = if i = j then 1 else 0 := by
  rw [← g i j,sum_comm]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [show conj (A i a b) = A i b a from (h i).apply b a]
lemma energy (h : herm A) (g : gram A) (v : Fin (n-1) → ℂ) :
    ∑ a, ∑ b, normSq (comb A v a b) = ∑ i, normSq (v i) := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,normSq_eq_conj_mul_self]
  have expansion : ∀ a b, conj (comb A v a b) * comb A v a b =
      ∑ i, ∑ j, conj (v i) * v j * (conj (A i a b) * A j a b) := by
    intro a b
    rw [comb,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  simp_rw [expansion]
  rw [sum_congr rfl (fun a _ => sum_comm),sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (fun a _ => sum_comm),sum_comm]
  simp only [← mul_sum,ortho_sum h g]
  simp

def checkdiag (A : Fam) (z : V) (j : Fin (n-1)) := ∑ k, z k * A j k k
lemma diag_bound (h : herm A) (g : gram A) (z : V) (hz : reg z) :
    ∑ i, normSq (checkdiag A z i) ≤ (n:ℝ) := by
  let v := checkdiag A z
  have d : ∑ a, normSq (comb A v a a) ≤ ∑ i, normSq (v i) := by
    rw [← energy h g v]
    exact sum_le_sum fun a _ => single_le_sum (f := fun b => normSq (comb A v a b))
      (fun _ _ => normSq_nonneg _) (mem_univ a)
  have e : ∑ a, z a * conj (comb A v a a) = ((∑ i, normSq (v i):ℝ):ℂ) := by
    simp only [comb,map_sum,map_mul,conj_diag h,mul_sum,ofReal_sum,normSq_eq_conj_mul_self]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rhs; unfold v checkdiag
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  have p := sum_nonneg (s:=univ) fun a _ => normSq_nonneg (z a - comb A v a a)
  rw [show ∑ a, normSq (z a - comb A v a a) = (n:ℝ) + (∑ a, normSq (comb A v a a))
       - 2 * ∑ a, (z a * conj (comb A v a a)).re by
    simp [normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,
      show ∀ a, normSq (z a) = 1 by intro i; rw [normSq_eq_norm_sq,hz i,one_pow]]] at p
  rw [← Complex.re_sum,e,ofReal_re] at p
  change (∑ i, normSq (v i)) ≤ _
  linarith

end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
def Q (p z : V) (s : ℝ) : Matrix (Fin n) (Fin 2) ℂ :=
  Matrix.of fun a j => (s:ℂ) * p a * (if j = 0 then 1 else z a)
lemma unit_c {p : Fin n → ℂ} (hp : reg p) (i : Fin n) : conj (p i) * p i = 1 := by
  rw [← normSq_eq_conj_mul_self,normSq_eq_norm_sq,hp i]; simp
lemma Q_frame (p z : V) (s : ℝ) (hp : reg p) (hz : reg z) (hs : s*s*(n:ℝ)=1) (h0 : zero z) :
    (Q p z s)ᴴ * Q p z s = 1 := by
  have t : (s:ℂ)*s*(n:ℂ) = 1 := by exact_mod_cast hs
  have z0 : ∑ i, conj (z i) = 0 := by rw [← map_sum,h0,map_zero]
  have t1 : ∀ a, conj ((s:ℂ)*p a) * ((s:ℂ)*p a) = (s:ℂ)*s := by
    intro a
    rw [map_mul,conj_ofReal]
    linear_combination (s:ℂ)*s * unit_c hp a
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,Q,Matrix.of_apply,Matrix.one_apply]
  have q : ∀ a, conj ((s:ℂ)*p a*z a) * ((s:ℂ)*p a*z a) = (s:ℂ)*s := by
    intro a
    rw [map_mul]
    calc
      _ = (conj ((s:ℂ)*p a) * ((s:ℂ)*p a)) * (conj (z a)*z a) := by ring
      _ = _ := by rw [t1,unit_c hz,mul_one]
  have q1 : ∀ a, conj ((s:ℂ)*p a) * ((s:ℂ)*p a*z a) = (s:ℂ)*s*z a := by
    intro a; rw [← mul_assoc,t1]
  have q2 : ∀ a, conj ((s:ℂ)*p a*z a) * ((s:ℂ)*p a) = (s:ℂ)*s*conj (z a) := by
    intro a; rw [map_mul]; linear_combination conj (z a)*t1 a
  have split2 : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
  rcases split2 i with rfl|rfl <;> rcases split2 j with rfl|rfl <;>
    simp only [if_true,if_neg (show (1:Fin 2) ≠ 0 by decide),if_neg (show (0:Fin 2) ≠ 1 by decide),
      q1,q2,mul_one,t1,q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,z0,mul_zero]
  · linear_combination t
  · rw [h0, mul_zero]
  · linear_combination t

def P (p : V) (a b : Fin n) := conj (p a) * p b
def J (X : Mat) (p z : V) := ∑ a, ∑ b, P p a b * z b * off X a b
def H (X : Mat) (p z : V) :=
  ∑ a, ∑ b, P p a b * (1 - conj (z a) * z b) * off X a b

lemma J_bound (X : Mat) (p z : V) (hp : reg p) (hz : reg z) :
    normSq (J X p z) ≤ (n:ℝ)^2 * wt X := by
  apply (cs_one _).trans
  rw [pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold wt
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  apply (cs_one _).trans
  unfold reg at hp hz
  simp [P,normSq_mul,normSq_eq_norm_sq,hp,hz]

lemma H_bound (X : Mat) (p z : V) (hp : reg p) (hz : reg z) :
    normSq (H X p z) ≤ (n:ℝ)^2 * (4 * wt X) := by
  apply (cs_one _).trans
  rw [pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold wt
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  apply (cs_one _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  rw [normSq_mul]
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  unfold reg at hp hz
  have q := norm_sub_le (1:ℂ) (conj (z a)*z b)
  simp [norm_mul,hz] at q
  rw [normSq_mul]
  have p1 : normSq (P p a b) = 1 := by simp [P,normSq_eq_norm_sq,norm_mul,hp]
  rw [p1,one_mul,normSq_eq_norm_sq]
  nlinarith [norm_nonneg (1-conj (z a)*z b)]

lemma Q_block (p z : V) (s : ℝ) (hp : reg p) (hz : reg z) (X : Mat) :
    let Y := (Q p z s)ᴴ * X * Q p z s
    Y 0 1 = ((s:ℂ)*s) * ((∑ k, z k * X k k) + J X p z) ∧
    Y 0 0 - Y 1 1 = ((s:ℂ)*s) * H X p z := by
  dsimp only
  rw [Matrix.mul_assoc]
  have d : (∑ k, z k * X k k) =
      ∑ a, ∑ b, (if a = b then z a * X a a else 0) := by simp
  rw [d]
  constructor
  · simp only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,Q,Matrix.of_apply,
      J,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · subst b
      simp [off,P]
      linear_combination ((s:ℂ)*s*z a*X a a)*unit_c hp a
    · simp [e,off,P]; ring
  · simp only [Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply,Q,Matrix.of_apply,
      H,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases e : a = b
    · subst b
      simp [off,P]
      linear_combination -((s:ℂ)*s*conj (p a)*p a*X a a)*unit_c hz a
    · simp [e,off,P]; ring
end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}
def Qval (X : Mat) (p z : V) (s : ℝ) :=
  let Y := (Q p z s)ᴴ * X * Q p z s
  normSq (Y 0 0 - Y 1 1)/2 + normSq (Y 0 1) + normSq (Y 1 0)

lemma Qest (p z : V) (s : ℝ) (hp : reg p) (hz : reg z) (hs : s*s*(n:ℝ)=1)
    (X : Mat) (hX : X.IsHermitian) :
    (n:ℝ)^2 * Qval X p z s ≤ 2 * normSq (∑ k, z k * X k k) +
      4 * (J X p z * conj (∑ k, z k * X k k)).re + 4 * (n:ℝ)^2 * wt X := by
  have hY : ((Q p z s)ᴴ * X * Q p z s).IsHermitian := by
    simp [Matrix.IsHermitian,Matrix.conjTranspose_mul,hX.eq,Matrix.mul_assoc]
  have hy : ((Q p z s)ᴴ * X * Q p z s) 1 0 = conj (((Q p z s)ᴴ * X * Q p z s) 0 1) :=
    (hY.apply 1 0).symm
  obtain ⟨h01,h00⟩ := Q_block p z s hp hz X
  have f : (n:ℝ)^2 * ((s*s)*(s*s)) = 1 := by
    linear_combination (s*s*n+1)*hs
  unfold Qval
  dsimp only
  rw [hy,normSq_conj,h00,h01,add_comm (∑ k, z k * X k k) (J X p z)]
  simp only [normSq_mul,normSq_ofReal,normSq_add]
  have j := J_bound X p z hp hz
  have d := H_bound X p z hp hz
  generalize (∑ k, z k * X k k) = L
  linear_combination 2*j + d/2 +
    (normSq (H X p z)/2 + 2*(normSq (J X p z) + normSq L + 2*(J X p z * conj L).re))*f

def val (A : Fam) (z p : V) := ∑ j, J (A j) p z * conj (checkdiag A z j)
lemma lower_val (hn : 3 ≤ n) (h : herm A) (g : gram A) (hl : large A)
    (z p : V) (hz : reg z) (h0 : zero z) (hp : reg p) :
    -((n:ℝ)^2 * mass A) ≤ (val A z p).re := by
  let s := (Real.sqrt n)⁻¹
  have pn : 0 < (n:ℝ) := by positivity
  have hs : s*s*(n:ℝ)=1 := by
    unfold s; rw [← mul_inv,Real.mul_self_sqrt pn.le,inv_mul_cancel₀ pn.ne']
  have f : qubit_compression_loss A (Q p z s) = ∑ j, Qval (A j) p z s := by
    simp only [qubit_compression_loss,in1920_tl_normsq,Qval]
  have q := mul_le_mul_of_nonneg_left (hl _ (Q_frame p z s hp hz hs h0)) (sq_nonneg (n:ℝ))
  rw [show (n:ℝ)^2*(2/(n:ℝ)) = 2*n by field_simp,f,mul_sum] at q
  have r := q.trans (sum_le_sum (fun j _ => Qest p z s hp hz hs (A j) (h j)))
  simp only [sum_add_distrib,← mul_sum,← Complex.re_sum] at r
  have d := diag_bound h g z hz
  unfold val checkdiag mass
  unfold checkdiag at d
  linarith

lemma val_add (A : Fam) (z p v : V) (hv : ∀ j, J (A j) v z = 0) :
    val A z (p+v) + val A z (p-v) = 2 * val A z p := by
  have q : ∀ j, J (A j) (p+v) z + J (A j) (p-v) z = 2*J (A j) p z := by
    intro j
    rw [← add_zero (2*J (A j) p z),← mul_zero (2:ℂ),← hv j]
    simp only [J,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [P,Pi.add_apply,Pi.sub_apply,map_add,map_sub]; ring
  unfold val
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,q,mul_assoc]

lemma J_single (X : Mat) (z : V) (a : Fin n) (w : ℂ) :
    J X (Pi.single a w) z = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro k _
  by_cases ia : i = a
  · subst i
    by_cases ka : k = a
    · subst k; simp [off]
    · simp [P,Pi.single_eq_of_ne ka]
  · simp [P,Pi.single_eq_of_ne ia]

lemma erase_val (hn : 3 ≤ n) (h : herm A) (g : gram A) (hl : large A)
    (z : V) (hz : reg z) (h0 : zero z) (S : Finset (Fin n)) :
    ∀ p : Fin n → ℂ, (∀ i, ‖p i‖ = if i ∈ S then 0 else 1) →
      -((n:ℝ)^2 * mass A) ≤ (val A z p).re := by
  induction S using Finset.induction_on with
  | empty =>
    intro p hp
    exact lower_val hn h g hl z p hz h0 (by intro i; simpa using hp i)
  | @insert a S ha ih =>
    intro p hp
    let v : Fin n → ℂ := Pi.single a 1
    have zeroa : p a = 0 := norm_eq_zero.mp (by simpa using hp a)
    have pos : ∀ i, ‖(p+v) i‖ = if i ∈ S then 0 else 1 := by
      intro i
      by_cases e : i = a
      · subst i; simp [v,zeroa,ha]
      · simpa [v,Pi.single_eq_of_ne e,e] using hp i
    have neg : ∀ i, ‖(p-v) i‖ = if i ∈ S then 0 else 1 := by
      intro i
      by_cases e : i = a
      · subst i; simp [v,zeroa,ha]
      · simpa [v,Pi.single_eq_of_ne e,e] using hp i
    have q := congrArg Complex.re (val_add A z p v (fun j => J_single (A j) z a 1))
    simp only [add_re,mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at q
    linarith [ih _ pos,ih _ neg]

end
end QFlat
namespace QFlat
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin (n-1) → Matrix (Fin n) (Fin n) ℂ
variable {A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ}

def edge (A : Fam) (a b : Fin n) (k : Fin n) := ∑ i, A i k k * A i a b
def weight (a b : Fin n) (z : V) (k : Fin n) := z b * conj (z k) + conj (z a) * z k
def test (a b : Fin n) (r z : V) := ∑ k, weight a b z k * r k
def two (a b : Fin n) (w : ℂ) : V := fun i => if i=a then 1 else if i=b then w else 0
lemma val_two {a b : Fin n} (ab : a ≠ b) (h : herm A) (z : V) (w : ℂ) :
    (val A z (two a b w)).re = (w * test a b (edge A a b) z).re := by
  have j2 : ∀ i, J (A i) (two a b w) z =
      w*z b*A i a b + conj w*z a*A i b a := by
    intro i
    let f := fun u v => P (two a b w) u v * z v * off (A i) u v
    have rest : ∀ u, ∑ v, f u v = f u a + f u b := by
      intro u
      rw [← sum_subset (subset_univ ({a,b}:Finset (Fin n)))]
      · simp [ab]
      · intro k _ hk
        simp only [mem_insert,mem_singleton,not_or] at hk
        simp [f,P,two,hk.1,hk.2]
    change ∑ u, ∑ v, f u v = _
    rw [← sum_subset (subset_univ ({a,b}:Finset (Fin n)))]
    · simp only [sum_insert (show a ∉ ({b} : Finset (Fin n)) by simp [ab]),sum_singleton,rest]
      simp [ab,f,P,two,off,Ne.symm ab]
    · intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      rw [rest]; simp [f,P,two,hk.1,hk.2]
  have e : w * test a b (edge A a b) z =
      ∑ i, (w*z b*A i a b*conj (checkdiag A z i) +
        conj (conj w*z a*A i b a*conj (checkdiag A z i))) := by
    simp only [test,edge,weight,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [checkdiag,map_sum,map_mul,starRingEnd_self_apply,conj_diag h,
      show conj (A i b a) = A i a b from (h i).apply _ _,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  simp only [e,val,j2,add_mul,Complex.re_sum,add_re,conj_re]

lemma norm_test {a b : Fin n} (ab : a ≠ b) (hn : 3 ≤ n) (h : herm A) (g : gram A)
    (hl : large A) (z : V) (hz : reg z) (h0 : zero z) :
    ‖test a b (edge A a b) z‖ ≤ (n:ℝ)^2 * mass A := by
  let R := test a b (edge A a b) z
  by_cases hr : R = 0
  · change ‖R‖ ≤ _
    rw [hr,norm_zero]
    exact mul_nonneg (sq_nonneg _) (mass_nn _)
  have t : (‖R‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hr
  let w := -conj R / (‖R‖:ℂ)
  have hw : ‖w‖ = 1 := by
    simp [w,norm_div,div_self (norm_ne_zero_iff.mpr hr)]
  have s : w * R = -(‖R‖:ℂ) := by
    unfold w
    rw [div_mul_eq_mul_div,neg_mul,← normSq_eq_conj_mul_self,normSq_eq_norm_sq]
    push_cast
    field_simp
  have v := erase_val hn h g hl z hz h0 (univ \ {a,b}) (two a b w) (by
    intro i
    by_cases ia : i = a
    · subst i; simp [two]
    by_cases ib : i = b
    · subst i; simp [two,hw,ia]
    simp [two,ia,ib])
  rw [val_two ab h] at v
  change -_ ≤ (w*R).re at v
  rw [s,neg_re,ofReal_re] at v
  exact neg_le_neg_iff.mp v

end
end QFlat

theorem qubit_compression_loss_flat_phase_bound (n : ℕ) (hn : 3 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hl : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 →
      2/(n:ℝ) ≤ qubit_compression_loss A Q)
    (a b : Fin n) (ab : a ≠ b) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h0 : ∑ i, z i = 0) :
    ‖∑ k, (z b * star (z k) + star (z a) * z k) * (∑ i, A i k k * A i a b)‖ ≤
     (n:ℝ)^2 * (∑ i, ∑ k, ∑ l, Complex.normSq (if k = l then 0 else A i k l)) := by
  exact QFlat.norm_test ab hn hH hg hl z hz h0
