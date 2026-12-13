import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitCompressionLossHollowExtremumRowOrthogonality
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# qubit_compression_loss_rigidity_of_common_zero_diagonal_basis

Topic: quantum   Node: 648f47faaf8f

Provenance: original. Related work: OP-3544, based on the rank-two scalar-compression loss of arXiv:2612.14414, Equation (3). In the critical dimension the earlier coordinate average handles the upper bound for simultaneously zero-diagonal families. This proves rigidity in every dimension for those families by a pair of variations.

Let n ≥ 2 and let A be a family indexed by Fin (n − 1) of Hermitian n by n complex matrices with total squared Frobenius norm n − 1. Suppose U is an n by n complex matrix with UᴴU = I and every diagonal entry of Uᴴ(A i)U vanishes for every i. If every n by 2 complex frame Q with QᴴQ = I has qubit_compression_loss A Q at least 2/n, then A i and A j commute for every i and j.
-/

namespace QPairs
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin n → Matrix (Fin n) (Fin n) ℂ

def E (x y : V) : ℂ := star x ⬝ᵥ y
def sq (x : V) : ℝ := (E x x).re
def e (a : Fin n) : V := Pi.single a 1
def M (T : Fam) (x : V) : Mat := Matrix.of fun k i => (T i *ᵥ x) k
def G (T : Fam) (x y : V) : V := (M T x)ᴴ *ᵥ y

lemma E_sym (x y : V) : conj (E x y) = E y x := by
  simp [E,dotProduct,mul_comm]
lemma E_adj (A : Mat) (x y : V) : E (A *ᵥ x) y = E x (Aᴴ *ᵥ y) := by
  simp only [E,Matrix.star_mulVec,Matrix.dotProduct_mulVec]
lemma E_adj' (A : Mat) (x y : V) : E (Aᴴ *ᵥ x) y = E x (A *ᵥ y) := by
  rw [E_adj,conjTranspose_conjTranspose]
lemma E_add (x y z : V) : E x (y+z) = E x y + E x z := dotProduct_add _ _ _
lemma add_E (x y z : V) : E (x+y) z = E x z + E y z := by
  simp only [E,star_add,add_dotProduct]
lemma E_sub (x y z : V) : E x (y-z) = E x y - E x z := dotProduct_sub _ _ _
lemma sub_E (x y z : V) : E (x-y) z = E x z - E y z := by
  simp only [E,star_sub,sub_dotProduct]
lemma E_smul (x y : V) (z : ℂ) : E x (z • y) = z * E x y := by
  simp only [E,dotProduct_smul, smul_eq_mul]
lemma smul_E (x y : V) (z : ℂ) : E (z • x) y = conj z * E x y := by
  simp only [E,star_smul,smul_dotProduct, starRingEnd_apply, smul_eq_mul]
@[simp] lemma E_e (x : V) (a : Fin n) : E x (e a) = conj (x a) := by
  simp [E,e]
@[simp] lemma e_E (x : V) (a : Fin n) : E (e a) x = x a := by
  rw [← E_sym,E_e,starRingEnd_self_apply]
@[simp] lemma e_self (a : Fin n) : e a a = 1 := by simp [e]
lemma e_ne {a b : Fin n} (h : a ≠ b) : e b a = 0 := by simp [e,Pi.single_apply,h]
@[simp] lemma sq_e (a : Fin n) : sq (e a) = 1 := by simp [sq]
lemma sq_sum (x : V) : sq x = ∑ i, normSq (x i) := by
  simp [sq,E,dotProduct,Complex.normSq_apply]
lemma sq_self (x : V) : (sq x : ℂ) = E x x := by
  rw [sq_sum,Complex.ofReal_sum]
  simp [E,dotProduct,Complex.normSq_eq_conj_mul_self]
lemma sq_nonneg' (x : V) : 0 ≤ sq x := by
  rw [sq_sum]; exact sum_nonneg fun i _ => normSq_nonneg _
lemma sq_zero {x : V} (h : sq x = 0) : x = 0 := by
  rw [sq_sum] at h
  funext i
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => normSq_nonneg (x k))).mp h i (mem_univ _))
lemma sq_smul (x : V) (z : ℂ) : sq (z • x) = normSq z * sq x := by
  simp [sq_sum,Complex.normSq_mul,mul_sum]
lemma sq_sub (x y : V) : sq (x-y) = sq x + sq y - 2*(E x y).re := by
  rw [sq,sub_E,E_sub,E_sub,← E_sym x y]
  simp [sq]
  ring
lemma G_apply (T : Fam) (x y : V) (i : Fin n) : G T x y i = E (T i *ᵥ x) y := by
  simp [G,M,E,Matrix.mulVec,dotProduct]
structure System (T : Fam) : Prop where
  herm : ∀ i, (T i).IsHermitian
  diag : ∀ a b i, T i a a = T i b b
  unit : ∀ a, M T (e a) * (M T (e a))ᴴ = 1

variable {T : Fin n → Matrix (Fin n) (Fin n) ℂ}
lemma g_val (h : System T) (x y : V) (i : Fin n) : G T x y i = E x (T i *ᵥ y) := by
  rw [G_apply,E_adj,(h.herm i).eq]
lemma g_sym (h : System T) (x y : V) : G T x y = star (G T y x) := by
  funext i
  rw [Pi.star_apply,← starRingEnd_apply, g_val h y x,E_sym,G_apply]
lemma g_diag (h : System T) (a b : Fin n) : G T (e a) (e a) = G T (e b) (e b) := by
  funext i
  rw [g_val h,g_val h,e_E,e_E]
  simpa [e,Matrix.mulVec_single_one,Matrix.col] using h.diag a b i
lemma G_iso (h : System T) (a : Fin n) (x y : V) :
    E (G T (e a) x) (G T (e a) y) = E x y := by
  rw [G,G,E_adj',Matrix.mulVec_mulVec,h.unit,Matrix.one_mulVec]
lemma G_sq (h : System T) (a : Fin n) (x : V) : sq (G T (e a) x) = sq x := by
  rw [sq,G_iso h]; rfl
lemma M_rev (h : System T) (a : Fin n) : (M T (e a))ᴴ * M T (e a) = 1 :=
  mul_eq_one_comm.mp (h.unit a)
lemma M_sq (h : System T) (a : Fin n) (x : V) : sq (M T (e a) *ᵥ x) = sq x := by
  rw [sq,E_adj,Matrix.mulVec_mulVec,M_rev h,Matrix.one_mulVec]; rfl
lemma M_G (h : System T) (a : Fin n) (x : V) : M T (e a) *ᵥ G T (e a) x = x := by
  rw [G,Matrix.mulVec_mulVec,h.unit,Matrix.one_mulVec]
lemma G_M (h : System T) (a : Fin n) (x : V) : G T (e a) (M T (e a) *ᵥ x) = x := by
  rw [G,Matrix.mulVec_mulVec,M_rev h,Matrix.one_mulVec]
lemma M_e (T : Fam) (x : V) (j : Fin n) : M T x *ᵥ e j = T j *ᵥ x := by
  rw [e,Matrix.mulVec_single_one]; rfl
lemma g_plus (T : Fam) (x y z : V) : G T x (y+z) = G T x y + G T x z := by
  simp only [G,mulVec_add]
lemma g_left (T : Fam) (x y z : V) : G T (x+y) z = G T x z + G T y z := by
  funext i; simp only [Pi.add_apply,G_apply,mulVec_add,add_E]
lemma g_smul (T : Fam) (x y : V) (z : ℂ) : G T x (z • y) = z • G T x y := by
  simp only [G,mulVec_smul]
lemma g_sleft (T : Fam) (x y : V) (z : ℂ) : G T (z • x) y = conj z • G T x y := by
  funext i; simp only [Pi.smul_apply,G_apply,mulVec_smul,smul_E,smul_eq_mul]
end
end QPairs
namespace QPairs
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin n → Matrix (Fin n) (Fin n) ℂ
variable {T : Fin n → Matrix (Fin n) (Fin n) ℂ}
def lower (T : Fam) : Prop :=
  ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 → 2 ≤ qubit_compression_loss T Q

def pair (x y : V) : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun k i => ![x,y] i k

lemma pair_val (x y : V) (i j : Fin 2) :
    ((pair x y)ᴴ * pair x y) i j = E (![x,y] i) (![x,y] j) := by
  simp [pair,E,Matrix.mul_apply,dotProduct]
lemma pair_frame {x y : V} (hx : sq x = 1) (hy : sq y = 1) (ho : E x y = 0) :
    (pair x y)ᴴ * pair x y = 1 := by
  have hxy : E y x = 0 := by rw [← E_sym,ho,map_zero]
  have hxx : E x x = 1 := by rw [← sq_self,hx,ofReal_one]
  have hyy : E y y = 1 := by rw [← sq_self,hy,ofReal_one]
  ext i j
  rw [pair_val]
  fin_cases i <;> fin_cases j <;> simp [hxx,hyy,ho,hxy]
lemma pair_block (h : System T) (x y : V) (i j : Fin 2) (k : Fin n) :
    ((pair x y)ᴴ * T k * pair x y) i j = G T (![x,y] i) (![x,y] j) k := by
  rw [Matrix.mul_assoc,g_val h]
  simp [pair,E,Matrix.mul_apply,dotProduct,Matrix.mulVec]
lemma sq_star (x : V) : sq (star x) = sq x := by
  simp [sq_sum,← starRingEnd_apply]
lemma pair_eval (h : System T) (x y : V) :
    qubit_compression_loss T (pair x y) =
    sq (G T x x - G T y y)/2 + 2*sq (G T x y) := by
  have q : qubit_compression_loss T (pair x y) =
      sq (G T x x - G T y y)/2 + sq (G T x y) + sq (G T y x) := by
    simp only [qubit_compression_loss,in1920_tl_normsq,pair_block h,Matrix.cons_val_zero,
      Matrix.cons_val_one,Finset.sum_add_distrib,← Finset.sum_div,sq_sum,Pi.sub_apply]
  rw [q,g_sym h y x,sq_star]
  ring

def B (T : Fam) (w x y z : V) := E (G T x w) (G T y z) - E w z * E y x
lemma B_val (T : Fam) (x y : V) :
    (B T y x x y).re = sq (G T x y) - sq y * sq x := by
  unfold B
  rw [← sq_self y,← sq_self x,sub_re,Complex.re_ofReal_mul,ofReal_re]
  rfl

lemma rescale {x : V} (p : 0 < sq x) :
    ∃ r : ℂ, normSq r * sq x = 1 ∧ sq (r • x) = 1 := by
  let r : ℂ := ((Real.sqrt (sq x))⁻¹ : ℝ)
  have t : normSq r * sq x = 1 := by
    rw [show r = (((Real.sqrt (sq x))⁻¹ : ℝ) : ℂ) from rfl,normSq_ofReal,← mul_inv,
      Real.mul_self_sqrt p.le,inv_mul_cancel₀ p.ne']
  exact ⟨r,t, by rw [sq_smul,t]⟩
lemma normalized (h : System T) (hl : lower T) (x y : V)
    (px : 0 < sq x) (py : 0 < sq y) (ho : E x y = 0) :
    0 ≤ sq ((sq y : ℂ) • G T x x - (sq x : ℂ) • G T y y) +
      4 * (sq x * sq y) * (B T y x x y).re := by
  obtain ⟨r,hr,hx⟩ := rescale px
  obtain ⟨s,hs,hy⟩ := rescale py
  have ho' : E (r • x) (s • y) = 0 := by rw [smul_E,E_smul,ho]; ring
  have l := hl _ (pair_frame hx hy ho')
  rw [pair_eval h] at l
  let d : ℝ := sq x * sq y
  have r1 : (d:ℂ) * (conj r * r) = (sq y:ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,← ofReal_mul]
    congr 1; unfold d; nlinarith [congrArg (fun z => z * sq y) hr]
  have s1 : (d:ℂ) * (conj s * s) = (sq x:ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,← ofReal_mul]
    congr 1; unfold d; nlinarith [congrArg (fun z => z * sq x) hs]
  have e1 : sq ((sq y : ℂ) • G T x x - (sq x : ℂ) • G T y y) =
      (d*d) * sq (G T (r • x) (r • x) - G T (s • y) (s • y)) := by
    rw [← normSq_ofReal,← sq_smul, smul_sub,g_sleft,g_sleft,g_smul,g_smul,
        smul_smul,smul_smul,smul_smul,smul_smul]
    simp only [mul_assoc,r1,s1]
  have e2 : d * sq (G T (r • x) (s • y)) = sq (G T x y) := by
    rw [g_sleft,g_smul,sq_smul,sq_smul,normSq_conj]
    calc
      _ = (normSq r * sq x) * (normSq s * sq y) * sq (G T x y) := by unfold d; ring
      _ = _ := by rw [hr,hs]; ring
  rw [e1,B_val]
  have z := mul_le_mul_of_nonneg_left l (mul_self_nonneg d)
  rw [mul_comm (sq y) (sq x)]
  change 0 ≤ _ + 4 * d * (_ - d)
  nlinarith only [z,congrArg (fun w => d * w) e2]

end
end QPairs
namespace QPairs
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin n → Matrix (Fin n) (Fin n) ℂ
variable {T : Fin n → Matrix (Fin n) (Fin n) ℂ}

lemma B_mid (h : System T) (a : Fin n) (w z : V) :
    B T w (e a) (e a) z = 0 := by
  simp [B,G_iso h]
lemma E_star (x y : V) : E (star x) (star y) = E y x := by
  simp [E,dotProduct,mul_comm]
lemma B_out (h : System T) (b : Fin n) (x y : V) :
    B T (e b) x y (e b) = 0 := by
  rw [B,g_sym h x (e b),g_sym h y (e b),E_star,G_iso h]
  simp
lemma B_conj (T : Fam) (w x y z : V) :
    conj (B T w x y z) = B T z y x w := by
  simp only [B,map_sub,map_mul,E_sym]

def line (a : Fin n) (u : V) (t : ℝ) : V := e a + (t:ℂ) • u
def C (T : Fam) (a b : Fin n) (u v : V) (t : ℝ) :=
  B T v u (line a u t) (line b v t) + B T (e b) u (line a u t) v +
  (B T v (e a) u (line b v t) + B T (e b) (e a) u v)

lemma out_exp (h : System T) (b : Fin n) (x y v : V) (t : ℝ) :
    B T (line b v t) x y (line b v t) =
      (t:ℂ) * (B T v x y (line b v t) + B T (e b) x y v) := by
  have H := B_out h b x y
  unfold B at H ⊢
  simp only [line,g_plus,g_smul,add_E,E_add,smul_E,E_smul,Complex.conj_ofReal]
  linear_combination H
lemma in_exp (h : System T) (a : Fin n) (x u : V) (t : ℝ) :
    B T x (line a u t) (line a u t) x =
      (t:ℂ) * (B T x u (line a u t) x + B T x (e a) u x) := by
  have H := B_mid h a x x
  unfold B at H ⊢
  simp only [line,g_left,g_sleft,add_E,E_add,smul_E,E_smul,Complex.conj_ofReal]
  linear_combination H
lemma B_exp (h : System T) (a b : Fin n) (u v : V) (t : ℝ) :
    (B T (line b v t) (line a u t) (line a u t) (line b v t)).re =
      t^2 * (C T a b u v t).re := by
  rw [in_exp h,out_exp h,out_exp h,← mul_add,← mul_assoc,← ofReal_mul,Complex.re_ofReal_mul,pow_two]
  rfl

def D (T : Fam) (a : Fin n) (u : V) (t : ℝ) : V :=
  G T u (line a u t) + G T (e a) u -
  ((t:ℂ) * (sq u:ℂ)) • G T (e a) (e a)
lemma diag_exp (T : Fam) (a : Fin n) (u : V) (hu : u a = 0) (t : ℝ) :
    G T (line a u t) (line a u t) =
      (sq (line a u t):ℂ) • G T (e a) (e a) + (t:ℂ) • D T a u t := by
  simp only [D,line,g_left,g_sleft,g_plus,g_smul,sq_self,add_E,E_add,smul_E,E_smul,
    Complex.conj_ofReal,E_e,e_E,e_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,mul_zero,add_zero,map_zero,map_one]
  module

def W (T : Fam) (a b : Fin n) (u v : V) (t : ℝ) :=
  (sq (line b v t):ℂ) • D T a u t - (sq (line a u t):ℂ) • D T b v t

lemma W_exp (h : System T) (a b : Fin n) (u v : V) (hu : u a = 0) (hv : v b = 0) (t : ℝ) :
    sq ((sq (line b v t):ℂ) • G T (line a u t) (line a u t) -
        (sq (line a u t):ℂ) • G T (line b v t) (line b v t)) =
      t^2 * sq (W T a b u v t) := by
  rw [diag_exp T a u hu,diag_exp T b v hv,g_diag h a b]
  rw [pow_two,← normSq_ofReal,← sq_smul]
  congr 1
  unfold W
  module

end
end QPairs
namespace QPairs
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin n → Matrix (Fin n) (Fin n) ℂ
variable {T : Fin n → Matrix (Fin n) (Fin n) ℂ}

def second (T : Fam) (a b : Fin n) (u v : V) (t : ℝ) :=
  sq (W T a b u v t) + 4*(sq (line a u t)*sq (line b v t))*(C T a b u v t).re
def corr (a : Fin n) (u v : V) (t : ℝ) : V := v - ((t:ℂ)*E u v) • e a

lemma positive_line (a : Fin n) (u : V) (hu : u a = 0) (t : ℝ) :
    0 < sq (line a u t) := by
  apply lt_of_le_of_ne (sq_nonneg' _)
  intro h
  have z := congrFun (sq_zero h.symm) a
  simp [line, hu] at z
lemma corr_orth {a b : Fin n} (ab : a ≠ b) (u v : V) (hu : u a = 0)
    (ho : E u (e b) + E (e a) v = 0) (t : ℝ) :
    E (line a u t) (line b (corr a u v t) t) = 0 := by
  simp only [line,corr,add_E,E_add,E_smul,smul_E,E_sub,Complex.conj_ofReal]
  have z : E (e a) (e b) = 0 := by rw [e_E,e_ne ab]
  have r : E u (e a) = 0 := by rw [E_e,hu,map_zero]
  have s : E (e a) (e a) = 1 := by simp
  rw [z,r,s]
  linear_combination (t:ℂ)*ho

lemma second_nonneg (h : System T) (hl : lower T) {a b : Fin n} (ab : a ≠ b)
    (u v : V) (hu : u a = 0) (hv : v b = 0) (ho : E u (e b) + E (e a) v = 0)
    (t : ℝ) (ht : t ≠ 0) : 0 ≤ second T a b u (corr a u v t) t := by
  have hb : corr a u v t b = 0 := by simp [corr,hv,e_ne ab.symm]
  have z := normalized h hl _ _ (positive_line a u hu t) (positive_line b _ hb t)
    (corr_orth ab u v hu ho t)
  rw [W_exp h a b _ _ hu hb,B_exp h] at z
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ht)
  unfold second
  linear_combination z

@[local fun_prop] lemma E_cont {x y : ℝ → (Fin n → ℂ)} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => E (x t) (y t)) := by
  simp only [E,dotProduct,Pi.star_apply]
  fun_prop
@[local fun_prop] lemma G_cont (T : Fam) {x y : ℝ → (Fin n → ℂ)} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => G T (x t) (y t)) := by
  apply continuous_pi
  intro i
  simp only [G_apply,E,dotProduct,Pi.star_apply,Matrix.mulVec]
  fun_prop
@[local fun_prop] lemma sq_cont {x : ℝ → (Fin n → ℂ)} (hx : Continuous x) :
    Continuous (fun t => sq (x t)) := by
  exact Complex.continuous_re.comp (E_cont hx hx)
lemma second_cont (T : Fam) (a b : Fin n) (u v : V) :
    Continuous (fun t => second T a b u (corr a u v t) t) := by
  unfold second W C B D line corr
  fun_prop

lemma curvature (h : System T) (hl : lower T) {a b : Fin n} (ab : a ≠ b)
    (u v : V) (hu : u a = 0) (hv : v b = 0) (ho : E u (e b) + E (e a) v = 0) :
    0 ≤ second T a b u v 0 := by
  have z : 0 ≤ second T a b u (corr a u v 0) 0 := by
    apply ge_of_tendsto ((second_cont T a b u v).continuousAt.continuousWithinAt
      (s := {0}ᶜ) (x := (0:ℝ)) : Tendsto _ _ _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact second_nonneg h hl ab u v hu hv ho t ht
  simpa [corr] using z

end
end QPairs
namespace QPairs
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin n → Matrix (Fin n) (Fin n) ℂ
variable {T : Fin n → Matrix (Fin n) (Fin n) ℂ}
lemma E_M (T : Fam) (x y z : V) : E x (M T y *ᵥ z) = E (G T y x) z := by
  rw [G,E_adj']
lemma swap (h : System T) (x y z w : V) :
    E (G T x y) (G T z w) = E (G T w z) (G T y x) := by
  rw [g_sym h x y,g_sym h z w,E_star]
def along (T : Fam) (a b : Fin n) (u : V) := M T (e b) *ᵥ G T (e a) u
def right (T : Fam) (a b : Fin n) (u : V) := M T u *ᵥ G T (e a) (e b)
def left (T : Fam) (a b : Fin n) (u : V) := M T (e a) *ᵥ G T u (e b)
def defect (T : Fam) (a b : Fin n) (u : V) := along T a b u - right T a b u
def vel (T : Fam) (a b : Fin n) (u : V) := defect T a b u - left T a b u

lemma along_b (h : System T) (a b : Fin n) (u : V) : along T a b u b = u a := by
  rw [← e_E (along T a b u) b,along,E_M,g_diag h b a,G_iso h,e_E]
lemma right_b (h : System T) (a b : Fin n) (u : V) : right T a b u b = u a := by
  rw [← e_E (right T a b u) b,right,E_M,swap h,G_iso h,e_E]
lemma left_b (h : System T) (a b : Fin n) (u : V) : left T a b u b = conj (u a) := by
  rw [← e_E (left T a b u) b,left,E_M,swap h,G_iso h,E_e]
lemma zero_b (h : System T) (a b : Fin n) (u : V) (hu : u a = 0) : vel T a b u b = 0 := by
  simp only [vel,defect,Pi.sub_apply,along_b h,right_b h,left_b h,hu,map_zero,sub_zero]
lemma vel_orth (h : System T) (a b : Fin n) (u : V) :
    E u (e b) + E (e a) (vel T a b u) = 0 := by
  rw [vel,defect,E_sub,E_sub,along,right,left,E_M,E_M,E_M,
      swap h u (e a) (e a) (e b),g_diag h a b,swap h (e b) (e b) u (e b),G_iso h]
  ring
lemma norm_left (h : System T) (a b : Fin n) (u : V) : sq (left T a b u) = sq u := by
  rw [left,M_sq h,g_sym h u (e b),sq_star,G_sq h]
lemma defect_same (h : System T) (a : Fin n) (u : V) : defect T a a u = 0 := by
  rw [defect,along,M_G h,sub_eq_zero]
  funext k
  rw [right,← e_E (M T u *ᵥ _) k,E_M,g_diag h a k,swap h,G_iso h,e_E]

lemma linear_M (T : Fam) (u w : V) (z : ℂ) :
    M T (z • u) *ᵥ w = z • (M T u *ᵥ w) := by
  have m : M T (z • u) = z • M T u := by
    ext k i
    simp [M,Matrix.mulVec_smul]
  rw [m,Matrix.smul_mulVec]
lemma vel_i (T : Fam) (a b : Fin n) (u : V) :
    vel T a b (I • u) = I • (defect T a b u + left T a b u) := by
  simp only [vel,defect,along,left,right,g_sleft,g_smul,linear_M,Matrix.mulVec_smul,
    Complex.conj_I,Matrix.mulVec_neg,neg_smul,smul_add,smul_sub,sub_neg_eq_add]

lemma C_zero (_h : System T) (a b : Fin n) (u v : V) (hu : u a = 0) :
    (C T a b u v 0).re = 2 * (E v (right T a b u + left T a b u)).re := by
  simp only [C,line,Complex.ofReal_zero,zero_smul,add_zero]
  rw [← B_conj T v (e a) u (e b),← B_conj T v u (e a) (e b)]
  simp only [add_re,conj_re]
  have r : B T v u (e a) (e b) = E v (right T a b u) := by
    simp only [B,e_E,hu,mul_zero,sub_zero,right,E_M]
  have l : B T v (e a) u (e b) = E v (left T a b u) := by
    simp only [B,E_e,hu,map_zero,mul_zero,sub_zero,left,E_M]
  rw [r,l,E_add,add_re]
  ring

lemma bound_star (x : V) : sq (star x + x) ≤ 4 * sq x := by
  simp only [sq_sum,Pi.add_apply,Pi.star_apply,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  change normSq (conj (x i) + x i) ≤ 4 * normSq (x i)
  simp only [Complex.normSq_apply,add_re,add_im,conj_re,conj_im]
  nlinarith [sq_nonneg (x i).im]

lemma W_zero (h : System T) (a b : Fin n) (u v : V) :
    sq (W T a b u v 0) ≤ 4 * sq (along T a b u - v) := by
  have iso : sq (G T (e a) u - G T (e b) v) = sq (along T a b u - v) := by
    rw [← M_sq h b (G T (e a) u - G T (e b) v),Matrix.mulVec_sub,M_G h,along]
  rw [← iso]
  have z : W T a b u v 0 = star (G T (e a) u - G T (e b) v) + (G T (e a) u - G T (e b) v) := by
    simp only [W,D,line,ofReal_zero,zero_smul,add_zero,zero_mul,sub_zero,sq_e,ofReal_one,
      one_smul,g_sym h u (e a),g_sym h v (e b),star_sub]
    abel
  rw [z]
  exact bound_star _

lemma contraction (h : System T) (hl : lower T) {a b : Fin n} (ab : a ≠ b) (u : V)
    (hu : u a = 0) : sq (vel T a b u) ≤ sq u := by
  let v := vel T a b u
  have q := curvature h hl ab u v hu (zero_b h a b u hu) (vel_orth h a b u)
  rw [second,C_zero h a b u v hu] at q
  simp only [line,ofReal_zero,zero_smul,add_zero,sq_e] at q
  have w := W_zero h a b u v
  have hv : right T a b u + left T a b u = along T a b u - v := by
    unfold v vel defect; abel
  rw [hv,E_sub,← sq_self v] at q
  rw [sq_sub,← E_sym v (along T a b u),conj_re,along,M_sq h,G_sq h] at w
  rw [sub_re,ofReal_re] at q
  change sq v ≤ sq u
  unfold along at q
  linarith

lemma defect_zero (h : System T) (hl : lower T) (a b : Fin n) (u : V) (hu : u a = 0) :
    defect T a b u = 0 := by
  by_cases ab : a = b
  · subst b; exact defect_same h a u
  have q := contraction h hl ab u hu
  have r := contraction h hl ab (I • u) (by simp [hu])
  rw [vel_i,sq_smul,sq_smul,normSq_I,one_mul,one_mul] at r
  have p : ∀ x y : V, sq (x-y) + sq (x+y) = 2*sq x + 2*sq y := by
    intros
    simp only [sq,sub_E,add_E,E_sub,E_add,add_re,sub_re]
    ring
  have z := p (defect T a b u) (left T a b u)
  rw [norm_left h] at z
  unfold vel at q
  apply sq_zero
  linarith [sq_nonneg' (defect T a b u)]

lemma commute (h : System T) (hl : lower T) (i j : Fin n) (hj : ∀ a, T j a a = 0) :
    T i * T j = T j * T i := by
  apply Matrix.ext_of_mulVec_single
  intro a
  let u := T j *ᵥ e a
  have hu : u a = 0 := by simpa [u,e,Matrix.mulVec_single_one,Matrix.col] using hj a
  have gu : G T (e a) u = e j := by unfold u; rw [← M_e, G_M h]
  have m : T j = M T u * (M T (e a))ᴴ := by
    apply Matrix.ext_of_mulVec_single
    intro b
    have z := defect_zero h hl a b u hu
    rw [defect,sub_eq_zero,along,gu,M_e,right,G,mulVec_mulVec] at z
    exact z
  change (T i * T j) *ᵥ e a = (T j * T i) *ᵥ e a
  rw [← mulVec_mulVec,← mulVec_mulVec]
  change T i *ᵥ u = T j *ᵥ (T i *ᵥ e a)
  rw [m,← mulVec_mulVec,← M_e T (e a) i,← G,G_M h,M_e]

end
end QPairs
namespace QPairs
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {m : ℕ}
local notation "AType" => Fin m → Matrix (Fin (m+1)) (Fin (m+1)) ℂ
local notation "TType" => Fin (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℂ

def aug (A : AType) (r : ℝ) : TType := fun i =>
  Fin.cases (motive := fun _ => Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    1 (fun j => (r:ℂ) • A j) i
@[simp] lemma aug_zero (A : AType) (r : ℝ) : aug A r 0 = 1 := rfl
@[simp] lemma aug_succ (A : AType) (r : ℝ) (j : Fin m) :
    aug A r j.succ = (r:ℂ) • A j := by simp [aug]
lemma lower_aug (A : AType) (r : ℝ) (hr : r*r = (m:ℝ)+1)
    (hg : ∀ Q : Matrix (Fin (m+1)) (Fin 2) ℂ, Qᴴ * Q = 1 →
      2/((m:ℝ)+1) ≤ qubit_compression_loss A Q) : lower (aug A r) := by
  intro Q hQ
  have e : qubit_compression_loss (aug A r) Q = (r*r)*qubit_compression_loss A Q := by
    unfold qubit_compression_loss
    rw [Fin.sum_univ_succ,Finset.mul_sum]
    simp only [in1920_tl_normsq,aug_zero,Matrix.mul_one,hQ,Matrix.one_apply,
      Fin.zero_ne_one,one_ne_zero,if_true,if_false,sub_self,normSq_zero,zero_div,
      zero_add]
    apply sum_congr rfl
    intro j _
    rw [aug_succ,Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sub,normSq_mul,normSq_ofReal]
    ring
  rw [e,hr,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp (hg Q hQ)

lemma sys_aug (A : AType) (r : ℝ) (hr : r*r = (m:ℝ)+1)
    (hH : ∀ i, (A i).IsHermitian) (hd : ∀ i a, A i a a = 0)
    (row : ∀ b a c, a ≠ b → b ≠ c →
      ∑ i, A i b a * A i c b = if a = c then ((1/((m:ℝ)+1):ℝ):ℂ) else 0) :
    System (aug A r) := by
  have herm : ∀ i, (aug A r i).IsHermitian := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Matrix.IsHermitian]
    · simp [Matrix.IsHermitian,(hH j).eq]
  refine ⟨herm,?_,?_⟩
  · intro a b i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [hd]
  intro b
  ext c a
  have ent : ∀ k i, M (aug A r) (e b) k i = aug A r i k b := by
    intros
    simp [M,e,Matrix.mulVec_single_one,Matrix.col]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,ent]
  simp_rw [fun i => (herm i).apply b a]
  rw [Fin.sum_univ_succ]
  simp only [aug_zero,aug_succ,Matrix.smul_apply,smul_eq_mul]
  have p : ∀ i, (r:ℂ)*A i c b * ((r:ℂ)*A i b a) =
      ((r:ℂ)*r) * (A i b a * A i c b) := by intro i; ring
  simp_rw [p]
  rw [← Finset.mul_sum]
  by_cases ab : a = b
  · subst a; simp [hd]
  by_cases bc : b = c
  · subst c; simp [hd]
  rw [row b a c ab bc,← ofReal_mul,hr]
  by_cases ac : a = c
  · subst c
    simp [Matrix.one_apply,ab,Ne.symm ab]
    field_simp
  · simp [Matrix.one_apply,ac,Ne.symm ac,ab,Ne.symm ab]

lemma hollow {n : ℕ} (hn : 2 ≤ n) (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (A i).IsHermitian) (hd : ∀ i a, A i a a = 0)
    (ht : ∑ i, (A i * A i).trace.re = (n:ℝ)-1)
    (hg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 → 2/(n:ℝ) ≤ qubit_compression_loss A Q) :
    ∀ i j, A i * A j = A j * A i := by
  have pn : (0:ℝ) < n := by positivity
  have t : ∑ i, (A i * A i).trace.re = (n:ℝ)*((n:ℝ)-1)*(1/(n:ℝ)) := by
    rw [ht]; field_simp
  have lo : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 →
      2 * (1/(n:ℝ)) ≤ qubit_compression_loss A Q := by
    intro Q hQ
    simpa only [← mul_div_assoc,mul_one] using hg Q hQ
  have row := qubit_compression_loss_hollow_extremum_row_orthogonality A _ hH hd t lo
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.cast_succ] at hg row
    let r := Real.sqrt ((m:ℝ)+1)
    have hr : r*r = (m:ℝ)+1 := Real.mul_self_sqrt (by positivity)
    have h := sys_aug (m := m) A r hr hH hd row
    have l := lower_aug (m := m) A r hr hg
    intro i j
    have z := commute h l i.succ j.succ (by simp [hd])
    simp only [aug_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← ofReal_mul,hr] at z
    have hp : Complex.ofReal ((m:ℝ)+1) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact smul_right_injective _ hp z
end
end QPairs

theorem qubit_compression_loss_rigidity_of_common_zero_diagonal_basis
    (n : ℕ) (hn : 2 ≤ n) (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (A i).IsHermitian) (ht : ∑ i, (A i * A i).trace.re = (n:ℝ) - 1)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hd : ∀ i a, (U.conjTranspose * A i * U) a a = 0)
    (hg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 →
      2 / (n:ℝ) ≤ qubit_compression_loss A Q) :
    ∀ i j, A i * A j = A j * A i := by
  have hu : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  let F := fun i => U.conjTranspose * A i * U
  have mul : ∀ i j, F i * F j = U.conjTranspose * (A i * A j) * U := by
    intro i j
    calc
      _ = U.conjTranspose * A i * (U * U.conjTranspose) * A j * U := by
        simp only [F,Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have fh : ∀ i, (F i).IsHermitian := by
    intro i
    simp [F,Matrix.IsHermitian,Matrix.conjTranspose_mul,(hH i).eq,Matrix.mul_assoc]
  have ft : ∑ i, (F i * F i).trace.re = (n:ℝ)-1 := by
    rw [← ht]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
  have fg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 →
      2 / (n:ℝ) ≤ qubit_compression_loss F Q := by
    intro Q hQ
    unfold F
    rw [qubit_compression_loss_unitary_conj]
    apply hg
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU, Matrix.one_mul,hQ]
  intro i j
  have z := QPairs.hollow hn F fh hd ft fg i j
  rw [mul,mul] at z
  have undo : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      U * (U.conjTranspose * X * U) * U.conjTranspose = X := by
    intro X
    rw [← Matrix.mul_assoc U,← Matrix.mul_assoc U,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  exact (undo _).symm.trans ((congrArg (fun X => U * X * U.conjTranspose) z).trans (undo _))
