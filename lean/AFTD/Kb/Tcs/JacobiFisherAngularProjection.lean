import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularMultiplier
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# jacobi_fisher_angular_projection

Topic: combinatorics   Node: 5e624f763ba3

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Use the first difference of successive angular moments. Transfer one summation index by the binomial recurrence, then exchange the two finite sums to expose the kernel.

For L>0, real q and naturals k,d, put μ=L+k/2. The projection of degree d+1 of the moment sequence Z(L,q,k), multiplied by 2(L+k+1/2)μ, equals the sum over h from 0 to k of binom(k,h)V(L,q,k,h,k−h)K(L,k,d,h).
-/

open Finset
namespace JFAng
noncomputable section
set_option maxHeartbeats 1400000

def D (μ : ℝ) (z : ℕ → ℝ) (l : ℕ) :=
  B l (fun j _ => (-1:ℝ)^j*r (l+2*μ-1) j/r μ j*z j)
def I (μ : ℝ) (z : ℕ → ℝ) (j : ℕ) := (μ+j)*z j-(2*μ+j)*z (j+1)

lemma dstep {μ : ℝ} (hm : 0<μ) (z : ℕ → ℝ) (d : ℕ) :
    μ*D μ z (d+1) =
      B d (fun j _ => (-1:ℝ)^j*r (d+2*μ+1) j/r (μ+1) j*I μ z j) := by
  let A := (d:ℝ)+2*μ
  have hp : 0<A := by unfold A; positivity
  let f := fun j (_:ℕ) => (-1:ℝ)^j*r (A+1) j/r (μ+1) j*z (j+1)
  let g := fun (j:ℕ) (_:ℕ) => -((-1:ℝ)^j*r A j/r μ j*z j)*(μ/A)
  have e := flow d f g (by
    intro i j _
    unfold g f
    rw [pow_succ,rf A,rf μ]
    have := rp (show 0<μ+1 by positivity) i
    field_simp)

  unfold D
  rw [Nat.cast_add,Nat.cast_one,show (d:ℝ)+1+2*μ-1=A by unfold A; ring,
    bs,← ba,bm]
  refine add_right_cancel (b := B d (fun j l => (l:ℝ)*f j l)) ?_
  conv_rhs => rw [e]
  rw [← ba,← ba]
  apply bc
  intro j l jl
  unfold I f g
  rw [show (l:ℝ) = d-(j:ℝ) by rw [←jl,Nat.cast_add];ring,
    show (d:ℝ)+2*μ+1=A+1 from rfl, pow_succ,rf μ,rf A]
  have z1 : r (A+1) j=r A j*(A+j)/A := by rw [← rl,rf]; field_simp
  have z2 : r (μ+1) j=r μ j*(μ+j)/μ := by rw [← rl,rf]; field_simp
  rw [z1,z2]
  have := rp hm j
  field_simp
  unfold A
  ring

def Z (L q : ℝ) (k : ℕ) (j : ℕ) :=
  r (L+k/2+1/2) j/(r (2*(L+k/2)) j*r (L+k+1/2) j)*r L j*P L q k (L+j)

def V (L q : ℝ) (k h l : ℕ) :=
  r (3/2) h*r L l*(((h:ℝ)-k/2)*w L q k h+(k-(h:ℝ))*w L q k (h+1))

lemma v1 (h : ℕ) : r (3/2) h=(2*h+1:ℝ)*r (1/2) h := by
  have e := (rf (1/2) h).symm.trans (rl (1/2) h)
  rw [show (1:ℝ)/2+1=3/2 by norm_num] at e
  linarith

lemma vmom (L q : ℝ) (k j : ℕ) :
    B k (fun h l => V L q k h l*r (L+k-h) j) =
    r L j*(2*(L+k/2+1/2+j)*M L q k (L+j) - (k:ℝ)/2*P L q k (L+j)) := by
  let f := fun h l => r (3/2) h *r (L+j) l*w L q k (h+1)
  let g := fun h l => 2*r (1/2) h*r (L+j) l*(L+j+l)*w L q k h
  have e := flow k f g (by
    intro h l _
    unfold f g
    rw [rl (L+j),rl (1/2),v1]
    ring)
  have t : B k (fun h l => V L q k h l*r (L+k-h) j) =
      r L j * (B k (fun h l => r (3/2) h*r (L+j) l*((h:ℝ)-k/2)*w L q k h) +
               B k (fun h l => (l:ℝ)*f h l)) := by
    rw [← ba,bm]
    apply bc
    intro h l hl
    have ek : (k:ℝ) = h+(l:ℝ) := by exact_mod_cast hl.symm
    unfold V f
    rw [ek,show L+(↑h+↑l)-↑h=L+l by ring]
    have z : r L l*r (L+l) j=r L j*r (L+j) l := by rw [←ra,←ra,add_comm l j]
    linear_combination
      r (3/2) h * (((h:ℝ)-(↑h+↑l)/2)*w L q k h+(↑l:ℝ)*w L q k (h+1))*z
  rw [t,e,← ba]
  unfold M P
  congr 1
  rw [sub_eq_add_neg,← neg_mul,bm,bm,← ba]
  apply bc
  intro h l hl
  unfold g
  rw [v1,show (k:ℝ) = h+(l:ℝ) by exact_mod_cast hl.symm]
  ring

lemma iv {L : ℝ} (hl : 0<L) (q : ℝ) (k j : ℕ) :
    (2*(L+k+1/2))*I (L+k/2) (Z L q k) j =
    r (L+k/2+1/2) j/(r (2*(L+k/2)) j*r (L+k+3/2) j)*
      B k (fun h l => V L q k h l*r (L+k-h) j) := by
  rw [vmom]
  unfold I Z
  rw [Nat.cast_add,Nat.cast_one,←add_assoc L (↑j) 1,rl (L+k/2+1/2),
    rl (2*(L+k/2)),rl L,rf (L+k+1/2)]
  rw [show L+k+1/2+1=L+k+3/2 by ring]
  have h1 := rp (show 0<2*(L+k/2) by positivity) j
  have h2 := rp (show 0<L+k+1/2 by positivity) j
  have z2 : r (L+k+3/2) j=r (L+k+1/2) j*(L+k+1/2+j)/(L+k+1/2) := by
    rw [←rl,rf,show L+k+1/2+1=L+k+3/2 by ring]
    field_simp
  rw [z2]
  have z := momX L q k (L+j)
  rw [show P L q k (L+j+1) = ((L+j+k)*P L q k (L+j) - M L q k (L+j))/(L+j) by
        apply (eq_div_iff (by positivity)).mpr
        rw [mul_comm]; exact z]
  field_simp
  ring

def K (L : ℝ) (k d h : ℕ) :=
    S d (L+k/2+1/2) (d+2*(L+k/2)+1) (L+k-h) (2*(L+k/2)) (L+k/2+1) (L+k+3/2)
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_projection {L : ℝ} (hl : 0<L) (q : ℝ) (k d : ℕ) :
    2*(L+k+1/2)*((L+k/2)*D (L+k/2) (Z L q k) (d+1)) =
    B k (fun h l => V L q k h l*K L k d h) := by
  rw [dstep (by positivity),bm]
  simp_rw [mul_left_comm (2*(L+k+1/2)) _ (I _ _ _), iv hl]
  simp only [K,S,B,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
