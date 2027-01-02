import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamCellPowerStep
import AFTD.Kb.Tcs.UlamFiniteCellPair
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_one_sided_jump_bound

Topic: combinatorics   Node: f27d95acaf57

Provenance: original. Related work: IN-3898, OP-4544. For the asymmetric comparison in state/campaigns/ulam_anticode_conjecture/regular.md toward ulam_three_regular_slices (arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6). Compare arXiv:math/0703683 Theorem 1.14 and arXiv:1704.04745, and the discrete induction in https://theoryofcomputing.org/articles/v012a004/ Section 2. See state/campaigns/ulam_anticode_conjecture/one.md for the comparison. Theorem 2.4 of https://theoryofcomputing.org/articles/v012a004/ uses the sums of cubed increments of both functions and trims the ranges for its Gaussian estimate. This different potential gives an untrimmed power estimate, even at equality in the correlation condition. This result does not itself bound permutation family sizes.

Let p=k+2 with k a positive integer. There is C depending only on p such that for functions f,g taking values in the unit interval on any finite product of independent uniform hidden atoms, observed through two coordinate partitions of maximal correlation at most 1−1/p per coordinate, the pth power of the product of the means is at most the expectation of fg plus C times the sum of the third absolute moments of the successive martingale increments of f in the given coordinate order. The hypotheses allow different observation partitions at each coordinate via the relations L,R. No minimum observation probability is required, and no increments of g appear.
-/

set_option maxHeartbeats 2000000
namespace UDrop
open UFans Finset UPulse
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}

def trunc (a y v : ℝ) := max (-(a*y)) (min (a*y) v)
def shrink (a y z : ℝ) := z * (1 - (2*a*y)⁻¹*|z|)
def short (a y v : ℝ) := shrink a y (trunc a y v)
def rhs (k : ℕ) (x y u v w : ℝ) :=
    (x*y)^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*(y*u+x*v) +
      (((k:ℝ)+2)/2)*(x*y)^k *
       (((k:ℝ)+1)*((y*u)^2+(x*w)^2) + 2*(k+2)*(y*u)*(x*w))

lemma credit (k : ℕ) (b h z : ℝ) (bp : 0 < b) (bz : b*|z| ≤ 1) :
    let p := (k:ℝ)+2
    let w := z*(1-b*|z|)
    b*(|z|^3/2 - (4*p)^3*|h|^3) ≤ ((k:ℝ)+1)*(z^2-w^2) + 2*p*h*(z-w) := by
  intro p w
  have pp : 0 < p := by unfold p; positivity
  have cube : |z|^3 = z^2*|z| := by rw [pow_succ, sq_abs]
  have gain : b*|z|^3 ≤ z^2-w^2 := by
    have e := mul_le_mul_of_nonneg_left bz (show 0 ≤ b*z^2*|z| by positivity)
    rw [cube]
    unfold w
    linarith only [e]
  have nn : 0 ≤ z^2-w^2 := le_trans (by positivity) gain
  have cross := neg_abs_le (2*p*h*(z-w))
  have eq : |2*p*h*(z-w)| = 2*p*b*|h| * z^2 := by
    rw [show z-w = b*|z| * z by unfold w; ring]
    simp only [abs_mul, abs_abs, abs_of_pos bp, abs_of_pos pp,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← sq_abs z]
    ring
  rw [eq] at cross
  have bound : 4*p*|h| * z^2 ≤ |z|^3 + 2*(4*p*|h|)^3 := by
    rcases le_total (4*p*|h|) |z| with small | large
    · rw [cube]
      linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg z),
        show 0 ≤ (4*p*|h|)^3 by positivity]
    · have sqle := pow_le_pow_left₀ (abs_nonneg z) large 2
      rw [sq_abs] at sqle
      linarith only [mul_le_mul_of_nonneg_left sqle (show 0 ≤ 4*p*|h| by positivity),
        show 0 ≤ (4*p*|h|)^3 by positivity, show 0 ≤ |z|^3 by positivity]
  rw [mul_pow] at bound
  linarith only [gain, cross, mul_le_mul_of_nonneg_left bound bp.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) nn]


private lemma near_scale (k : ℕ) (x y p q h z w : ℝ) :
    rhs k (x*p) (y*q) (x*h) (y*z) (y*w) = (x*y)^(k+2) * rhs k p q h z w := by
  unfold rhs
  simp only [mul_pow, pow_succ]
  ring

lemma near (k : ℕ) (hk : 0 < k) : ∃ a B : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < B ∧ ∀ x y u w : ℝ,
    0 < x → x ≤ 1 → 0 < y → y ≤ 1 → |u| ≤ a*x → |w| ≤ a*y →
    rhs k x y u w (shrink a y w) ≤ ((x+u)*(y+w))^(k+2) + B * |u|^3 := by
  let L : ℝ := ((k:ℝ)+2)/2 * ((1/2)*(1/2))^k / 4
  have lp := loss_pos k
  have pos : 0 < L := by unfold L; positivity
  let b := 1 + 2*loss k/L
  let a := b⁻¹
  have bp : 0 < b := by unfold b; positivity
  have ap : 0 < a := by unfold a; positivity
  have a1 : a ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  let D := loss k + L*b*(4*((k:ℝ)+2))^3
  have dp : 0 < D := by unfold D; positivity
  have cost : loss k ≤ L*b/2 := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    linarith
  have half (h z : ℝ) (hh : |h| ≤ a/2) (hz : |z| ≤ a/2) :
      rhs k (1/2) (1/2) h z (z*(1-b*|z|)) ≤ ((1/2+h)*(1/2+z))^(k+2) + D*|h|^3 := by
    have t : b*|z| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (show |z| ≤ b⁻¹ by change |z| ≤ a; linarith) bp.le).trans_eq
        (mul_inv_cancel₀ bp.ne')
    have e := credit k b h z bp t
    dsimp only at e
    have err := mul_le_mul_of_nonneg_left e pos.le
    have err' := mul_le_mul_of_nonneg_right cost (show 0 ≤ |z|^3 by positivity)
    obtain ⟨hl, hu⟩ := abs_le.mp hh
    obtain ⟨zl, zu⟩ := abs_le.mp hz
    have q := lower_quad (x := 1/2) (y := 1/2) (u := h) (v := z)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith) k
    unfold rhs D
    unfold L at err err' ⊢
    linarith only [err,err',q]
  refine ⟨a, 4^(k+2)*D, ap, a1, by positivity, ?_⟩
  intro x y u w xp xh yp yh hu hw
  have small (v t : ℝ) (tp : 0 < t) (hv : |v| ≤ a*t) : |v/(2*t)| ≤ a/2 := by
    rw [abs_div, abs_of_pos (show 0 < 2*t by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hv]
  have e := mul_le_mul_of_nonneg_left (half _ _ (small u x xp hu) (small w y yp hw))
    (show 0 ≤ (2*x*(2*y))^(k+2) by positivity)
  have prod (h z : ℝ) : 2*x*(2*y)*((1/2+h)*(1/2+z)) =
      (2*x*(1/2)+2*x*h)*(2*y*(1/2)+2*y*z) := by ring
  have iz : 2*y*(w/(2*y)*(1-b*|w/(2*y)|)) = shrink a y w := by
    unfold shrink a
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity), abs_div, abs_of_pos (by positivity : 0 < 2*y)]
    field_simp
  rw [← near_scale, iz,mul_add,← mul_pow, prod, show 2*x*(1/2)=x by ring, show 2*y*(1/2)=y by ring,
    show 2*x*(u/(2*x))=u by rw [mul_comm, div_mul_cancel₀ _ (by positivity)],
    show 2*y*(w/(2*y))=w by rw [mul_comm, div_mul_cancel₀ _ (by positivity)]] at e
  refine e.trans (add_le_add le_rfl ?_)
  have sy : y^(k+2) ≤ 1 := pow_le_one₀ yp.le yh
  have sx := pow_le_pow_of_le_one xp.le xh (show 3 ≤ k+2 by omega)
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*x),div_pow,← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ (by positivity),show 2*x*(2*y)=4*(x*y) by ring,mul_pow,mul_pow]
  have m := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (pow_nonneg xp.le (k+2)) sy).trans sx)
    (show 0 ≤ (4:ℝ)^(k+2)*D*|u|^3 by positivity)
  linarith only [m,show 0 ≤ (4:ℝ)^(k+2)*D*|u|^3*x^3 by positivity]


lemma beyond (k : ℕ) {x y u v a : ℝ} (ap : 0 < a) (ah : a ≤ 1)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (up : 0 ≤ x+u) (vp : 0 ≤ y+v) (sm : 8*|u| ≤ a*x) :
    ((x+u)*(y+trunc a y v))^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*x*(v-trunc a y v) ≤
      ((x+u)*(y+v))^(k+2) := by
  have line (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ z+w) :
      z^(k+2)+((k:ℝ)+2)*z^(k+1)*w ≤ (z+w)^(k+2) := by
    have h (m : ℕ) : z^(m+1)+((m:ℝ)+1)*z^m*w ≤ (z+w)^(m+1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have t := mul_le_mul_of_nonneg_right ih hw
        have o := mul_nonneg (show 0 ≤ ((m:ℝ)+1)*z^m by positivity) (sq_nonneg w)
        push_cast
        simp only [pow_succ] at t ⊢
        linarith only [t,o]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using h (k+1)
  have slope {r s z w : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (h : z ≤ w) (h' : z*r ≤ w*s) :
      ((k:ℝ)+2)*z^(k+1)*r ≤ ((k:ℝ)+2)*w^(k+1)*s := by
    have t := mul_le_mul (pow_le_pow_left₀ hz h k) h' (mul_nonneg hz hr)
      (pow_nonneg (hz.trans h) k)
    simp only [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (k:ℝ)+2 by positivity)]
  have yl : 0 ≤ y + -(a*y) := by linarith only [mul_le_of_le_one_left yp ah]
  have tp : 0 ≤ y+trunc a y v := by
    unfold trunc
    exact yl.trans (add_le_add le_rfl (le_max_left _ _))
  have eq : (x+u)*(y+trunc a y v)+(x+u)*(v-trunc a y v) = (x+u)*(y+v) := by ring
  have t := line _ ((x+u)*(v-trunc a y v)) (mul_nonneg up tp) (by rw [eq]; exact mul_nonneg up vp)
  rw [eq, ← mul_assoc _ (x+u) (v-trunc a y v)] at t
  refine le_trans (add_le_add le_rfl ?_) t
  unfold trunc
  rcases le_total (a*y) v with h|h
  · rw [min_eq_left h, max_eq_right (by linarith only [mul_nonneg ap.le yp] : -(a*y) ≤ a*y)]
    have lo : (1-a/8)*x ≤ x+u := by linarith only [sm, neg_le_abs u]
    have lo' := pow_le_pow_left₀ (mul_nonneg (by linarith only [ah] : 0 ≤ 1-a/8) xp) lo 2
    have m1 : 1 ≤ (1-a/8)*(1+a) := by linarith only [ap, mul_le_of_le_one_right ap.le ah]
    have m2 : 1 ≤ (1-a/8)^2*(1+a) := by
      linarith only [ap, mul_le_of_le_one_right ap.le ah, pow_nonneg ap.le 3]
    have yh : 0 ≤ y+a*y := by positivity
    refine mul_le_mul_of_nonneg_right (slope xp (mul_nonneg xp yp) ?_ ?_) (sub_nonneg.mpr h)
    · linarith only [mul_le_mul_of_nonneg_right m1 (mul_nonneg xp yp),
        mul_le_mul_of_nonneg_right lo yh]
    · linarith only [mul_le_mul_of_nonneg_right m2 (mul_nonneg (sq_nonneg x) yp),
        mul_le_mul_of_nonneg_right lo' yh]
  rw [min_eq_right h]
  rcases le_total v (-(a*y)) with b|b
  · rw [max_eq_left b]
    have hi : x+u ≤ (1+a/8)*x := by linarith only [sm, le_abs_self u]
    have hi' := pow_le_pow_left₀ up hi 2
    have m1 : (1+a/8)*(1-a) ≤ 1 := by linarith only [ap, sq_nonneg a]
    have m2 : (1+a/8)^2*(1-a) ≤ 1 := by
      linarith only [ap, sq_nonneg a, pow_nonneg ap.le 3]
    refine mul_le_mul_of_nonpos_right (slope up (mul_nonneg up yl) ?_ ?_) (sub_nonpos.mpr b)
    · linarith only [mul_le_mul_of_nonneg_right m1 (mul_nonneg xp yp),
        mul_le_mul_of_nonneg_right hi yl]
    · linarith only [mul_le_mul_of_nonneg_right m2 (mul_nonneg (sq_nonneg x) yp),
        mul_le_mul_of_nonneg_right hi' yl]
  simp [max_eq_right b]

lemma far (k : ℕ) (hk : 0 < k) (a : ℝ) (ap : 0 < a) (ah : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y u v : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ x+u → x+u ≤ 1 → 0 ≤ y+v → y+v ≤ 1 → a*x ≤ 8*|u| →
      rhs k x y u v (short a y v) ≤ C * |u|^3 := by
  let p := (k:ℝ)+2
  let D := 1+p+p/2*(2*((k:ℝ)+1)+2*p)
  have pp : 0 < p := by unfold p; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D*(8/a+1)^3, by positivity, ?_⟩
  intro x y u v xp xh yp yh _ _ _ vh h
  let z := x+|u|
  let w := short a y v
  have zp : 0 ≤ z := by unfold z; positivity
  have zx : x ≤ z := le_add_of_nonneg_right (abs_nonneg _)
  have xy := mul_nonneg xp yp
  have xz := (mul_le_of_le_one_right xp yh).trans zx
  have power : (x*y)^k ≤ z :=
    (pow_le_pow_of_le_one xy (mul_le_one₀ xh yp yh) (show 1 ≤ k from hk)).trans
      (show (x*y)^1 ≤ z by simpa using xz)
  have wu : |w| ≤ 1 := by
    have q : |trunc a y v| ≤ a*y := by
      unfold trunc
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [mul_nonneg ap.le yp]) (min_le_left _ _)⟩
    change |trunc a y v * (1 - (2*a*y)⁻¹*|trunc a y v|)| ≤ 1
    rw [abs_mul]
    apply mul_le_one₀ (q.trans (mul_le_one₀ ah yp yh)) (abs_nonneg _)
    have r : (2*a*y)⁻¹*|trunc a y v| ≤ 1 := by
      rcases yp.eq_or_lt with z|ypos
      · subst y; simp
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [mul_nonneg ap.le yp]
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ (2*a*y)⁻¹*|trunc a y v| by positivity]⟩
  have yu : |y*u| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg yp]
    exact mul_le_of_le_one_left (abs_nonneg _) yh
  have lin : y*u+x*v ≤ z :=
    (add_le_add ((le_abs_self _).trans yu)
      (mul_le_of_le_one_right xp (by linarith only [yp,vh]))).trans_eq (add_comm _ _)
  have ls : p*(x*y)*(y*u+x*v) ≤ p*z*z :=
    (mul_le_mul_of_nonneg_left lin (mul_nonneg pp.le xy)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xz pp.le) zp)
  have su : (y*u)^2 ≤ z^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (yu.trans (le_add_of_nonneg_left xp)) 2
  have sw : (x*w)^2 ≤ z^2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg xp]
    exact pow_le_pow_left₀ (mul_nonneg xp (abs_nonneg _))
      ((mul_le_of_le_one_right xp wu).trans zx) 2
  have cross : (y*u)*(x*w) ≤ z^2 := by
    nlinarith only [su,sw,sq_nonneg (y*u-x*w)]
  have zd : z ≤ (8/a+1)*|u| := by
    have e : x ≤ 8/a*|u| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ap, mul_comm x a]
      exact h
    unfold z
    linarith only [e]
  calc
    _ = (x*y)^k * ((x*y)^2 + p*(x*y)*(y*u+x*v) +
        p/2*((k+1)*((y*u)^2+(x*w)^2)+2*p*((y*u)*(x*w)))) := by
      unfold rhs p w
      simp only [pow_succ]
      ring
    _ ≤ (x*y)^k * (z^2 + p*z*z + p/2*((k+1)*(z^2+z^2)+2*p*z^2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (pow_le_pow_left₀ xy xz 2) ls)
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add su sw) (by positivity))
          (mul_le_mul_of_nonneg_left cross (by positivity))) (by positivity))) (by positivity)
    _ = (x*y)^k * (D*z^2) := by unfold D; ring
    _ ≤ z * (D*z^2) := mul_le_mul_of_nonneg_right power (by positivity)
    _ = D*z^3 := by ring
    _ ≤ D*((8/a+1)*|u|)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp zd 3) dp.le
    _ = _ := by rw [mul_pow, mul_assoc]


def Cost (k : ℕ) (a C : ℝ) : Prop :=
  ∀ x y u v : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ x+u → x+u ≤ 1 →
    0 ≤ y+v → y+v ≤ 1 →
    rhs k x y u v (short a y v) ≤ ((x+u)*(y+v))^(k+2) + C*|u|^3

lemma obtain_cost (k : ℕ) (hk : 0 < k) : ∃ a C : ℝ, 0 < C ∧ Cost k a C := by
  obtain ⟨a,B,ap,ah,bp,localq⟩ := near k hk
  obtain ⟨C,cp,large⟩ := far k hk a ap ah
  refine ⟨a,C+B,by positivity,?_⟩
  intro x y u v xp xh yp yh up uh vp vh
  rcases le_total (a*x) (8*|u|) with bg|sm
  · rw [add_mul C B, ← add_assoc]
    exact le_trans ((large x y u v xp xh yp yh up uh vp vh bg).trans
      (le_add_of_nonneg_left (pow_nonneg (mul_nonneg up vp) _))) (le_add_of_nonneg_right (by positivity))
  rcases xp.eq_or_lt with e|xpos
  · subst x
    unfold rhs
    simp only [zero_mul,mul_zero, zero_pow (ne_of_gt hk), zero_pow (Nat.succ_ne_zero _), add_zero]
    exact add_nonneg (pow_nonneg (mul_nonneg up vp) _) (by positivity)
  rcases yp.eq_or_lt with e|ypos
  · subst y
    unfold rhs
    simp only [zero_mul,mul_zero, zero_pow (ne_of_gt hk), zero_pow (Nat.succ_ne_zero _), add_zero]
    exact add_nonneg (pow_nonneg (mul_nonneg up vp) _) (by positivity)
  have wt : |trunc a y v| ≤ a*y := by
    unfold trunc
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [mul_pos ap ypos]) (min_le_left _ _)⟩
  have c := localq x y u (trunc a y v) xpos xh ypos yh (by linarith [abs_nonneg u]) wt
  have d := beyond k ap ah xp yp up vp sm
  have z : 0 ≤ C*|u|^3 := by positivity
  unfold short
  unfold rhs at c ⊢
  linarith only [c,d,z]
lemma mean_step {x y a C : ℝ} (k : ℕ) (cost : Cost k a C)
    (kr : ((k:ℝ)+2)*ρ ≤ k+1) (rp : 0 ≤ ρ)
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 ≤ y) (yh : y ≤ 1)
    (u v : A → ℝ) (hu : (𝔼 b, u b) = 0) (hv : (𝔼 b, v b) = 0)
    (ub : ∀ b, 0 ≤ x+u b ∧ x+u b ≤ 1) (vb : ∀ b, 0 ≤ y+v b ∧ y+v b ≤ 1)
    (corr : ∀ w : A → ℝ, (∀ b c, v b = v c → w b = w c) → (𝔼 b, w b) = 0 →
       (𝔼 b, u b * w b)^2 ≤ ρ^2 * (𝔼 b, u b ^ 2) * (𝔼 b, w b ^ 2)) :
    (x*y)^(k+2) ≤ (𝔼 b, ((x+u b)*(y+v b))^(k+2)) + C*(𝔼 b, |u b|^3) := by
  let w := fun b => short a y (v b)
  let m := 𝔼 b, w b
  have c := corr (fun b => w b - m) (fun b d h => by simp only [w,h])
    (by rw [expect_sub_distrib,Fintype.expect_const];exact sub_self _)
  have wc : (𝔼 b, u b * w b)^2 ≤ ρ^2 * (𝔼 b, u b ^ 2) * (𝔼 b, w b ^ 2) := by
    simp only [mul_sub,expect_sub_distrib,← expect_mul,hu,zero_mul,sub_zero] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _)
      (expect_nonneg fun _ _ => sq_nonneg _)))
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← expect_mul,
      ← mul_expect]
    unfold m
    linarith only [sq_nonneg (𝔼 b, w b)]
  have t : (𝔼 b, ((x*y)^(k+2) + ((k:ℝ)+2)*(x*y)^(k+1)*(y*u b+x*v b))) = (x*y)^(k+2) := by
    simp only [expect_add_distrib, ← mul_expect,Fintype.expect_const,hu,hv,mul_zero,add_zero]
  have h := Finset.expect_le_expect (s:=univ) fun b _ =>
    cost x y (u b) (v b) xp xh yp yh (ub b).1 (ub b).2 (vb b).1 (vb b).2
  unfold rhs at h
  conv_rhs at h => rw [expect_add_distrib, ← mul_expect]
  conv_lhs at h => rw [expect_add_distrib,t,← mul_expect]
  have d := mul_nonneg (show 0 ≤ ((k:ℝ)+2)/2*(x*y)^k by positivity)
    (p_quad k kr rp xp yp u w wc)
  exact (le_add_of_nonneg_right d).trans h

lemma jump_step {a C : ℝ} (k : ℕ) (cost : Cost k a C) (gap : Gap L R ρ)
    (rp : 0 ≤ ρ) (lf : Live L f) (rg : Live R g)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (kr : ((k:ℝ)+2)*ρ ≤ k+1) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    pot k f g S ≤ pot k f g (insert i S) + C*(𝔼 x, |jump f S i x|^3) := by
  let z := fun x => (pin (insert i S) f x*pin (insert i S) g x)^(k+2)
  have step (x : ι → A) :
      (pin S f x*pin S g x)^(k+2) ≤ (𝔼 b, z (Function.update x i b)) +
        C * (𝔼 b, |jump f S i (Function.update x i b)|^3) := by
    have t (l : (ι → A) → ℝ) (a : A) :
        pin S l x + jump l S i (Function.update x i a) = pin (insert i S) l (Function.update x i a) := by
      unfold jump
      rw [p_stable l hi]; ring
    have m (l : (ι → A) → ℝ) :
        (𝔼 a, jump l S i (Function.update x i a)) = 0 := by
      simp only [jump,p_stable l hi,expect_sub_distrib,Fintype.expect_const,pin_update hi,sub_self]
    obtain ⟨f0,f1⟩ := p_range hf S x
    obtain ⟨g0,g1⟩ := p_range hg S x
    have t1 := mean_step k cost kr rp f0 f1 g0 g1 _ _ (m f) (m g)
      (fun a => by rw [t]; exact p_range hf _ _) (fun a => by rw [t]; exact p_range hg _ _)
      (fun w hw hw0 => gap i _ _ (jump_live lf S i i x)
        (fun b c h => hw b c (jump_live rg S i i x b c h)) (m f) hw0)
    simpa only [t] using t1
  have res := Finset.expect_le_expect (s:=univ) fun x _ => step x
  rw [expect_add_distrib,← mul_expect,avupd i z,avupd i
    (fun x => |jump f S i x|^3)] at res
  exact res


end
end UDrop
open UFans Finset UPulse UDrop
open scoped BigOperators

theorem ulam_one_sided_jump_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι A : Type} [Fintype ι] [LinearOrder ι] [Fintype A] [Nonempty A]
      {L R : ι → A → A → Prop} {ρ : ℝ} {f g : (ι → A) → ℝ},
      Gap L R ρ → 0 ≤ ρ → ((k:ℝ)+2)*ρ ≤ k+1 → Live L f → Live R g →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) ≤ (𝔼 x, f x * g x) +
        C * ∑ i, 𝔼 x, |jump f (univ.filter (fun j => j < i)) i x|^3 := by
  obtain ⟨a,C,cp,cost⟩ := obtain_cost k hk
  refine ⟨C,cp,?_⟩
  intro ι A fi di fa na L R ρ f g gap rp kr lf rg hf hg
  have val (S : Finset ι) : pot k f g ∅ ≤ pot k f g S +
      C * ∑ i ∈ S, 𝔼 x, |jump f (S.filter (fun j => j < i)) i x|^3 := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert i S lt ih =>
      have hi : i ∉ S := fun h => (lt_irrefl _) (lt i h)
      have eq : (insert i S).filter (fun j => j < i) = S := by
        rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem lt]
      have eq' (z : ι) (hz : z ∈ S) :
          (insert i S).filter (fun j => j < z) = S.filter (fun j => j < z) := by
        rw [filter_insert, if_neg (not_lt.mpr (lt z hz).le)]
      rw [sum_insert hi,eq]
      have s : (∑ z ∈ S, 𝔼 x, |jump f ((insert i S).filter (fun j => j < z)) z x|^3) =
          ∑ z ∈ S, 𝔼 x, |jump f (S.filter (fun j => j < z)) z x|^3 := by
        refine sum_congr rfl fun z hz => ?_
        rw [eq' z hz]
      rw [s,mul_add,← add_assoc]
      exact ih.trans (add_le_add (jump_step k cost gap rp lf rg hf hg kr hi) le_rfl)
  have base : pot k f g ∅ = ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) := by
    simp only [pot,pin_none,Fintype.expect_const]
  have endp : pot k f g univ ≤ (𝔼 x, f x*g x) := by
    simp only [pot,pin_all]
    refine expect_le_expect fun x _ => ?_
    have b : 0 ≤ f x*g x := mul_nonneg (hf x).1 (hg x).1
    have u : f x*g x ≤ 1 := mul_le_one₀ (hf x).2 (hg x).1 (hg x).2
    simpa only [pow_one] using pow_le_pow_of_le_one b u (show 1 ≤ k+2 by omega)
  rw [← base]
  exact (val univ).trans (add_le_add endp le_rfl)
