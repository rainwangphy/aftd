import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse

/-!
# cradle_negative_kernel_row_increment

Topic: classical_mechanics   Node: d80557b99c1d

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Expand qb−pD as (q−p)D+q(a−1)D+qa m p. Multiply by k and use the given bounds with y|D|, t|D|≤512H and k≥H/4 to handle the first two terms.

Given H,t>0, y≥0, 0≤m≤H, k≥H/4, 0≤c≤tH and a=1−c/k≥0, suppose |p|,|q|≤128, |yF|≤128H, (t+y)|D|≤512H, y²F=k(p−q) and b=a(D+mp). Then |qb−pD|≤10⁶H.
-/

open Finset

theorem cradle_negative_kernel_row_increment {a b m k p q D F c H t y : ℝ}
    (ht : 0 < t) (hh : 0 < H) (hy : 0 ≤ y)
    (ma : 0 ≤ m) (mb : m ≤ H) (ka : H/4 ≤ k)
    (pa : |p| ≤ 128) (qa : |q| ≤ 128)
    (fa : |y*F| ≤ 128*H) (da : (t+y)*|D| ≤ 512*H)
    (ca : 0 ≤ c) (cb : c ≤ t*H)
    (ratio : a = 1-c/k) (ea : 0 ≤ a)
    (flux : y^2*F=k*(p-q)) (ker : b=a*(D+m*p)) :
    |q*b-p*D| ≤ 10^6*H := by
  have pk : 0 < k := by linarith
  have ua : a ≤ 1 := by rw [ratio];exact sub_le_self _ (div_nonneg ca pk.le)
  have h : k*(1-a)=c := by rw [ratio];field_simp;ring
  have l1 : y*|D| ≤ 512*H := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht.le)
    (abs_nonneg _)).trans da
  have l2 : t*|D| ≤ 512*H := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy)
    (abs_nonneg _)).trans da
  have u : |(p-q)*D| ≤ 262144*H := by
    apply le_of_mul_le_mul_left _ pk
    rw [←abs_of_pos pk,←abs_mul,←mul_assoc,←flux,show y^2*F*D=(y*F)*(y*D) by ring,
      abs_mul,abs_mul y D,abs_of_nonneg hy,abs_of_pos pk]
    exact (mul_le_mul fa l1 (by positivity) (by positivity)).trans (by
      linarith only [mul_le_mul_of_nonneg_right ka hh.le])
  have v : |(1-a)*q*D| ≤ 262144*H := by
    apply le_of_mul_le_mul_left _ pk
    rw [←abs_of_pos pk,←abs_mul,←mul_assoc,←mul_assoc,h,abs_mul,abs_mul,abs_of_nonneg ca,abs_of_pos pk]
    calc
      _ ≤ t*H*128*|D| := mul_le_mul_of_nonneg_right
        (mul_le_mul cb qa (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ka hh.le,mul_le_mul_of_nonneg_left l2 hh.le]
  have w : |a*q*m*p| ≤ 16384*H := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ea,abs_of_nonneg ma]
    exact (mul_le_mul (mul_le_mul (mul_le_mul ua qa (abs_nonneg _) (by norm_num)) mb
      ma (by norm_num)) pa (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [ker,abs_le]
  rw [abs_le] at u v w
  constructor <;> linarith only [u.1,u.2,v.1,v.2,w.1,w.2,hh]
