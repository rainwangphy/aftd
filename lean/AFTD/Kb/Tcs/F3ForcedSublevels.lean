import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_forced_sublevels

Topic: combinatorics   Node: 596029b566e2

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

For ternary sides B,C in volume Q=3^d with d positive and total size r≤0.71Q, suppose 36 times the sum of their loss from the 2r² bound and 6w is less than 9rQ−5Q². Some two nonconstant linear levels in the sides have combined size h with 9hQ>5Q²+216w.
-/

set_option maxHeartbeats 1200000
open TriF Finset

namespace TriLink
variable {q b c x y s t w : ℤ}

set_option maxHeartbeats 800000 in
theorem mass (hq : 0 < q)
    (h : 36*(b-c)^2 + 5*q^2 < 9*(b+c)*q)
    (hr : 100*(b+c) ≤ 71*q) : q^2 ≤ 6*b*(q-b) := by
  have lo : 4*q ≤ 9*(b+c) := by
    by_contra! small
    have p := mul_nonneg hq.le (show 0 ≤ 4*q-9*(b+c) by omega)
    linarith only [p,h,sq_nonneg q,sq_nonneg (b-c)]
  have lb : 2*q ≤ 9*b := by
    by_contra! small
    have p := mul_nonneg (show 0 ≤ 2*q-9*b by omega) (show 0 ≤ 9*c-2*q by omega)
    linarith only [h,p,sq_nonneg (72*(b+c)-41*q),sq_nonneg q]
  have ub : 2*b ≤ q := by
    by_contra! large
    have p := mul_nonneg (show 0 ≤ 4*(b-c)-q by omega) (show 0 ≤ 4*(b-c)+q by omega)
    have r := mul_nonneg hq.le (show 0 ≤ 3*q-4*(b+c) by omega)
    linarith only [h,p,r,sq_nonneg q]
  have u := mul_nonneg (show 0 ≤ 9*b-2*q by omega) (show 0 ≤ 7*q-9*b by omega)
  linarith only [u,sq_nonneg q]

theorem gain (hq : 0 < q)
    (h : 36*(b-c)^2 + 5*q^2 < 9*(b+c)*q)
    (hr : 100*(b+c) ≤ 71*q) (hs : s ≤ b)
    (mom : 2*q*x + q*b^2 ≤ 3*s*b*(q-b) + 3*b^3) :
    b*q + 4*x ≤ s*q + 4*b^2 := by
  have p := mul_le_mul_of_nonneg_left (mass hq h hr) (sub_nonneg.mpr hs)
  apply le_of_mul_le_mul_left _ hq
  linarith only [p,mom]

theorem force (hq : 0 < q) (hw : 0 ≤ w)
    (h : 36*((b+c)^2*2 - (x+y+6*b*c) + 6*w) + 5*q^2 < 9*(b+c)*q)
    (hr : 100*(b+c) ≤ 71*q) (hx : x ≤ b^2) (hy : y ≤ c^2)
    (hs : s ≤ b) (ht : t ≤ c)
    (mb : 2*q*x + q*b^2 ≤ 3*s*b*(q-b) + 3*b^3)
    (mc : 2*q*y + q*c^2 ≤ 3*t*c*(q-c) + 3*c^3) :
    5*q^2 + 216*w < 9*(s+t)*q := by
  have hb : 36*(b-c)^2 + 5*q^2 < 9*(b+c)*q := by
    linarith only [h,hx,hy,hw]
  have hc : 36*(c-b)^2 + 5*q^2 < 9*(c+b)*q := by
    linarith only [hb]
  have B := gain hq hb hr hs mb
  have C := gain hq hc (by rw [add_comm c b]; exact hr) ht mc
  linarith only [h,B,C,sq_nonneg (b-c)]

end TriLink

theorem f3_forced_sublevels {d : ℕ} (hd : 0 < d) (B C : Finset (V d)) (w : ℕ)
    (h : 36*((B.card+C.card)^2*2 - (wt B + wt C + 6*B.card*C.card) + 6*w) +
      5*(3^d)^2 < 9*(B.card+C.card)*3^d)
    (hr : 100*(B.card+C.card) ≤ 71*3^d) :
    ∃ (u v : V d) (j k : ZMod 3), u ≠ 0 ∧ v ≠ 0 ∧
      5*(3^d)^2 + 216*w < 9*((fiber B u j).card + (fiber C v k).card)*3^d := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨u,j,hu,mb⟩ := large_fiber B
    obtain ⟨v,k,hv,mc⟩ := large_fiber C
    refine ⟨u,v,j,k,hu,hv,?_⟩
    have hb := wt_sq B
    have hc := wt_sq C
    have hs : (fiber B u j).card ≤ B.card := card_filter_le _ _
    have ht : (fiber C v k).card ≤ C.card := card_filter_le _ _
    have upper : wt B + wt C + 6*B.card*C.card ≤ (B.card+C.card)^2*2 := by
      rw [mul_comm _ 2]
      exact wt_upper B C
    zify [upper,card_cap B,card_cap C] at h hr mb mc hb hc hs ht ⊢
    exact TriLink.force (by positivity) (Int.natCast_nonneg w) h hr hb hc hs ht mb mc
