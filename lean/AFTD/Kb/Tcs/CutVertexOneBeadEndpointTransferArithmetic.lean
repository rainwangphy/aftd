import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_vertex_one_bead_endpoint_transfer_arithmetic

Topic: graphs   Node: 5bbe743479e9

Provenance: helper lemma. Arithmetic bottleneck in the one-internal-bead reduction toward arXiv:2612.00029, Conjecture 1.

Let a, x, t, T, q, l, v, d be integers with a at least two, 2x = a(a-1), t at least one, T nonnegative, q at least t, l nonnegative, v at least x+l, d at least minus one, and d nonnegative when a equals two. Then the displayed endpoint-transfer difference is strictly positive.
-/

theorem cut_vertex_one_bead_endpoint_transfer_arithmetic
    (a x t T q l v d : ℤ)
    (ha : 2 ≤ a) (hx : 2*x = a*(a-1))
    (ht : 1 ≤ t) (hT : 0 ≤ T) (hq : t ≤ q)
    (hl : 0 ≤ l) (hv : x+l ≤ v) (hd : -1 ≤ d)
    (hd2 : a = 2 → 0 ≤ d) :
    0 < 2*T+4*t + (x+l+v)*(T+2*t) + (x+l)*v*q
          - (l+3+v)*(T+a*t) + d := by
  have xlower : a-1 ≤ x := by nlinarith [sq_nonneg (a-2)]
  have xone : 1 ≤ x := by omega
  have vpos : 0 ≤ v := by omega
  have qdiff : 0 ≤ q-t := by omega
  have exprod : 0 ≤ (x+l)*v*(q-t) := by positivity
  have etprod : 0 ≤ (x-1)*T := by positivity
  have etl : 0 ≤ t*l := by positivity
  have vl : 0 ≤ v-(x+l) := by omega
  have z : 0 ≤ x+l+2-a := by omega
  have ecmp : 0 ≤ t*(v-(x+l))*(x+l+2-a) := by positivity
  have el2 : 0 ≤ t*l*l := by positivity
  have ed : 0 ≤ d+1 := by omega
  by_cases htwo : a=2
  · have hx1 : x=1 := by rw [htwo] at hx; omega
    have delta : 0 ≤ d := hd2 htwo
    subst a
    subst x
    nlinarith [mul_nonneg (by omega : 0 ≤ t) (by omega : 0 ≤ l),
      mul_nonneg (by omega : 0 ≤ t) (by omega : 0 ≤ v-l-1)]
  · have ha3 : 3 ≤ a := by omega
    have hxa : a ≤ x := by nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ a) (by omega : 0 ≤ a-3)]
    have xx : 0 ≤ x*(x-a) := by positivity
    have la : 0 ≤ l*(2*x+4-2*a) := by
      apply mul_nonneg hl
      omega
    have cp : 2 ≤ 4+4*x-3*a+x*(x-a)+l*(2*x+4-2*a)+l*l := by
      nlinarith [sq_nonneg (a-2)]
    have cp_t : 0 ≤ t*(4+4*x-3*a+x*(x-a)+l*(2*x+4-2*a)+l*l-2) := by positivity
    nlinarith
