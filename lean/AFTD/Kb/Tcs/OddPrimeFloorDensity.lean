import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# odd_prime_floor_density

Topic: graphs   Node: 4b8b8e3f51c5

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let n,c,u,v be natural numbers with c positive, 2 ≤ u < v and cuv ≤ n. Set D=floor(n/(cu))+floor(n/(cv))−floor(n/(cuv)). Then n(u+v)(u+v−1) ≤ Dcuv(u+v+2).
-/

theorem odd_prime_floor_density {n c u v : ℕ} (hc : 0 < c) (hu : 2 ≤ u)
    (hv : u < v) (big : c*u*v ≤ n) :
    n*(u+v)*(u+v-1) ≤ (n/(c*u)+n/(c*v)-n/(c*u*v))*c*u*v*(u+v+2) := by
  let M := c*u*v
  let k := n/M
  let x := n/(c*u)
  let y := n/(c*v)
  let D := x+y-k
  let s := u+v-1
  have e : s+1 = u+v := Nat.sub_add_cancel (by omega)
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have mp : 0 < M := by dsimp [M]; positivity
  have kp : 1 ≤ k := (Nat.le_div_iff_mul_le mp).mpr (by simpa only [one_mul] using big)
  have km : k*M ≤ n := Nat.div_mul_le_self _ _
  have lowx : k*v ≤ x := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < c*u)).mpr
    exact le_trans (le_of_eq (show k*v*(c*u) = k*M by dsimp only [M]; ring)) km
  have lowy : k*u ≤ y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < c*v)).mpr
    exact le_trans (le_of_eq (show k*u*(c*v) = k*M by dsimp only [M]; ring)) km
  have low : k*(s+1) ≤ x+y := by rw [e]; linarith only [lowx,lowy]
  have dk : D+k = x+y := Nat.sub_add_cancel
    (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)) low)
  have ds : k*s ≤ D := by linarith only [dk,low]
  have extra : (k+2)*s ≤ 3*D := by
    linarith only [ds,Nat.mul_le_mul_right s (show k+2 ≤ 3*k by omega)]
  have tx : n < (x+1)*(c*u) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < c*u)).mp (Nat.lt_succ_self x)
  have ty : n < (y+1)*(c*v) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < c*v)).mp (Nat.lt_succ_self y)
  have bound : n*(u+v) ≤ (D+k+2)*M := by
    rw [dk]
    dsimp only [M]
    linarith only [Nat.mul_le_mul_right v tx.le,Nat.mul_le_mul_right u ty.le]
  change n*(u+v)*s ≤ D*c*u*v*(u+v+2)
  rw [show D*c*u*v = D*M by dsimp only [M]; ring]
  linarith only [Nat.mul_le_mul_right s bound,Nat.mul_le_mul_right M extra,
    congrArg (fun z : ℕ => D*M*z) e]
