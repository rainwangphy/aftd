import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# canonical_five_counts_at_box_maximum_have_short_diagonal

Topic: elementary_number_theory   Node: 51d3569945d2

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

For m≥3, positive site counts on both opposite edges solving the two extremal-length equations have either both offset-one counts or both offset-q counts at least m, under the stated coprimality and prime-size inequalities.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem opposed_scarce_offsets_arithmetic (m q B x y z t : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (qm : q ≤ m)
    (bx : B+q = 4*m^2) (cop : B.Coprime (q-1)) (yp : 0 < y)
    (xx : m*B = 2*m*(x+y)+z+q*t) (yy : m*B = 2*m*(z+t)+x+q*y)
    (ys : y < m) (zs : z < m) : False := by
  have q1 : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)];simp
  have eqB : (B:ℤ)+q = 4*(m:ℤ)^2 := by exact_mod_cast bx
  have eqx : (m:ℤ)*B = 2*m*(x+y)+z+q*t := by exact_mod_cast xx
  have eqy : (m:ℤ)*B = 2*m*(z+t)+x+q*y := by exact_mod_cast yy
  have dZ : (B:ℤ) ∣ ((q-1:ℕ):ℤ)*(2*m*y+z) := by
    refine ⟨(2*(m:ℤ)-1)*m-(z+t),?_⟩
    rw [q1];linear_combination eqx - 2*(m:ℤ)*eqy + (z+t)*eqB
  have dvd : B ∣ (q-1)*(2*m*y+z) := by exact_mod_cast dZ
  have small := cop.dvd_of_dvd_mul_left dvd
  have bound := Nat.le_of_dvd (by positivity : 0 < 2*m*y+z) small
  have cap := Nat.mul_le_mul_left (2*m) (show y+1 ≤ m by omega)
  nlinarith only [bound,bx,cap,zs,qm,show 0 < m^2 by positivity]

theorem canonical_five_counts_at_box_maximum_have_short_diagonal
    (m q B x y z t : ℕ) (hm : 3 ≤ m) (hq : 2 ≤ q) (qm : q ≤ m) (bx : B+q = 4*m^2)
    (cop : B.Coprime (q-1)) (pos : 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t)
    (xx : m*B = 2*m*(x+y)+z+q*t) (yy : m*B = 2*m*(z+t)+x+q*y) :
    (m ≤ x ∧ m ≤ z) ∨ (m ≤ y ∧ m ≤ t) := by
  have dim (x y z t : ℕ) (xx : m*B = 2*m*(x+y)+z+q*t) (yy : m*B = 2*m*(z+t)+x+q*y) :
      2*m ≤ x+y := by
    have prod : m*B ≤ m*(2*(x+y)+(z+t)) := by
      have ht := Nat.mul_le_mul_right t qm
      have hz := Nat.mul_le_mul_right z (show 1 ≤ m by omega)
      nlinarith only [xx,ht,hz]
    have ul := Nat.le_of_mul_le_mul_left prod (by omega)
    have u : 2*(z+t) ≤ B := Nat.le_of_mul_le_mul_left (show m*(2*(z+t)) ≤ m*B by nlinarith only [yy]) (by omega)
    have low : 8*m ≤ B := by nlinarith only [bx,qm,Nat.mul_le_mul_left m (show 3 ≤ m from hm)]
    omega
  have a := dim x y z t xx yy
  have b := dim z t x y yy xx
  by_contra! no
  by_cases e : m ≤ x
  · have zsmall : z < m := no.1 e
    have yt : m ≤ t := by omega
    have ysmall : y < m := by by_contra! bad;exact (no.2 bad).not_ge yt
    exact opposed_scarce_offsets_arithmetic m q B x y z t (by omega) hq qm bx cop pos.2.1 xx yy ysmall zsmall
  · have ym : m ≤ y := by omega
    have tsmall : t < m := no.2 ym
    exact opposed_scarce_offsets_arithmetic m q B z t x y (by omega) hq qm bx cop pos.2.2.2 yy xx tsmall (by omega)
