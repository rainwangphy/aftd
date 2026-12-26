import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation

/-!
# oa_three_five_ternary_family

Topic: combinatorics   Node: 2bbcc4987316

Provenance: original. Related work: OP-4505, arXiv:2612.40199, Theorems 1.1–1.2 and Construction 3.3. A new ternary starred design gives an order below the smallest singly-even example reported in J. Combin. Theory Ser. A 204 (2024), 105864, doi:10.1016/j.jcta.2024.105864.

For all natural numbers p, r and a, if p is prime, p^r is at least 5 and a is at least 2, then an index-one orthogonal array of strength 3, degree 5 and order 3^a times (3 times p^r plus 1) exists.
-/

theorem oa_three_five_ternary_family (p r a : ℕ) (hp : Nat.Prime p)
    (hg : 5 ≤ p ^ r) (ha : 2 ≤ a) :
    has_index_one_oa 3 5 (3 ^ a * (3 * p ^ r + 1)) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite _
  let : Fintype (GaloisField 3 a) := Fintype.ofFinite _
  let : Fintype (GaloisField 3 (a+1)) := Fintype.ofFinite _
  have hr : r ≠ 0 := by rintro rfl; simp at hg
  have g : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr]
  have h : Fintype.card (GaloisField 3 a) = 3^a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 a (by omega)]
  have f : Fintype.card (GaloisField 3 (a+1)) = 3^(a+1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 (a+1) (by omega)]
  have app := oa_three_five_ternary_inflation (GaloisField p r) (GaloisField 3 (a+1))
    (GaloisField 3 a) (by rwa [g]) (by
      rw [h]
      exact le_trans (by decide : 5 ≤ 3^2) (Nat.pow_le_pow_right (by decide) ha))
    (by rw [f,h,pow_succ,mul_comm])
  rw [g,h,f,pow_succ] at app
  convert app using 1
  ring
