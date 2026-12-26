import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveProjectionInflation

/-!
# oa_three_five_projection_family

Topic: combinatorics   Node: 1b3a503d0541

Provenance: original. Related work: OP-4505. Extends the ternary construction by using two opposite signs and p minus two ordinary residues. Compare arXiv:2612.40199, Section 2 and Construction 3.3 and the known families in Section 1.

For primes p and q with p at least three and natural numbers a and b with p^a and q^b both at least five, the existence of an index-one orthogonal array of strength three, degree five and order p+1 implies existence at the same strength, degree and index for order p^a times (p times q^b plus one).
-/

theorem oa_three_five_projection_family (p a q b : ℕ)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hq : Nat.Prime q)
    (hh : 5 ≤ p^a) (hg : 5 ≤ q^b) (base : has_index_one_oa 3 5 (p+1)) :
    has_index_one_oa 3 5 (p^a * (p * q^b + 1)) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let : Fintype (GaloisField q b) := Fintype.ofFinite _
  let : Fintype (GaloisField p a) := Fintype.ofFinite _
  let : Fintype (GaloisField p (a+1)) := Fintype.ofFinite _
  have hb : b ≠ 0 := by rintro rfl; simp at hg
  have ha : a ≠ 0 := by rintro rfl; simp at hh
  have g : Fintype.card (GaloisField q b) = q^b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q b hb]
  have h : Fintype.card (GaloisField p a) = p^a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha]
  have f : Fintype.card (GaloisField p (a+1)) = p^(a+1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (a+1) (by omega)]
  have odd : (2 : ZMod p) ≠ 0 := by
    intro h₂
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h₂)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have app := oa_three_five_projection_inflation (ZMod p) (GaloisField q b)
    (GaloisField p (a+1)) (GaloisField p a) odd (by rwa [g]) (by rwa [h])
    (by rw [f,h,ZMod.card,pow_succ,mul_comm]) (by rwa [ZMod.card])
  rw [g,h,f,pow_succ] at app
  convert app using 1
  ring
