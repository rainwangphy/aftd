import AFTD.Prelude

/-!
# odd_order_two_nsmul_bijective

Topic: combinatorics   Node: cb53b67a3de6

Provenance: helper lemma. arXiv:2611.38615 "Exact Completion of Locally Few-Distance Sets in Odd Regular Polygons", Proof of Lemma 3.2

In any finite abelian group of odd order, the doubling map $x \mapsto 2x$ is a bijection.
-/

/-- Doubling is a bijection on any finite abelian group of odd order. -/
theorem odd_order_two_nsmul_bijective {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    Function.Bijective (fun x : G => (2 : ℕ) • x) := by
  have hinj : Function.Injective (fun x : G => (2 : ℕ) • x) := by
    intro x y hxy
    have hxy' : (2 : ℕ) • x = (2 : ℕ) • y := hxy
    have hz : (2 : ℕ) • (x - y) = 0 := by
      rw [nsmul_sub, hxy', sub_self]
    have hdvd2 : addOrderOf (x - y) ∣ 2 := by
      rwa [addOrderOf_dvd_iff_nsmul_eq_zero]
    have hdvdG : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
    have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
    have hgcd : Nat.gcd 2 (Fintype.card G) = 1 := hcop
    have hdvd1 : addOrderOf (x - y) ∣ 1 := by
      simpa [hgcd] using Nat.dvd_gcd hdvd2 hdvdG
    have hd : addOrderOf (x - y) = 1 := Nat.dvd_one.mp hdvd1
    have hzero : x - y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hd
    exact sub_eq_zero.mp hzero
  exact hinj.bijective_of_finite
