import AFTD.Prelude

/-!
# lev_visit_histogram_odd_order_torsion_density

Topic: combinatorics   Node: 612a462fc08b

Provenance: helper lemma. arXiv:2612.33544

For any finite additive commutative group G with odd cardinality |G|, the 2-torsion density |{x ∈ G : 2 • x = 0}| / |G| (cast to ℝ) equals 1 / |G| (cast to ℝ).
-/

/-- In any finite abelian group of odd order, the 2-torsion density d = |{x ∈ G : 2x = 0}|/|G| is exactly 1/|G|. -/
theorem lev_visit_histogram_odd_order_torsion_density
    (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) :
    (((Finset.univ.filter (fun x : G => 2 • x = 0)).card : ℝ) / (Fintype.card G : ℝ)) = 1 / (Fintype.card G : ℝ) := by
  have hzero : ∀ x : G, (2 • x = 0) → x = 0 := by
    intro x hx
    have hdvd2 : addOrderOf x ∣ 2 := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hx
    have hdvdcard : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
    have hcases := Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (addOrderOf x) hdvd2
    cases hcases with
    | inl h1 => exact AddMonoid.addOrderOf_eq_one_iff.mp h1
    | inr h2 =>
        have h2card : 2 ∣ Fintype.card G := by simpa [h2] using hdvdcard
        have hmod : Fintype.card G % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2card
        have hodd' : Fintype.card G % 2 = 1 := Nat.odd_iff.mp hodd
        omega
  have hfilter : (Finset.univ.filter (fun x : G => 2 • x = 0)) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact hzero x
    · intro hx
      rw [hx]
      simp
  rw [hfilter, Finset.card_singleton]
  simp
