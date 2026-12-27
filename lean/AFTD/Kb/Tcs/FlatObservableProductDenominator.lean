import AFTD.Prelude

/-!
# flat_observable_product_denominator

Topic: quantum   Node: 35a4ce2b262c

Provenance: helper lemma. OP-4066. Denominator reduction for the projected product matrix. At a single scalar code take R=r+1 and L=(1+t(t+3)−r)R². See experiment 84783.

Let L,R,g,a,b,N be natural numbers, with R positive and L+agR=bR²+g². If L divides NR² then L divides Ng².
-/

lemma flat_observable_product_denominator_coprime {L R g a b N : ℕ}
    (he : L + a * g * R = b * R^2 + g^2) (hcop : g.Coprime R) (hd : L ∣ N * R^2) :
    L ∣ N := by
  have h_cop_L_R : L.Coprime R := by
    apply Nat.eq_one_of_dvd_one
    have hdvd_gcd : L.gcd R ∣ (g^2).gcd R := by
      apply Nat.dvd_gcd
      · have h1 : L.gcd R ∣ L + a * g * R := by
          apply dvd_add (Nat.gcd_dvd_left L R)
          have : L.gcd R ∣ R := Nat.gcd_dvd_right L R
          exact dvd_mul_of_dvd_right this (a * g)
        rw [he] at h1
        have h2 : L.gcd R ∣ b * R^2 := by
          have : L.gcd R ∣ R := Nat.gcd_dvd_right L R
          have : L.gcd R ∣ R^2 := dvd_trans this (dvd_pow_self R (by decide))
          exact dvd_mul_of_dvd_right this b
        exact (Nat.dvd_add_iff_right h2).mpr h1
      · exact Nat.gcd_dvd_right L R
    have hg2_cop : (g^2).Coprime R := Nat.Coprime.pow_left 2 hcop
    rwa [hg2_cop] at hdvd_gcd
  have h_cop_L_R2 : L.Coprime (R^2) := Nat.Coprime.pow_right 2 h_cop_L_R
  exact Nat.Coprime.dvd_of_dvd_mul_right h_cop_L_R2 hd

theorem flat_observable_product_denominator {L R g a b N : ℕ} (hR : 0 < R)
    (he : L + a*g*R = b*R^2 + g^2) (hd : L ∣ N*R^2) :
    L ∣ N*g^2 := by
  have hex := Nat.exists_coprime g R
  set d := g.gcd R
  obtain ⟨g', R', hcop, (hg : g = g' * d), (hR' : R = R' * d)⟩ := hex
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right g hR
  have hd2_pos : 0 < d^2 := by positivity
  rw [hg, hR'] at he
  rw [hR'] at hd
  rw [hg]
  have hdvdL : d^2 ∣ L := by
    have h1 : d^2 ∣ a * (g' * d) * (R' * d) := ⟨a * g' * R', by ring⟩
    have h2 : d^2 ∣ b * (R' * d)^2 + (g' * d)^2 := ⟨b * R'^2 + g'^2, by ring⟩
    rw [← he] at h2
    exact (Nat.dvd_add_iff_left h1).mpr h2
  obtain ⟨L', rfl⟩ := hdvdL
  have he' : L' + a * g' * R' = b * R'^2 + g'^2 := by
    have he_mul : d^2 * (L' + a * g' * R') = d^2 * (b * R'^2 + g'^2) := by
      calc d^2 * (L' + a * g' * R')
        _ = d^2 * L' + a * (g' * d) * (R' * d) := by ring
        _ = b * (R' * d)^2 + (g' * d)^2 := he
        _ = d^2 * (b * R'^2 + g'^2) := by ring
    exact Nat.mul_left_cancel hd2_pos he_mul
  have hd' : L' ∣ N * R'^2 := by
    have hd_mul : d^2 * L' ∣ d^2 * (N * R'^2) := by
      have : N * (R' * d)^2 = d^2 * (N * R'^2) := by ring
      rwa [this] at hd
    exact (Nat.mul_dvd_mul_iff_left hd2_pos).mp hd_mul
  have hdvdN : L' ∣ N := flat_observable_product_denominator_coprime he' hcop hd'
  have hL_dvd_Nd2 : d^2 * L' ∣ d^2 * N := mul_dvd_mul_left (d^2) hdvdN
  have hNd2_dvd : d^2 * N ∣ N * (g' * d)^2 := ⟨g'^2, by ring⟩
  exact dvd_trans hL_dvd_Nd2 hNd2_dvd
