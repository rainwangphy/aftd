import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth

/-!
# lu_root_inverse_residues

Topic: graphs   Node: 47c1aa6e9e9f

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

For nonzero P and m>deg P there is a finite set S of reduced residues modulo P, each the inverse of some soluble monic of degree m, of size at least |good n K m| divided by q^(m−deg P).
-/

open Polynomial Finset LUCount LUPoly Classical

theorem lu_root_inverse_residues_inv_exists {F : Type} [Field F] [Fintype F] {n m : ℕ} {K : F} {P Q : F[X]}
    (p0 : P ≠ 0) (hm : P.natDegree < m) (hQ : Q ∈ good n K m) :
    ∃ U ∈ small F P.natDegree, P ∣ Q * U - 1 := by
  have hQm : Irreducible Q := (mem_good.mp hQ).2.1
  have hcop : IsCoprime Q P := by
    rw [Irreducible.coprime_iff_not_dvd hQm]
    rintro ⟨k, rfl⟩
    have hk : k ≠ 0 := by rintro rfl; exact p0 (mul_zero Q)
    have hd : (Q * k).natDegree = Q.natDegree + k.natDegree := natDegree_mul (hQm.ne_zero) hk
    have hQd : Q.natDegree = m := (mem_good.mp hQ).2.2.1
    omega
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a % P, ?_, ?_⟩
  · rw [mem_small]
    have hdeg : (a % P).degree < P.degree := EuclideanDomain.mod_lt a p0
    rwa [degree_eq_natDegree p0] at hdeg
  · have hdiv : P ∣ a * Q - 1 := by
      use -b
      calc a * Q - 1 = - (b * P) := by linear_combination hab
      _ = P * -b := by ring
    have hdiff : P ∣ Q * (a % P) - (a * Q) := by
      rw [mul_comm a Q]
      have : Q * (a % P) - Q * a = Q * ((a % P) - a) := by ring
      rw [this]
      apply dvd_mul_of_dvd_right
      have := EuclideanDomain.mod_add_div a P
      have : (a % P) - a = - (P * (a / P)) := by linear_combination this
      rw [this]
      exact dvd_neg.mpr (dvd_mul_right P (a / P))
    have : Q * (a % P) - 1 = (Q * (a % P) - a * Q) + (a * Q - 1) := by ring
    rw [this]
    exact dvd_add hdiff hdiv

open Polynomial Finset LUCount LUPoly Classical in
theorem lu_root_inverse_residues {F : Type} [Field F] [Fintype F] {K : F} {n m : ℕ}
    {P : F[X]} (p0 : P ≠ 0) (hm : P.natDegree < m) :
    ∃ S : Finset F[X], S ⊆ small F P.natDegree ∧
      (good n K m).card ≤ S.card * Nat.card F ^ (m-P.natDegree) ∧
      ∀ U ∈ S, ∃ Q V : F[X], Q.Monic ∧ Q.natDegree=m ∧ P ∣ Q*U-1 ∧
        V.degree < Q.degree ∧ Q ∣ H n K V := by
  let invP (Q : F[X]) : F[X] :=
    if h : Q ∈ good n K m then (lu_root_inverse_residues_inv_exists p0 hm h).choose else 0
  have hinv : ∀ Q ∈ good n K m, invP Q ∈ small F P.natDegree ∧ P ∣ Q * invP Q - 1 := by
    intro Q hQ
    dsimp [invP]
    rw [dif_pos hQ]
    exact (lu_root_inverse_residues_inv_exists p0 hm hQ).choose_spec
  let S := (good n K m).image invP
  use S
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    rcases mem_image.mp hU with ⟨Q, hQ, rfl⟩
    exact (hinv Q hQ).1
  · have hcard := card_le_mul_card_image (good n K m) (Nat.card F ^ (m - P.natDegree)) (f := invP)
    rw [mul_comm] at hcard
    apply hcard
    intro U hU
    have hnonempty : ({Q ∈ good n K m | invP Q = U} : Finset F[X]).Nonempty := by
      rcases mem_image.mp hU with ⟨A, hAg, rfl⟩
      exact ⟨A, mem_filter.mpr ⟨hAg, rfl⟩⟩
    rcases hnonempty with ⟨A, hA⟩
    rw [mem_filter] at hA
    have hAg := hA.1
    have hAu := hA.2
    have hAm : A.Monic := (mem_good.mp hAg).1
    have hAd : A.natDegree = m := (mem_good.mp hAg).2.2.1
    have hAdg : A.degree = (m : WithBot ℕ) := by
      rw [degree_eq_natDegree (Monic.ne_zero hAm), hAd]
    have hAlc : A.leadingCoeff = 1 := hAm
    have hAdiv : P ∣ A * U - 1 := by
      have := (hinv A hAg).2
      rwa [hAu] at this
    have hcop : IsCoprime P U := by
      obtain ⟨k, hk⟩ := hAdiv
      use -k, A
      calc -k * P + A * U = -(P * k) + A * U := by ring
      _ = -(A * U - 1) + A * U := by rw [← hk]
      _ = 1 := by ring
    rw [← small_card F (m - P.natDegree)]
    apply card_le_card_of_injOn (fun Q => (Q - A) / P)
    · intro Q hQ
      dsimp only
      rw [mem_coe, mem_filter] at hQ
      have hQg := hQ.1
      have hQu := hQ.2
      have hQm : Q.Monic := (mem_good.mp hQg).1
      have hQd : Q.natDegree = m := (mem_good.mp hQg).2.2.1
      have hQdg : Q.degree = (m : WithBot ℕ) := by
        rw [degree_eq_natDegree (Monic.ne_zero hQm), hQd]
      have hQlc : Q.leadingCoeff = 1 := hQm
      have hQdiv : P ∣ Q * U - 1 := by
        have := (hinv Q hQg).2
        rwa [hQu] at this
      have hdiv : P ∣ Q - A := by
        have hdiff : P ∣ (Q - A) * U := by
          have : (Q - A) * U = (Q * U - 1) - (A * U - 1) := by ring
          rw [this]
          exact dvd_sub hQdiv hAdiv
        exact IsCoprime.dvd_of_dvd_mul_right hcop hdiff
      have hdeg_lt : (Q - A).degree < (m : WithBot ℕ) := by
        have hdeq : Q.degree = A.degree := by rw [hQdg, hAdg]
        have hqne : Q ≠ 0 := Monic.ne_zero hQm
        have hlceq : Q.leadingCoeff = A.leadingCoeff := by rw [hQlc, hAlc]
        have := degree_sub_lt_left hdeq hqne hlceq
        rwa [hQdg] at this
      rw [mem_coe, mem_small]
      by_cases he : (Q - A) / P = 0
      · rw [he, degree_zero]
        exact WithBot.bot_lt_coe _
      · have h_mul : P * ((Q - A) / P) = Q - A := EuclideanDomain.mul_div_cancel' p0 hdiv
        have hd_mul : (P * ((Q - A) / P)).degree < (m : WithBot ℕ) := by
          rw [h_mul]; exact hdeg_lt
        rw [degree_mul, degree_eq_natDegree p0, degree_eq_natDegree he] at hd_mul
        norm_cast at hd_mul
        rw [degree_eq_natDegree he]
        norm_cast
        omega
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      dsimp only at heq
      rw [mem_coe, mem_filter] at hQ₁ hQ₂
      have hdiv₁ : P ∣ Q₁ - A := by
        have hQdiv : P ∣ Q₁ * U - 1 := by
          have := (hinv Q₁ hQ₁.1).2
          rwa [hQ₁.2] at this
        have hdiff : P ∣ (Q₁ - A) * U := by
          have : (Q₁ - A) * U = (Q₁ * U - 1) - (A * U - 1) := by ring
          rw [this]
          exact dvd_sub hQdiv hAdiv
        exact IsCoprime.dvd_of_dvd_mul_right hcop hdiff
      have hdiv₂ : P ∣ Q₂ - A := by
        have hQdiv : P ∣ Q₂ * U - 1 := by
          have := (hinv Q₂ hQ₂.1).2
          rwa [hQ₂.2] at this
        have hdiff : P ∣ (Q₂ - A) * U := by
          have : (Q₂ - A) * U = (Q₂ * U - 1) - (A * U - 1) := by ring
          rw [this]
          exact dvd_sub hQdiv hAdiv
        exact IsCoprime.dvd_of_dvd_mul_right hcop hdiff
      have hmul : P * ((Q₁ - A) / P) = P * ((Q₂ - A) / P) := by rw [heq]
      rw [EuclideanDomain.mul_div_cancel' p0 hdiv₁, EuclideanDomain.mul_div_cancel' p0 hdiv₂] at hmul
      exact sub_left_inj.mp hmul
  · intro U hU
    rcases mem_image.mp hU with ⟨Q, hQ, rfl⟩
    have hQg := mem_good.mp hQ
    have hQm := hQg.1
    have hQd := hQg.2.2.1
    have hinvQ := (hinv Q hQ).2
    rcases hQg.2.2.2.2 with ⟨V0, hV0⟩
    have q0 : Q ≠ 0 := Monic.ne_zero hQm
    refine ⟨Q, V0 % Q, hQm, hQd, hinvQ, EuclideanDomain.mod_lt V0 q0, ?_⟩
    have hrem : Q ∣ V0 % Q - V0 := by
      have h1 := EuclideanDomain.mod_add_div V0 Q
      have h2 : V0 % Q - V0 = - (Q * (V0 / Q)) := by linear_combination h1
      rw [h2]
      exact dvd_neg.mpr (dvd_mul_right Q (V0 / Q))
    exact H_dvd hV0 hrem
