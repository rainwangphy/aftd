import AFTD.Prelude
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuTwoSplitPrimeCodes

/-!
# lu_medium_split_product

Topic: graphs   Node: 4905fffd46df

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Selecting a product for the coefficient estimate.

Let S consist of monic irreducibles of degrees from a≥2 through z in a finite field, norm at least 100n, with exactly two roots of H(n,K). If t>0 of them occur exactly once in the monic E, one can write E=P R with monic factors and P coprime to X R, deg P from a through tz, exactly 2^t roots modulo P, and every monic prime of P of degree at least a and norm at least 100n.
-/

open Polynomial Finset LUCount LUPoly Classical

lemma lu_medium_split_product_solutions_card_prod {F : Type} [Field F] [Fintype F] {n : ℕ} {K : F}
    (T : Finset F[X]) (hmon : ∀ p ∈ T, (p : F[X]).Monic)
    (hcop : (↑T : Set F[X]).Pairwise (Function.onFun IsCoprime id))
    (hsol : ∀ p ∈ T, (solutions n K p).card = 2) :
    (solutions n K (∏ p ∈ T, p)).card = 2 ^ T.card := by
  induction' T using Finset.induction_on with p T hp IH
  · simp only [prod_empty, card_empty, pow_zero]
    have h := rho_one n K (F := F)
    unfold rho at h
    exact_mod_cast h
  · rw [prod_insert hp, card_insert_of_notMem hp, pow_succ']
    have hp_mon : p.Monic := hmon p (mem_insert_self p T)
    have hT_mon : ∀ q ∈ T, (q : F[X]).Monic := fun q hq => hmon q (mem_insert_of_mem hq)
    have hprod_mon : (∏ q ∈ T, q).Monic := monic_prod_of_monic T id hT_mon
    have hcop' : (↑T : Set F[X]).Pairwise (Function.onFun IsCoprime id) :=
      Set.Pairwise.mono (Finset.coe_subset.mpr (subset_insert p T)) hcop
    have hsol' : ∀ q ∈ T, (solutions n K q).card = 2 := fun q hq => hsol q (mem_insert_of_mem hq)
    have ih := IH hT_mon hcop' hsol'
    have hcop_p_prod : IsCoprime p (∏ q ∈ T, q) := by
      rw [IsCoprime.prod_right_iff]
      intro q hq
      apply hcop (mem_insert_self p T) (mem_insert_of_mem hq)
      rintro rfl
      exact hp hq
    have hmul := rho_mul n K p (∏ q ∈ T, q) hp_mon hprod_mon hcop_p_prod
    unfold rho at hmul
    have hmul_cast : (solutions n K (p * ∏ q ∈ T, q)).card =
        (solutions n K p).card * (solutions n K (∏ q ∈ T, q)).card := by
      exact_mod_cast hmul
    rw [hmul_cast, hsol p (mem_insert_self p T), ih]

open Polynomial Finset LUCount LUPoly Classical in
theorem lu_medium_split_product {F : Type} [Field F] [Fintype F] {K : F} {n a z t : ℕ}
    {E : F[X]} (he : E.Monic) (ha : 2 ≤ a) (ht : 0 < t) (S : Finset F[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card = 2 ∧
      a ≤ p.natDegree ∧ p.natDegree ≤ z ∧ 100*n ≤ Nat.card F^p.natDegree)
    (hz : t ≤ (S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E).card) :
    ∃ P R : F[X], P.Monic ∧ R.Monic ∧ E=P*R ∧ IsCoprime P (X*R) ∧
      a ≤ P.natDegree ∧ P.natDegree ≤ t*z ∧ (solutions n K P).card=2^t ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
        a ≤ p.natDegree ∧ 100*n ≤ Nat.card F^p.natDegree := by
  set S_E := S.filter fun p => p ∣ E ∧ ¬p^2 ∣ E
  obtain ⟨T, hTS, hT_card⟩ := le_card_iff_exists_subset_card.mp hz
  have hT_in_S : ∀ p ∈ T, p ∈ S := fun p hp => (mem_filter.mp (hTS hp)).1
  have hT_dvd_E : ∀ p ∈ T, p ∣ E := fun p hp => (mem_filter.mp (hTS hp)).2.1
  have hT_not_sq : ∀ p ∈ T, ¬p^2 ∣ E := fun p hp => (mem_filter.mp (hTS hp)).2.2
  have hT_prop : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ (solutions n K p).card = 2 ∧
      a ≤ p.natDegree ∧ p.natDegree ≤ z ∧ 100*n ≤ Nat.card F^p.natDegree :=
    fun p hp => hs p (hT_in_S p hp)
  have hT_mon : ∀ p ∈ T, p.Monic := fun p hp => (hT_prop p hp).1
  have hT_irr : ∀ p ∈ T, Irreducible p := fun p hp => (hT_prop p hp).2.1
  have hT_sol : ∀ p ∈ T, (solutions n K p).card = 2 := fun p hp => (hT_prop p hp).2.2.1
  have hT_deg_lo : ∀ p ∈ T, a ≤ p.natDegree := fun p hp => (hT_prop p hp).2.2.2.1
  have hT_deg_hi : ∀ p ∈ T, p.natDegree ≤ z := fun p hp => (hT_prop p hp).2.2.2.2.1
  have hT_norm : ∀ p ∈ T, 100*n ≤ Nat.card F^p.natDegree := fun p hp => (hT_prop p hp).2.2.2.2.2
  have hcop_T : (↑T : Set F[X]).Pairwise (Function.onFun IsCoprime id) := by
    intro p hp q hq hne
    dsimp [Function.onFun]
    have hp_irr := hT_irr p hp
    have hp_mon := hT_mon p hp
    have hq_irr := hT_irr q hq
    have hq_mon := hT_mon q hq
    obtain hcop | hdvd := hp_irr.isCoprime_or_dvd q
    · exact hcop
    · have hass := hp_irr.associated_of_dvd hq_irr hdvd
      have heq := eq_of_monic_of_associated hp_mon hq_mon hass
      contradiction
  set P := ∏ p ∈ T, p
  have hP_mon : P.Monic := monic_prod_of_monic T id hT_mon
  have hP_dvd : P ∣ E := Finset.prod_dvd_of_coprime hcop_T (fun p hp => hT_dvd_E p hp)
  obtain ⟨R, hE_PR⟩ := hP_dvd
  have hR_mon : R.Monic := by
    have h1 : E.leadingCoeff = 1 := he
    have h2 : P.leadingCoeff = 1 := hP_mon
    rw [hE_PR, leadingCoeff_mul, h2, one_mul] at h1
    exact h1
  refine ⟨P, R, hP_mon, hR_mon, hE_PR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsCoprime.mul_right_iff]
    constructor
    · rw [IsCoprime.prod_left_iff]
      intro p hp
      obtain hcop | hdvd := (hT_irr p hp).isCoprime_or_dvd X
      · exact hcop
      · exfalso
        have hd1 : natDegree (X : F[X]) = 1 := natDegree_X
        have hd2 := natDegree_le_of_dvd hdvd X_ne_zero
        rw [hd1] at hd2
        have := hT_deg_lo p hp
        omega
    · rw [IsCoprime.prod_left_iff]
      intro p hp
      obtain hcop | hdvd := (hT_irr p hp).isCoprime_or_dvd R
      · exact hcop
      · exfalso
        have hp_dvd_P : p ∣ P := dvd_prod_of_mem id hp
        have hp2_dvd_E : p^2 ∣ E := by
          rw [pow_two, hE_PR]
          exact mul_dvd_mul hp_dvd_P hdvd
        exact hT_not_sq p hp hp2_dvd_E
  · have hdeg : P.natDegree = ∑ p ∈ T, p.natDegree := natDegree_prod_of_monic T id hT_mon
    rw [hdeg]
    have hne : T.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp only [card_empty] at hT_card
      omega
    obtain ⟨p0, hp0⟩ := hne
    have h1 : a ≤ p0.natDegree := hT_deg_lo p0 hp0
    have h2 : p0.natDegree ≤ ∑ p ∈ T, p.natDegree := single_le_sum (fun _ _ => Nat.zero_le _) hp0
    exact le_trans h1 h2
  · have hdeg : P.natDegree = ∑ p ∈ T, p.natDegree := natDegree_prod_of_monic T id hT_mon
    rw [hdeg]
    have h1 : ∑ p ∈ T, p.natDegree ≤ ∑ p ∈ T, z := sum_le_sum (fun p hp => hT_deg_hi p hp)
    rw [sum_const, nsmul_eq_mul, hT_card] at h1
    exact h1
  · have hsol := lu_medium_split_product_solutions_card_prod T hT_mon hcop_T hT_sol
    rw [hsol, hT_card]
  · intro p hp_mon hp_irr hdvd
    have hp_prime : Prime p := irreducible_iff_prime.mp hp_irr
    obtain ⟨q, hq_mem, hq_dvd⟩ := Prime.exists_mem_finset_dvd hp_prime hdvd
    have hq_irr := hT_irr q hq_mem
    have hq_mon := hT_mon q hq_mem
    have hass := hp_irr.associated_of_dvd hq_irr hq_dvd
    have heq := eq_of_monic_of_associated hp_mon hq_mon hass
    subst heq
    exact ⟨hT_deg_lo p hq_mem, hT_norm p hq_mem⟩
