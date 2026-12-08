import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsPosetRealizer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# abelian_group_torsion_of_subgroup_poset_dimension_finite

Topic: combinatorics   Node: 178580d6bf77

Provenance: formalization of a published result. Source: arXiv:2612.07407 Sec. 4 -- Finite-Dimensional Posets

Let A be an abelian additive group. If the subgroup lattice of A, ordered by inclusion, has finite Dushnik-Miller dimension (there exist a natural number d and d linear orders on AddSubgroup A realizing the inclusion order), then A is a torsion group (every element of A has finite order).
-/

lemma abelian_group_torsion_of_subgroup_poset_dimension_finite_standard_example_card_le
    {α : Type*} [LE α] {ι : Type*} [Fintype ι]
    {d : ℕ} (R : Fin d → LinearOrder α) (hR : is_poset_realizer (· ≤ ·) R)
    (v u : ι → α)
    (h_not_le : ∀ s, ¬ (v s ≤ u s))
    (h_le_of_ne : ∀ s t, s ≠ t → v s ≤ u t) :
    Fintype.card ι ≤ d := by
  classical
  have h_ex_i : ∀ s : ι, ∃ i : Fin d, ¬ (R i).le (v s) (u s) := by
    intro s
    by_contra hcon
    have hall : ∀ i, (R i).le (v s) (u s) := by
      intro i
      by_contra hi
      exact hcon ⟨i, hi⟩
    have : v s ≤ u s := (hR (v s) (u s)).mpr hall
    exact h_not_le s this
  choose f hf using h_ex_i
  have hf_inj : Function.Injective f := by
    intro s t hst
    by_contra h_ne
    have h1 := hf s
    have h2 := hf t
    rw [hst] at h1
    set lo := R (f t)
    have h_le1 : (v s ≤ u t) := h_le_of_ne s t h_ne
    have h_le2 : (v t ≤ u s) := h_le_of_ne t s (Ne.symm h_ne)
    have h_R_le1 : lo.le (v s) (u t) := (hR (v s) (u t)).mp h_le1 (f t)
    have h_R_le2 : lo.le (v t) (u s) := (hR (v t) (u s)).mp h_le2 (f t)
    have h_u_v : lo.le (u s) (v s) := by
      rcases lo.le_total (u s) (v s) with h | h
      · exact h
      · exact False.elim (h1 h)
    have h_ut_vt : lo.le (u t) (v t) := by
      rcases lo.le_total (u t) (v t) with h | h
      · exact h
      · exact False.elim (h2 h)
    have h_u_ut : lo.le (u s) (u t) := lo.le_trans (u s) (v s) (u t) h_u_v h_R_le1
    have h_ut_u : lo.le (u t) (u s) := lo.le_trans (u t) (v t) (u s) h_ut_vt h_R_le2
    have h_eq : u s = u t := lo.le_antisymm (u s) (u t) h_u_ut h_ut_u
    rw [h_eq] at h1
    exact h1 h_R_le1
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin] at hcard
  exact hcard

lemma abelian_group_torsion_of_subgroup_poset_dimension_finite_zmultiples_le_zmultiples_iff
    {A : Type*} [AddCommGroup A] (x : A) (hx : ¬ IsOfFinAddOrder x) (a b : ℕ) :
    AddSubgroup.zmultiples ((a : ℤ) • x) ≤ AddSubgroup.zmultiples ((b : ℤ) • x) ↔ b ∣ a := by
  rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((k * (b : ℤ) - (a : ℤ)) • x) = 0 := by
      rw [sub_zsmul, mul_zsmul, hk, add_neg_cancel]
    have h2 : k * (b : ℤ) - (a : ℤ) = 0 := by
      by_contra hn
      apply hx
      rw [isOfFinAddOrder_iff_zsmul_eq_zero]
      exact ⟨k * (b : ℤ) - (a : ℤ), hn, h1⟩
    have h3 : (a : ℤ) = k * (b : ℤ) := by linarith
    have h4 : (b : ℤ) ∣ (a : ℤ) := ⟨k, by rw [h3, mul_comm]⟩
    exact Int.natCast_dvd_natCast.mp h4
  · rintro ⟨c, rfl⟩
    use c
    rw [Nat.cast_mul, mul_comm, mul_zsmul]

/-- If the subgroup lattice of an abelian group has finite Dushnik-Miller dimension, then the group is a torsion group. -/
theorem abelian_group_torsion_of_subgroup_poset_dimension_finite (A : Type*) [AddCommGroup A]
    (h_dim : ∃ (d : ℕ) (R : Fin d → LinearOrder (AddSubgroup A)), is_poset_realizer (· ≤ ·) R) :
    IsAddTorsion A := by
  obtain ⟨d, R, hR⟩ := h_dim
  intro x
  by_contra hx
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq Nat.infinite_setOfPred_prime (d + 1)
  have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => hS_sub hp
  let ι := {p // p ∈ S}
  let v (s : ι) : AddSubgroup A :=
    AddSubgroup.zmultiples ((((S.erase s.1).prod id : ℕ) : ℤ) • x)
  let u (s : ι) : AddSubgroup A :=
    AddSubgroup.zmultiples ((s.1 : ℤ) • x)
  have h_not_le : ∀ s : ι, ¬ (v s ≤ u s) := by
    intro s
    rw [abelian_group_torsion_of_subgroup_poset_dimension_finite_zmultiples_le_zmultiples_iff x hx]
    have hs_prime : Prime s.1 := Nat.Prime.prime (hS_prime s.1 s.2)
    rw [Prime.dvd_finsetProd_iff hs_prime]
    rintro ⟨a, ha, hdiv⟩
    rw [Finset.mem_erase] at ha
    have ha_prime : Nat.Prime a := hS_prime a ha.2
    have h_eq : s.1 = a :=
      ((Nat.Prime.dvd_iff_eq ha_prime (Nat.Prime.ne_one (hS_prime s.1 s.2))).mp hdiv).symm
    exact ha.1 h_eq.symm
  have h_le_of_ne : ∀ s t : ι, s ≠ t → v s ≤ u t := by
    intro s t hst
    rw [abelian_group_torsion_of_subgroup_poset_dimension_finite_zmultiples_le_zmultiples_iff x hx]
    apply Finset.dvd_prod_of_mem id
    rw [Finset.mem_erase]
    refine ⟨?_, t.2⟩
    intro h
    apply hst
    exact Subtype.ext h.symm
  have h_card_le :=
    abelian_group_torsion_of_subgroup_poset_dimension_finite_standard_example_card_le
      R hR v u h_not_le h_le_of_ne
  rw [Fintype.card_coe, hS_card] at h_card_le
  exact Nat.not_succ_le_self d h_card_le
