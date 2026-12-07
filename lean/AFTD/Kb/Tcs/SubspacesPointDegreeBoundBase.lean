import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# subspaces_point_degree_bound_base

Topic: combinatorics   Node: a13d52dc43d9

Provenance: helper lemma. arXiv:2612.03583 Lemma 4.1

Let F be a finite field and let E be a vector space over F of dimension 2 * r with 1 ≤ r. Let (V_i)_{i ∈ ι} be a finite family of r-dimensional subspaces of E such that every nonzero vector of E belongs to V_i for at most 1 index i. Then the number of subspaces |ι| is at most |F|^r + 1.
-/

open scoped Classical in
/-- Base case t = 1 of Lemma 4.1: subspaces of dimension r in a space of dimension 2r with pairwise trivial intersection. -/
theorem subspaces_point_degree_bound_base
    {F E ι : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [Fintype ι]
    (r : ℕ) (hr : 1 ≤ r)
    (hE : Module.finrank F E = 2 * r)
    (V : ι → Submodule F E)
    (hdim : ∀ i : ι, Module.finrank F (V i) = r)
    (hdeg : ∀ x : E, x ≠ 0 → (Finset.filter (fun i => x ∈ V i) Finset.univ).card ≤ 1) :
    Fintype.card ι ≤ Fintype.card F ^ r + 1 := by
  have hE_pos : 0 < Module.finrank F E := by omega
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos hE_pos
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite (V i)
  have h_card_E : Fintype.card E = Fintype.card F ^ (2 * r) := by
    rw [@Module.card_eq_pow_finrank F E, hE]
  have h_card_V : ∀ i, Fintype.card (V i) = Fintype.card F ^ r := by
    intro i
    rw [@Module.card_eq_pow_finrank F (V i), hdim i]
  let t : ι → Finset E := fun i => (Finset.filter (fun x => x ∈ V i) Finset.univ).erase 0
  have ht_card : ∀ i, (t i).card = Fintype.card F ^ r - 1 := by
    intro i
    change ((Finset.filter (fun x => x ∈ V i) Finset.univ).erase 0).card = Fintype.card F ^ r - 1
    rw [Finset.card_erase_of_mem, ← Fintype.card_subtype, h_card_V i]
    simp
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint t := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [t, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    rcases hxi with ⟨hx0, hxi⟩
    rcases hxj with ⟨-, hxj⟩
    have h_two : 2 ≤ (Finset.filter (fun k => x ∈ V k) Finset.univ).card := by
      have h_sub : {i, j} ⊆ Finset.filter (fun k => x ∈ V k) Finset.univ := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · simp [hxi]
        · simp [hxj]
      have h_card_le := Finset.card_le_card h_sub
      rw [Finset.card_pair hij] at h_card_le
      exact h_card_le
    have h_one := hdeg x hx0
    omega
  have hsub : ∀ i, t i ⊆ Finset.univ.erase 0 := by
    intro i x hx
    simp only [t, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx.1]
  have h_sum_le : ∑ i : ι, (t i).card ≤ (Finset.univ.erase (0 : E)).card := by
    have h1 : (Finset.univ.biUnion t).card ≤ (Finset.univ.erase (0 : E)).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, hi⟩
      exact hsub i hi
    have h2 : (Finset.univ.biUnion t).card = ∑ i : ι, (t i).card := Finset.card_biUnion hdisj
    linarith
  have h_univ_erase : (Finset.univ.erase (0 : E)).card = Fintype.card F ^ (2 * r) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, h_card_E]
  have h_sum_eq : ∑ i : ι, (t i).card = Fintype.card ι * (Fintype.card F ^ r - 1) := by
    simp_rw [ht_card]
    simp [Finset.card_univ]
  rw [h_sum_eq, h_univ_erase] at h_sum_le
  set q := Fintype.card F
  set A := q ^ r
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hA : 2 ≤ A := by
    have h1 : q ^ 1 ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr
    rw [pow_one] at h1
    omega
  have hA1 : 1 ≤ A := by omega
  have h_alg : (A + 1) * (A - 1) = A ^ 2 - 1 := by
    rw [mul_comm]
    have : 1 ≤ A ^ 2 := by nlinarith
    zify [hA1, this]
    ring
  have h2r : q ^ (2 * r) = A ^ 2 := by
    change q ^ (2 * r) = (q ^ r) ^ 2
    rw [← Nat.pow_mul, mul_comm 2 r]
  rw [h2r, ← h_alg] at h_sum_le
  have h_pos : 0 < A - 1 := by omega
  exact Nat.le_of_mul_le_mul_right h_sum_le h_pos
