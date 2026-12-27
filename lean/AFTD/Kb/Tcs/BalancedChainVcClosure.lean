import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcGrowth

/-!
# balanced_chain_vc_closure

Topic: combinatorics   Node: 6ecd0f2c6483

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

The closure of a family under adjoining endpoints and interpolating between any pair by label-order prefixes in one step has VC dimension bounded in terms of the original dimension. Specifically the new sets are A union an initial segment of B, with A and B original members or endpoints.
-/

open Finset in
theorem balanced_chain_vc_closure (r : ℕ) : ∃ s : ℕ, ∀ n : ℕ,
    ∀ F : Finset (Finset (Fin n)), F.vcDim ≤ r →
    ∃ H : Finset (Finset (Fin n)), H.vcDim ≤ s ∧
      ∀ A ∈ insert ∅ (insert univ F), ∀ B ∈ insert ∅ (insert univ F),
        ∀ i : ℕ, A ∪ (B.filter fun x => x.val < i) ∈ H := by
  classical
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (r+r+1)
    (r := (2 : ℝ)) (by norm_num)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ)^(r+r+1) / (2 : ℝ)^m < 1/18 :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  have hlarge (m : ℕ) (hm : s ≤ m) : 9*(m+1)^(r+r+1) < 2^m := by
    have h := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2^(m+1))
      (by norm_num : (0 : ℝ) < 18)).mp (hs (m+1) (by omega))
    rw [one_mul] at h
    have h' : (m+1)^(r+r+1) * 18 < 2^(m+1) := by exact_mod_cast h
    rw [pow_succ 2] at h'
    omega
  refine ⟨s, ?_⟩
  intro n F hr
  let G := insert (∅ : Finset (Fin n)) (insert univ F)
  let H := (univ : Finset (Finset (Fin n))).filter fun S =>
    ∃ A ∈ G, ∃ B ∈ G, ∃ i : ℕ, S = A ∪ (B.filter fun x => x.val < i)
  refine ⟨H, ?_, fun A hA B hB i => mem_filter.mpr
    ⟨mem_univ _, A, hA, B, hB, i, rfl⟩⟩
  unfold vcDim
  apply Finset.sup_le
  intro D hD
  have hsh : H.Shatters D := mem_shatterer.mp hD
  let P := G.image (fun S => S ∩ D)
  let Q := insert 0 (D.image fun x => x.val + 1)
  have hP : P.card ≤ 3*(D.card+1)^r := by
    unfold P G
    rw [image_insert, image_insert]
    have h := balanced_chain_vc_growth F hr D
    have hp : 0 < (D.card+1)^r := by positivity
    exact (card_insert_le _ _).trans
      ((Nat.succ_le_succ (card_insert_le _ _)).trans (by omega))
  have hQ : Q.card ≤ D.card+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  have cut (i : ℕ) : ∃ j ∈ Q, ∀ x ∈ D, x.val < i ↔ x.val < j := by
    let C := D.filter fun x => x.val < i
    by_cases hc : C.Nonempty
    · let a := C.max' hc
      have ha : a ∈ D ∧ a.val < i := mem_filter.mp (C.max'_mem hc)
      refine ⟨a.val+1, mem_insert_of_mem (mem_image_of_mem _ ha.1), ?_⟩
      intro x hx
      constructor
      · intro hi
        have hxa : x ≤ a := C.le_max' x (mem_filter.mpr ⟨hx, hi⟩)
        exact Nat.lt_succ_of_le (Fin.le_def.mp hxa)
      · intro hj
        omega
    · refine ⟨0, mem_insert_self _ _, ?_⟩
      intro x hx
      have hxi : ¬ x.val < i := fun hi => hc ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
      omega
  let f : Finset (Fin n) × Finset (Fin n) × ℕ → Finset (Fin n) :=
    fun z => z.1 ∪ (z.2.1.filter fun x => x.val < z.2.2)
  have hsub : D.powerset ⊆ (P ×ˢ (P ×ˢ Q)).image f := by
    intro X hX
    obtain ⟨S, hS, he⟩ := hsh (mem_powerset.mp hX)
    obtain ⟨A, hA, B, hB, i, rfl⟩ := (mem_filter.mp hS).2
    obtain ⟨j, hj, hj'⟩ := cut i
    refine mem_image.mpr ⟨(A ∩ D, B ∩ D, j), mem_product.mpr
      ⟨mem_image_of_mem _ hA, mem_product.mpr ⟨mem_image_of_mem _ hB, hj⟩⟩, ?_⟩
    rw [← he]
    ext x
    by_cases hx : x ∈ D
    · simp only [f, mem_union, mem_inter, mem_filter, hx, hj' x hx, true_and, and_true]
    · simp [f, hx]
  have hpow : 2^D.card ≤ 9*(D.card+1)^(r+r+1) := by
    calc
      2^D.card = D.powerset.card := (card_powerset D).symm
      _ ≤ (P ×ˢ (P ×ˢ Q)).card := (card_le_card hsub).trans card_image_le
      _ = P.card * (P.card * Q.card) := by rw [card_product, card_product]
      _ ≤ (3*(D.card+1)^r) * ((3*(D.card+1)^r) * (D.card+1)) :=
        Nat.mul_le_mul hP (Nat.mul_le_mul hP hQ)
      _ = 9*(D.card+1)^(r+r+1) := by rw [pow_succ, pow_add]; ring
  by_contra! hgt
  exact (not_lt_of_ge hpow) (hlarge D.card hgt.le)
