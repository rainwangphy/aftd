import AFTD.Prelude
import AFTD.Kb.Tcs.PhiMax
import AFTD.Kb.Tcs.IsMinimalPiCover
import AFTD.Kb.Tcs.PhiFamily

/-!
# op_3924_negation

Topic: combinatorics   Node: 3b79b8f48ee2

Provenance: formalization of a published result. Source: scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:204

It is not true that for all integers p ≥ 3 and k ≥ p, the supremum in ℕ phi_max k p p of minimal (p, p)-covers of k-uniform hypergraphs equals (Nat.choose k p)^2.
-/

open scoped Classical

lemma op_3924_negation_le_sSup_nat_of_ne_zero {s : Set ℕ} {a : ℕ} (ha : a ∈ s) {n : ℕ} (hn : sSup s = n) (hn0 : n ≠ 0) :
    a ≤ n := by
  have h_def : sSup s = if h : ∃ m, ∀ x ∈ s, x ≤ m then Nat.find h else 0 := rfl
  rw [hn] at h_def
  split_ifs at h_def with h
  · have hspec := Nat.find_spec h
    rw [h_def]
    exact hspec a ha
  · contradiction

lemma op_3924_negation_is_minimal_pi_cover_iff {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (p i : ℕ) (C : Finset α) :
    is_minimal_pi_cover F p i C ↔
    C.card = p + i ∧ (∀ e ∈ F, p ≤ (C ∩ e).card) ∧ ∀ x ∈ C, ∃ e ∈ F, ((C.erase x) ∩ e).card < p := by
  constructor
  · intro ⟨hcard, hcov, hmin⟩
    refine ⟨hcard, hcov, fun x hx => ?_⟩
    have hsub : C.erase x ⊂ C := Finset.erase_ssubset hx
    exact hmin (C.erase x) hsub
  · intro ⟨hcard, hcov, hmin⟩
    refine ⟨hcard, hcov, fun C' hC' => ?_⟩
    obtain ⟨x, hxC, hxnot⟩ := Finset.exists_of_ssubset hC'
    obtain ⟨e, heF, he⟩ := hmin x hxC
    refine ⟨e, heF, lt_of_le_of_lt ?_ he⟩
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_inter] at hy ⊢
    rw [Finset.mem_erase]
    exact ⟨⟨fun hyx => hxnot (hyx ▸ hy.1), hC'.1 hy.1⟩, hy.2⟩

def op_3924_negation_is_minimal_pi_cover_fast (F : Finset (Finset ℕ)) (p i : ℕ) (C : Finset ℕ) :
    Decidable (is_minimal_pi_cover F p i C) :=
  decidable_of_iff (C.card = p + i ∧ (∀ e ∈ F, p ≤ (C ∩ e).card) ∧ ∀ x ∈ C, ∃ e ∈ F, ((C.erase x) ∩ e).card < p)
    (op_3924_negation_is_minimal_pi_cover_iff F p i C).symm

def op_3924_negation_phi_family_comp (F : Finset (Finset ℕ)) (p i : ℕ) : ℕ :=
  haveI : DecidablePred (is_minimal_pi_cover F p i) := op_3924_negation_is_minimal_pi_cover_fast F p i
  ((F.biUnion id).powerset.filter (fun C => is_minimal_pi_cover F p i C)).card

lemma op_3924_negation_phi_family_eq_phi_family_comp (F : Finset (Finset ℕ)) (p i : ℕ) :
    phi_family F p i = op_3924_negation_phi_family_comp F p i := by
  unfold phi_family op_3924_negation_phi_family_comp
  congr 1
  exact @Finset.filter_congr_decidable _ _ _ (fun C => Classical.propDecidable _) (op_3924_negation_is_minimal_pi_cover_fast F p i)

def op_3924_negation_F : Finset (Finset ℕ) := { {0, 1, 2, 3, 4}, {0, 1, 5, 6, 7}, {0, 1, 8, 9, 10} }

lemma op_3924_negation_phi_family_val : phi_family op_3924_negation_F 4 4 = 27 := by
  rw [op_3924_negation_phi_family_eq_phi_family_comp]
  decide

lemma op_3924_negation_uniform : ∀ e ∈ op_3924_negation_F, e.card = 5 := by
  decide

/-- Refutation of OP-3924: it is not the case that phi(k, p, p) = binom(k, p)^2 for all p >= 3 and k >= p. -/
theorem op_3924_negation : ¬ (∀ (p : ℕ) (hp : 3 ≤ p) (k : ℕ) (hk : p ≤ k), phi_max k p p = (Nat.choose k p) ^ 2) := by
  intro h
  have h45 : phi_max 5 4 4 = (Nat.choose 5 4) ^ 2 := h 4 (by decide) 5 (by decide)
  have hchoose : (Nat.choose 5 4) ^ 2 = 25 := by decide
  rw [hchoose] at h45
  have hmem : 27 ∈ { n : ℕ | ∃ (F : Finset (Finset ℕ)), (∀ e ∈ F, e.card = 5) ∧ phi_family F 4 4 = n } :=
    ⟨op_3924_negation_F, op_3924_negation_uniform, op_3924_negation_phi_family_val⟩
  have hle : 27 ≤ 25 := op_3924_negation_le_sSup_nat_of_ne_zero hmem h45 (by decide)
  revert hle
  decide
