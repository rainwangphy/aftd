import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_ok_of_value

Topic: fair_division   Node: 7abfecff2ee3

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

A bundle is pairwise maximin satisfactory toward a disjoint bundle of no larger additive value.
-/

set_option maxHeartbeats 2000000
open Finset
namespace E3130
abbrev Goods (m : ℕ) := Finset (Fin m)
def part {n m : ℕ} (x : Fin n → Goods m) :=
  (∀ a b, a ≠ b → Disjoint (x a) (x b)) ∧ univ.biUnion x = univ
noncomputable abbrev worth {m : ℕ} (v : Fin m → ℝ) := additive_valuation v
def ok {m : ℕ} (v : Fin m → ℝ) (A B : Goods m) :=
  pairwise_maximin_share (worth v) (A ∪ B) ≤ worth v A
def takes {n m : ℕ} (u : Fin n → Fin m → ℝ) (i : Fin n) (b : Goods m) :=
  ∃ x : Fin n → Goods m, part x ∧ ∃ a, x a = b ∧ ∀ j, ok (u i) b (x j)
end E3130
open E3130

theorem epmms_ok_of_value {m : ℕ} (v : Fin m → ℝ) (A B : Goods m) (h : worth v B ≤ worth v A)
    (hd : Disjoint A B) : ok v A B := by
  unfold ok pairwise_maximin_share
  haveI : Nonempty {T : Goods m // T ⊆ A ∪ B} := ⟨⟨∅,empty_subset _⟩⟩
  apply ciSup_le
  intro T
  have hs := sum_sdiff (f:=v) T.property
  rw [sum_union hd] at hs
  change min (∑ i ∈ T.val, v i) (∑ i ∈ (A ∪ B) \ T.val, v i) ≤ ∑ i ∈ A, v i
  unfold worth additive_valuation at h
  rcases le_total (∑ i ∈ T.val, v i) (∑ i ∈ A, v i) with e|e
  · exact le_trans (min_le_left _ _) e
  · exact le_trans (min_le_right _ _) (by linarith)
