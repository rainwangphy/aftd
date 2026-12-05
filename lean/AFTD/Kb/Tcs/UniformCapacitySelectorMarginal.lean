import AFTD.Prelude
import AFTD.Kb.Tcs.UniformCapacitySelectorWeight

/-!
# uniform_capacity_selector_marginal

Topic: online_algorithms   Node: 7674ddd860bd

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

A given active item survives uniform truncation with conditional probability min(k,|R|)/|R|.
-/

open Finset

theorem uniform_capacity_selector_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 1≤ k) (R : Finset V) (i : V) (hi : i∈R) :
    (∑ S ∈ univ.filter (fun S : Finset V => i∈S),uniform_capacity_selector_weight k R S)=
      (min k R.card:ℕ)/(R.card:ℝ) := by
  classical
  let j := min k R.card
  let P := R.powersetCard j
  have hn : 0<R.card := card_pos.mpr ⟨i,hi⟩
  have hj : 1≤ j := le_min hk hn
  have hden : 0<(R.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (min_le_right k R.card)
  have hc := card_filter_powersetCard_subset ({i} : Finset V) R j (singleton_subset_iff.mpr hi) (by simpa using hj)
  simp only [card_singleton,singleton_subset_iff] at hc
  have hc' : (P.filter (fun S => i∈S)).card=(R.card-1).choose (j-1) := hc
  have sets : (univ.filter (fun S : Finset V => i∈S)).filter (fun S => S∈P) = P.filter (fun S => i∈S) := by
    ext S; simp [and_comm]
  change (∑ S ∈ univ.filter (fun S : Finset V => i∈S), if S∈P then 1/(R.card.choose j:ℝ) else 0)=(j:ℝ)/R.card
  rw [← sum_filter,sets,sum_const,nsmul_eq_mul,hc']
  have h := Nat.choose_mul (n:=R.card) (k:=j) (s:=1) hj
  simp only [Nat.choose_one_right] at h
  have h' : (R.card.choose j:ℝ)*j=(R.card:ℝ)*((R.card-1).choose (j-1):ℝ) := by exact_mod_cast h
  field_simp [hden.ne',show (R.card:ℝ)≠0 by exact_mod_cast hn.ne']
  linarith only [h']
