import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_witness_length_mod_four

Topic: combinatorics   Node: d977806e9c78

Provenance: helper lemma. The witness parity observation in https://arxiv.org/html/2612.03291v1.

Every witness window has length congruent to three modulo four.
-/

open Finset

lemma recaman_witness_length_mod_four_nat_mod_four (L : ℕ) (h1 : L % 2 = 1) (h2 : (L * (L - 1) / 2) % 2 = 1) : L % 4 = 3 := by
  have hmod : L % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : L % 4
  · omega
  · exfalso
    have hsub : L - 1 = 4 * (L / 4) := by omega
    have hmul : L * (L - 1) = 2 * (2 * (L / 4) * L) := by
      calc L * (L - 1) = L * (4 * (L / 4)) := by rw [hsub]
      _ = 2 * (2 * (L / 4) * L) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)] at h2
    have heven : (2 * ((L / 4) * L)) % 2 = 0 := by simp [Nat.mul_mod_right]
    have h2' : (2 * ((L / 4) * L)) % 2 = 1 := by
      have : 2 * (L / 4) * L = 2 * ((L / 4) * L) := by ring
      rwa [this] at h2
    omega
  · omega
  · rfl

lemma recaman_witness_length_mod_four_val_mod_two (N : ℕ) (u : Fin (N + 1) → ℤ) (hu : finite_walk N u) (i : Fin (N + 1)) :
    (u i : ZMod 2) = (u 0 : ZMod 2) + (i.val : ZMod 2) := by
  refine Fin.inductionOn i ?_ ?_
  · simp
  · intro j hj
    have hstep : (u j.succ : ZMod 2) = (u j.castSucc : ZMod 2) + 1 := by
      rcases hu j with h | h
      · rw [h]; push_cast; rfl
      · rw [h]
        have h1 : (((u j.castSucc - 1 : ℤ) : ZMod 2)) = (u j.castSucc : ZMod 2) - 1 := by push_cast; rfl
        rw [h1, sub_eq_add_neg]
        have hneg : (-1 : ZMod 2) = 1 := by decide
        rw [hneg]
    rw [hstep, hj]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring

lemma recaman_witness_length_mod_four_sum_ico (N : ℕ) (s : Fin (N + 1)) (t : Fin N) (hs : s < t.castSucc) :
    ∑ i ∈ Ico s t.castSucc, ((i.val : ZMod 2) - (s.val : ZMod 2)) =
    ∑ k ∈ range ((t : ℕ) - (s : ℕ)), (k : ZMod 2) := by
  have ht_val : (t.castSucc : ℕ) = (t : ℕ) := rfl
  have h_bound : ∀ k ∈ range ((t : ℕ) - (s : ℕ)), (s : ℕ) + k < N + 1 := by
    intro k hk
    rw [mem_range] at hk
    have : (t : ℕ) < N + 1 := t.is_lt.trans (Nat.lt_succ_self N)
    omega
  refine sum_bij' (fun a _ => (a : ℕ) - (s : ℕ)) (fun k hk => ⟨(s : ℕ) + k, h_bound k hk⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_Ico] at ha; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; rw [mem_Ico]
    exact ⟨Nat.le_add_right (s : ℕ) k, by show (s : ℕ) + k < (t.castSucc : ℕ); rw [ht_val]; omega⟩
  · intro a ha; rw [mem_Ico] at ha; ext; dsimp; omega
  · intro k hk; dsimp; omega
  · intro a ha; rw [mem_Ico] at ha; have hle : (s : ℕ) ≤ (a : ℕ) := ha.1
    have h1 : (a : ℕ) = (s : ℕ) + ((a : ℕ) - (s : ℕ)) := by omega
    have h2 : (a.val : ZMod 2) = (s.val : ZMod 2) + (((a : ℕ) - (s : ℕ) : ℕ) : ZMod 2) := by
      conv_lhs => rw [h1]
      push_cast
      rfl
    linear_combination h2

theorem recaman_witness_length_mod_four (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (s : Fin (N+1)) (t : Fin N)
    (hw : finite_walk_witness u s t) :
    ((t : ℕ) - (s : ℕ)) % 4 = 3 := by
  have hs_lt : (s : ℕ) < (t : ℕ) := hw.1
  have hu_t := hw.2.1
  have hsum := hw.2.2
  have hu_mod := recaman_witness_length_mod_four_val_mod_two N u hu
  have ht_mod := hu_mod t.castSucc
  have hs_mod := hu_mod s
  have h_eq : ((u t.castSucc : ℤ) : ZMod 2) = (((u s + 1 : ℤ)) : ZMod 2) := by rw [hu_t]
  push_cast at h_eq
  rw [ht_mod, hs_mod] at h_eq
  have ht_val : (t.castSucc : ℕ) = (t : ℕ) := rfl
  rw [ht_val] at h_eq
  have hL1 : ((t : ℕ) - (s : ℕ)) % 2 = 1 := by
    have h_add : (t : ℕ) = (s : ℕ) + ((t : ℕ) - (s : ℕ)) := by omega
    have h_cast : ((t : ℕ) : ZMod 2) = (s : ℕ) + (((t : ℕ) - (s : ℕ) : ℕ) : ZMod 2) := by
      conv_lhs => rw [h_add]
      push_cast
      rfl
    rw [h_cast] at h_eq
    have h1 : ((((t : ℕ) - (s : ℕ) : ℕ) : ZMod 2)) = 1 := by
      linear_combination h_eq
    have := congr_arg ZMod.val h1
    rw [ZMod.val_natCast] at this
    exact this
  have hL2 : (((t : ℕ) - (s : ℕ)) * (((t : ℕ) - (s : ℕ)) - 1) / 2) % 2 = 1 := by
    have h_sum_cast : (((∑ i ∈ Finset.Ico s t.castSucc, (u i - u s) : ℤ)) : ZMod 2) = (((-1 : ℤ)) : ZMod 2) := by
      rw [hsum]
    push_cast at h_sum_cast
    have h_neg : (-1 : ZMod 2) = 1 := by decide
    rw [h_neg] at h_sum_cast
    have h_terms : (∑ i ∈ Finset.Ico s t.castSucc, ((u i : ZMod 2) - (u s : ZMod 2))) =
        ∑ i ∈ Finset.Ico s t.castSucc, ((i.val : ZMod 2) - (s.val : ZMod 2)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hu_mod i, hu_mod s]
      ring
    rw [h_terms] at h_sum_cast
    rw [recaman_witness_length_mod_four_sum_ico N s t hw.1] at h_sum_cast
    rw [← Nat.cast_sum, Finset.sum_range_id] at h_sum_cast
    have := congr_arg ZMod.val h_sum_cast
    rw [ZMod.val_natCast] at this
    exact this
  exact recaman_witness_length_mod_four_nat_mod_four ((t : ℕ) - (s : ℕ)) hL1 hL2
