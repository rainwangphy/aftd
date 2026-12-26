import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeOneCutPhaseBound

/-!
# multislope_sparse_phase_count

Topic: online_algorithms   Node: 2e815fc53743

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate was also obtained in Theorem 1.4 of https://research.luminaryoddities.org/LO-2026-0497/v/1 (doi:10.5281/zenodo.25029969). This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

Take J≥1, M=100000000 J and any finite D with fewer than J points in [floor(x),floor(x)+2). On at least a quarter of the M unit phases every d at most the next endpoint with d in D or d at most x has max(x,d) at least 10000/M below that endpoint.
-/

namespace SkiBins
open Finset

noncomputable def near (D : Finset ℝ) (s : ℤ) : Finset ℝ :=
  D.filter (fun d => (s : ℝ) ≤ d ∧ d < (s:ℝ)+2)

lemma near_index {s : ℤ} {d : ℝ} (hd : (s : ℝ) ≤ d ∧ d < (s:ℝ)+2) :
    s = ⌊d⌋ ∨ s = ⌊d⌋ - 1 := by
  have hlo : s ≤ ⌊d⌋ := Int.le_floor.mpr hd.1
  have hup : ⌊d⌋ < s + 2 := Int.floor_lt.mpr (by push_cast; exact hd.2)
  omega

theorem cover (D : Finset ℝ) (J : ℕ) (hJ : 0 < J) :
    ∃ S : Finset ℤ, S.card * J ≤ 2 * D.card ∧ ∀ s : ℤ, s ∉ S → (near D s).card < J := by
  let T := D.image (fun d => ⌊d⌋) ∪ D.image (fun d => ⌊d⌋ - 1)
  let S := T.filter fun s => J ≤ (near D s).card
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card * J = ∑ _ ∈ S, J := by simp
      _ ≤ ∑ s ∈ S, (near D s).card :=
        sum_le_sum fun _ hs => (mem_filter.mp hs).2
      _ = ∑ d ∈ D, (S.filter (fun s : ℤ => (s:ℝ) ≤ d ∧ d < (s:ℝ)+2)).card := by
        simp only [near, card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ D, 2 := by
        refine sum_le_sum fun d _ => ?_
        have hsub : S.filter (fun s : ℤ => (s:ℝ) ≤ d ∧ d < (s:ℝ)+2) ⊆ {⌊d⌋, ⌊d⌋ - 1} := by
          intro s hs
          simpa only [mem_insert, mem_singleton] using near_index (mem_filter.mp hs).2
        exact (card_le_card hsub).trans (by simp [show ⌊d⌋ ≠ ⌊d⌋ - 1 by omega])
      _ = 2 * D.card := by simp [Nat.mul_comm]
  intro s hs
  by_contra! h
  obtain ⟨d,hd⟩ := card_pos.mp (hJ.trans_le h)
  obtain ⟨hd',hb⟩ := mem_filter.mp hd
  apply hs
  refine mem_filter.mpr ⟨mem_union.mpr ?_,h⟩
  rcases near_index hb with h₁|h₂
  · exact Or.inl (mem_image.mpr ⟨d,hd',h₁.symm⟩)
  exact Or.inr (mem_image.mpr ⟨d,hd',h₂.symm⟩)

end SkiBins

namespace SkiBins

theorem rank_prefix {M : ℕ} (r : Equiv.Perm (Fin M)) :
    (Finset.univ.filter fun i => (r i).val < M / 2).card = M / 2 := by
  apply Eq.trans _ (Finset.card_range (M / 2))
  refine Finset.card_bij (fun i _ => (r i).val) ?_ ?_ ?_
  · exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => r.injective (Fin.ext h)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    let t : Fin M := ⟨j, by omega⟩
    refine ⟨r.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [t] using hj'
    · simp [t]

theorem short_window {M : ℕ} (hM : 0 < (M:ℝ)) (r : Equiv.Perm (Fin M)) (x : ℝ)
    (y : Fin M → ℝ)
    (hr : ∀ i, (r i:ℝ) ≤ (x+1-y i) * M ∧ (x+1-y i) * M < (r i:ℝ) + 1) (d : ℝ) :
    (Finset.univ.filter fun i => d ≤ y i ∧ y i < d + 10000 / M).card ≤ 10001 := by
  let B := Finset.univ.filter fun i => d ≤ y i ∧ y i < d + 10000 / M
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨j,hj,hmin⟩ := B.exists_min_image (fun i => (r i).val) hn
  apply le_trans _ (show (Finset.Ico (r j).val ((r j).val + 10001)).card ≤ 10001 by
    rw [Nat.card_Ico]; omega)
  refine Finset.card_le_card_of_injOn (fun i => (r i).val) ?_
    (fun _ _ _ _ h => r.injective (Fin.ext h))
  intro i hi
  refine Finset.mem_Ico.mpr ⟨hmin i hi,?_⟩
  have hi' : d ≤ y i := (Finset.mem_filter.mp hi).2.1
  have hj' : y j < d + 10000 / M := (Finset.mem_filter.mp hj).2.2
  have h : (r i:ℝ) < (r j:ℝ) + 10001 := by
    linarith only [(hr i).1, (hr j).2, mul_le_mul_of_nonneg_right hi' hM.le,
      (lt_div_iff₀ hM).mp (sub_lt_iff_lt_add'.mpr hj')]
  exact_mod_cast h

theorem survivors {J M : ℕ} (hJ : 0 < J) (hM : M = 100000000 * J)
    (D : Finset ℝ) (x : ℝ) (hd : (near D ⌊x⌋).card < J) (k : Fin M → ℤ)
    (hk : ∀ i, SkiPhase.grid M 0 0 i (k i) ≤ x ∧ x < SkiPhase.grid M 0 0 i (k i+1)) :
    ∃ G : Finset (Fin M), M ≤ 4 * G.card ∧ ∀ i ∈ G, ∀ d : ℝ, (d ∈ D ∨ d ≤ x) →
      d ≤ SkiPhase.grid M 0 0 i (k i+1) →
      max x d + 10000/(M:ℝ) ≤ SkiPhase.grid M 0 0 i (k i+1) := by
  have hM0 : 0 < M := by omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM0
  have hb : 100000000 ≤ (M:ℝ) := by exact_mod_cast (show 100000000 ≤ M by omega)
  let y := fun i => SkiPhase.grid M 0 0 i (k i+1)
  have hy (i) : y i = (k i:ℝ) + (i:ℝ)/M + 1 := by
    simp [y, SkiPhase.grid, add_right_comm (k i:ℝ) 1]
  have hki (i) : 0 + 1 * ((k i:ℝ) + (i:ℝ) / M) ≤ x ∧
      x < 0 + 1 * ((k i:ℝ) + (i:ℝ) / M + 1) := by
    simpa [SkiPhase.grid, add_right_comm (k i:ℝ) 1] using hk i
  obtain ⟨r, hr⟩ := SkiPhase.ranking hM0 one_pos k hki
  have he (i) : (r i:ℝ) ≤ (x+1-y i) * M ∧ (x+1-y i) * M < (r i:ℝ) + 1 := by
    rw [hy, add_sub_add_right_eq_sub]
    simpa using hr i
  let A := Finset.univ.filter fun i => (r i).val < M / 2
  let B := fun d : ℝ => Finset.univ.filter fun i => d ≤ y i ∧ y i < d + 10000 / M
  let R := (near D ⌊x⌋).biUnion B
  have ha : A.card = M / 2 := rank_prefix r
  have hc : R.card ≤ (near D ⌊x⌋).card * 10001 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun d _ => short_window hm r x y he d
  refine ⟨A \ R, by have := Finset.le_card_sdiff R A; omega, ?_⟩
  intro i hi d hd' hdy
  change d ≤ y i at hdy
  change max x d + _ ≤ y i
  have ⟨hiA,hiR⟩ := Finset.mem_sdiff.mp hi
  have hi' : (r i).val < M / 2 := (Finset.mem_filter.mp hiA).2
  have hri : (2:ℝ) * ((r i:ℝ) + 1) ≤ M :=
    by exact_mod_cast (show 2 * ((r i).val + 1) ≤ M by omega)
  have hxy : x + 10000 / (M:ℝ) ≤ y i := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hm]
    linarith only [hri, (he i).2, hb]
  rcases le_or_gt d x with hs|hs
  · simpa [max_eq_left hs] using hxy
  rw [max_eq_right hs.le]
  by_contra! h
  apply hiR
  have hy' : y i ≤ x + 1 := by
    rw [hy]
    linarith [(hki i).1]
  have hdnear : d ∈ near D ⌊x⌋ := by
    refine Finset.mem_filter.mpr ⟨hd'.resolve_right hs.not_ge, (Int.floor_le x).trans hs.le, ?_⟩
    linarith [Int.lt_floor_add_one x]
  exact Finset.mem_biUnion.mpr ⟨d, hdnear, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdy, h⟩⟩

end SkiBins

theorem multislope_sparse_phase_count {J M : ℕ} (hJ : 0 < J) (hM : M = 100000000 * J)
    (D : Finset ℝ) (x : ℝ) (hd : (SkiBins.near D ⌊x⌋).card < J) (k : Fin M → ℤ)
    (hk : ∀ i, SkiPhase.grid M 0 0 i (k i) ≤ x ∧ x < SkiPhase.grid M 0 0 i (k i+1)) :
    ∃ G : Finset (Fin M), M ≤ 4 * G.card ∧ ∀ i ∈ G, ∀ d : ℝ, (d ∈ D ∨ d ≤ x) →
      d ≤ SkiPhase.grid M 0 0 i (k i+1) →
      max x d + 10000/(M:ℝ) ≤ SkiPhase.grid M 0 0 i (k i+1) := by
  exact SkiBins.survivors hJ hM D x hd k hk
