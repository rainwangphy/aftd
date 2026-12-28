import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# alternating_tverberg_sample_changes

Topic: combinatorics   Node: 1b2148355c79

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose a binary sequence admits no increasing alternation of length d+2 starting false. Sample it at strictly increasing indices. Before the next sample, including the endpoints, each nonfinal sample has a true value somewhere in its interval. For any set of false samples twice its cardinality plus an optional unit for a true final sample is at most d+2.
-/

set_option maxHeartbeats 1600000

/-- Suppose a binary sequence admits no increasing alternation of length d+2 starting false. Sample it at strictly increasing indices. Before the next sample, including the endpoints, each nonfinal sample has a true value somewhere in its interval. For any set of false samples twice its cardinality plus an optional unit for a true final sample is at most d+2. -/
theorem alternating_tverberg_sample_changes {n m d : ℕ}
    (P : Fin n → Prop) (u v : Fin (m+1) → Fin n) (hu : StrictMono u)
    (hit : ∀ b, b ≠ Fin.last m → u b ≤ v b ∧ P (v b) ∧ ∀ c, b < c → v b ≤ u c)
    (var : ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) ↔ j.val%2 = 1)
    (Z : Finset (Fin (m+1))) (hZ : ∀ b ∈ Z, ¬ P (u b))
    (δ : ℕ) (hδ : δ ≤ 1) (he : δ = 1 → P (u (Fin.last m))) :
    2 * Z.card + δ ≤ d+2 := by
  by_contra! h
  let q : Fin (d+2) → Fin Z.card := fun j => ⟨j.val/2,by omega⟩
  let b (j : Fin (d+2)) := Z.orderEmbOfFin rfl (q j)
  have hb (j) := Z.orderEmbOfFin_mem rfl (q j)
  have hbad (j) : ¬ P (u (b j)) := hZ _ (hb j)
  have hnext (j : Fin (d+2)) (hj : j.val%2 = 1) : b j ≠ Fin.last m := by
    intro hlast
    by_cases he' : δ = 1
    · exact hbad j (hlast.symm ▸ he he')
    let p : Fin Z.card := ⟨j.val/2+1,by omega⟩
    have hgt : b j < Z.orderEmbOfFin rfl p :=
      (Z.orderEmbOfFin rfl).strictMono (show q j < p from Nat.lt_succ_self _)
    rw [hlast] at hgt
    exact (not_lt.mpr (Fin.le_last _)) hgt
  let f (j : Fin (d+2)) := if j.val%2 = 1 then v (b j) else u (b j)
  have step (j : Fin (d+2)) (hj : j.val%2 = 1) :
      u (b j) < v (b j) ∧ P (v (b j)) := by
    obtain ⟨h₁,h₂,_⟩ := hit (b j) (hnext j hj)
    exact ⟨lt_of_le_of_ne h₁ (fun h => hbad j (h.symm ▸ h₂)),h₂⟩
  have hs : StrictMono f := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hq : i.val/2 = j.val/2
    · have hbij : b i = b j := congrArg (Z.orderEmbOfFin rfl) (show q i = q j from Fin.ext hq)
      have hi : i.val%2 ≠ 1 := by omega
      have hj : j.val%2 = 1 := by omega
      simp only [f, if_neg hi, if_pos hj, hbij]
      exact (step _ hj).1
    have hbij : b i < b j := (Z.orderEmbOfFin rfl).strictMono
      (show q i < q j from Fin.lt_def.mpr (by dsimp [q]; omega))
    have hr : u (b j) ≤ f j := by
      unfold f
      split
      · exact (step _ ‹_›).1.le
      · exact le_rfl
    refine lt_of_lt_of_le ?_ hr
    unfold f
    split
    · have ha := (hit (b i) (hnext i ‹_›)).2
      exact lt_of_le_of_ne (ha.2 _ hbij) (fun heq => hbad j (heq ▸ ha.1))
    · exact hu hbij
  apply var
  refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
  change P (f j) ↔ _
  by_cases hj : j.val%2 = 1
  · simpa only [f,if_pos hj,hj,iff_true] using (step j hj).2
  · simpa only [f,if_neg hj,hj,iff_false] using hbad j
