import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_three_interested

Topic: fair_division   Node: 2e9d7c576404

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4. The sparse-interest version extends the two-owner half-share guarantee for graphical valuations in arXiv:2506.20317 Theorem 11.

Let n be a positive number of agents and m a natural number of indivisible goods. Suppose every agent has a normalized, monotone, subadditive real valuation on subsets of the goods. Assume that for each good at most three agents assign strictly positive value to its singleton. Then there is a complete assignment of goods to agents giving each agent at least half their ordinary n-way maximin share.
-/

theorem subadditive_half_mms_three_interested {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (sparse : ∀ z, (Finset.univ.filter fun i => 0 < v i {z}).card ≤ 3) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have best (i : Fin n) : ∃ P : Fin m → Fin n,
      ∀ j, maximin_share (v i) n ≤ v i (bundle_of P j) := by
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin n => ⨅ j, v i (bundle_of Q j))
    refine ⟨P,fun j => ?_⟩
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  choose P hp using best
  have zero (i : Fin n) (S : Finset (Fin m)) (h : ∀ z ∈ S, ¬ 0 < v i {z}) : v i S ≤ 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hv i).1.le
    | @insert z S _ ih =>
      have t := (hv i).2.2 {z} S
      rw [Finset.singleton_union] at t
      exact t.trans (add_nonpos (le_of_not_gt (h z (Finset.mem_insert_self _ _)))
        (ih (fun u q => h u (Finset.mem_insert_of_mem q))))
  have trim (i : Fin n) (S : Finset (Fin m)) : v i S ≤ v i (S.filter fun z => 0 < v i {z}) := by
    have t := (hv i).2.2 (S.filter fun z => 0 < v i {z}) (S.filter fun z => ¬ 0 < v i {z})
    rw [Finset.filter_union_filter_not_eq] at t
    exact t.trans (add_le_of_nonpos_right (zero i _ (fun z h => (Finset.mem_filter.mp h).2)))
  let C (l : Fin n × Fin n) := (bundle_of (P l.1) l.2).filter fun z => 0 < v l.1 {z}
  apply subadditive_half_mms_three_occurrences hn v hv C (fun l => (hp l.1 l.2).trans (trim _ _))
  intro z
  let T := Finset.univ.filter fun i => 0 < v i {z}
  have b : T.card ≤ n := by simpa using Finset.card_le_univ T
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (le_min b (sparse z))
  · intro l h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩
  rintro ⟨i,j⟩ h ⟨k,r⟩ t e
  change i=k at e
  subst k
  have a : P i z = j := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1).2
  have q : P i z = r := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp t).2).1).2
  exact Prod.ext rfl (a.symm.trans q)
