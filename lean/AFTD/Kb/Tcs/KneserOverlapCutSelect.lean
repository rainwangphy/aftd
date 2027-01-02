import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_cut_select

Topic: combinatorics   Node: 59e2046bcc78

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

On a finite poset let F,G be nested dual sections with the upper at any point forcing the lower at every strictly larger point. Assume never-accepted points keep their old cost on average and each complementary pivot pair has a mean cheaper cost at most its two old costs. For a fixed-point-free complement one common outcome and a monotone self-dual intermediate section then have no larger total cost.
-/

open Finset in
theorem kneser_overlap_cut_select {ι : Type*} [Fintype ι] [PartialOrder ι]
    {N : ℕ} (hn : 0 < N) (c : ι ≃ ι) (cc : ∀ z, c (c z) = z)
    (fix : ∀ z, c z ≠ z)
    (F G : ι → Prop) [DecidablePred F] [DecidablePred G]
    (nest : ∀ z, F z → G z) (dual : ∀ z, F (c z) ↔ ¬ G z)
    (shift : ∀ x y, x < y → G x → F y)
    (base : ι → ℕ) (D : ℕ → ι → ℕ)
    (miss : ∀ z, ¬ G z → (∑ t ∈ range N, D t z) ≤ N*base z)
    (pivot : ∀ z, ¬ F z → G z → (∑ t ∈ range N, min (D t z) (D t (c z))) ≤
      N*(base z + base (c z))) :
    ∃ t ∈ range N, ∃ U : ι → Prop, ∃ dec : DecidablePred U,
      Monotone U ∧ (∀ z, F z → U z) ∧ (∀ z, U z → G z) ∧ (∀ z, U (c z) ↔ ¬ U z) ∧
        (∑ z, @ite ℕ (U z) (dec z) 0 (D t z)) ≤ ∑ z, base z := by
  classical
  let rank := Fintype.equivFin ι
  let better (t : ℕ) (z : ι) := D t (c z) < D t z ∨
    (D t (c z) = D t z ∧ rank (c z) < rank z)
  let U (t : ℕ) (z : ι) := F z ∨ (G z ∧ better t z)
  have incl (t z) : U t z → G z := fun h => h.elim (nest z) And.left
  have ud (t z) : U t (c z) ↔ ¬ U t z := by
    have ne : rank (c z) ≠ rank z := fun e => fix z (rank.injective e)
    have aux : better t (c z) ↔ ¬ better t z := by
      unfold better
      rw [cc]
      rcases ne.lt_or_gt with h|h <;> simp [h,h.asymm] <;> omega
    have d := dual (c z)
    rw [cc] at d
    unfold U
    rw [dual,aux]
    have := nest z
    tauto
  let pay t z := if U t z then 0 else D t z
  have paid t z (h : F z) : pay t z = 0 := if_pos (Or.inl h)
  have unpaid t z (h : ¬ G z) : pay t z = D t z := if_neg (fun h' => h (incl t z h'))
  have pair (z) : (∑ t ∈ range N, (pay t z + pay t (c z))) ≤ N*(base z + base (c z)) := by
    by_cases h : F z
    · have e : ¬ G (c z) := (dual _).mp (by rwa [cc])
      simp only [paid _ _ h,unpaid _ _ e,zero_add]
      exact (miss _ e).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    by_cases f : G z
    · apply le_trans _ (pivot z h f)
      apply sum_le_sum
      intro t _
      unfold pay
      simp only [ud t z]
      by_cases win : U t z
      · have w : D t (c z) ≤ D t z := (win.resolve_left h).2.elim le_of_lt (fun g => g.1.le)
        simp [win,min_eq_right w]
      · have w : D t z ≤ D t (c z) := le_of_not_gt fun lt => win (Or.inr ⟨f,Or.inl lt⟩)
        simp [win,min_eq_left w]
    · have e := (dual _).mpr f
      simp only [unpaid _ _ f,paid _ _ e,add_zero]
      exact (miss _ f).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have flip (w : ι → ℕ) : (∑ z, w (c z)) = ∑ z, w z :=
    Fintype.sum_equiv c _ _ (fun _ => rfl)
  have tot := sum_le_sum (s := univ) (fun z _ => pair z)
  have eq (t) : (∑ z, (pay t z + pay t (c z))) = (∑ z, pay t z)+(∑ z, pay t z) := by
    rw [sum_add_distrib,flip (pay t)]
  rw [sum_comm,← mul_sum,sum_add_distrib (f := base),flip base] at tot
  simp only [eq,sum_add_distrib, mul_add] at tot
  have av : (∑ t ∈ range N, ∑ z, pay t z) ≤ ∑ _t ∈ range N, ∑ z, base z := by
    rw [sum_const,card_range,smul_eq_mul]
    omega
  obtain ⟨t,ht,win⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') av
  refine ⟨t,ht,U t,inferInstance,?_,fun z => Or.inl,incl t,ud t,win⟩
  intro x y l
  change U t x → U t y
  rcases l.eq_or_lt with e|lt
  · rw [e]
    exact id
  exact fun h => Or.inl (shift _ _ lt (incl t x h))
