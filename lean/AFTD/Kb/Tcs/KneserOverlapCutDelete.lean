import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutSelect
import AFTD.Kb.Tcs.KneserOverlapCutMarginal
import AFTD.Kb.Tcs.KneserOverlapCutCoupling
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_overlap_cut_delete

Topic: combinatorics   Node: a75ef3a62a52

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

On a finite poset of remaining traces, complementary ranks sum to 2k+s−N. Suppose the red sections without and with the last bit are nested, dual and strictly separated by the order. The cut has antitone thresholds A,B on N−1 tail bits with unit drops and complementary sums at least N. Outside two equal-level configurations at red pivots, the bit can be removed from red and absorbed into the cut tail without increasing the sum of misses against the cut and its dual. The new red rule is increasing and self-dual. The new threshold depends only on the old two thresholds.
-/

open Finset in
theorem kneser_overlap_cut_delete {ι : Type*} [Fintype ι] [PartialOrder ι]
    {N k s : ℕ} (hn : 0 < N) (hs : 0 < s)
    (c : ι ≃ ι) (cc : ∀ z, c (c z) = z) (fix : ∀ z, c z ≠ z)
    (r : ι → ℕ) (balance : ∀ z, r z + r (c z) + N = 2*k+s)
    (F G : ι → Prop) [DecidablePred F] [DecidablePred G]
    (nest : ∀ z, F z → G z) (dual : ∀ z, F (c z) ↔ ¬ G z)
    (shift : ∀ x y, x < y → G x → F y)
    (A B : ι → ℕ) (ua : ∀ z, A z ≤ N) (ma : Antitone A) (mb : Antitone B)
    (step₁ : ∀ z, B z ≤ A z) (step₂ : ∀ z, A z ≤ B z+1)
    (safe : ∀ z, N ≤ A z+B (c z))
    (except : ∀ z, ¬ F z → G z → r z ≤ k → r (c z) ≤ k → r (c z) ≤ r z →
      A z = B z → A (c z) = B (c z) → A z = A (c z) →
      let j := k-r z
      let h := k-r (c z)
      (A z = h → 2*h = N → h ≤ s ∨ s = 1) ∧ (j = h → h+A z = N → j ≤ s)) :
    let fee (n j u v : ℕ) := (if j < u then 1 else 0) + (if j+v < n then 1 else 0)
    let base (z : ι) := if k < r z then 0 else
      let j := k-r z
      (if F z then 0 else (N-1).choose j * fee N j (A z) (B (c z))) +
      (if 0 < j ∧ ¬ G z then (N-1).choose (j-1) * fee N (j-1) (B z) (A (c z)) else 0)
    ∃ T : ι → ℕ, Antitone T ∧ (∀ z, A z ≤ T z ∧ T z ≤ B z+1 ∧ T z ≤ N+1) ∧
      (∀ z w, A z = A w → B z = B w → T z = T w) ∧
      ∃ U : ι → Prop, ∃ dec : DecidablePred U,
        Monotone U ∧ (∀ z, F z → U z) ∧ (∀ z, U z → G z) ∧ (∀ z, U (c z) ↔ ¬ U z) ∧
        (∑ z, @ite ℕ (U z) (dec z) 0 (if k < r z then 0 else
          N.choose (k-r z) * fee (N+1) (k-r z) (T z) (T (c z)))) ≤ ∑ z, base z := by
  classical
  intro fee base
  obtain ⟨rev,m,h⟩ := kneser_overlap_cut_coupling (N := N) hs
  let idx (l t : ℕ) := if rev l then N-1-t else t
  let step (l b t : ℕ) := if l = b ∧ idx l t < l then l+1 else l
  let T (t : ℕ) (z : ι) := step (A z) (B z) t
  let D (t : ℕ) (z : ι) := if k < r z then 0 else
    N.choose (k-r z) * fee (N+1) (k-r z) (T t z) (T t (c z))
  have miss (z) (g : ¬ G z) : (∑ t ∈ range N, D t z) ≤ N*base z := by
    by_cases hr : k < r z
    · simp [D,hr]
    have f : ¬ F z := fun w => g (nest z w)
    have u := kneser_overlap_cut_marginal (j := k-r z) hn (step₁ z) (step₂ z)
      (step₁ (c z)) (step₂ (c z)) rev
    simp only [D,base,if_neg hr,if_neg f,g,not_false_eq_true,and_true]
    exact u.le
  have pair (z) (f : ¬ F z) (g : G z) (lz : r (c z) ≤ r z) :
      (∑ t ∈ range N, min (D t z) (D t (c z))) ≤ N*(base z + base (c z)) := by
    by_cases hr : k < r z
    · simp [D,hr]
    have hr' : ¬ k < r (c z) := by omega
    have fc : ¬ F (c z) := fun w => (dual z).mp w g
    have gc : G (c z) := by
      by_contra d
      exact f (by simpa only [cc] using (dual (c z)).mpr d)
    have jh : k-r z + (k-r (c z)) + s = N := by have := balance z; omega
    have b := except z f g (by omega) (by omega) lz
    have saf := safe (c z)
    rw [cc] at saf
    have v := h (k-r z) (k-r (c z)) (A z) (B z) (A (c z)) (B (c z)) jh
      (by omega) (step₁ _) (step₂ _) (step₁ _) (step₂ _) (safe z) saf
      (fun i j e => (b i j e).1) (fun i j e => (b i j e).2)
    simp only [D,base,cc,if_neg hr,if_neg hr',if_neg fc,if_neg f,g,gc,not_true_eq_false,
      and_false,if_false,add_zero]
    exact v
  have both (z) (f : ¬ F z) (g : G z) :
      (∑ t ∈ range N, min (D t z) (D t (c z))) ≤ N*(base z + base (c z)) := by
    rcases le_total (r (c z)) (r z) with l|l
    · exact pair z f g l
    have fc : ¬ F (c z) := fun w => (dual z).mp w g
    have gc : G (c z) := by
      by_contra d
      exact f (by simpa only [cc] using (dual (c z)).mpr d)
    have e := pair _ fc gc (by rwa [cc])
    rw [cc,add_comm (base (c z))] at e
    simpa only [min_comm] using e
  obtain ⟨t,_,U,dec,win⟩ := kneser_overlap_cut_select hn c cc fix F G nest dual shift base D miss both
  refine ⟨T t,?_,?_,?_,U,dec,win⟩
  · intro z w sub
    exact m _ _ _ _ _ (step₁ w) (step₁ z) (ma sub) (mb sub)
  · intro z
    have lim := step₂ z
    have bound := ua z
    unfold T step
    split_ifs <;> omega
  · intro z w ea eb
    unfold T
    rw [ea,eb]
