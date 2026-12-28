import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FoldSchedule
import AFTD.Kb.Tcs.Op3013TimerRealization
import AFTD.Kb.Tcs.Op3013FoldPositions

/-!
# op_3013_reverse_trio

Topic: automata   Node: 3cff1f3d1f66

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87684. Couples three realizations of op_3013_fold_schedule in the late-marker proof.

Given the synchronized schedules and their three finite realizations, labels separated pairwise by cyclic distance at most 8(3^k−1) in phase, with 8 times 3^k less than a third of the period, have predecessors through any given gap. One of the predecessor trajectories is cold throughout the gap. The bound on phase distances is unchanged for gaps shorter than G/3, and otherwise k increases by one.
-/

open GateWidth.Fold in

theorem op_3013_reverse_trio (m G C : ℕ) (mp : 0 < m) (md : 3 ∣ m)
    (P : ℕ → ℕ → ℕ → ℕ) (pr : Program m G P)
    (σ : ℕ → ℕ → Bool → ℕ) (rs : ∀ h < 3, Realizes m G C (P h) (σ h)) :
    Trio m G C σ := by
  refine ⟨fun h hh => (rs h hh).hot, fun h hh => (rs h hh).wait,
    fun h hh => (rs h hh).bound, fun h hh => (rs h hh).last, ?_⟩
  intro g k z hz dist small
  have prev (h : ℕ) (hh : h < 3) := (rs h hh).prev g (z h) (hz h hh)
  choose! x hx using prev
  refine ⟨x, fun h hh => (hx h hh).1, fun h hh => (hx h hh).2.1, ?_, ?_⟩
  · intro h hh l hl
    have left := hx h hh
    have right := hx l hl
    have shift := circ_add (z := x h/3) (w := x l/3) mp (by omega) (by omega) g
    rw [left.2.2.1, right.2.2.1] at shift
    rw [← shift]
    have d := dist h hh l hl
    by_cases cheap : 3*g < G
    · rw [if_pos cheap, Nat.add_zero,
        pr.2.1 h hh g _ (hz h hh) cheap, pr.2.1 l hl g _ (hz l hl) cheap]
      exact d
    obtain ⟨t, ht, near⟩ := pr.2.2.1 g
    have pay := near_circ ht (hz h hh) (hz l hl) (near h hh _ (hz h hh)) (near l hl _ (hz l hl))
    rw [if_neg cheap, pow_succ]
    omega
  by_cases short : g+m < G
  · exact ⟨0, by omega, (hx 0 (by omega)).2.2.2 (Or.inr short)⟩
  have close (h : ℕ) (hh : h < 3) (l : ℕ) (hl : l < 3) :
      circ m (z h/3) (z l/3) < m/3 := by
    have := dist h hh l hl
    omega
  have cold := some_cold md (hz 0 (by omega)) (hz 1 (by omega)) (hz 2 (by omega))
    (close _ (by omega) _ (by omega)) (close _ (by omega) _ (by omega))
    (close _ (by omega) _ (by omega))
  have useCold (h : ℕ) (hh : h < 3) (hslot : pos m h (m/3) (z h) % 3 ≠ 1) :
      ∀ i < g, m ≤ afterLabel m (σ h) i (x h) := by
    apply (hx h hh).2.2.2
    exact Or.inl (by rwa [pr.2.2.2 h hh _ _ (hz h hh) (le_of_not_gt short)])
  rcases cold with c | c | c
  · exact ⟨0, by omega, useCold 0 (by omega) c⟩
  · exact ⟨1, by omega, useCold 1 (by omega) c⟩
  · exact ⟨2, by omega, useCold 2 (by omega) c⟩
