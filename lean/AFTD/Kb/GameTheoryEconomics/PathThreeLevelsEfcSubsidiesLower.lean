import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfcSubsidiesRealizeSplitConstraints
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsConnectedAllocation
import AFTD.Kb.GameTheoryEconomics.IsPathConnected
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# path_three_levels_efc_subsidies_lower

Topic: fair_division   Node: eb59ffc4c23f

Provenance: original. Related work: OP-4563, IN-3510, related to arXiv:2610.14994. Three-level case including n=2. Compare path_submodular_efc_envy_freeable_lower and path_one_outlier_efc_swap_gap for n at least three, path_efc_envy_freeable_upper and arXiv:2209.01348. Experiment 93691.

For any natural numbers n at least two, c and m with m strictly greater than n times c, some n normalized monotone valuations on the m ordered goods taking only values zero, one and three admit no complete interval allocation that is both EFc and envy-freeable by nonnegative subsidies. Empty intervals are allowed.
-/

open Finset in
/-- For any natural numbers n at least two, c and m with m strictly greater than n times c, some n normalized monotone valuations on the m ordered goods taking only values zero, one and three admit no complete interval allocation that is both EFc and envy-freeable by nonnegative subsidies. Empty intervals are allowed. -/
theorem path_three_levels_efc_subsidies_lower {n m c : ℕ} (hn : 2 ≤ n)
    (h : n*c < m) :
    ∃ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        ∀ S, v i S = 0 ∨ v i S = 1 ∨ v i S = 3) ∧
      ¬ ∃ A : Fin m → Fin n, is_connected_allocation A ∧ allocation_is_efc c v A ∧
        allocation_is_envy_freeable v A := by
  classical
  let b (i : ℕ) (hi : i ≤ n) : Fin m := ⟨i*c,lt_of_le_of_lt (Nat.mul_le_mul_right c hi) h⟩
  let E (i : Fin n) := Icc (b i.val i.isLt.le) (b (i.val+1) i.isLt)
  have size (i : Fin n) : c < (E i).card := by
    simp only [E,Fin.card_Icc,b,Nat.add_mul,one_mul]
    omega
  have cross : ∃ a d, a ≠ d ∧ ∃ x, x ∈ E a ∧ x ∈ E d := by
    refine ⟨⟨0,by omega⟩,⟨1,hn⟩,by intro e; have := congrArg Fin.val e; simp at this,
      b 1 (by omega),?_,?_⟩ <;> simp [E,b,Fin.le_def] <;> omega
  obtain ⟨v,profile,test⟩ := efc_subsidies_realize_split_constraints hn E size cross
  refine ⟨v,profile,?_⟩
  rintro ⟨A,conn,ef,p⟩
  have splitE := (test A).mpr ⟨Equiv.refl _,ef,p⟩
  let f (i : Fin (n+1)) := A (b i.val (by omega))
  have increasing (i j : Fin (n+1)) (l : i.val < j.val) : f i ≠ f j := by
    intro e
    let a : Fin n := ⟨i.val,by omega⟩
    apply splitE a (f i)
    intro x hx
    obtain ⟨u,w⟩ := mem_Icc.mp hx
    apply conn (f i) (b i.val (by omega)) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (b j.val (by omega)) (mem_filter.mpr ⟨mem_univ _,e.symm⟩) x u
    apply w.trans
    change (i.val+1) * c ≤ j.val * c
    exact Nat.mul_le_mul_right c l
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (increasing i j l e).elim
    · exact Fin.ext l
    exact (increasing j i l e.symm).elim
  have bad := Fintype.card_le_of_injective f inj
  simp at bad
