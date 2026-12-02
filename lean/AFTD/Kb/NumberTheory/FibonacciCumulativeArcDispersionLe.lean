import AFTD.Prelude
import AFTD.Kb.NumberTheory.MinCumulativeArcDispersion
import AFTD.Kb.NumberTheory.CumulativeArcDispersion

/-!
# fibonacci_cumulative_arc_dispersion_le

Topic: elementary_number_theory   Node: 3971f074cbb5

Provenance: helper lemma. arXiv:2611.40197 Sec. 9, Open question 3

For every natural number n ≥ 3, the minimal cumulative circular arc-length dispersion min_cumulative_arc_dispersion (Nat.fib n) is less than or equal to cumulative_arc_dispersion (Nat.fib n) (Nat.fib (n - 1)).
-/

/-- The minimal dispersion m(F_n) is at most Phi(F_n, F_{n-1}) for any n >= 3. -/
theorem fibonacci_cumulative_arc_dispersion_le (n : ℕ) (hn : 3 ≤ n) :
    min_cumulative_arc_dispersion (Nat.fib n) ≤
      cumulative_arc_dispersion (Nat.fib n) (Nat.fib (n - 1)) := by
  have hp : 2 ≤ Nat.fib n := by
    have h3 : Nat.fib 3 ≤ Nat.fib n := Nat.fib_mono hn
    have hfib3 : Nat.fib 3 = 2 := rfl
    omega
  have : NeZero (Nat.fib n) := ⟨by omega⟩
  have hcop : (Nat.fib (n - 1)).Coprime (Nat.fib n) := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [this]
    exact Nat.fib_coprime_fib_succ (n - 1)
  unfold min_cumulative_arc_dispersion
  rw [dif_pos hp]
  let u : (ZMod (Nat.fib n))ˣ := ZMod.unitOfCoprime (Nat.fib (n - 1)) hcop
  have hu : (u : ZMod (Nat.fib n)) = (Nat.fib (n - 1) : ZMod (Nat.fib n)) :=
    ZMod.coe_unitOfCoprime (Nat.fib (n - 1)) hcop
  have hmem : cumulative_arc_dispersion (Nat.fib n) (Nat.fib (n - 1) : ZMod (Nat.fib n)) ∈
      Finset.image (fun (r : (ZMod (Nat.fib n))ˣ) => cumulative_arc_dispersion (Nat.fib n) (r : ZMod (Nat.fib n))) Finset.univ := by
    rw [Finset.mem_image]
    exact ⟨u, Finset.mem_univ u, congrArg _ hu⟩
  exact Finset.min'_le _ _ hmem
