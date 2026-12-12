import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# borda_arc_defect

Topic: fair_division   Node: fa93db221f7c

Provenance: formalization of a published result. Source: arXiv:2611.41596, Theorem 2.7

The integer-valued function borda_arc_defect parameterized by n, m : ℕ, a picking sequence W : Fin m → Fin n, indices i, j : Fin n, and a proof hj that {t : Fin m | W t = j} is nonempty, defined as (F j : Int) - (F i : Int) - (c d_j : Int) + (total_lambda : Int), where c(t) = m - t.val, F(a) is the sum of c(t) over turns t with W(t) = a, d_j is the maximum turn with W(t) = j, eps(t) is -1 for W(t) = i, 1 for W(t) = j and t ≠ d_j, and 0 otherwise, H(y) is the sum of eps(t) for t ≤ y, lift_gain(g) is the maximum over y ≥ g of H(y) - H(g), and total_lambda is the sum of lift_gain(g) over all third-party turns g with W(g) ≠ i and W(g) ≠ j.
-/

/-- Exact defect of an arc i → j under positive Borda profiles. -/
def borda_arc_defect (n m : ℕ) (W : Fin m → Fin n) (i j : Fin n)
    (hj : (Finset.univ.filter (fun (t : Fin m) => W t = j)).Nonempty) : Int :=
  let c (t : Fin m) : ℕ := m - t.val
  let X (a : Fin n) : Finset (Fin m) := Finset.univ.filter (fun t => W t = a)
  let F (a : Fin n) : ℕ := ∑ t ∈ X a, c t
  let d_j : Fin m := (X j).max' hj
  let eps (t : Fin m) : Int :=
    if W t = i then -1
    else if W t = j ∧ t ≠ d_j then 1
    else 0
  let H (y : Fin m) : Int :=
    ∑ t ∈ Finset.univ.filter (fun t => t ≤ y), eps t
  let lift_gain (g : Fin m) : ℕ :=
    let future : Finset (Fin m) := Finset.univ.filter (fun y => g ≤ y)
    have hfut : future.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, le_refl g⟩⟩
    let diffs := future.image (fun y => H y - H g)
    (diffs.max' (hfut.image _)).toNat
  let total_lambda : ℕ := ∑ g ∈ Finset.univ.filter (fun g => W g ≠ i ∧ W g ≠ j), lift_gain g
  (F j : Int) - (F i : Int) - (c d_j : Int) + (total_lambda : Int)
