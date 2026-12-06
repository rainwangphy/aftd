import AFTD.Prelude
import AFTD.Kb.Tcs.FixedTreeAntichainOrbitSeparation

/-!
# hierarchy_antichain_tip_degree

Topic: graphs   Node: eb8abae5d993

Provenance: helper lemma. Antichain separating invariants for the fixed-core question in arXiv:2612.02091v1; compare https://doi.org/10.1093/qmathj/50.1.93.

Every recursively selected antichain monomial on a fixed indexed rooted tree has total degree at most the number of its terminal tips. A vertex with no children contributes one tip.
-/

open Finset SimpleGraph MvPolynomial
open scoped Pointwise Classical

def hierarchyTipCount {V : Type*} : (h : ℕ) → hierarchySites V h → ℕ
  | 0,_ => 1
  | h+1,s => max 1 (s.2.map (hierarchyTipCount h)).sum

open Finset SimpleGraph in
theorem hierarchy_antichain_tip_degree {V : Type*} (h : ℕ) (s : hierarchySites V h)
    (p : MvPolynomial V ℚ) (hp : p ∈ hierarchyAntichainMonomials h s) :
    p.totalDegree ≤ hierarchyTipCount h s := by
  induction h generalizing p with
  | zero =>
    rcases hp with rfl | he
    · simp [hierarchyTipCount]
    · change p = X s at he
      rw [he]; exact (MvPolynomial.totalDegree_X (R := ℚ) (s : V)).le
  | succ h ih =>
    rcases hp with he | hf
    · change p = X s.1 at he
      simp [he,hierarchyTipCount,totalDegree_X]
    · have aux (l : List (hierarchySites V h)) (q : MvPolynomial V ℚ)
          (hq : q ∈ (l.map (hierarchyAntichainMonomials h)).prod) :
          q.totalDegree ≤ (l.map (hierarchyTipCount h)).sum := by
        induction l generalizing q with
        | nil =>
          have he : q = 1 := hq
          simp [he]
        | cons b l il =>
          obtain ⟨a,ha,c,hc,rfl⟩ := hq
          exact le_trans (totalDegree_mul a c) (Nat.add_le_add (ih b a ha) (il c hc))
      exact le_trans (aux s.2 p hf) (le_max_right ..)
