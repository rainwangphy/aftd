import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.IsTwoInducedTreePartition
import AFTD.Kb.Tcs.MarkedSubdivisionZeroSetForcesTwoTrees
import AFTD.Kb.Tcs.MarkedSubdivisionZeroSetInjective

/-!
# marked_subdivision_tree_injection

Topic: graphs   Node: e12da3d64415

Provenance: original. Related work: OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph of minimum degree at least three and mark two distinct vertices u,v. Subdivide every edge once and add uv. Fix arbitrary nonzero real weights on the edges. Among invertible real symmetric matrices with these off-diagonals and zero inverse diagonal, the map recording the zero subdivision diagonals is an injection into the internal edge sets of partitions of H into two induced trees separating the marks.
-/

theorem marked_subdivision_tree_injection
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hd : ∀ i : V, 3 ≤ H.degree i) (u v : V) (huv : u ≠ v)
    (W : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ) (_hw : W.transpose = W)
    (hs : ∀ i j, i ≠ j → (W i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j)) :
    let sol : Set (Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ) :=
      {A | A.transpose = A ∧ IsUnit A ∧ (∀ i j, i ≠ j → A i j = W i j) ∧ ∀ i, A⁻¹ i i = 0}
    let zeros := fun A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ =>
      {e : H.edgeSet | A (.inr e) (.inr e) = 0}
    let inside := fun S : Set V => {e : H.edgeSet |
      (∀ i ∈ (e : Sym2 V), i ∈ S) ∨ (∀ i ∈ (e : Sym2 V), i ∉ S)}
    let parts := {S : Set V | is_two_induced_tree_partition H u v S}
    Set.MapsTo zeros sol (inside '' parts) ∧ Set.InjOn zeros sol := by
  intro sol zeros inside parts
  have pat (A) (h : A ∈ sol) (i j) (ne : i ≠ j) :
      A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j := by
    rw [h.2.2.1 i j ne]
    exact hs i j ne
  constructor
  · intro A h
    have r := marked_subdivision_zero_set_forces_two_trees H u v huv A h.1 (pat A h)
      h.2.1 h.2.2.2 hd
    exact ⟨_, r.1, r.2.symm⟩
  · intro A ha C hc eq
    apply marked_subdivision_zero_set_injective H u v huv A ha.1 (pat A ha) ha.2.1 ha.2.2.2
      C hc.1 (pat C hc) hc.2.1 hc.2.2.2 hd
    · intro i j ne
      exact (ha.2.2.1 i j ne).trans (hc.2.2.1 i j ne).symm
    · intro e
      change e ∈ zeros A ↔ e ∈ zeros C
      rw [eq]
