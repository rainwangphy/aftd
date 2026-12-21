import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.IsTwoInducedTreePartition
import AFTD.Kb.Tcs.MarkedSubdivisionInverseTwoClasses
import AFTD.Kb.Tcs.MarkedSubdivisionSideTree

/-!
# marked_subdivision_zero_set_forces_two_trees

Topic: graphs   Node: ea353fb1e710

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. The old vertices with B[i,u]=0 and their complement induce trees separating u from v. Their internal edges are exactly the zero subdivision diagonals.
-/

theorem marked_subdivision_zero_set_forces_two_trees
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i) :
    let S := {i : V | A⁻¹ (.inl i) (.inl u) = 0}
    is_two_induced_tree_partition H u v S ∧
    {e : H.edgeSet | A (.inr e) (.inr e) = 0} =
      {e : H.edgeSet | (∀ i ∈ (e : Sym2 V), i ∈ S) ∨ (∀ i ∈ (e : Sym2 V), i ∉ S)} := by
  intro S
  obtain ⟨nz,ev,_,same⟩ := marked_subdivision_inverse_two_classes H u v huv A hs hp ha hz hd
  have uu : u ∈ S := hz _
  have vv : v ∉ S := fun h => (ev v).mp h (hz _)
  constructor
  · refine ⟨uu,vv,?_,?_⟩
    · apply marked_subdivision_side_tree H u v huv A hs hp ha hz hd S u v uu
      · rintro i hi (rfl|rfl)
        · rfl
        · exact (vv hi).elim
      · exact fun i hi => (ev i).mp hi
      · exact same
    · apply marked_subdivision_side_tree H u v huv A hs hp ha hz hd Sᶜ v u vv
      · rintro i hi (rfl|rfl)
        · exact (hi uu).elim
        · rfl
      · exact fun _ hi => hi
      · intro i j h e
        exact (same i j h).trans (by
          change (i ∈ S ↔ j ∈ S) ↔ (i ∉ S ↔ j ∉ S)
          tauto)
  · ext e
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ i j =>
      have h := H.mem_edgeSet.mp he
      simp only [Set.mem_ofPred_eq,Sym2.mem_iff]
      refine (same i j h).trans ?_
      change (i ∈ S ↔ j ∈ S) ↔ _
      grind
