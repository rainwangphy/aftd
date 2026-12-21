import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow

/-!
# marked_subdivision_inverse_row_scaling

Topic: graphs   Node: ab5f0f943fa5

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. For ij with A[e,e]=0 the two endpoint rows of B are proportional by a nonzero factor away from column e.
-/

theorem marked_subdivision_inverse_row_scaling
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (i j : V) (h : H.Adj i j)
    (e : H.edgeSet) (he : (e : Sym2 V) = s(i,j)) (he0 : A (.inr e) (.inr e) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ p : V ⊕ H.edgeSet, p ≠ Sum.inr e →
      A⁻¹ (.inl j) p = c * A⁻¹ (.inl i) p := by
  have eq : (⟨s(i,j),H.mem_edgeSet.mpr h⟩ : H.edgeSet) = e := Subtype.ext he.symm
  have row := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j h).1
  rw [eq] at row
  have ai : A (.inr e) (.inl i) ≠ 0 := (hp _ _ (by simp)).mpr (by
    change i ∈ (e : Sym2 V)
    rw [he]; simp)
  have aj : A (.inr e) (.inl j) ≠ 0 := (hp _ _ (by simp)).mpr (by
    change j ∈ (e : Sym2 V)
    rw [he]; simp)
  refine ⟨-A (.inr e) (.inl i) / A (.inr e) (.inl j),div_ne_zero (neg_ne_zero.mpr ai) aj,?_⟩
  intro p hne
  have w := row p
  rw [he0,zero_mul,zero_add,if_neg hne.symm] at w
  field_simp
  linarith
