import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionSameZerosAgree
import AFTD.Kb.Tcs.MarkedSubdivisionDiagonalDifferenceSum
import AFTD.Kb.Tcs.MarkedSubdivisionMixedOriginalKernel

/-!
# marked_subdivision_zero_set_injective

Topic: graphs   Node: 39f807c28aa9

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. Then A=C.
-/

theorem marked_subdivision_zero_set_injective
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (C : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (cs : C.transpose = C)
    (cp : ∀ i j, i ≠ j → (C i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ca : IsUnit C) (cz : ∀ i, C⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i)
    (hag : ∀ i j, i ≠ j → A i j = C i j)
    (hzero : ∀ e : H.edgeSet, A (.inr e) (.inr e) = 0 ↔ C (.inr e) (.inr e) = 0) :
    A = C := by
  let d := fun i : V => A (.inl i) (.inl i) - C (.inl i) (.inl i)
  let B := fun i : V => A⁻¹ (.inl i)
  let D := fun i : V => C⁻¹ (.inl i)
  have ann (p) : ∑ i, d i * (B i p * D i p) = 0 :=
    marked_subdivision_diagonal_difference_sum H u v huv A hs hp ha hz
      C cs cp ca cz hd hag hzero p
  have ker := marked_subdivision_mixed_original_kernel H u v huv A hs hp ha hz
    C cs cp ca cz hd hag hzero d ann
  ext i j
  by_cases ij : i=j
  · subst j
    cases i with
    | inl i =>
      apply sub_eq_zero.mp
      exact ker i
    | inr e =>
      exact (marked_subdivision_same_zeros_agree H u v huv A hs hp ha hz
        C cs cp ca cz hd hag hzero).2 e
  exact hag i j ij
