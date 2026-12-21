import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionInverseTwoClasses
import AFTD.Kb.Tcs.MarkedSubdivisionMixedColumnSpan

/-!
# marked_subdivision_mixed_original_kernel

Topic: graphs   Node: 8561817610c9

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. If d on the old vertices has zero dot product with each column of the entrywise product of B and D restricted to those vertices, then d is zero.
-/

theorem marked_subdivision_mixed_original_kernel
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
    (hzero : ∀ e : H.edgeSet, A (.inr e) (.inr e) = 0 ↔ C (.inr e) (.inr e) = 0)
    (d : V → ℝ) (ann : ∀ t, ∑ i, d i * (A⁻¹ (.inl i) t * C⁻¹ (.inl i) t) = 0) :
    ∀ i, d i = 0 := by
  let B := fun i : V => A⁻¹ (.inl i)
  let D := fun i : V => C⁻¹ (.inl i)
  have mixed (k : V) (t) : ∑ i, d i * (B i t * D i (.inl k)) = 0 := by
    obtain ⟨a,b,c,eq⟩ := marked_subdivision_mixed_column_span H u v huv A hs hp ha hz
      C cs cp ca cz hd hag hzero k t
    calc
      _ = ∑ i, (a * (d i * (B i t * D i t)) +
                b * (d i * (B i (.inl u) * D i (.inl u))) +
                c * (d i * (B i (.inl v) * D i (.inl v)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold B D
        rw [eq]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,← Finset.mul_sum,ann,ann,ann]
        ring
  have term (i k : V) : d i * D i (.inl k) = 0 := by
    have prod (j : V) : ∑ t, B j t * A t (.inl i) = if j=i then 1 else 0 := by
      have r := congrFun (congrFun (A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp ha))
        (.inl j)) (.inl i)
      simpa only [Matrix.mul_apply,Matrix.one_apply,Sum.inl.injEq,B] using r
    calc
      _ = ∑ j, d j * D j (.inl k) * (∑ t, B j t * A t (.inl i)) := by
        simp [prod]
      _ = ∑ t, (∑ j, d j * (B j t * D j (.inl k))) * A t (.inl i) := by
        simp_rw [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = 0 := by simp [mixed]
  have c := (marked_subdivision_inverse_two_classes H u v huv C cs cp ca cz hd).2.1
  intro i
  by_cases h : D i (.inl u) = 0
  · exact (mul_eq_zero.mp (term i v)).resolve_right ((c i).mp h)
  · exact (mul_eq_zero.mp (term i u)).resolve_right h
