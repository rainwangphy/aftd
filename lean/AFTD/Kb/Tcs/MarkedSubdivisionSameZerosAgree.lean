import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionInverseMarkEntry
import AFTD.Kb.Tcs.MarkedSubdivisionDiagonalFromInverse
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow
import AFTD.Kb.Tcs.MarkedSubdivisionZeroEdgeInduction

/-!
# marked_subdivision_same_zeros_agree

Topic: graphs   Node: d93f5c9e7e57

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. B and D coincide on the old vertex block, and the subdivision diagonals of A and C agree.
-/

theorem marked_subdivision_same_zeros_agree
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
    (∀ i j : V, A⁻¹ (.inl i) (.inl j) = C⁻¹ (.inl i) (.inl j)) ∧
    ∀ e : H.edgeSet, A (.inr e) (.inr e) = C (.inr e) (.inr e) := by
  let P := fun i j : V => A⁻¹ (.inl i) (.inl j) = C⁻¹ (.inl i) (.inl j)
  have ab : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have cb : (C⁻¹).transpose = C⁻¹ := by rw [Matrix.transpose_nonsing_inv,cs]
  have flip (i j) (h : P i j) : P j i :=
    (congrFun (congrFun ab (.inl i)) (.inl j)).trans
      (h.trans (congrFun (congrFun cb (.inl i)) (.inl j)).symm)
  have uv : P u v := by
    have a := marked_subdivision_inverse_mark_entry H u v huv A hs hp ha hz
    have c := marked_subdivision_inverse_mark_entry H u v huv C cs cp ca cz
    have e : (Sum.inl u : V ⊕ H.edgeSet) ≠ Sum.inl v := by simpa using huv
    rw [← hag _ _ e] at c
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ((hp _ _ e).mpr (.inl ⟨rfl,rfl⟩)))
      (a.trans c.symm)
  have spread (k : V) (a : P u k) (b : P v k) : ∀ i, P i k := by
    refine marked_subdivision_zero_edge_induction H u v huv A hs hp ha hz hd (fun i => P i k)
      (fun _ => ⟨a,b⟩) ?_
    intro i j h e he hi
    let s : V ⊕ H.edgeSet := Sum.inr e
    have ai := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j h).1 (.inl k)
    have ci := (marked_subdivision_incident_inverse_row H u v huv C cs cp ca cz i j h).1 (.inl k)
    have ce := (hzero e).mp he
    have neq : A s (.inl j) ≠ 0 := (hp _ _ (by simp [s])).mpr (by
      change j ∈ s(i,j)
      simp)
    have m (x : V) := hag s (.inl x) (by simp [s])
    change A s s * A⁻¹ s (.inl k) + A s (.inl i) * A⁻¹ (.inl i) (.inl k) +
      A s (.inl j) * A⁻¹ (.inl j) (.inl k) = if s=.inl k then 1 else 0 at ai
    change C s s * C⁻¹ s (.inl k) + C s (.inl i) * C⁻¹ (.inl i) (.inl k) +
      C s (.inl j) * C⁻¹ (.inl j) (.inl k) = if s=.inl k then 1 else 0 at ci
    change A s s = 0 at he
    change C s s = 0 at ce
    unfold P at hi ⊢
    rw [he,zero_mul,hi] at ai
    rw [ce,zero_mul,← m i,← m j] at ci
    exact mul_left_cancel₀ neq (add_left_cancel (ai.trans ci.symm))
  have diag (i : V) : P i i := (hz _).trans (cz _).symm
  have all (i j) : P i j := spread j (flip _ _ (spread u (diag _) (flip _ _ uv) j))
    (flip _ _ (spread v uv (diag _) j)) i
  refine ⟨all,?_⟩
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    have h := H.mem_edgeSet.mp he
    have a := marked_subdivision_diagonal_from_inverse H u v huv A hs hp ha hz i j h
    have c := marked_subdivision_diagonal_from_inverse H u v huv C cs cp ca cz i j h
    dsimp only at a c
    have h' := all i j
    unfold P at h'
    rw [hag _ (.inl i) (by simp),hag _ (.inl j) (by simp),h'] at a
    exact a.trans c.symm
