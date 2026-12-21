import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionPairedEdgeInduction
import AFTD.Kb.Tcs.MarkedSubdivisionHollowResponseMark
import AFTD.Kb.Tcs.MarkedSubdivisionHollowResponseEdge

/-!
# marked_subdivision_hollow_response_zero_edges

Topic: graphs   Node: 0994398ee6ec

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Suppose R is symmetric with zero diagonal and AR=diag(d) B. Then d vanishes at every subdivision vertex.
-/

theorem marked_subdivision_hollow_response_zero_edges
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (R : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ) (rsym : R.transpose = R)
    (rz : ∀ i, R i i = 0) (d : V ⊕ H.edgeSet → ℝ) (resp : A * R = Matrix.diagonal d * A⁻¹) (hd : ∀ i : V, 3 ≤ H.degree i) :
    ∀ e : H.edgeSet, d (.inr e) = 0 := by
  have edge := marked_subdivision_hollow_response_edge H u v huv A hs hp ha hz R rsym rz d resp
  have mark := marked_subdivision_hollow_response_mark H u v huv A hs hp ha hz R rsym rz d resp
  let P := fun i j : V => R (.inl i) (.inl j) = 0
  have flip (i j : V) (h : P i j) : P j i :=
    (congrFun (congrFun rsym (.inl i)) (.inl j)).trans h
  have spread (k : V) (a : P u k) (b : P v k) : ∀ i, P i k := by
    refine marked_subdivision_paired_edge_induction H u v huv A hs hp ha hz
      A hs hp ha hz hd (fun _ _ _ => rfl) (fun _ => Iff.rfl) (fun i => P i k) ⟨a,b⟩ ?_
    intro i j h e he hn
    exact (edge i j h).2 he hn k
  have diag (i : V) : P i i := rz _
  have all (i j) : P i j := spread j (flip _ _ (spread u (diag _) (flip _ _ mark) j))
    (flip _ _ (spread v mark (diag _) j)) i
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    have r := (edge i j (H.mem_edgeSet.mp he)).1
    rw [show R (.inl i) (.inl j) = 0 from all i j,mul_zero] at r
    exact r
