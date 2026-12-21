import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow
import AFTD.Kb.Tcs.MarkedSubdivisionZeroEdgeInduction
import AFTD.Kb.Tcs.MarkedSubdivisionInverseRowScaling
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# marked_subdivision_side_tree

Topic: graphs   Node: 317fe25fd7fd

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Suppose S contains r and no mark other than r, some old column of B is nonzero throughout S, and A[e,e]=0 exactly for endpoints on the same side of S. Then H induced on S is a tree.
-/

theorem marked_subdivision_side_tree
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i)
    (S : Set V) (r t : V) (hr : r ∈ S) (hmark : ∀ i ∈ S, i=u ∨ i=v → i=r)
    (hnz : ∀ i ∈ S, A⁻¹ (.inl i) (.inl t) ≠ 0)
    (hsame : ∀ i j : V, ∀ h : H.Adj i j,
      let e : H.edgeSet := ⟨s(i,j),H.mem_edgeSet.mpr h⟩
      A (.inr e) (.inr e) = 0 ↔ (i ∈ S ↔ j ∈ S)) :
    (H.induce S).IsTree := by
  let G := H.induce S
  have conn : G.Connected := by
    let P := fun i => ∀ h : i ∈ S, G.Reachable ⟨r,hr⟩ ⟨i,h⟩
    have h : ∀ i, P i := by
      refine marked_subdivision_zero_edge_induction H u v huv A hs hp ha hz hd P ?_ ?_
      · intro _
        have root (i : V) (h : i=u ∨ i=v) : P i := by
          intro hi
          obtain rfl := hmark i hi h
          exact SimpleGraph.Reachable.refl _
        exact ⟨root u (.inl rfl),root v (.inr rfl)⟩
      intro i j h _ he hi hj
      have hi' := ((hsame i j h).mp he).mpr hj
      exact (hi hi').trans (SimpleGraph.Adj.reachable (G:=G) (v:=⟨j,hj⟩) h)
    let _ : Nonempty S := ⟨⟨r,hr⟩⟩
    exact ⟨fun a b => (h a a.property).symm.trans (h b b.property)⟩
  refine ⟨conn,SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro a b hab
  have hab' : H.Adj a.val b.val := hab
  let e : H.edgeSet := ⟨s(a.val,b.val),H.mem_edgeSet.mpr hab'⟩
  have he : A (.inr e) (.inr e) = 0 :=
    (hsame _ _ hab').mpr (iff_of_true a.property b.property)
  let L := G.deleteEdges {s(a,b)}
  let d := A⁻¹ (.inl a.val) (.inr e) / A⁻¹ (.inl a.val) (.inl t)
  let P := fun w : S => A⁻¹ (.inl w.val) (.inr e) = d * A⁻¹ (.inl w.val) (.inl t)
  have pa : P a := by
    unfold P d
    rw [div_mul_cancel₀ _ (hnz _ a.property)]
  have step (i j : S) (h : L.Adj i j) (pi : P i) : P j := by
    obtain ⟨h',hdiff⟩ := SimpleGraph.deleteEdges_adj.mp h
    have hij : H.Adj i.val j.val := h'
    let f : H.edgeSet := ⟨s(i.val,j.val),H.mem_edgeSet.mpr hij⟩
    have hf : A (.inr f) (.inr f) = 0 :=
      (hsame _ _ hij).mpr (iff_of_true i.property j.property)
    have ne : (Sum.inr e : V ⊕ H.edgeSet) ≠ Sum.inr f := by
      intro eq
      have eq' : s(i.val,j.val) = s(a.val,b.val) := congrArg Subtype.val (Sum.inr.inj eq).symm
      apply hdiff
      change s(i,j) = s(a,b)
      rcases Sym2.eq_iff.mp eq' with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1,Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1,Subtype.ext h2⟩)
    obtain ⟨c,_,sc⟩ := marked_subdivision_inverse_row_scaling H u v huv A hs hp ha hz
      _ _ hij f rfl hf
    unfold P at pi ⊢
    rw [sc _ ne,sc (.inl t) (by simp),pi]
    ring
  rw [SimpleGraph.isBridge_iff]
  intro path
  have pb : P b := by
    have gen (w : S) (path' : L.Reachable a w) : P w := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at path'
      induction path' with
      | refl => exact pa
      | tail _ h ih => exact step _ _ h ih
    exact gen b path
  have row := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz _ _ hab').1
  have eq := row (.inr e)
  have eq' := row (.inl t)
  change A (.inr e) (.inr e) * A⁻¹ (.inr e) (.inr e) +
    A (.inr e) (.inl a.val) * A⁻¹ (.inl a.val) (.inr e) +
    A (.inr e) (.inl b.val) * A⁻¹ (.inl b.val) (.inr e) =
      if (Sum.inr e : V ⊕ H.edgeSet) = .inr e then 1 else 0 at eq
  unfold P at pa pb
  rw [he,zero_mul,zero_add,if_pos rfl,pa,pb] at eq
  simp only [show (⟨s(a.val,b.val),H.mem_edgeSet.mpr hab'⟩ : H.edgeSet) = e from rfl,
    he,zero_mul,zero_add,reduceCtorEq,if_false] at eq'
  have impossible : (1:ℝ) = 0 := by linear_combination -eq + d * eq'
  exact one_ne_zero impossible
