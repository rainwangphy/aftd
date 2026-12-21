import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow

/-!
# marked_subdivision_zero_edge_induction

Topic: graphs   Node: 6aad6817c2d4

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let P be a property of old vertices that holds at both marks whenever B[u,v] is nonzero, and propagates across each ij with A[e,e]=0. Then P holds everywhere.
-/

theorem marked_subdivision_zero_edge_induction
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i)
    (P : V → Prop) (hmark : A⁻¹ (.inl u) (.inl v) ≠ 0 → P u ∧ P v)
    (hcl : ∀ i j : V, ∀ h : H.Adj i j,
      let e : H.edgeSet := ⟨s(i,j),H.mem_edgeSet.mpr h⟩
      A (.inr e) (.inr e) = 0 → P i → P j) :
    ∀ i, P i := by
  classical
  let T := Finset.univ.filter (fun i => ¬ P i)
  let F := fun (i : V) (e : H.edgeSet) =>
    2 * A (.inr e) (.inl i) * A⁻¹ (.inl i) (.inr e) -
      if i ∈ (e : Sym2 V) then (1 : ℝ) else 0
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (i j) : A⁻¹ i j = A⁻¹ j i := congrFun (congrFun hb j) i
  have edge (e : H.edgeSet) : ∑ i ∈ T, F i e = 0 := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := H.mem_edgeSet.mp he
      let e : H.edgeSet := ⟨s(i,j),he⟩
      let s : V ⊕ H.edgeSet := Sum.inr e
      have eq : (∑ k ∈ T, F k e) = (if i ∈ T then F i e else 0) + (if j ∈ T then F j e else 0) := by
        have ft (k : V) : F k e = (if k=i then F i e else 0) + (if k=j then F j e else 0) := by
          by_cases ki : k=i
          · subst k; simp [hij.ne]
          by_cases kj : k=j
          · subst k; simp [hij.ne.symm]
          have nk : k ∉ (e : Sym2 V) := by simp [e,Sym2.mem_iff,ki,kj]
          have a : A (.inr e) (.inl k) = 0 :=
            not_ne_iff.mp (mt (hp _ _ (by simp)).mp nk)
          simp [F,nk,a,ki,kj]
        rw [Finset.sum_congr rfl (fun k _ => ft k)]
        simp [Finset.sum_add_distrib]
      change (∑ k ∈ T, F k e) = 0
      rw [eq]
      obtain ⟨row,unit⟩ := marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j hij
      have fi : F i e = 2 * A s (.inl i) * A⁻¹ (.inl i) s - 1 := by simp [F,s,e]
      have fj : F j e = 2 * A s (.inl j) * A⁻¹ (.inl j) s - 1 := by simp [F,s,e]
      by_cases h : A s s = 0
      · have e' : (⟨s(j,i),H.mem_edgeSet.mpr hij.symm⟩ : H.edgeSet) = e :=
          Subtype.ext (Sym2.eq_swap)
        have eqP : P i ↔ P j := by
          refine ⟨hcl i j hij h, ?_⟩
          apply hcl j i hij.symm
          rw [e']
          exact h
        have mem : i ∈ T ↔ j ∈ T := by simp [T,eqP]
        have a := row s
        change A s s * A⁻¹ s s + A s (.inl i) * A⁻¹ (.inl i) s +
          A s (.inl j) * A⁻¹ (.inl j) s = if s=s then 1 else 0 at a
        rw [h,zero_mul,zero_add,if_pos rfl] at a
        rw [if_congr mem rfl rfl,fi,fj]
        split <;> linarith
      · obtain ⟨ai,aj⟩ := unit h
        have hi : F i e = 0 := fi.trans (sub_eq_zero.mpr ai)
        have hj : F j e = 0 := fj.trans (sub_eq_zero.mpr aj)
        simp [hi,hj]
  have neg (i : V) (hi : i ∈ T) : ∑ e, F i e < 0 := by
    have ni : ¬ P i := (Finset.mem_filter.mp hi).2
    have z (j : V) : A (.inl i) (.inl j) * A⁻¹ (.inl j) (.inl i) = 0 := by
      by_cases eq : i=j
      · subst j; simp [hz]
      by_cases h : (marked_subdivision H u v huv).Adj (.inl i) (.inl j)
      · change (i=u ∧ j=v) ∨ (i=v ∧ j=u) at h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [sym (.inl j) (.inl i),not_ne_iff.mp (fun h => ni (hmark h).1),mul_zero]
        · rw [not_ne_iff.mp (fun h => ni (hmark h).2),mul_zero]
      rw [not_ne_iff.mp (mt (hp _ _ (by simpa using eq)).mp h),zero_mul]
    have h := congrFun (congrFun (A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha)) (.inl i)) (.inl i)
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply_eq,z,Finset.sum_const_zero,zero_add] at h
    have deg : (∑ e : H.edgeSet, if i ∈ (e : Sym2 V) then (1 : ℝ) else 0) = H.degree i := by
      have h' := Finset.sum_subtype (p:=fun e => e ∈ H.edgeSet) (F:=inferInstanceAs (Fintype H.edgeSet)) H.edgeFinset
        (fun e => H.mem_edgeFinset) (fun e : Sym2 V => if i ∈ e then (1 : ℝ) else 0)
      rw [← h',← Finset.sum_filter,← H.incidenceFinset_eq_filter]
      simp
    have flip (e : H.edgeSet) : A (.inr e) (.inl i) = A (.inl i) (.inr e) :=
      congrFun (congrFun hs _) _
    unfold F
    rw [Finset.sum_sub_distrib,deg]
    simp_rw [flip,fun e : H.edgeSet => sym (.inl i) (.inr e),mul_assoc]
    rw [← Finset.mul_sum,h]
    have hi3 : (3:ℝ) ≤ H.degree i := by exact_mod_cast hd i
    linarith
  intro k
  by_contra hk
  have lt := Finset.sum_neg neg (show T.Nonempty from ⟨k,by simp [T,hk]⟩)
  rw [Finset.sum_comm] at lt
  simp [edge] at lt
