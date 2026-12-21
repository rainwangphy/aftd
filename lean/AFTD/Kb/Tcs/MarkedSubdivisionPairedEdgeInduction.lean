import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow

/-!
# marked_subdivision_paired_edge_induction

Topic: graphs   Node: e5441f78fafe

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. Every property holding at the marks and propagating across zero subdivision edges from i when A[e,i](B[i,e]+D[i,e]) differs from one holds everywhere.
-/

theorem marked_subdivision_paired_edge_induction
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
    (P : V → Prop) (hmark : P u ∧ P v)
    (hcl : ∀ i j : V, ∀ h : H.Adj i j,
      let e : H.edgeSet := ⟨s(i,j),H.mem_edgeSet.mpr h⟩
      A (.inr e) (.inr e) = 0 →
      A (.inr e) (.inl i) * (A⁻¹ (.inl i) (.inr e) + C⁻¹ (.inl i) (.inr e)) ≠ 1 → P i → P j) :
    ∀ i, P i := by
  classical
  let T := Finset.univ.filter (fun i => ¬ P i)
  let F := fun (i : V) (e : H.edgeSet) =>
    A (.inr e) (.inl i) * (A⁻¹ (.inl i) (.inr e) + C⁻¹ (.inl i) (.inr e)) -
      if i ∈ (e : Sym2 V) then (1 : ℝ) else 0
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
      obtain ⟨row',unit'⟩ := marked_subdivision_incident_inverse_row H u v huv C cs cp ca cz i j hij
      have fi : F i e = A s (.inl i) * (A⁻¹ (.inl i) s + C⁻¹ (.inl i) s) - 1 := by simp [F,s,e]
      have fj : F j e = A s (.inl j) * (A⁻¹ (.inl j) s + C⁻¹ (.inl j) s) - 1 := by simp [F,s,e]
      have ai := hag s (.inl i) (by simp [s])
      have aj := hag s (.inl j) (by simp [s])
      have add : F i e + F j e = 0 := by
        have a := row s
        have c := row' s
        change A s s * A⁻¹ s s + A s (.inl i) * A⁻¹ (.inl i) s +
          A s (.inl j) * A⁻¹ (.inl j) s = if s=s then 1 else 0 at a
        change C s s * C⁻¹ s s + C s (.inl i) * C⁻¹ (.inl i) s +
          C s (.inl j) * C⁻¹ (.inl j) s = if s=s then 1 else 0 at c
        rw [hz,mul_zero,zero_add,if_pos rfl] at a
        rw [cz,mul_zero,zero_add,if_pos rfl,← ai,← aj] at c
        rw [fi,fj]
        linarith
      by_cases h : A s s = 0
      · have e' : (⟨s(j,i),H.mem_edgeSet.mpr hij.symm⟩ : H.edgeSet) = e :=
          Subtype.ext Sym2.eq_swap
        by_cases hi : F i e = 0
        · have hj : F j e = 0 := by linarith
          simp [hi,hj]
        have eqP : P i ↔ P j := by
          refine ⟨hcl i j hij h (fun eq' => hi (fi.trans (sub_eq_zero.mpr eq'))), ?_⟩
          apply hcl j i hij.symm
          · rw [e']; exact h
          · rw [e']
            intro heq
            have hj := fj.trans (sub_eq_zero.mpr heq)
            exact hi (by linarith)
        have mem : i ∈ T ↔ j ∈ T := by simp [T,eqP]
        rw [if_congr mem rfl rfl]
        split <;> simp [add]
      · have ua : 2 * A s (.inl i) * A⁻¹ (.inl i) s = 1 := (unit h).1
        have uc : 2 * C s (.inl i) * C⁻¹ (.inl i) s = 1 := (unit' (mt (hzero e).mpr h)).1
        rw [← ai] at uc
        have hi : F i e = 0 := by rw [fi]; linarith
        have hj : F j e = 0 := by linarith
        simp [hi,hj]
  have neg (i : V) (hi : i ∈ T) : ∑ e, F i e < 0 := by
    have ni : ¬ P i := (Finset.mem_filter.mp hi).2
    have rows (M : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
        (ms : M.transpose = M)
        (mp : ∀ a b, a ≠ b → (M a b ≠ 0 ↔ (marked_subdivision H u v huv).Adj a b))
        (ma : IsUnit M) (mz : ∀ k, M⁻¹ k k = 0)
        (mag : ∀ e, A (.inr e) (.inl i) = M (.inr e) (.inl i)) :
        (∑ e, A (.inr e) (.inl i) * M⁻¹ (.inl i) (.inr e)) = 1 := by
      have mb : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv,ms]
      have z (j : V) : M (.inl i) (.inl j) * M⁻¹ (.inl j) (.inl i) = 0 := by
        by_cases eq : i=j
        · subst j; simp [mz]
        have no : ¬ (marked_subdivision H u v huv).Adj (.inl i) (.inl j) := by
          change ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u))
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact ni hmark.1
          · exact ni hmark.2
        rw [not_ne_iff.mp (mt (mp _ _ (by simpa using eq)).mp no),zero_mul]
      have h := congrFun (congrFun (M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp ma)) (.inl i)) (.inl i)
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply_eq,z,Finset.sum_const_zero,zero_add] at h
      have flip (e : H.edgeSet) : A (.inr e) (.inl i) = M (.inl i) (.inr e) :=
        (mag e).trans (congrFun (congrFun ms _) _)
      have flip' (e : H.edgeSet) : M⁻¹ (.inl i) (.inr e) = M⁻¹ (.inr e) (.inl i) :=
        congrFun (congrFun mb _) _
      simp_rw [flip,flip']
      exact h
    have deg : (∑ e : H.edgeSet, if i ∈ (e : Sym2 V) then (1 : ℝ) else 0) = H.degree i := by
      have h' := Finset.sum_subtype (p:=fun e => e ∈ H.edgeSet) (F:=inferInstanceAs (Fintype H.edgeSet)) H.edgeFinset
        (fun e => H.mem_edgeFinset) (fun e : Sym2 V => if i ∈ e then (1 : ℝ) else 0)
      rw [← h',← Finset.sum_filter,← H.incidenceFinset_eq_filter]
      simp
    unfold F
    simp only [mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,deg]
    rw [rows A hs hp ha hz (fun _ => rfl),rows C cs cp ca cz (fun _ => hag _ _ (by simp))]
    have hi3 : (3:ℝ) ≤ H.degree i := by exact_mod_cast hd i
    linarith
  intro k
  by_contra hk
  have lt := Finset.sum_neg neg (show T.Nonempty from ⟨k,by simp [T,hk]⟩)
  rw [Finset.sum_comm] at lt
  simp [edge] at lt
