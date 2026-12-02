import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidHiddenAnchoredMonochromeFixedQueriesLower
import AFTD.Kb.Tcs.C

/-!
# matroid_hidden_anchored_fixed_query_complexity

Topic: algorithms   Node: f10c0675fafe

Provenance: original. Related work: Hidden-class matroid coverage model for OP-1998, based on arXiv:2611.23624, Section 3. Anchored promise and bounds developed in experiment 46057.

For k≥2 named class anchors and t additional rows, an assignment gives each row either one of the k class labels or no label. For a query Q, the binary answer is true exactly when at most one label has both its anchor and all of its assigned rows in Q. A fixed list of q queries decides whether every row is labeled if, whenever two assignments give identical answers to all q queries, either both assignments have no unlabeled row or both have at least one unlabeled row. Such a fixed list exists if and only if q≥t⌈k/2⌉. The query list is required to decide the presence of a hole, not to identify the labels.
-/

private def mono1312Full {k t : ℕ} (g : Fin t → Option (Fin k)) (Q : Finset (Fin k ⊕ Fin t)) : Prop :=
  (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    ∀ i : Fin t, g i=some a → Sum.inr i ∈ Q).card ≤ 1

private theorem mono1312ArbitraryRow {k t : ℕ} (P : Finset (Fin k)) (hP : P.card=2)
    (x : Fin t) (g : Fin t → Option (Fin k)) :
    mono1312Full g (P.disjSum (Finset.univ.erase x)) ↔ ∃ c∈P, g x=some c := by
  classical
  let Q := P.disjSum (Finset.univ.erase x)
  let A := Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    ∀ i : Fin t, g i=some a → Sum.inr i ∈ Q
  have hm (a) : a∈A ↔ a∈P ∧ g x≠some a := by
    simp only [A, Q, Finset.mem_filter,Finset.mem_univ,true_and,Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, Finset.mem_erase,and_true]
    constructor
    · rintro ⟨ha,all⟩
      exact ⟨ha,fun eq => all x eq rfl⟩
    · rintro ⟨ha,miss⟩
      exact ⟨ha,fun i eq ix => miss (ix ▸ eq)⟩
  change A.card ≤ 1 ↔ _
  cases e : g x with
  | none =>
    have eq : A=P := by ext a; simp [hm,e]
    rw [eq,hP]
    simp
  | some c =>
    have eq : A=P.erase c := by
      ext a
      simp only [hm,e,ne_eq,Option.some.injEq,Finset.mem_erase]
      exact ⟨fun ⟨ha,ne⟩ => ⟨Ne.symm ne,ha⟩,fun ⟨ne,ha⟩ => ⟨ha,Ne.symm ne⟩⟩
    rw [eq]
    simp only [Option.some.injEq,exists_prop,exists_eq_right']
    by_cases mem : c∈P
    · have n := Finset.card_erase_add_one mem
      exact iff_of_true (by omega) mem
    · rw [Finset.erase_eq_of_notMem mem]
      exact iff_of_false (by omega) mem

private theorem mono1312Pairs (k : ℕ) (hk : 2≤k) :
    ∃ P : Fin ((k+1)/2) → Finset (Fin k), (∀ j, (P j).card=2) ∧ ∀ c, ∃ j,c∈P j := by
  let P (j : Fin ((k+1)/2)) : Finset (Fin k) :=
    {⟨2*j.val,by omega⟩,⟨if 2*j.val+1<k then 2*j.val+1 else 0,by split_ifs <;> omega⟩}
  refine ⟨P,?_,?_⟩
  · intro j
    apply Finset.card_pair_eq_two_iff.mpr
    intro eq
    have e := congrArg Fin.val eq
    change 2*j.val=(if 2*j.val+1<k then 2*j.val+1 else 0) at e
    split_ifs at e <;> omega
  · intro c
    refine ⟨⟨c.val/2,by omega⟩,?_⟩
    simp only [P,Finset.mem_insert,Finset.mem_singleton]
    by_cases even : c.val=2*(c.val/2)
    · exact .inl (Fin.ext even)
    · right
      apply Fin.ext
      change c.val=(if 2*(c.val/2)+1<k then 2*(c.val/2)+1 else 0)
      split_ifs <;> omega

theorem matroid_hidden_anchored_fixed_query_complexity (k t q : ℕ) (hk : 2≤k) :
    let answer := fun (g : Fin t → Option (Fin k)) (Q : Finset (Fin k ⊕ Fin t)) =>
      (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        ∀ i : Fin t, g i=some a → Sum.inr i ∈ Q).card ≤ 1
    (∃ Q : Fin q → Finset (Fin k ⊕ Fin t),
        ∀ (g h : Fin t → Option (Fin k)), (∀ j, answer g (Q j) ↔ answer h (Q j)) →
          ((∀ i, g i≠none) ↔ (∀ i, h i≠none))) ↔ t*((k+1)/2) ≤ q := by
  classical
  change (∃ Q : Fin q → Finset (Fin k ⊕ Fin t),
      ∀ g h : Fin t → Option (Fin k), (∀ j, mono1312Full g (Q j) ↔ mono1312Full h (Q j)) →
      ((∀ i, g i≠none) ↔ (∀ i, h i≠none))) ↔ _
  constructor
  · rintro ⟨Q,hQ⟩
    apply matroid_hidden_anchored_monochrome_fixed_queries_lower k t q Q
    intro c x
    by_contra! same
    let g (_ : Fin t) := some c
    let h (i : Fin t) := if i=x then (none : Option (Fin k)) else some c
    have contradiction' := hQ g h (fun j => by
      apply Iff.trans _ ((same j).trans _)
      · unfold mono1312Full
        apply Iff.of_eq
        apply congrArg (fun X : Finset (Fin k) => X.card ≤ 1)
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply and_congr_right
        intro _
        exact ⟨fun all ac i => all i (congrArg some ac.symm),
          fun all i ca => all (Option.some.inj ca).symm i⟩
      · unfold mono1312Full
        apply Iff.of_eq
        apply congrArg (fun X : Finset (Fin k) => X.card ≤ 1)
        ext a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        apply and_congr_right
        intro _
        constructor
        · intro all i eq
          by_cases ix : i=x
          · simp [h,ix] at eq
          · have ca : c=a := by simpa [h,ix] using eq
            exact all ca.symm i ix
        · intro all ac i ix
          exact all i (by simp [h,ix,ac]))
    have impossible := contradiction'.mp (fun i => by simp [g]) x
    simpa [h] using impossible
  · intro enough
    obtain ⟨P,sz,cover⟩ := mono1312Pairs k hk
    let Q (j : Fin q) : Finset (Fin k ⊕ Fin t) :=
      if small : j.val<t*((k+1)/2) then
        let z : Fin t × Fin ((k+1)/2) := finProdFinEquiv.symm ⟨j.val,small⟩
        (P z.2).disjSum (Finset.univ.erase z.1)
      else ∅
    refine ⟨Q,?_⟩
    intro g h obs
    have transfer (g h : Fin t → Option (Fin k))
        (same : ∀ j, mono1312Full g (Q j) ↔ mono1312Full h (Q j))
        (full : ∀ i, g i≠none) (x : Fin t) : h x≠none := by
      cases gx : g x with
      | none => exact (full x gx).elim
      | some c =>
        obtain ⟨j,hj⟩ := cover c
        let v : Fin (t*((k+1)/2)) := finProdFinEquiv (x,j)
        let u : Fin q := ⟨v.val,lt_of_lt_of_le v.isLt enough⟩
        have E : Q u=(P j).disjSum (Finset.univ.erase x) := by
          simp only [Q,u,dif_pos v.isLt]
          change (P (finProdFinEquiv.symm (finProdFinEquiv (x,j))).2).disjSum
            (Finset.univ.erase (finProdFinEquiv.symm (finProdFinEquiv (x,j))).1) = _
          rw [Equiv.symm_apply_apply]
        have move := same u
        rw [E,mono1312ArbitraryRow _ (sz j),mono1312ArbitraryRow _ (sz j)] at move
        obtain ⟨d,_,hd⟩ := move.mp ⟨c,hj,gx⟩
        simp [hd]
    exact ⟨transfer g h obs,transfer h g (fun j => (obs j).symm)⟩
