import AFTD.Prelude

/-!
# matroid_hidden_anchored_monochrome_fixed_queries_lower

Topic: algorithms   Node: 837ee15b8f23

Provenance: helper lemma. Hidden-class matroid coverage model for OP-1998, based on arXiv:2611.23624, Section 3. Anchored promise and bounds developed in experiment 46057.

On k labeled anchors plus t remaining rows of one unknown color, a fixed list distinguishing every fully colored assignment from every single-row deletion needs at least t times the ceiling of k/2 raw queries. Each raw independence query asks whether at most one whole color class is contained in the queried set.
-/

open scoped BigOperators

private def anch1312FixedAns {k t : ℕ} (Q : Finset (Fin k ⊕ Fin t)) (c : Fin k) (h : Option (Fin t)) : Prop :=
  (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1

private theorem anch1312FixedSensitive {k t : ℕ} (Q : Finset (Fin k ⊕ Fin t)) (c : Fin k) (x : Fin t)
    (diff : ¬(anch1312FixedAns Q c none ↔ anch1312FixedAns Q c (some x))) :
    (Finset.univ.filter (fun i : Fin t => Sum.inr i ∉ Q))={x} ∧
    (Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q)).card=2 ∧ Sum.inl c ∈ Q := by
  classical
  let S := Finset.univ.filter (fun i : Fin t => Sum.inr i ∉ Q)
  let J := Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q)
  have memS (i : Fin t) : i ∈ S ↔ Sum.inr i ∉ Q := by simp [S]
  have memJ (a : Fin k) : a ∈ J ↔ Sum.inl a ∈ Q := by simp [J]
  have repr (h : Option (Fin t)) :
      anch1312FixedAns Q c h ↔ (if ∃ i ∈ S, some i ≠ h then J.erase c else J).card ≤ 1 := by
    unfold anch1312FixedAns
    apply Iff.of_eq
    apply congrArg (fun X : Finset (Fin k) => X.card ≤ 1)
    ext a
    by_cases hit : ∃ i ∈ S, some i ≠ h
    · rw [if_pos hit]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,memJ]
      obtain ⟨i,hi,hh⟩ := hit
      exact ⟨fun ⟨ha,hc⟩ => ⟨fun eq => (memS i).mp hi (hc eq i hh),ha⟩,
        fun ⟨ne,ha⟩ => ⟨ha,fun eq => (ne eq).elim⟩⟩
    · rw [if_neg hit]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,memJ]
      exact ⟨And.left,fun ha => ⟨ha,fun _ i hn => by
        by_contra bad
        exact hit ⟨i,(memS i).mpr bad,hn⟩⟩⟩
  rw [repr,repr] at diff
  have non : S.Nonempty := by
    by_contra empty
    have no (h : Option (Fin t)) : ¬∃ i ∈ S, some i ≠ h := fun ⟨i,hi,_⟩ => empty ⟨i,hi⟩
    simp only [if_neg (no _),iff_self,not_true_eq_false] at diff
  obtain ⟨i,hi⟩ := non
  have pos : ∃ j ∈ S, some j ≠ (none : Option (Fin t)) := ⟨i,hi,by simp⟩
  rw [if_pos pos] at diff
  have nx : ¬∃ j ∈ S, some j ≠ some x := by
    intro yes
    rw [if_pos yes] at diff
    exact diff Iff.rfl
  rw [if_neg nx] at diff
  have sub : S ⊆ {x} := by
    intro j hj
    by_contra hjx
    exact nx ⟨j,hj,fun eq => hjx (Finset.mem_singleton.mpr (Option.some.inj eq))⟩
  have mem : c ∈ J := by
    by_contra no
    rw [Finset.erase_eq_of_notMem no] at diff
    exact diff Iff.rfl
  have card := Finset.card_erase_add_one mem
  change S={x} ∧ J.card=2 ∧ Sum.inl c ∈ Q
  exact ⟨(Finset.Nonempty.subset_singleton_iff ⟨i,hi⟩).mp sub,by omega,(memJ c).mp mem⟩

theorem matroid_hidden_anchored_monochrome_fixed_queries_lower (k t q : ℕ)
    (Q : Fin q → Finset (Fin k ⊕ Fin t))
    (distinguish : ∀ (c : Fin k) (x : Fin t), ∃ j : Fin q, ¬
      (((Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q j ∧
        (a=c → ∀ i : Fin t, Sum.inr i ∈ Q j)).card ≤ 1) ↔
       ((Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q j ∧
        (a=c → ∀ i : Fin t, i≠x → Sum.inr i ∈ Q j)).card ≤ 1))) :
    t*((k+1)/2) ≤ q := by
  classical
  let S (j : Fin q) := Finset.univ.filter (fun i : Fin t => Sum.inr i ∉ Q j)
  let J (j : Fin q) := Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q j)
  let I (x : Fin t) := Finset.univ.filter (fun j : Fin q => S j={x} ∧ (J j).card=2)
  have bound (x : Fin t) : (k+1)/2 ≤ (I x).card := by
    have full : (I x).biUnion J = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro c
      obtain ⟨j,hj⟩ := distinguish c x
      have d : ¬(anch1312FixedAns (Q j) c none ↔ anch1312FixedAns (Q j) c (some x)) := by
        simpa only [anch1312FixedAns,ne_eq,Option.some_ne_none,not_false_eq_true,true_implies,
          Option.some.injEq] using hj
      obtain ⟨sites,two,mem⟩ := anch1312FixedSensitive _ _ _ d
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sites,two⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩⟩
    have count := Finset.card_biUnion_le_card_mul (I x) J 2
      (fun j hj => le_of_eq (Finset.mem_filter.mp hj).2.2)
    rw [full,Finset.card_univ,Fintype.card_fin] at count
    omega
  have dis : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint I := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro j hxj hyj
    have h₁ := (Finset.mem_filter.mp hxj).2.1
    have h₂ := (Finset.mem_filter.mp hyj).2.1
    exact hxy (Finset.singleton_inj.mp (h₁.symm.trans h₂))
  calc
    t*((k+1)/2) = ∑ _x : Fin t, (k+1)/2 := by simp
    _ ≤ ∑ x : Fin t, (I x).card := Finset.sum_le_sum fun x _ => bound x
    _ = (Finset.univ.biUnion I).card := (Finset.card_biUnion dis).symm
    _ ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
