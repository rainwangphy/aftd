import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval

/-!
# matroid_hidden_anchored_monochrome_adaptive_lower

Topic: algorithms   Node: 763dece03795

Provenance: helper lemma. Hidden-class matroid coverage model for OP-1998, based on arXiv:2611.23624, Section 3. Anchored promise and bounds developed in experiment 46057.

Given a representative for each of k≥2 colors and t≥1 additional points of one common unknown color, possibly with one uncolored point, every deterministic adaptive tree deciding coverage needs at least t+floor((k−1)/2) independence queries.
-/

open scoped BigOperators

private def mono1312Ans {k t : ℕ} (Q : Finset (Fin k ⊕ Fin t)) (c : Fin k) (h : Option (Fin t)) : Prop :=
  (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1

private theorem mono1312Sensitive {k t : ℕ} (Q : Finset (Fin k ⊕ Fin t)) (c : Fin k) (x : Fin t)
    (diff : ¬(mono1312Ans Q c none ↔ mono1312Ans Q c (some x))) :
    (Finset.univ.filter (fun i : Fin t => Sum.inr i ∉ Q))={x} ∧
    (Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q)).card=2 ∧ Sum.inl c ∈ Q := by
  classical
  let S := Finset.univ.filter (fun i : Fin t => Sum.inr i ∉ Q)
  let J := Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q)
  have memS (i : Fin t) : i ∈ S ↔ Sum.inr i ∉ Q := by simp [S]
  have memJ (a : Fin k) : a ∈ J ↔ Sum.inl a ∈ Q := by simp [J]
  have repr (h : Option (Fin t)) :
      mono1312Ans Q c h ↔ (if ∃ i ∈ S, some i ≠ h then J.erase c else J).card ≤ 1 := by
    unfold mono1312Ans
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

private theorem mono1312CountRows {α : Type} {t : ℕ}
    (p : Finset α → Bool) (o : Fin t → Finset α → Bool)
    (each : ∀ Q, (Finset.univ.filter fun x => p Q ≠ o x Q).card ≤ 1)
    (T : MatroidIndepQueryTree α) (U : Finset (Fin t))
    (sep : ∀ x ∈ U, T.eval p ≠ T.eval (o x)) : U.card ≤ T.depth := by
  classical
  induction T generalizing U with
  | leaf b =>
    have empty : U=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact sep x hx rfl
    simp [empty, MatroidIndepQueryTree.depth]
  | query Q no yes ihno ihyes =>
    let bad := Finset.univ.filter fun x => p Q ≠ o x Q
    have count : U.card ≤ (U\bad).card + bad.card := Finset.card_le_card_sdiff_add_card
    have bound : bad.card ≤ 1 := each Q
    have eq (x) (hx : x∈U\bad) : p Q=o x Q := by
      by_contra ne
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    cases e : p Q with
    | false =>
      have h := ihno (U\bad) (fun x hx => by
        have s := sep x (Finset.mem_sdiff.mp hx).1
        simpa only [MatroidIndepQueryTree.eval,←eq x hx,e,Bool.false_eq_true,if_false] using s)
      simp only [MatroidIndepQueryTree.depth]; omega
    | true =>
      have h := ihyes (U\bad) (fun x hx => by
        have s := sep x (Finset.mem_sdiff.mp hx).1
        simpa only [MatroidIndepQueryTree.eval,←eq x hx,e,if_true] using s)
      simp only [MatroidIndepQueryTree.depth]; omega

private theorem mono1312CountColors {α : Type} {k t : ℕ} (ht : 0<t)
    (o : Fin k → Option (Fin t) → Finset α → Bool)
    (each : ∀ c Q, (Finset.univ.filter fun x => o c none Q ≠ o c (some x) Q).card ≤ 1)
    (common : ∀ Q, ∃ (P : Finset (Fin k)) (b : Bool), P.card ≤ 2 ∧
      ∀ c ∉ P, ∀ h, o c h Q=b)
    (T : MatroidIndepQueryTree α) (C : Finset (Fin k)) (nc : C.Nonempty)
    (sep : ∀ c ∈ C, ∀ x, T.eval (o c none) ≠ T.eval (o c (some x))) :
    t+(C.card-1)/2 ≤ T.depth := by
  classical
  induction T generalizing C with
  | leaf b =>
    obtain ⟨c,hc⟩ := nc
    exact (sep c hc ⟨0,ht⟩ rfl).elim
  | query Q no yes ihno ihyes =>
    by_cases small : C.card ≤ 2
    · obtain ⟨c,hc⟩ := nc
      have hh := mono1312CountRows (o c none) (fun x => o c (some x)) (each c)
        (.query Q no yes) Finset.univ (fun x _ => sep c hc x)
      rw [Finset.card_univ,Fintype.card_fin] at hh
      omega
    · obtain ⟨P,b,psz,hb⟩ := common Q
      have count : C.card ≤ (C\P).card + P.card := Finset.card_le_card_sdiff_add_card
      have nc' : (C\P).Nonempty := Finset.card_pos.mp (by omega)
      cases b with
      | false =>
        have h := ihno (C\P) nc' (fun c hc x => by
          obtain ⟨hC,hP⟩ := Finset.mem_sdiff.mp hc
          have s := sep c hC x
          simpa only [MatroidIndepQueryTree.eval,hb c hP,Bool.false_eq_true,if_false] using s)
        simp only [MatroidIndepQueryTree.depth]; omega
      | true =>
        have h := ihyes (C\P) nc' (fun c hc x => by
          obtain ⟨hC,hP⟩ := Finset.mem_sdiff.mp hc
          have s := sep c hC x
          simpa only [MatroidIndepQueryTree.eval,hb c hP,if_true] using s)
        simp only [MatroidIndepQueryTree.depth]; omega

theorem matroid_hidden_anchored_monochrome_adaptive_lower (k t : ℕ) (hk : 2≤k) (ht : 0<t)
    (T : MatroidIndepQueryTree (Fin k ⊕ Fin t))
    (o : Fin k → Option (Fin t) → Finset (Fin k ⊕ Fin t) → Bool)
    (raw : ∀ c h Q, o c h Q=true ↔
      (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1)
    (correct : ∀ c h, T.eval (o c h)=true ↔ h=none) :
    t+(k-1)/2 ≤ T.depth := by
  classical
  have truth (c h Q) : o c h Q=true ↔ mono1312Ans Q c h := raw c h Q
  have each (c : Fin k) (Q : Finset (Fin k ⊕ Fin t)) :
      (Finset.univ.filter fun x => o c none Q ≠ o c (some x) Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have one (z) (dz : o c none Q ≠ o c (some z) Q) := mono1312Sensitive Q c z (by
      intro eq
      apply dz
      exact Bool.eq_iff_iff.mpr ((truth c none Q).trans (eq.trans (truth c (some z) Q).symm)))
    exact Finset.singleton_inj.mp ((one _ (Finset.mem_filter.mp hx).2).1.symm.trans
      (one _ (Finset.mem_filter.mp hy).2).1)
  have common (Q : Finset (Fin k ⊕ Fin t)) : ∃ (P : Finset (Fin k)) (b : Bool), P.card ≤ 2 ∧
      ∀ c ∉ P, ∀ h, o c h Q=b := by
    let J := Finset.univ.filter (fun a : Fin k => Sum.inl a ∈ Q)
    let P := if J.card=2 then J else ∅
    refine (show ∃ (P : Finset (Fin k)) (b : Bool), P.card ≤ 2 ∧
      ∀ c ∉ P, ∀ h, o c h Q=b from ⟨P,decide (J.card ≤ 1),?_,?_⟩)
    · dsimp [P]; split_ifs <;> simp_all
    · intro c hc h
      apply Bool.eq_iff_iff.mpr
      rw [truth,decide_eq_true_eq]
      let A := Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)
      change A.card ≤ 1 ↔ J.card ≤ 1
      have sub : A ⊆ J := fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
      have rest : J.erase c ⊆ A := by
        intro x hx
        obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,
          fun eq => (ne eq).elim⟩
      refine ⟨fun ha => ?_,fun hj => (Finset.card_le_card sub).trans hj⟩
      have le := (Finset.card_le_card rest).trans ha
      by_cases cj : c∈J
      · have n := Finset.card_erase_add_one cj
        have nt : J.card≠2 := fun two => hc (by simpa [P,two] using cj)
        omega
      · simpa [Finset.erase_eq_of_notMem cj] using le
  have res := mono1312CountColors ht o each common T Finset.univ
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
    (fun c _ x eq => by
      have a := (correct c none).2 rfl
      have b := (correct c (some x)).1 (eq ▸ a)
      contradiction)
  simpa using res
