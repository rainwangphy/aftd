import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval

/-!
# matroid_hidden_anchored_monochrome_adaptive_upper

Topic: algorithms   Node: bc5678a4f6e4

Provenance: helper lemma. Hidden-class matroid coverage model for OP-1998, based on arXiv:2611.23624, Section 3. Anchored promise and bounds developed in experiment 46057.

On the anchored monochromatic promise there exists a deterministic tree recognizing coverage in t+floor((k−1)/2) queries. Each oracle query tests whether at most one whole class is present.
-/

open scoped BigOperators

private def anch1312UpperAns {k t : ℕ} (Q : Finset (Fin k ⊕ Fin t)) (c : Fin k) (h : Option (Fin t)) : Prop :=
  (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
    (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1

private def anch1312UpperPool {k t : ℕ} (P : Finset (Fin k)) (S : Finset (Fin t)) : Finset (Fin k ⊕ Fin t) :=
  P.disjSum (Finset.univ \ S)

private theorem anch1312UpperPoolSpec {k t : ℕ} (P : Finset (Fin k)) (hp : P.card=2)
    (S : Finset (Fin t)) (c : Fin k) (h : Option (Fin t)) :
    anch1312UpperAns (anch1312UpperPool P S) c h ↔ c∈P ∧ ∃ x∈S, some x≠h := by
  classical
  have anchor (a : Fin k) : Sum.inl a ∈ anch1312UpperPool P S ↔ a∈P := by simp [anch1312UpperPool]
  have row (i : Fin t) : Sum.inr i ∈ anch1312UpperPool P S ↔ i∉S := by simp [anch1312UpperPool]
  unfold anch1312UpperAns
  by_cases hit : ∃ x∈S, some x≠h
  · have eq : (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ anch1312UpperPool P S ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ anch1312UpperPool P S)) = P.erase c := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,anchor,row,Finset.mem_erase]
      obtain ⟨x,hx,diff⟩ := hit
      exact ⟨fun ⟨ha,e⟩ => ⟨fun ac => e ac x diff hx,ha⟩,
        fun ⟨ne,ha⟩ => ⟨ha,fun ac => (ne ac).elim⟩⟩
    rw [eq, and_iff_left hit]
    by_cases mem : c∈P
    · have n := Finset.card_erase_add_one mem
      exact iff_of_true (by omega) mem
    · rw [Finset.erase_eq_of_notMem mem]
      exact iff_of_false (by omega) mem
  · have eq : (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ anch1312UpperPool P S ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ anch1312UpperPool P S)) = P := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,anchor,row]
      exact ⟨And.left,fun ha => ⟨ha,fun _ x diff mem => hit ⟨x,mem,diff⟩⟩⟩
    rw [eq,hp]
    exact iff_of_false (by decide) (fun h' => hit h'.2)

private def anch1312UpperRows {k t : ℕ} (P : Finset (Fin k)) :
    List (Fin t) → MatroidIndepQueryTree (Fin k ⊕ Fin t)
  | [] => .leaf true
  | x::xs => .query (anch1312UpperPool P {x}) (.leaf false) (anch1312UpperRows P xs)

private theorem anch1312UpperRowsDepth {k t : ℕ} (P : Finset (Fin k)) (xs : List (Fin t)) :
    (anch1312UpperRows P xs).depth=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [anch1312UpperRows,MatroidIndepQueryTree.depth,ih,Nat.add_comm]

private theorem anch1312UpperRowsEval {k t : ℕ} (P : Finset (Fin k)) (hp : P.card=2) (xs : List (Fin t))
    (c : Fin k) (h : Option (Fin t)) (o : Finset (Fin k ⊕ Fin t) → Bool)
    (raw : ∀ Q, o Q=true ↔ anch1312UpperAns Q c h) :
    (anch1312UpperRows P xs).eval o=true ↔ ∀ x∈xs, c∈P ∧ some x≠h := by
  induction xs with
  | nil => simp [anch1312UpperRows,MatroidIndepQueryTree.eval]
  | cons x xs ih =>
    have eq := (raw _).trans (anch1312UpperPoolSpec P hp {x} c h)
    simp only [Finset.mem_singleton,exists_eq_left] at eq
    simp only [anch1312UpperRows,MatroidIndepQueryTree.eval]
    by_cases yes : o (anch1312UpperPool P {x})=true
    · rw [if_pos yes,ih]
      simp [List.forall_mem_cons,(eq.mp yes)]
    · rw [if_neg yes]
      exact iff_of_false (by decide) (fun all => yes (eq.mpr (all x (List.mem_cons_self ..))))

private def anch1312UpperScan {k t : ℕ} (last : Finset (Fin k)) (xs : List (Fin t)) :
    List (Finset (Fin k)) → MatroidIndepQueryTree (Fin k ⊕ Fin t)
  | [] => anch1312UpperRows last xs
  | P::Ps => .query (anch1312UpperPool P Finset.univ) (anch1312UpperScan last xs Ps) (anch1312UpperRows P xs)

private theorem anch1312UpperScanDepth {k t : ℕ} (last : Finset (Fin k)) (xs : List (Fin t))
    (Ps : List (Finset (Fin k))) : (anch1312UpperScan last xs Ps).depth ≤ xs.length+Ps.length := by
  induction Ps with
  | nil => simp [anch1312UpperScan,anch1312UpperRowsDepth]
  | cons p ps ih =>
    simp only [anch1312UpperScan,MatroidIndepQueryTree.depth,anch1312UpperRowsDepth,List.length_cons]
    omega

private theorem anch1312UpperScanEval {k t : ℕ} (ht : 0<t) (last : Finset (Fin k)) (sz : last.card=2)
    (Ps : List (Finset (Fin k))) (cs : ∀ p∈Ps, p.card=2) (c : Fin k) (h : Option (Fin t))
    (o : Finset (Fin k ⊕ Fin t) → Bool) (raw : ∀ Q, o Q=true ↔ anch1312UpperAns Q c h)
    (cover : h=none → c∈last ∨ ∃ p∈Ps, c∈p) :
    (anch1312UpperScan last (List.finRange t) Ps).eval o=true ↔ h=none := by
  have rows (p : Finset (Fin k)) (hp : p.card=2) :
      (anch1312UpperRows p (List.finRange t)).eval o=true ↔ c∈p ∧ h=none := by
    rw [anch1312UpperRowsEval p hp _ c h o raw]
    constructor
    · intro a
      refine ⟨(a ⟨0,ht⟩ (List.mem_finRange _)).1,?_⟩
      cases h with
      | none => rfl
      | some v => exact ((a v (List.mem_finRange _)).2 rfl).elim
    · rintro ⟨hc,rfl⟩ x _
      exact ⟨hc,by simp⟩
  induction Ps with
  | nil =>
    simp only [anch1312UpperScan,rows last sz]
    exact ⟨And.right,fun hh => ⟨by simpa using cover hh,hh⟩⟩
  | cons p ps ih =>
    have hp := cs p (by simp)
    have pool := (raw _).trans (anch1312UpperPoolSpec p hp (Finset.univ : Finset (Fin t)) c h)
    simp only [anch1312UpperScan,MatroidIndepQueryTree.eval]
    by_cases yes : o (anch1312UpperPool p Finset.univ)=true
    · rw [if_pos yes,rows p hp]
      exact ⟨And.right,fun hh => ⟨(pool.mp yes).1,hh⟩⟩
    · rw [if_neg yes]
      apply ih (fun p' mem => cs p' (by simp [mem]))
      intro hh
      rcases cover hh with hl|⟨p',mem,hc⟩
      · exact .inl hl
      · rcases List.mem_cons.mp mem with eq|mem
        · subst p'
          exact (yes (pool.mpr ⟨hc,⟨⟨0,ht⟩,Finset.mem_univ _,by simp [hh]⟩⟩)).elim
        · exact .inr ⟨p',mem,hc⟩

theorem matroid_hidden_anchored_monochrome_adaptive_upper (k t : ℕ) (hk : 2≤k) (ht : 0<t) :
    ∃ T : MatroidIndepQueryTree (Fin k ⊕ Fin t), T.depth ≤ t+(k-1)/2 ∧
      ∀ (c : Fin k) (h : Option (Fin t)) (o : Finset (Fin k ⊕ Fin t) → Bool),
      (∀ Q, o Q=true ↔ (Finset.univ.filter fun a : Fin k => Sum.inl a ∈ Q ∧
        (a=c → ∀ i : Fin t, some i ≠ h → Sum.inr i ∈ Q)).card ≤ 1) →
      (T.eval o=true ↔ h=none) := by
  classical
  let m := (k-1)/2
  let pair (j : Fin (m+1)) : Finset (Fin k) :=
    {⟨2*j.val,by dsimp [m] at *; omega⟩,
     ⟨if 2*j.val+1<k then 2*j.val+1 else 0,by split_ifs <;> omega⟩}
  have dist (j : Fin (m+1)) : (pair j).card=2 := by
    apply Finset.card_pair_eq_two_iff.mpr
    intro eq
    have h := congrArg Fin.val eq
    change 2*j.val=(if 2*j.val+1<k then 2*j.val+1 else 0) at h
    split_ifs at h <;> omega
  let last := pair (Fin.last m)
  let ps := (List.finRange m).map (fun j => pair j.castSucc)
  have psok (p) (hp : p∈ps) : p.card=2 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact dist _
  refine ⟨anch1312UpperScan last (List.finRange t) ps,?_,?_⟩
  · simpa [ps,m] using anch1312UpperScanDepth last (List.finRange t) ps
  · intro c h o raw
    apply anch1312UpperScanEval ht last (dist _) ps psok c h o raw
    intro _
    let j : Fin (m+1) := ⟨c.val/2,by dsimp [m]; omega⟩
    have mem : c∈pair j := by
      simp only [pair,Finset.mem_insert,Finset.mem_singleton]
      by_cases even : c.val=2*j.val
      · exact .inl (Fin.ext even)
      · right
        apply Fin.ext
        change c.val=(if 2*j.val+1<k then 2*j.val+1 else 0)
        dsimp [j] at *
        split_ifs <;> omega
    by_cases eq : j.val=m
    · left
      change c∈pair (Fin.last m)
      rwa [←(show j=Fin.last m from Fin.ext eq)]
    · let i : Fin m := ⟨j.val,by omega⟩
      have same : i.castSucc=j := Fin.ext rfl
      exact .inr ⟨pair i.castSucc,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,by rwa [same]⟩
