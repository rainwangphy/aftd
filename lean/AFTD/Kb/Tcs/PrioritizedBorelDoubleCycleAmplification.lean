import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385StateWalk
import AFTD.Kb.Tcs.PrioritizedBorelNoDoubleCycleSegments

/-!
# prioritized_borel_double_cycle_amplification

Topic: automata   Node: 578fb7586fb5

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

Two different closed walks from one state spelling the same word give 2^n different closed walks spelling a common word of n times the original length.
-/

theorem prioritized_borel_double_cycle_amplification {Q : Type} (T : Q → Bool → Q → Prop)
    (q : Q) (x y : List (Bool × Q)) (hx : Op1385StateWalk T q x q) (hy : Op1385StateWalk T q y q)
    (hw : x.map Prod.fst = y.map Prod.fst) (hne : x ≠ y) (n : ℕ) :
    ∃ (w : List Bool) (F : Finset (List (Bool × Q))), w.length = n*x.length ∧ F.card = 2^n ∧
      ∀ z ∈ F, Op1385StateWalk T q z q ∧ z.map Prod.fst = w := by
  classical
  have hlen : x.length = y.length := by simpa using congrArg List.length hw
  induction n with
  | zero =>
    refine ⟨[],{[]},by simp,by simp,?_⟩
    intro z hz
    have he : z = [] := Finset.mem_singleton.mp hz
    subst z
    exact ⟨.root,rfl⟩
  | succ n ih =>
    obtain ⟨w,F,hwlen,hcard,hF⟩ := ih
    let embed (a : List (Bool × Q)) : List (Bool × Q) ↪ List (Bool × Q) :=
      ⟨(fun l => l ++ a), fun _ _ h => List.append_cancel_right h⟩
    have hd : Disjoint (F.map (embed x)) (F.map (embed y)) := by
      rw [Finset.disjoint_left]
      intro l hl hr
      obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hl
      obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hr
      have heq : u ++ x = v ++ y := hu.trans hv.symm
      exact hne (List.append_inj_right' heq hlen)
    refine ⟨w ++ x.map Prod.fst,F.map (embed x) ∪ F.map (embed y),?_,?_,?_⟩
    · simp [hwlen,Nat.succ_mul]
    · rw [Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map,hcard,pow_succ]
      omega
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
        exact ⟨op1385_walk_append (hF t ht).1 hx,by change (t ++ x).map Prod.fst = _; rw [List.map_append,(hF t ht).2]⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
        exact ⟨op1385_walk_append (hF t ht).1 hy,by change (t ++ y).map Prod.fst = _; rw [List.map_append,(hF t ht).2,hw]⟩
