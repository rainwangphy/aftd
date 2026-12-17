import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount

/-!
# quartic_cycle_count_even_or_one

Topic: graphs   Node: 2f47ac47b208

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. The empty subset always qualifies. Given any nonempty qualifying subset, taking symmetric difference with it acts without fixed points and preserves the parity at each vertex.

For any subset X of the edges of a finite simple graph, the number of even-degree edge subsets contained in X is either one or even.
-/

open Finset

theorem quartic_cycle_count_even_or_one {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj]
    (C : Finset (Finset D.edgeSet))
    (cycle : ∀ X : Finset D.edgeSet, X ∈ C ↔
      ∀ v : V, Even (X.filter (fun e => v ∈ e.val)).card) :
    ∀ X : Finset D.edgeSet, (C.filter fun c => c ⊆ X).card=1 ∨
      Even (C.filter fun c => c ⊆ X).card := by
  classical
  rw [Q3798Graph.fam_id D C cycle]
  intro X
  let S : Finset (Finset D.edgeSet) := (Q3798Graph.family D).filter fun c => c ⊆ X
  let T := Q3798Graph.enc (E:=D.edgeSet)
  have e : ∅∈S := by
    simp [S,Q3798Graph.even_mem,Q3798Graph.bd,Q3798Graph.enc,funext_iff]
  by_cases h : ∀ a ∈ S, a=∅
  · exact .inl (card_eq_one.mpr ⟨∅,by ext a;rw [mem_singleton];exact ⟨h a,fun z => z.symm ▸ e⟩⟩)
  push Not at h
  obtain ⟨a,ha,ne⟩ := h
  right
  rw [←ZMod.natCast_eq_zero_iff_even]
  change (S.card:ZMod 2)=0
  rw [show (S.card:ZMod 2)=∑ _b ∈ S, (1:ZMod 2) by simp]
  let f (b) := Q3798Graph.dec (T b+T a)
  have t (b) : T (f b)=T b+T a := Q3798Graph.enc_dec _
  apply sum_involution (fun b _ => f b)
  · intro b _;decide
  · intro b _ _ eq
    have d := t b
    rw [eq] at d
    have z : T a=0 := (left_eq_add.mp d)
    exact ne.ne_empty (Q3798Graph.enc_inj (z.trans (by ext;simp [Q3798Graph.enc])))
  · intro b hb
    have u (c) (hc : c∈S) : Q3798Graph.bd D (T c)=0 :=
      (Q3798Graph.even_mem _ _).mp (mem_filter.mp hc).1
    refine mem_filter.mpr ⟨(Q3798Graph.even_mem D _).mpr ?_,?_⟩
    · change Q3798Graph.bd D (T (f b))=0
      rw [t,Q3798Graph.bd_add,u a ha,u b hb,zero_add]
    intro i hi
    by_contra hn
    have d := (Q3798Graph.enc_eq (f b) i).mpr hi
    change T (f b) i=1 at d
    have l := (Q3798Graph.enc_zero b i).mpr (fun h => hn ((mem_filter.mp hb).2 h))
    have r := (Q3798Graph.enc_zero a i).mpr (fun h => hn ((mem_filter.mp ha).2 h))
    rw [t,Pi.add_apply,show T b i=0 from l,show T a i=0 from r] at d
    rw [zero_add] at d;exact zero_ne_one d
  intro b _
  apply Q3798Graph.enc_inj
  change T (f (f b))=T b
  rw [t,t,add_assoc,Q3798Fourier.dbl,add_zero]
