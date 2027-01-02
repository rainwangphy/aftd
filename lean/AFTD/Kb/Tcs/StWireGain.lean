import AFTD.Prelude
import AFTD.Kb.Tcs.StChainWalk

/-!
# st_wire_gain

Topic: graphs   Node: fb07adbe5417

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103305.

Let P be a walk from x to a distinct y. Assume the extra vertex z followed by the incoming vertices of an STWire.RowPlan and then the support of P has no repetitions. Let a immediately precede b in P, with z adjacent to a and the first incoming vertex (default z) adjacent to b. Suppose all planned blocks are present and avoid the cut a,b. There is a simple path with the same ends whose support is a permutation of that combined list and whose length increases by one more than the number of blocks.
-/

set_option maxHeartbeats 1500000
namespace STWire
variable {V : Type*}

def OrderedPair (l : List V) (a b : V) : Prop :=
  ∃ p q : List V, l = p ++ a :: b :: q

def RouteBond (l : List V) (a b : V) : Prop :=
  OrderedPair l a b ∨ OrderedPair l b a

variable {l r : List V} {a b x y : V}

lemma OrderedPair.left_unique (h : OrderedPair l a b) (nd : l.Nodup)
    (p q : List V) (e : l = p ++ a :: q) : ∃ r, q = b :: r := by
  obtain ⟨u,v,orig⟩ := h
  rw [e] at nd
  have hp : a ∉ p := fun ha => List.disjoint_of_nodup_append nd ha (by simp)
  have hq : a ∉ q := (List.nodup_cons.mp nd.of_append_right).1
  exact ⟨v, ((List.append_cons_inj_of_notMem hp hq).mp (e.symm.trans orig)).2.2⟩

lemma OrderedPair.reverse (h : OrderedPair l a b) : OrderedPair l.reverse b a := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨v.reverse,u.reverse,by simp [List.reverse_append, List.reverse_cons, List.append_assoc]⟩

lemma OrderedPair.left (h : OrderedPair l a b) (p : List V) : OrderedPair (l ++ p) a b := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨u,v ++ p,by simp [List.append_assoc]⟩

lemma OrderedPair.right (h : OrderedPair l a b) (p : List V) : OrderedPair (p ++ l) a b := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨p ++ u,v,by simp [List.append_assoc]⟩

-- Compare the cut between l and r with the prefix before the pair.
-- A single extra element on the left is exactly the excluded crossing.
lemma OrderedPair.split (h : OrderedPair (l ++ r) a b) (hx : l.getLast? = some x)
    (hy : r.head? = some y) (bad : ¬ (a = x ∧ b = y)) :
    OrderedPair l a b ∨ OrderedPair r a b := by
  obtain ⟨p,q,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨s,_,hr⟩ | ⟨s,hl,hs⟩
  · exact Or.inr ⟨s,q,hr⟩
  cases s with
  | nil => exact Or.inr ⟨[],q,hs.symm⟩
  | cons u s =>
    rw [List.cons_append, List.cons.injEq] at hs
    obtain ⟨au,rest⟩ := hs
    subst u
    cases s with
    | nil =>
      have ha : l.getLast? = some a := List.getLast?_eq_some_iff.mpr ⟨p,hl⟩
      have hb : r.head? = some b := List.head?_eq_some_iff.mpr ⟨q,rest.symm⟩
      exact (bad ⟨Option.some.inj (ha.symm.trans hx),Option.some.inj (hb.symm.trans hy)⟩).elim
    | cons v s =>
      rw [List.cons_append, List.cons.injEq] at rest
      obtain ⟨bv,_⟩ := rest
      subst v
      exact Or.inl ⟨p,s,hl⟩

lemma RouteBond.symm (h : RouteBond l a b) : RouteBond l b a := by
  rcases h with h | h
  · exact Or.inr h
  exact Or.inl h

lemma RouteBond.reverse (h : RouteBond l a b) : RouteBond l.reverse a b := by
  rcases h with h | h
  · exact Or.inr h.reverse
  exact Or.inl h.reverse

lemma RouteBond.left (h : RouteBond l a b) (p : List V) : RouteBond (l ++ p) a b := by
  rcases h with h | h
  · exact Or.inl (h.left p)
  exact Or.inr (h.left p)

lemma RouteBond.right (h : RouteBond l a b) (p : List V) : RouteBond (p ++ l) a b := by
  rcases h with h | h
  · exact Or.inl (h.right p)
  exact Or.inr (h.right p)

lemma RouteBond.split (h : RouteBond (l ++ r) a b) (hx : l.getLast? = some x)
    (hy : r.head? = some y) (bad : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
    RouteBond l a b ∨ RouteBond r a b := by
  rcases h with h | h
  · rcases h.split hx hy (fun e => bad (Or.inl e)) with g | g
    · exact Or.inl (Or.inl g)
    exact Or.inr (Or.inl g)
  rcases h.split hx hy (fun e => bad (Or.inr ⟨e.2,e.1⟩)) with g | g
  · exact Or.inl (Or.inr g)
  exact Or.inr (Or.inr g)

end STWire

open STWire

theorem st_bond_split {V : Type*} {l r : List V} {a b x y : V}
    (h : RouteBond (l ++ r) a b) (hx : l.getLast? = some x)
    (hy : r.head? = some y) (bad : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
    RouteBond l a b ∨ RouteBond r a b := by
  exact h.split hx hy bad

namespace STWire

def WithEnds {V : Type*} (R : V → V → Prop) (x y a b : V) : Prop :=
  R a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

-- Cutting an oriented bond starts the new path at its second vertex.
private lemma open_forward {V : Type*} {R : V → V → Prop} {x y : V}
    (l : List V) (nd : l.Nodup) (ch : l.IsChain (WithEnds R x y)) (bond : OrderedPair l x y)
    (close : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, R a b) :
    ∃ t : List V, t.Perm l ∧ t.IsChain R ∧ t.head? = some y ∧ t.getLast? = some x := by
  obtain ⟨p,q,h⟩ := bond
  let u := p ++ [x]
  let v := y :: q
  have split : l = u ++ v := by simp [u,v,h,List.append_assoc]
  rw [split] at nd ch close ⊢
  have xu : x ∈ u := by simp [u]
  have yv : y ∈ v := by simp [v]
  have une : u ≠ [] := List.ne_nil_of_mem xu
  have vne : v ≠ [] := List.ne_nil_of_mem yv
  have yu : y ∉ u := fun h => nd.disjoint h yv
  have xv : x ∉ v := fun h => nd.disjoint xu h
  have cu : u.IsChain R := by
    apply ch.left_of_append.imp_of_mem_imp
    intro a b ha hb hab
    rcases hab with e | ⟨_,e⟩ | ⟨e,_⟩
    · exact e
    · exact (yu (e ▸ hb)).elim
    · exact (yu (e ▸ ha)).elim
  have cv : v.IsChain R := by
    apply ch.right_of_append.imp_of_mem_imp
    intro a b ha hb hab
    rcases hab with e | ⟨e,_⟩ | ⟨_,e⟩
    · exact e
    · exact (xv (e ▸ ha)).elim
    · exact (xv (e ▸ hb)).elim
  rw [List.getLast?_append_of_ne_nil u vne, List.head?_append_of_ne_nil u une] at close
  refine ⟨v ++ u, List.perm_append_comm, cv.append cu close, ?_, ?_⟩
  · exact List.head?_eq_some_iff.mpr ⟨q ++ u,rfl⟩
  · exact List.getLast?_eq_some_iff.mpr ⟨v ++ p,by simp [u,List.append_assoc]⟩

end STWire

open STWire

theorem st_open_ring {V : Type*} {R : V → V → Prop}
    (sym : ∀ ⦃a b⦄, R a b → R b a) {x y : V} (xy : x ≠ y)
    (l : List V) (nd : l.Nodup) (ch : l.IsChain (WithEnds R x y)) (bond : RouteBond l x y)
    (close : ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, R a b) :
    ∃ t : List V, t.Perm l ∧ t.IsChain R ∧ t.head? = some x ∧ t.getLast? = some y := by
  clear xy
  rcases bond with h | h
  · obtain ⟨t,perm,chain,first,last⟩ := open_forward l nd ch h close
    refine ⟨t.reverse, (List.reverse_perm t).trans perm,
      List.isChain_reverse.mpr (chain.imp sym), ?_, ?_⟩
    · rw [List.head?_reverse, last]
    · rw [List.getLast?_reverse, first]
  · have ch' : l.IsChain (WithEnds R y x) := by
      apply ch.imp
      intro a b hab
      rcases hab with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    exact open_forward l nd ch' h close

open STWire

private theorem st_pivot_after {V : Type*} {l : List V} {a b c : V}
    (nd : l.Nodup) (ba : OrderedPair l b a) (bc : OrderedPair l b c) : a = c := by
  obtain ⟨p, q, e⟩ := bc
  obtain ⟨r, h⟩ := ba.left_unique nd p (c :: q) e
  exact (List.cons.inj h).1.symm

private theorem st_pivot_reverse {V : Type*} {l : List V} {a b : V}
    (h : OrderedPair l a b) : OrderedPair l.reverse b a := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨q.reverse, p.reverse, by simp [List.reverse_append, List.append_assoc]⟩

theorem st_pivot_side {V : Type*} (l : List V) (nd : l.Nodup) (a b c : V)
    (ac : a ≠ c) (ab : RouteBond l a b) (bc : RouteBond l b c) :
    (OrderedPair l a b ∧ OrderedPair l b c) ∨ (OrderedPair l c b ∧ OrderedPair l b a) := by
  rcases ab with ab | ba <;> rcases bc with bc | cb
  · exact Or.inl ⟨ab, bc⟩
  · exact (ac (st_pivot_after (List.nodup_reverse.mpr nd)
      (st_pivot_reverse ab) (st_pivot_reverse cb))).elim
  · exact (ac (st_pivot_after nd ba bc)).elim
  · exact Or.inr ⟨cb, ba⟩

namespace STWire

variable {V : Type*}

def DifferentPair (a b x y : V) : Prop := ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))

def KeepPairs (l t : List V) (x y : V) : Prop :=
  ∀ ⦃a b⦄, RouteBond l a b → DifferentPair a b x y → RouteBond t a b

end STWire

open STWire

theorem st_pass_row {V : Type*} {R : V → V → Prop}
    (sym : ∀ ⦃a b⦄, R a b → R b a)
    (l : List V) (ch : l.IsChain R) (u x y : V)
    (h : OrderedPair l x y) (first : ∀ v ∈ l.head?, R u v) (pivot : R u y) :
    ∃ t : List V, t.Perm (u :: l) ∧ t.IsChain R ∧ t.head? = some x ∧
      t.getLast? = l.getLast? ∧ KeepPairs l t x y := by
  obtain ⟨p,q,rfl⟩ := h
  let A := p ++ [x]
  let B := y :: q
  have eq : p ++ x :: y :: q = A ++ B := by simp [A,B]
  rw [eq] at ch first ⊢
  have left : A.getLast? = some x := by simp [A]
  have right : B.head? = some y := rfl
  have na : A ≠ [] := by simp [A]
  have nb : B ≠ [] := List.cons_ne_nil _ _
  refine ⟨A.reverse ++ u :: B,?_,?_,?_,?_,?_⟩
  · have a := List.Perm.append_right (u :: B) (List.reverse_perm A)
    exact a.trans List.perm_middle
  · have rev : A.reverse.IsChain R := List.isChain_reverse.mpr (ch.left_of_append.imp sym)
    have post : (u :: B).IsChain R := by
      apply List.isChain_cons.mpr
      exact ⟨by simpa [B] using pivot, ch.right_of_append⟩
    apply rev.append post
    rw [List.head?_append_of_ne_nil _ na] at first
    rw [List.getLast?_reverse]
    intro a ha b hb
    have eqb : b = u := by simpa [Option.mem_def,eq_comm] using hb
    rw [eqb]
    exact sym (first a ha)
  · rw [List.head?_append_of_ne_nil _ (by simpa using na),List.head?_reverse,left]
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ nb]
    simp [B]
  · intro a b hab different
    rcases hab.split left right different with hA|hB
    · exact hA.reverse.left _
    · have hb : RouteBond (u :: B) a b := hB.right [u]
      exact hb.right _

namespace STWire

structure TurnBlock (V : Type*) where
  a : V
  b : V
  c : V

variable {V : Type*}

def TurnBlock.Edge (g : TurnBlock V) (u v : V) : Prop :=
  (u = g.a ∧ v = g.b) ∨ (u = g.b ∧ v = g.c) ∨
  (u = g.c ∧ v = g.b) ∨ (u = g.b ∧ v = g.a)

def TurnBlock.On (g : TurnBlock V) (l : List V) : Prop :=
  RouteBond l g.a g.b ∧ RouteBond l g.b g.c

def TurnBlock.Fit (g : TurnBlock V) (R : V → V → Prop) (u v : V) : Prop :=
  g.a ≠ g.c ∧
  ((R v g.a ∧ R u g.b) ∨ (R v g.b ∧ R u g.c)) ∧
  ((R v g.c ∧ R u g.b) ∨ (R v g.b ∧ R u g.a))

def TurnBlock.Avoid (g : TurnBlock V) (x y : V) : Prop :=
  DifferentPair g.a g.b x y ∧ DifferentPair g.b g.c x y

def TurnBlock.Apart (g h : TurnBlock V) : Prop := ∀ x y, g.Edge x y → h.Avoid x y

lemma TurnBlock.carry {g : TurnBlock V} {l t : List V} {x y : V} (present : g.On l)
    (free : g.Avoid x y) (h : KeepPairs l t x y) : g.On t :=
  ⟨h present.1 free.1,h present.2 free.2⟩

end STWire

open STWire

theorem st_pass_block {V : Type*} {R : V → V → Prop}
    (l : List V) (nd : l.Nodup) (g : TurnBlock V) (present : g.On l)
    (u v : V) (fit : g.Fit R u v) :
    ∃ a b, g.Edge a b ∧ OrderedPair l a b ∧ R v a ∧ R u b := by
  rcases st_pivot_side l nd g.a g.b g.c fit.1 present.1 present.2 with ⟨h,k⟩|⟨h,k⟩
  · rcases fit.2.1 with t|t
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,h,t⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),k,t⟩
  · rcases fit.2.2 with t|t
    · exact ⟨_,_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),h,t⟩
    · exact ⟨_,_,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),k,t⟩

namespace STWire

variable {V : Type*}

abbrev Turns (V : Type*) := List (V × TurnBlock V)

def firstRow (z : V) : Turns V → V
  | [] => z
  | (u,_) :: _ => u

def RowPlan (R : V → V → Prop) (x y z : V) : Turns V → Prop
  | [] => True
  | (u,g) :: w => g.Fit R u (firstRow z w) ∧
    (∀ a b, g.Edge a b → DifferentPair x y a b) ∧
    (∀ t ∈ w, g.Apart t.2) ∧ RowPlan R x y z w

lemma plusSym {R : V → V → Prop} (sym : ∀ ⦃a b⦄, R a b → R b a)
    {x y : V} : ∀ ⦃a b⦄, WithEnds R x y a b → WithEnds R x y b a := by
  rintro a b (h|h|h)
  · exact Or.inl (sym h)
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)

end STWire

open STWire

theorem st_thread_rows {V : Type*} {R : V → V → Prop}
    (sym : ∀ ⦃a b⦄, R a b → R b a) (x y z : V) (w : Turns V)
    (plan : RowPlan R x y z w) (l : List V)
    (nd : (w.map Prod.fst ++ l).Nodup) (ch : l.IsChain (WithEnds R x y))
    (mark : RouteBond l x y) (ready : ∀ t ∈ w, t.2.On l)
    (first : ∀ v ∈ l.head?, R (firstRow z w) v) :
    ∃ t : List V, t.Perm (w.map Prod.fst ++ l) ∧ t.IsChain (WithEnds R x y) ∧
      RouteBond t x y ∧ t.getLast? = l.getLast? ∧ ∀ v ∈ t.head?, R z v := by
  induction w generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,ch,mark,rfl,first⟩
  | cons job w ih =>
    obtain ⟨u,g⟩ := job
    obtain ⟨fit,free,apart,plan'⟩ := plan
    have hg : g.On l := ready (u,g) (by simp)
    obtain ⟨a,b,hab,cut,va,ub⟩ := st_pass_block l nd.of_append_right g hg u (firstRow z w) fit
    obtain ⟨t,perm,ct,ht,lt,keep⟩ := st_pass_row (plusSym sym) l ch u a b cut
      (fun j hj => Or.inl (first j hj)) (Or.inl ub)
    have perm' : (w.map Prod.fst ++ t).Perm (((u,g)::w).map Prod.fst ++ l) :=
      (perm.append_left _).trans List.perm_middle
    have rest : ∀ j ∈ w, j.2.On t := fun j hj => TurnBlock.carry
      (ready j (List.mem_cons_of_mem _ hj)) (apart j hj a b hab) keep
    have start : ∀ j ∈ t.head?, R (firstRow z w) j := by
      rw [ht]
      simpa [Option.mem_def] using va
    obtain ⟨s,ps,cs,ms,ls,hs⟩ := ih plan' t (perm'.symm.nodup nd) ct
      (keep mark (free a b hab)) rest start
    exact ⟨s,ps.trans perm',cs,ms,ls.trans lt,hs⟩

open STWire

theorem st_split_spine {V : Type*} {R : V → V → Prop} (x y : V) (l : List V)
    (ch : l.IsChain R) (hd : l.head? = some x) (last : l.getLast? = some y)
    (a b : V) (h : OrderedPair l a b) :
    ∃ t : List V, t.Perm l ∧ t.IsChain (WithEnds R x y) ∧ RouteBond t x y ∧
      t.head? = some b ∧ t.getLast? = some a ∧ KeepPairs l t a b := by
  obtain ⟨p,q,e⟩ := h
  let A := p ++ [a]
  let B := b :: q
  have eq : l = A ++ B := by simp [e,A,B]
  rw [eq] at ch hd last ⊢
  have left : A.getLast? = some a := by simp [A]
  have right : B.head? = some b := rfl
  have na : A ≠ [] := by simp [A]
  have nb : B ≠ [] := List.cons_ne_nil _ _
  rw [List.head?_append_of_ne_nil _ na] at hd
  rw [List.getLast?_append_of_ne_nil _ nb] at last
  refine ⟨B ++ A,List.perm_append_comm,?_,?_,?_,?_,?_⟩
  · have sub : ∀ ⦃u v⦄, R u v → WithEnds R x y u v := fun _ _ h => Or.inl h
    apply (ch.right_of_append.imp sub).append (ch.left_of_append.imp sub)
    rw [hd,last]
    simp [Option.mem_def,WithEnds]
  · obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp hd
    exact Or.inr ⟨u,v,by simp [hu,hv,List.append_assoc]⟩
  · rw [List.head?_append_of_ne_nil _ nb,right]
  · rw [List.getLast?_append_of_ne_nil _ na,left]
  · intro u v huv diff
    rcases huv.split left right diff with ha|hb
    · exact ha.right _
    · exact hb.left _

open SimpleGraph SimpleGraph.Walk STWire

theorem st_wire_gain {V : Type*} {G : SimpleGraph V} {x y : V} (xy : x ≠ y)
    (P : G.Walk x y) (a b z : V) (w : Turns V)
    (nd : (z :: (w.map Prod.fst ++ P.support)).Nodup)
    (cut : OrderedPair P.support a b) (za : G.Adj z a) (fb : G.Adj (firstRow z w) b)
    (plan : RowPlan G.Adj x y z w)
    (ready : ∀ j ∈ w, j.2.On P.support ∧ j.2.Avoid a b) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.length = P.length + (w.length + 1) ∧
      Q.support.Perm (z :: (w.map Prod.fst ++ P.support)) := by
  have sym : ∀ ⦃u v⦄, G.Adj u v → G.Adj v u := fun _ _ h => h.symm
  have hd : P.support.head? = some x := by
    rw [List.head?_eq_some_head P.support_ne_nil,P.head_support]
  have last : P.support.getLast? = some y := by
    rw [List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  obtain ⟨t,pt,ct,mt,ht,lt,keep⟩ := st_split_spine x y P.support
    P.isChain_adj_support hd last a b cut
  have pt' := pt.append_left (w.map Prod.fst)
  have allOn : ∀ j ∈ w, j.2.On t :=
    fun j hj => TurnBlock.carry (ready j hj).1 (ready j hj).2 keep
  have first : ∀ v ∈ t.head?, G.Adj (firstRow z w) v := by
    rw [ht]
    simpa [Option.mem_def] using fb
  obtain ⟨l,pl,cl,ml,ll,hl⟩ := st_thread_rows sym x y z w plan t
    (pt'.symm.nodup (List.nodup_cons.mp nd).2) ct mt allOn first
  have perm := (pl.trans pt').cons z
  have ch : (z :: l).IsChain (WithEnds G.Adj x y) :=
    List.isChain_cons.mpr ⟨fun v hv => Or.inl (hl v hv),cl⟩
  have nz : l ≠ [] := by
    have e := ll.trans lt
    rintro rfl
    simp at e
  have close : ∀ u ∈ (z :: l).getLast?, ∀ v ∈ (z :: l).head?, G.Adj u v := by
    rw [List.getLast?_cons_of_ne_nil nz,ll,lt]
    simpa [Option.mem_def] using za.symm
  have mark : RouteBond (z :: l) x y := ml.right [z]
  obtain ⟨s,ps,cs,hs,ls⟩ := st_open_ring sym xy _ (perm.symm.nodup nd) ch mark close
  have hd' : s.headD y = x := by simp [List.headD_eq_head?_getD,hs]
  obtain ⟨Q,hq,eq,_⟩ := st_chain_walk s (ps.symm.nodup (perm.symm.nodup nd)) hd' ls
    G.Adj sym (fun {_ _} h => h) cs
  have e : Q.support.Perm (z :: (w.map Prod.fst ++ P.support)) := by
    rw [eq]
    exact ps.trans perm
  refine ⟨Q,hq,?_,e⟩
  have len := e.length_eq
  rw [length_support,List.length_cons,List.length_append,List.length_map,length_support] at len
  omega
