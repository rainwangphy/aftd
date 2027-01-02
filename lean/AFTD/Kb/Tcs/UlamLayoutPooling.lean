import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamThreeRigidityReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamThreeMissingTraces

/-!
# ulam_layout_pooling

Topic: combinatorics   Node: 67123d59662f

Provenance: original. Related work: IN-3974, OP-4544. Conjecture 1 of arXiv:2403.02276 and the question at diameter n-3 in Section 6 of arXiv:2612.40620. Cross-family extension of the layout approach. See state/campaigns/ulam_three_anticode/pooled.md for the arc count and layout.md for the one-order criterion. Reuses the two reversing lists of ulam_three_two_orders.

Let n be at least three and x,y,z distinct labels. Let F and G be two families of permutations of the n labels. Every member of F has x before y before z. No member of G has this order. Distinct members of G have different layouts, meaning some label outside x,y,z has different positions in the two words. Suppose every member of F shares a common subsequence of length at least three with every member of G. Then the sum of the two sizes is at most n!/6. Neither family has an internal agreement hypothesis.
-/

namespace UArc
open UStar UBound ULay Finset
open scoped List Classical
variable {n : ℕ}
abbrev Arc (n : ℕ) := Row n × Row n
def src (p : Arc n) := p.1 ++ p.2
def dst (p : Arc n) := p.2 ++ p.1
def D (p u : Arc n) : Prop := ∃ L R : Row n, p.1 = L ++ u.1 ++ R ∧ u.2 = R ++ p.2 ++ L
def I (p u : Arc n) : Prop := src p = dst u ∨ dst p = src u
def Frame (p r : Arc n) (x y z : Fin n) :=
  mark p.1 x p.2 y r.2.reverse z r.1.reverse
def Opp (u v : Arc n) (i j k : Fin n) := Frame v.swap u.swap i j k
def Rel (a f : Fin n) (p u : Arc n) : Prop := if a = f then I p u else D p u

noncomputable section
variable {p q u : Arc n} {A E : Finset (Arc n)}
def Both (A : Finset (Arc n)) (u : Arc n) : Prop :=
  (∃ p ∈ A, D p u) ∧ ∃ q ∈ A, I q u

def side (b : Bool) (p : Arc n) : Row n := if b then dst p else src p
def Joins (u : Arc n) (x y : Row n) : Prop :=
  (src u = x ∧ dst u = y) ∨ (src u = y ∧ dst u = x)

lemma Joins.swap {x y : Row n} (h : Joins u x y) : Joins u y x := h.symm
lemma Joins.unique {x y z : Row n} (h : Joins u x y) (k : Joins u x z) : y=z := by
  rcases h with h|h <;> rcases k with k|k <;> grind

lemma simple (nod : (src p).Nodup) (ep : src p ≠ dst p) (eq : src q ≠ dst q)
    (s : src p = src q) (t : dst p = dst q) : p=q := by
  have aux {p q : Arc n} (nod : (src p).Nodup) (eq : src q ≠ dst q)
      (t : dst p = dst q) (L : Row n) (h : q.1 = p.1 ++ L) (g : p.2 = L ++ q.2) :
      p=q := by
    cases L with
    | nil => exact Prod.ext (by simpa using h.symm) (by simpa using g)
    | cons a l =>
      have k : q.2 ≠ [] := by intro z; exact eq (by simp [src,dst,z])
      have bad : a ∈ q.2 := by
        revert t g k
        cases v : q.2 with
        | nil => simp
        | cons b r =>
          intro t g _
          unfold dst at t
          rw [g,v] at t
          simp only [List.cons_append, List.cons.injEq] at t
          exact List.mem_cons.mpr (.inl t.1)
      unfold src at nod
      rw [g] at nod
      have dn := (List.nodup_append.mp nod).2.1
      exact False.elim ((List.nodup_cons.mp dn).1 (List.mem_append_right _ bad))
  rcases List.append_eq_append_iff.mp s with ⟨L,h,g⟩|⟨L,h,g⟩
  · exact aux nod eq t L h g
  · exact (aux (s ▸ nod) ep t.symm L h g).symm

lemma pair_end {b : Bool} (hp : p ∈ A) (hq : q ∈ A) (h : side (!b) p = side (!b) q) :
    ∃ u, Both A u ∧ Joins u (side b p) (side b q) := by
  have left {p q : Arc n} (hp : p ∈ A) (hq : q ∈ A)
      (L : Row n) (a : q.1 = p.1 ++ L) (c : p.2 = L ++ q.2) :
      ∃ u, Both A u ∧ Joins u (dst p) (dst q) := by
    refine ⟨(L,q.2++p.1), ⟨⟨q,hq,p.1,[],?_,?_⟩,⟨p,hp,Or.inr ?_⟩⟩, Or.inl ⟨?_,?_⟩⟩
    all_goals simp [src,dst,a,c,List.append_assoc]
  have right {p q : Arc n} (hp : p ∈ A) (hq : q ∈ A)
      (L : Row n) (a : q.2 = p.2 ++ L) (c : p.1 = L ++ q.1) :
      ∃ u, Both A u ∧ Joins u (src p) (src q) := by
    refine ⟨(L,q.1++p.2), ⟨⟨p,hp,[],q.1,?_,?_⟩,⟨q,hq,Or.inl ?_⟩⟩, Or.inl ⟨?_,?_⟩⟩
    all_goals simp [src,dst,a,c,List.append_assoc]
  cases b
  · change dst p = dst q at h
    rcases List.append_eq_append_iff.mp h with ⟨L,a,c⟩|⟨L,a,c⟩
    · exact right hp hq L a c
    obtain ⟨u,k,g⟩ := right hq hp L a c
    exact ⟨u,k,g.swap⟩
  · change src p = src q at h
    rcases List.append_eq_append_iff.mp h with ⟨L,a,c⟩|⟨L,a,c⟩
    · exact left hp hq L a c
    obtain ⟨u,k,g⟩ := left hq hp L a c
    exact ⟨u,k,g.swap⟩

def Based (E : Finset (Arc n)) (u : Arc n) : Prop :=
  ∃ b : Bool, ∃ p ∈ E, ∃ q ∈ E, Joins u (side b p) (side b q)
def degree (E : Finset (Arc n)) (p : Arc n) (b : Bool) :=
  E.filter fun q => side b q = side b p

lemma peel (h : ∀ p ∈ E, (src p).Nodup) (dif : ∀ p ∈ E, ∀ q ∈ E, src p ≠ dst q) :
    ∃ Y : Finset (Arc n), E.card ≤ Y.card ∧ ∀ u ∈ Y, Both E u ∧ Based E u := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases empty : E = ∅
    · exact ⟨∅,by simp [empty],by simp⟩
    have pos := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨⟨p,b⟩,pb,sm⟩ := Finset.exists_min_image (E ×ˢ (univ : Finset Bool))
      (fun t => (degree E t.1 t.2).card) (pos.product univ_nonempty)
    have hp := (mem_product.mp pb).1
    have le : (degree E p b).card ≤ (degree E p (!b)).card :=
      sm (p,!b) (mem_product.mpr ⟨hp,mem_univ _⟩)
    let R := E.filter fun q => side b q ≠ side b p
    have sub : R ⊆ E := filter_subset _ _
    have ss : R ⊂ E := ⟨sub,fun bad => (mem_filter.mp (bad hp)).2 rfl⟩
    obtain ⟨Y,cy,hy⟩ := ih R ss (fun q v => h q (sub v))
      (fun q v r w => dif q (sub v) r (sub w))
    have free (q) (w : q ∈ R) (a : Bool) : side b p ≠ side a q := by
      by_cases e : b = a
      · subst a; exact ((mem_filter.mp w).2).symm
      cases b <;> cases a <;> first | contradiction | exact dif _ hp _ (sub w) | exact (dif _ (sub w) _ hp).symm
    have get (q) (hq : q ∈ degree E p (!b)) :
        ∃ u, Both E u ∧ Joins u (side b p) (side b q) := by
      obtain ⟨v,g⟩ := mem_filter.mp hq
      exact pair_end hp v g.symm
    choose! f hf using get
    let N := degree E p (!b)
    have inj : Set.InjOn f ↑N := by
      intro q qn z zn eq
      have g := (hf q qn).2
      rw [eq] at g
      have a := g.unique (hf z zn).2
      obtain ⟨v,u⟩ := mem_filter.mp (show q ∈ degree E p (!b) from qn)
      obtain ⟨w,t⟩ := mem_filter.mp (show z ∈ degree E p (!b) from zn)
      have d := u.trans t.symm
      apply simple (h q v) (dif _ v _ v) (dif _ w _ w)
      · cases b
        · exact a
        · exact d
      · cases b
        · exact d
        · exact a
    have dis : Disjoint (N.image f) Y := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨q,qn,rfl⟩ := mem_image.mp h1
      obtain ⟨a,v,vr,w,wr,j⟩ := (hy _ h2).2
      rcases (hf q qn).2 with g|g <;> rcases j with t|t
      · exact free _ vr a (g.1.symm.trans t.1)
      · exact free _ wr a (g.1.symm.trans t.1)
      · exact free _ wr a (g.2.symm.trans t.2)
      · exact free _ vr a (g.2.symm.trans t.2)
    refine ⟨N.image f ∪ Y,?_,?_⟩
    · rw [card_union_of_disjoint dis,card_image_of_injOn inj]
      have t : (degree E p b).card + R.card = E.card :=
        Finset.card_filter_add_card_filter_not (s:=E) (fun q => side b q = side b p)
      exact t ▸ Nat.add_le_add le cy
    · intro u hu
      rcases mem_union.mp hu with g|g
      · obtain ⟨q,qn,rfl⟩ := mem_image.mp g
        exact ⟨(hf q qn).1,b,p,hp,q,(mem_filter.mp qn).1,(hf q qn).2⟩
      · obtain ⟨⟨⟨v,w,j⟩,⟨l,e,t⟩⟩,a,z,k,y,c,d⟩ := hy _ g
        exact ⟨⟨⟨v,sub w,j⟩,⟨l,sub e,t⟩⟩,a,z,sub k,y,sub c,d⟩

lemma expand (h : ∀ p ∈ A, (src p).Nodup) :
    ∃ Y : Finset (Arc n), A.card ≤ Y.card ∧ ∀ u ∈ Y, Both A u := by
  let lost (p : Arc n) := ¬ ∃ q ∈ A, I q p
  let E := A.filter lost
  let R := A.filter fun p => ¬ lost p
  have sub : E ⊆ A := filter_subset _ _
  have dif (p) (hp : p ∈ E) (q) (hq : q ∈ A) : src p ≠ dst q :=
    fun eq => (mem_filter.mp hp).2 ⟨q,hq,.inr eq.symm⟩
  have opp (p) (hp : p ∈ E) (q) (hq : q ∈ A) : dst p ≠ src q :=
    fun eq => (mem_filter.mp hp).2 ⟨q,hq,.inl eq.symm⟩
  obtain ⟨Y,cy,hy⟩ := peel (E:=E) (fun p g => h p (sub g)) (fun p g q k => dif p g q (sub k))
  have dis : Disjoint Y R := by
    rw [Finset.disjoint_left]
    intro u hu h1
    have ua := (mem_filter.mp h1).1
    obtain ⟨b,p,hp,q,hq,t⟩ := (hy _ hu).2
    cases b <;> rcases t with k|k
    · exact dif q hq _ ua k.2.symm
    · exact dif p hp _ ua k.2.symm
    · exact opp p hp _ ua k.1.symm
    · exact opp q hq _ ua k.1.symm
  refine ⟨Y ∪ R,?_,?_⟩
  · rw [card_union_of_disjoint dis]
    have t : E.card + R.card = A.card := Finset.card_filter_add_card_filter_not lost
    exact t ▸ Nat.add_le_add_right cy _
  · intro u g
    rcases mem_union.mp g with w|w
    · obtain ⟨⟨⟨p,v,d⟩,⟨q,r,i⟩⟩,_⟩ := hy u w
      exact ⟨⟨p,sub v,d⟩,⟨q,sub r,i⟩⟩
    obtain ⟨v,j⟩ := mem_filter.mp w
    exact ⟨⟨u,v,[],[],by simp,by simp⟩,not_not.mp j⟩

abbrev Board (n : ℕ) := Arc n × Arc n

lemma front (X : Finset (Board n)) (h : ∀ p r, (p,r) ∈ X → (src p).Nodup) :
    ∃ Y : Finset (Board n), X.card ≤ Y.card ∧
      ∀ u r, (u,r) ∈ Y → ∀ a f : Fin n, ∃ p, (p,r) ∈ X ∧ Rel a f p u := by
  let W := X.image Prod.snd
  let B := fun r : Arc n => X.filter fun z => z.2 = r
  let A := fun r : Arc n => (B r).image Prod.fst
  have mem (p r : Arc n) : p ∈ A r ↔ (p,r) ∈ X := by
    constructor
    · intro hp
      obtain ⟨⟨p',r'⟩,k,t⟩ := mem_image.mp hp
      obtain ⟨v,z⟩ := mem_filter.mp k
      change r'=r at z
      change p'=p at t
      rwa [← t,← z]
    · intro v; exact mem_image.mpr ⟨(p,r),mem_filter.mpr ⟨v,rfl⟩,rfl⟩
  have card (r : Arc n) : (A r).card = (B r).card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  choose Y le c using fun r => expand (A:=A r) (fun p v => h p r ((mem p r).mp v))
  let Z := fun r : Arc n => (Y r).image fun u => (u,r)
  have dis : (↑W:Set (Arc n)).PairwiseDisjoint Z := by
    intro r _ t _ rt
    change Disjoint (Z r) (Z t)
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    obtain ⟨q,_,eq⟩ := mem_image.mp hv
    exact rt (congrArg Prod.snd eq.symm)
  refine ⟨W.biUnion Z,?_,?_⟩
  · rw [card_biUnion dis]
    have xx : ∑ r ∈ W, (B r).card = X.card := by
      unfold B
      rw [sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (filter_true_of_mem (fun i hi => mem_image_of_mem _ hi))
    rw [← xx]
    refine sum_le_sum fun r _ => ?_
    rw [← card]
    unfold Z
    rw [card_image_of_injective _ (f:=fun u : Arc n => (u,r)) (fun _ _ e => congrArg Prod.fst e)]
    exact le r
  · intro u r v a f
    obtain ⟨s,_,g⟩ := mem_biUnion.mp v
    obtain ⟨t,ht,eq⟩ := mem_image.mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    unfold Rel
    split
    · obtain ⟨p,hp,i⟩ := (c _ _ ht).2
      exact ⟨p,(mem _ _).mp hp,i⟩
    · obtain ⟨p,hp,d⟩ := (c _ _ ht).1
      exact ⟨p,(mem _ _).mp hp,d⟩

lemma grid (X : Finset (Board n)) (x z : Fin n)
    (h : ∀ p r, (p,r) ∈ X → (src p).Nodup ∧ (src r).Nodup) :
    ∃ Y : Finset (Board n), X.card ≤ Y.card ∧ ∀ v u, (v,u) ∈ Y →
      ∀ i k : Fin n, ∃ p r, (p,r) ∈ X ∧ Rel x k p u ∧ Rel z i r v := by
  obtain ⟨B,cb,g⟩ := front X (fun p r t => (h p r t).1)
  let C := B.image Prod.swap
  have sw (r u : Arc n) : (r,u) ∈ C ↔ (u,r) ∈ B := by
    constructor
    · intro m
      obtain ⟨q,hq,t⟩ := mem_image.mp m
      have eq : q = (u,r) := by simpa using congrArg Prod.swap t
      rwa [← eq]
    exact fun m => mem_image.mpr ⟨(u,r),m,rfl⟩
  have ok (r u : Arc n) (m : (r,u) ∈ C) : (src r).Nodup := by
    obtain ⟨p,t,_⟩ := g _ _ ((sw _ _).mp m) x x
    exact (h p r t).2
  obtain ⟨Y,cy,k⟩ := front C ok
  have cc : C.card = B.card := card_image_of_injective _ (fun _ _ e => by
    simpa using congrArg Prod.swap e)
  refine ⟨Y,cb.trans (cc ▸ cy),?_⟩
  intro v u m i j
  obtain ⟨r,t,f⟩ := k v u m z i
  obtain ⟨p,o,d⟩ := g u r ((sw _ _).mp t) x j
  exact ⟨p,r,o,d,f⟩


variable {r v : Arc n} {x y z a b c i j k : Fin n} {w w' : Word n}

lemma frame_ok (h : nice (Frame p r x y z)) :
    (src p).Nodup ∧ (src r).Nodup := by
  have m := ((gather.symm.trans h).symm.nodup (List.nodup_finRange _))
  have t := (List.nodup_append.mp m).2.1
  rw [List.append_assoc (p.1++p.2),← List.reverse_append] at t
  exact ⟨(List.nodup_append.mp t).1,List.nodup_reverse.mp (List.nodup_append.mp t).2.1⟩

lemma frame_change (h : nice (Frame p r i j k)) (perm : [i,j,k].Perm [x,y,z]) :
    nice (Frame p r x y z) := by
  exact gather.trans ((perm.symm.append_right _).trans (gather.symm.trans h))

lemma opp_ok (h : nice (Frame p r x y z)) (d : D p u) (e : D r v) :
    nice (Opp u v x y z) := by
  obtain ⟨L,M,g,j⟩ := d
  obtain ⟨K,N,f,o⟩ := e
  refine List.Perm.trans ?_ h
  apply List.perm_iff_count.mpr
  intro t
  simp only [Frame,Opp,Prod.swap,mark,List.count_append,List.count_reverse,
    List.count_cons,List.count_nil,g,j,f,o]
  omega

lemma frame_order (hw : line w = Frame p r x y z) :
    pos w x < pos w y ∧ pos w y < pos w z :=
  (starts_iff x y z w).mp ⟨_,_,_,_,hw⟩


lemma trim {A B C D' : Row n} (nd : (A ++ x :: B).Nodup)
    (e : A ++ x :: B = C ++ x :: D') : A=C ∧ B=D' := by
  have en : (C ++ x :: D').Nodup := e ▸ nd
  have p := (List.nodup_cons.mp (List.nodup_middle.mp nd)).1
  have q := (List.nodup_cons.mp (List.nodup_middle.mp en)).1
  have h := congrArg (List.idxOf x) e
  rw [List.idxOf_append_of_notMem (fun h => p (List.mem_append_left _ h)),
      List.idxOf_append_of_notMem (fun h => q (List.mem_append_left _ h))] at h
  have l : A.length = C.length := by simpa using h
  obtain ⟨a,b⟩ := List.append_inj e l
  exact ⟨a,(List.cons.inj b).2⟩

lemma frame_unique {p' r' : Arc n} (h : nice (Frame p r x y z))
    (eq : Frame p r x y z = Frame p' r' x y z) : (p,r) = (p',r') := by
  have nd := h.symm.nodup (List.nodup_finRange _)
  simp only [Frame,mark,List.append_assoc,List.cons_append,List.nil_append] at eq nd
  obtain ⟨a,bc⟩ := trim nd eq
  have nn := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  obtain ⟨b,cd⟩ := trim nn bc
  have mm := (List.nodup_cons.mp (List.nodup_append.mp nn).2.1).2
  obtain ⟨c,d⟩ := trim mm cd
  exact Prod.ext (Prod.ext a b)
    (Prod.ext (List.reverse_injective d) (List.reverse_injective c))

lemma slots_le (L : Finset (Board n)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hn : 3 ≤ n)
    (good : ∀ c ∈ L, nice (Frame c.1 c.2 x y z)) : L.card ≤ n.descFactorial (n-3) := by
  choose! f hf using fun c hc => line_surj (good c hc)
  rw [← UAlts.tri_size x y z xy xz yz hn]
  apply Finset.card_le_card_of_injOn f
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _,frame_order (hf _ hc)⟩
  intro c hc d hd e
  have g := (hf _ hc).symm.trans ((congrArg line e).trans (hf _ hd))
  exact frame_unique (good _ hc) g

lemma position (w : Word n) (t : Fin n) : (line w).idxOf t = pos w t := by
  have nd := (line_perm w).symm.nodup (List.nodup_finRange _)
  have len : pos w t < (line w).length := by simp [line,pos]
  have atp : (line w)[pos w t] = t := by simp [line,pos]
  simpa only [atp] using nd.idxOf_getElem _ len

lemma alt_slot {a' b' c' : Fin n}
    (perm : [a,b,c].Perm [x,y,z]) (perm' : [a',b',c'].Perm [x,y,z])
    (e : line w = Frame p r a b c) (e' : line w' = Frame p r a' b' c')
    (t : Fin n) (ht : t ∉ ({x,y,z} : Pool n)) : pos w t = pos w' t := by
  have h₁ : t ∉ ({a,b,c} : Pool n) := (change_mark perm).symm ▸ ht
  have h₂ : t ∉ ({a',b',c'} : Pool n) := (change_mark perm').symm ▸ ht
  simp only [mem_insert,mem_singleton,not_or] at h₁ h₂
  rw [← position, ← position, e,e']
  simp [Frame, mark, List.idxOf_append,List.idxOf_cons_ne,Ne.symm h₁.1,Ne.symm h₁.2.1,
    Ne.symm h₁.2.2,Ne.symm h₂.1,Ne.symm h₂.2.1,Ne.symm h₂.2.2]

private def arcS (p : Arc n) (a : Fin n) : Row n := p.1 ++ [a] ++ p.2
private def arcT (u : Arc n) (k : Fin n) : Row n := u.2 ++ [k] ++ u.1

-- Read the second word backwards until the final conversion to Flip.
private def ArcJoin (W T : Row n) : Prop :=
  ∃ A B : Row n, A <+ W ∧ B <+ W ∧ A <+ T ∧ B <+ T ∧
    ∀ z ∈ W, z ∈ A ∨ z ∈ B

private lemma arc_join_append {W T X Y : Row n} (h : ArcJoin W T) (g : ArcJoin X Y) :
    ArcJoin (W ++ X) (T ++ Y) := by
  obtain ⟨A,B,aw,bw,at',bt,cw⟩ := h
  obtain ⟨C,E,cx,ex,cy,ey,cc⟩ := g
  refine ⟨A ++ C, B ++ E, aw.append cx, bw.append ex, at'.append cy, bt.append ey, ?_⟩
  intro z hz
  simp only [List.mem_append] at hz ⊢
  rcases hz with hz | hz
  · exact (cw z hz).imp Or.inl Or.inl
  · exact (cc z hz).imp Or.inr Or.inr

private lemma arc_join_rev {W T : Row n} (h : ArcJoin W T) :
    ArcJoin W.reverse T.reverse := by
  obtain ⟨A,B,aw,bw,at',bt,cw⟩ := h
  refine ⟨A.reverse,B.reverse,aw.reverse,bw.reverse,at'.reverse,bt.reverse,?_⟩
  intro z hz
  simp only [List.mem_reverse] at hz ⊢
  exact cw z hz

private lemma arc_join_rot (A B : Row n) : ArcJoin (A ++ B) (B ++ A) := by
  exact ⟨A,B,List.sublist_append_left _ _,List.sublist_append_right _ _,
    List.sublist_append_right _ _,List.sublist_append_left _ _,
    fun _ hz => List.mem_append.mp hz⟩

private lemma arc_join_I {p u : Arc n} (a : Fin n) (h : I p u) :
    ArcJoin (arcS p a) (arcT u a) := by
  rcases h with h | h
  · change p.1 ++ p.2 = u.2 ++ u.1 at h
    refine ⟨p.1 ++ p.2,[a],?_,?_,?_,?_,?_⟩
    · exact (List.sublist_append_left p.1 [a]).append_right p.2
    · simp [arcS]
    · rw [h]
      exact (List.sublist_append_left u.2 [a]).append_right u.1
    · simp [arcT]
    · intro z hz
      simp only [arcS,List.mem_append] at hz ⊢
      tauto
  · change p.2 ++ p.1 = u.1 ++ u.2 at h
    rcases List.append_eq_append_iff.mp h with ⟨R,hr,hs⟩ | ⟨R,hr,hs⟩
    · simpa only [arcS,arcT,hr,hs,List.append_assoc] using
        (arc_join_rot R (u.2 ++ [a] ++ p.2))
    · simpa only [arcS,arcT,hr,hs,List.append_assoc] using
        (arc_join_rot (p.1 ++ [a] ++ u.1) R)

-- On a contained arc the first list ends before the source mark,
-- and the second list ends before the target mark.
private lemma arc_split_D {p u : Arc n} (a k : Fin n) (h : D p u) :
    ∃ A B : Row n, A ++ [a] <+ arcS p a ∧ B <+ arcS p a ∧
      A <+ arcT u k ∧ B ++ [k] <+ arcT u k ∧
      ∀ z ∈ arcS p a, z ∈ A ∨ z = a ∨ z ∈ B := by
  obtain ⟨L,R,hp,hu⟩ := h
  unfold arcS arcT
  rw [hp,hu]
  refine ⟨L ++ u.1,R ++ p.2,?_,?_,?_,?_,?_⟩
  · exact ((List.sublist_append_left (L ++ u.1) R).append_right [a]).trans
      (List.sublist_append_left _ p.2)
  · exact ((List.sublist_append_right (L ++ u.1) R).trans
      (List.sublist_append_left _ [a])).append_right p.2
  · exact ((List.sublist_append_right (R ++ p.2) L).trans
      (List.sublist_append_left _ [k])).append_right u.1
  · exact ((List.sublist_append_left (R ++ p.2) L).append_right [k]).trans
      (List.sublist_append_left _ u.1)
  · intro z hz
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hz ⊢
    tauto

private lemma arc_join_D {p u : Arc n} (a b : Fin n) (h : D p u) :
    ArcJoin (arcS p a ++ [b]) (arcT u b ++ [a]) := by
  obtain ⟨A,B,aw,bw,at',bt,cw⟩ := arc_split_D a b h
  refine ⟨A ++ [a],B ++ [b],aw.trans (List.sublist_append_left _ _),
    bw.append_right _,at'.append_right _,bt.trans (List.sublist_append_left _ _),?_⟩
  intro z hz
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with hz | hz
  · rcases cw z hz with ha | ha | hb
    · exact .inl (.inl ha)
    · exact .inl (.inr ha)
    · exact .inr (.inl hb)
  · exact .inr (.inr hz)

private lemma arc_join_DD {p r u v : Arc n} (a b c : Fin n) (h : D p u) (g : D r v) :
    ArcJoin (arcS p a ++ [b] ++ (arcS r c).reverse)
      (arcT u b ++ [c] ++ (arcT v a).reverse) := by
  obtain ⟨A,B,aw,bw,at',bt,cw⟩ := arc_split_D a b h
  obtain ⟨E,C,ew,cc,et',ct,ce⟩ := arc_split_D c a g
  refine ⟨A ++ [a] ++ C.reverse, B ++ [b] ++ [c] ++ E.reverse, ?_, ?_, ?_, ?_, ?_⟩
  · exact (aw.trans (List.sublist_append_left _ [b])).append cc.reverse
  · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc] using (bw.append_right [b]).append ew.reverse
  · simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc] using
        (at'.trans (List.sublist_append_left _ [c])).append ct.reverse
  · exact (bt.append_right [c]).append et'.reverse
  · intro z hz
    simp only [List.mem_append,List.mem_reverse,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with (hz | hz) | hz
    · rcases cw z hz with hz | hz | hz
      · exact .inl (.inl (.inl hz))
      · exact .inl (.inl (.inr hz))
      · exact .inr (.inl (.inl (.inl hz)))
    · exact .inr (.inl (.inl (.inr hz)))
    · rcases ce z hz with hz | hz | hz
      · exact .inr (.inr hz)
      · exact .inr (.inl (.inr hz))
      · exact .inl (.inr hz)

private lemma arc_cases {a b c i j k : Fin n}
    (perm : [i,j,k].Perm [a,b,c]) (ne : [i,j,k] ≠ [a,b,c]) :
    (i=c ∧ j=b ∧ k=a) ∨
    (c≠i ∧ i=b ∧ j=c ∧ k=a) ∨
    (a≠k ∧ i=c ∧ j=a ∧ k=b) ∨
    (a≠k ∧ c≠i ∧ ((i=a ∧ j=c ∧ k=b) ∨ (i=b ∧ j=a ∧ k=c))) := by
  rcases ULay.perm3 perm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> grind

lemma arc_flip {p r u v : Arc n} {a b c i j k : Fin n}
    (perm : [i,j,k].Perm [a,b,c]) (ne : [i,j,k] ≠ [a,b,c])
    (h : Rel a k p u) (g : Rel c i r v) :
    Flip (Frame p r a b c) (Opp u v i j k) := by
  suffices hj : ArcJoin (arcS p a ++ [b] ++ (arcS r c).reverse)
      (arcT u k ++ [j] ++ (arcT v i).reverse) by
    obtain ⟨A,B,aw,bw,at',bt,cw⟩ := hj
    have e : Flip (arcS p a ++ [b] ++ (arcS r c).reverse)
        (arcT u k ++ [j] ++ (arcT v i).reverse).reverse :=
      ⟨A,B,aw,bw,at'.reverse,bt.reverse,cw⟩
    simpa only [Frame,Opp,Prod.swap,mark,arcS,arcT,List.reverse_append,
      List.reverse_reverse,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.cons_append] using e
  unfold Rel at h g
  rcases arc_cases perm ne with ⟨hi,hj,hk⟩ | ⟨hc,hi,hj,hk⟩ | ⟨ha,hi,hj,hk⟩ |
      ⟨ha,hc,hd⟩
  · rw [if_pos hk.symm] at h
    rw [if_pos hi.symm] at g
    rw [hi,hj,hk]
    exact arc_join_append (arc_join_append (arc_join_I a h) (arc_join_rot [b] []))
      (arc_join_rev (arc_join_I c g))
  · rw [if_pos hk.symm] at h
    rw [if_neg hc] at g
    rw [hi,hj,hk]
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc] using
      arc_join_append (arc_join_I a h) (arc_join_rev (arc_join_D c b g))
  · rw [if_neg ha] at h
    rw [if_pos hi.symm] at g
    rw [hi,hj,hk]
    exact arc_join_append (arc_join_D a b h) (arc_join_rev (arc_join_I c g))
  · rw [if_neg ha] at h
    rw [if_neg hc] at g
    rcases hd with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩
    · rw [hi,hj,hk]
      exact arc_join_DD a b c h g
    · rw [hi,hj,hk]
      simpa only [List.reverse_append,List.reverse_reverse,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.append_assoc] using
        arc_join_rev (arc_join_DD c b a g h)


lemma primary {F : Fam n} (af : ∀ w ∈ F, pos w x < pos w y ∧ pos w y < pos w z) :
    ∃ X : Finset (Board n), X.card = F.card ∧ ∀ p r, (p,r) ∈ X → hit F (Frame p r x y z) := by
  have t (w : Word n) (hw : w ∈ F) : ∃ h : Board n, line w = Frame h.1 h.2 x y z := by
    obtain ⟨A,B,C,D,e⟩ := (starts_iff x y z w).mpr (af w hw)
    exact ⟨((A,B),(D.reverse,C.reverse)),by simp [Frame,mark,e]⟩
  choose! f hf using t
  refine ⟨F.image f,card_image_of_injOn ?_,?_⟩
  · intro w hw b hb e
    apply line_inj
    rw [hf _ hw,hf _ hb,e]
  · intro p r h
    obtain ⟨w,hw,m⟩ := mem_image.mp h
    exact ⟨w,hw,by simpa [m] using hf w hw⟩

lemma others {G : Fam n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (bg : ∀ w ∈ G, ¬(pos w x < pos w y ∧ pos w y < pos w z))
    (inj : ∀ w ∈ G, ∀ t ∈ G, (∀ j ∉ ({x,y,z} : Pool n), pos w j = pos t j) → w = t) :
    ∃ Z : Finset (Board n), Z.card = G.card ∧ ∀ p r, (p,r) ∈ Z →
      ∃ i j k, [i,j,k].Perm [x,y,z] ∧ [i,j,k] ≠ [x,y,z] ∧ hit G (Frame p r i j k) := by
  have t (w : Word n) (hw : w ∈ G) : ∃ h : Board n, ∃ i j k,
      [i,j,k].Perm [x,y,z] ∧ [i,j,k] ≠ [x,y,z] ∧ line w = Frame h.1 h.2 i j k := by
    obtain ⟨i,j,k,perm,A,B,C,D,e⟩ := orient (p:=w) xy xz yz
    refine ⟨((A,B),(D.reverse,C.reverse)),i,j,k,perm,?_,by simp [Frame,e]⟩
    intro eq
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl,_⟩ := eq
    exact bg w hw ((starts_iff _ _ _ _).mp ⟨A,B,C,D,e⟩)
  choose! f hf using t
  refine ⟨G.image f,card_image_of_injOn ?_,?_⟩
  · intro w hw b hb e
    obtain ⟨i,j,k,g,_,a⟩ := hf _ hw
    obtain ⟨i',j',k',g',_,a'⟩ := hf _ hb
    rw [e] at a
    exact inj _ hw _ hb (alt_slot g g' a a')
  · intro p r h
    obtain ⟨w,hw,m⟩ := mem_image.mp h
    obtain ⟨i,j,k,g,ne,a⟩ := hf _ hw
    exact ⟨i,j,k,g,ne,w,hw,by simpa [m] using a⟩

end
end UArc

open Finset UBound UStar UArc ULay

theorem ulam_layout_pooling {n : ℕ} (hn : 3 ≤ n) (x y z : Fin n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (F G : Fam n)
    (af : ∀ w ∈ F, pos w x < pos w y ∧ pos w y < pos w z)
    (bg : ∀ w ∈ G, ¬(pos w x < pos w y ∧ pos w y < pos w z))
    (inj : ∀ w ∈ G, ∀ t ∈ G, (∀ j ∉ ({x,y,z} : Pool n), pos w j = pos t j) → w = t)
    (cross : ∀ w ∈ F, ∀ t ∈ G, 3 ≤ ulam_lcs n w t) :
    F.card + G.card ≤ n.descFactorial (n-3) := by
  obtain ⟨X,cx,hx⟩ := primary af
  obtain ⟨Y,cy,hy⟩ := grid X x z (fun p r m => frame_ok (hx _ _ m).nice)
  obtain ⟨Z,cz,hz⟩ := others xy xz yz bg inj
  let g := fun t : Board n => (t.1.swap,t.2.swap)
  have gi : Function.Injective g := by
    intro a b e
    simpa [g] using congrArg g e
  have dis : Disjoint (Y.image g) Z := by
    rw [Finset.disjoint_left]
    intro m h k
    obtain ⟨⟨v,u⟩,hm,rfl⟩ := mem_image.mp h
    obtain ⟨i,j,k,perm,ne,t,ht,e⟩ := hz _ _ k
    obtain ⟨p,r,pr,d,f⟩ := hy _ _ hm i k
    obtain ⟨w,hw,a⟩ := hx _ _ pr
    have bad := arc_flip perm ne d f
    have hbad : Flip (line w) (line t) := by rw [a,e]; exact bad
    have short := flip_bad w t hbad
    have long := cross w hw t ht
    omega
  have ok : ∀ a ∈ (Y.image g ∪ Z), nice (Frame a.1 a.2 x y z) := by
    intro a m
    rcases mem_union.mp m with k|k
    · obtain ⟨⟨v,u⟩,hm,rfl⟩ := mem_image.mp k
      obtain ⟨p,r,pr,d,f⟩ := hy _ _ hm x z
      rw [UArc.Rel,if_neg xz] at d
      rw [UArc.Rel,if_neg xz.symm] at f
      exact opp_ok (hx _ _ pr).nice d f
    · obtain ⟨i,j,k,perm,_,hit⟩ := hz _ _ k
      exact frame_change hit.nice perm
  have le := slots_le _ xy xz yz hn ok
  rw [card_union_of_disjoint dis,card_image_of_injective _ gi,cz] at le
  rw [cx] at cy
  omega
