import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Physics.OptionPowerset

/-!
# marked_cycle_degree_sum_bound

Topic: combinatorics   Node: 37303dbf0934

Provenance: helper lemma. Weighted global circumference implication of Theorem 6, A weighted cycle-localization inequality, https://arxiv.org/abs/2603.18536, for the rooted-path reduction of OP-1853.

In a finite graph mark a set B of vertices. If t is at least three and each simple cycle contains fewer than t marked vertices, then the sum of the degrees of the marked vertices is at most (t−1) times the number of vertices.
-/

set_option maxHeartbeats 750000
open SimpleGraph Classical
open scoped BigOperators
private def ds1321_rotation_endpoint {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r : V) (C : Finset V) (x : V) : Prop :=
  ∃ P : List V, P.head?=some r ∧ P.getLast?=some x ∧ P.Nodup ∧ P.IsChain G.Adj ∧ P.toFinset=C

private theorem ds1321_rotation_rotate_suffix {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r x y w : V}
    (A D : List V) (hd : (A++y::w::D).head?=some r) (tl : (A++y::w::D).getLast?=some x)
    (nd : (A++y::w::D).Nodup) (ch : (A++y::w::D).IsChain G.Adj) (edge : G.Adj x y) :
    ds1321_rotation_endpoint G r (A++y::w::D).toFinset w := by
  let Q := (A++[y])++(w::D).reverse
  have alt : (A++y::w::D) = (A++[y])++(w::D) := by simp
  have last : (w::D).getLast?=some x := by
    rwa [alt,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w D)] at tl
  have head : (w::D).reverse.head?=some x := by rw [List.head?_reverse]; exact last
  have perm : Q.Perm (A++y::w::D) := by
    rw [alt]; exact (List.reverse_perm (w::D)).append_left _
  refine ⟨Q,?_,?_,perm.nodup_iff.mpr nd,?_,?_⟩
  · cases A <;> simpa [Q] using hd
  · change ((A++[y])++(w::D).reverse).getLast?=some w
    rw [List.getLast?_append_of_ne_nil _ (by simp : (w::D).reverse ≠ []),List.getLast?_reverse];rfl
  · have start := (List.isChain_append_cons_cons.mp ch).1
    have rest := (List.isChain_append_cons_cons.mp ch).2.2
    refine start.append (List.isChain_reverse.mpr (rest.imp (fun _ _ h => h.symm))) ?_
    intro a ha b hb
    have ay : a=y := Eq.symm (by simpa using ha)
    have bx : b=x := Eq.symm (by simpa only [head,Option.mem_some_iff] using hb)
    simpa [ay,bx] using edge.symm
  · ext b; exact List.mem_toFinset.trans ((perm.mem_iff (a:=b)).trans List.mem_toFinset.symm)

private theorem ds1321_rotation_endpoint_set {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (r : V) (hr : r∈W) :
    ∃ C E : Finset V, C⊆W ∧ E.Nonempty ∧ E⊆C ∧ (∀ x, x∈E ↔ ds1321_rotation_endpoint G r C x) ∧
      (∀ U⊆W, ∀ y, ds1321_rotation_endpoint G r U y → U.card≤C.card) ∧ ∀ x∈E, W.filter (G.Adj x) ⊆ C ∧ (W.filter (G.Adj x)).card ≤ E.card := by
  classical
  let candidates := W.powerset.filter (fun C => ∃ x, ds1321_rotation_endpoint G r C x)
  have seed : ({r} : Finset V) ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr),r,[r],rfl,rfl,by simp,by simp,by simp⟩
  obtain ⟨C,ok,maximal⟩ := candidates.exists_max_image Finset.card ⟨_,seed⟩
  obtain ⟨cw,x,ex⟩ := Finset.mem_filter.mp ok
  have subCW := Finset.mem_powerset.mp cw
  let E := C.filter (ds1321_rotation_endpoint G r C)
  have members {v : V} (ev : ds1321_rotation_endpoint G r C v) : v∈C := by
    obtain ⟨P,_,hl,_,_,eq⟩ := ev
    rw [←eq]
    exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa [hl]))
  have allNeighbors (x : V) (hx : ds1321_rotation_endpoint G r C x) : W.filter (G.Adj x) ⊆ C := by
    obtain ⟨P,hd,hl,nd,ch,peq⟩ := hx
    intro y hy
    obtain ⟨yw,xy⟩ := Finset.mem_filter.mp hy
    by_contra yout
    have yp : y∉P := fun h => yout (peq ▸ List.mem_toFinset.mpr h)
    have ne : P≠[] := by intro e; simp [e] at hd
    have ext : ds1321_rotation_endpoint G r (insert y C) y := by
      refine ⟨P++[y],?_,by simp,?_,?_,?_⟩
      · simpa [List.head?_append_of_ne_nil _ ne] using hd
      · simp [List.nodup_append,nd,yp,List.disjoint_left]; aesop
      · refine ch.append (by simp) ?_
        intro v hv w hw
        have vx : v=x := Eq.symm (by simpa [hl] using hv)
        have wy : w=y := Eq.symm (by simpa using hw)
        simpa [vx,wy] using xy
      · ext w; simp [←peq, or_comm]
    have big := maximal (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset yw subCW),y,ext⟩)
    rw [Finset.card_insert_of_notMem yout] at big; omega
  refine ⟨C,E,subCW,⟨x,Finset.mem_filter.mpr ⟨members ex,ex⟩⟩,Finset.filter_subset _ _,
    fun _ => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨members h,h⟩⟩,
    fun U uw y ey => maximal U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr uw,y,ey⟩),?_⟩
  intro x hx
  have ex := (Finset.mem_filter.mp hx).2
  have neighbors := allNeighbors x ex
  refine ⟨neighbors,?_⟩
  obtain ⟨P,hd,tl,nd,ch,peq⟩ := ex
  have ne : P≠[] := by intro e; simp [e] at hd
  let f (y : V) := P.nextOr y (P.head ne)
  have memP {y : V} (h : y∈W.filter (G.Adj x)) : y∈P := List.mem_toFinset.mp (peq.symm ▸ neighbors h)
  have drop {y : V} (h : y∈W.filter (G.Adj x)) : y∈P.dropLast := by
    have mem := memP h
    rw [← List.dropLast_append_getLast ne, List.mem_append, List.mem_singleton] at mem
    rcases mem with hy|eq
    · exact hy
    · have e : P.getLast ne=x := by simpa [List.getLast?_eq_getLast_of_ne_nil ne] using tl
      exact ((Finset.mem_filter.mp h).2.ne (eq.trans e).symm).elim
  apply Finset.card_le_card_of_injOn f
  · intro y hy
    obtain ⟨A,D,rep⟩ := List.nextOr_infix_of_mem_dropLast (drop hy) (P.head ne)
    have eq : P=A++y::(f y)::D := by simpa [f,List.append_assoc] using rep.symm
    have rot := ds1321_rotation_rotate_suffix A D (eq ▸ hd) (eq ▸ tl) (eq ▸ nd) (eq ▸ ch) (Finset.mem_filter.mp hy).2
    rw [←eq,peq] at rot
    exact Finset.mem_filter.mpr ⟨members rot,rot⟩
  · intro a ha b hb eq
    have same (v : V) (hv : v∈W.filter (G.Adj x)) : P.next v (memP hv)=f v :=
      List.nextOr_eq_nextOr_of_mem_dropLast P v _ _ (drop hv)
    have e : P.next a (memP ha) = P.next b (memP hb) := (same a ha).trans (eq.trans (same b hb).symm)
    have l := P.prev_next nd a (memP ha)
    have h := P.prev_next nd b (memP hb)
    calc a = P.prev _ (P.next_mem a (memP ha)) := l.symm
         _ = P.prev _ (P.next_mem b (memP hb)) := by congr 1
         _ = b := h

private def ds1321_rotation_arcs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ∑ x∈X, (Y.filter (G.Adj x)).card

private theorem ds1321_rotation_arcs_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    ds1321_rotation_arcs G X Y = ds1321_rotation_arcs G Y X := by
  classical
  unfold ds1321_rotation_arcs
  calc
    _ = ∑ y∈Y, (X.filter (fun x => G.Adj x y)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s:=X) (t:=Y)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      ext x; simp [adj_comm]

private theorem ds1321_rotation_arcs_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (h : Disjoint X Y) (Z : Finset V) :
    ds1321_rotation_arcs G (X∪Y) Z=ds1321_rotation_arcs G X Z+ds1321_rotation_arcs G Y Z := Finset.sum_union h

private theorem ds1321_rotation_arc_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W B E : Finset V) (sub : E ⊆ W) :
    ds1321_rotation_arcs G (W∩B) W = ds1321_rotation_arcs G ((W\E)∩B) (W\E) +
      ds1321_rotation_arcs G (E∩B) W + ds1321_rotation_arcs G E ((W\E)∩B) := by
  classical
  let U := W\E
  have dis : Disjoint U E := disjoint_sdiff_self_left
  have disB : Disjoint (U∩B) (E∩B) := dis.mono Finset.inter_subset_left Finset.inter_subset_left
  have un : U∪E=W := Finset.sdiff_union_of_subset sub
  have unB : (U∩B)∪(E∩B)=W∩B := by rw [←un,Finset.union_inter_distrib_right]
  calc
    ds1321_rotation_arcs G (W∩B) W = ds1321_rotation_arcs G (U∩B) W + ds1321_rotation_arcs G (E∩B) W := by rw [←ds1321_rotation_arcs_union G disB,unB]
    _ = (ds1321_rotation_arcs G U (U∩B) + ds1321_rotation_arcs G E (U∩B)) + ds1321_rotation_arcs G (E∩B) W := by
      rw [←ds1321_rotation_arcs_union G dis,un,ds1321_rotation_arcs_comm G W (U∩B)]
    _ = _ := by rw [ds1321_rotation_arcs_comm G U (U∩B)]; dsimp only [U]; omega

private theorem ds1321_rotation_degree_peel {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (d : ℕ) (W : Finset V)
    (peel : ∀ U⊆W, U.Nonempty → ∃ C E : Finset V, C⊆U ∧ (C∩B).card≤d ∧ E.Nonempty ∧ E⊆C ∧
      ∀ x∈E, U.filter (G.Adj x) ⊆ C ∧ (U.filter (G.Adj x)).card ≤ E.card) :
    ds1321_rotation_arcs G (W∩B) W ≤ d*W.card := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases nw : W.Nonempty
    · obtain ⟨C,E,cw,cd,ne,ec,neighbors⟩ := peel W (fun _ h => h) nw
      obtain ⟨x,hx⟩ := ne
      have remove (D : Finset V) (dn : D.Nonempty) (dw : D⊆W)
          (loss : ds1321_rotation_arcs G (D∩B) W + ds1321_rotation_arcs G D ((W\D)∩B) ≤ d*D.card) :
          ds1321_rotation_arcs G (W∩B) W ≤ d*W.card := by
        have strict : W\D ⊂ W := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
          intro eq
          obtain ⟨v,hv⟩ := dn
          have bad : v∈W\D := by rw [eq]; exact dw hv
          exact (Finset.mem_sdiff.mp bad).2 hv
        have small := ih (W\D) strict (fun U u ne => peel U (u.trans Finset.sdiff_subset) ne)
        have Wsum : (W\D).card + D.card = W.card := Finset.card_sdiff_add_card_eq_card dw
        rw [ds1321_rotation_arc_cut G W B D dw,←Wsum,Nat.mul_add]; omega
      by_cases bad : ∃ y∈E, y∉B
      · obtain ⟨y,hy,yb⟩ := bad
        apply remove {y} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr (cw (ec hy)))
        have empty : ({y} : Finset V)∩B=∅ := by ext v; simp [yb]
        have subset : (((W\{y})∩B).filter (G.Adj y)) ⊆ C∩B := by
          intro z hz
          obtain ⟨hzm,hzy⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzW,hzB⟩ := Finset.mem_inter.mp hzm
          exact Finset.mem_inter.mpr ⟨(neighbors y hy).1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzW).1,hzy⟩),hzB⟩
        simpa [empty,ds1321_rotation_arcs] using (Finset.card_le_card subset).trans cd
      · push_neg at bad
        have eb : E⊆B := fun y hy => bad y hy
        have es : E⊆C∩B := Finset.subset_inter ec eb
        apply remove E ⟨x,hx⟩ (ec.trans cw)
        rw [Finset.inter_eq_left.mpr eb]
        unfold ds1321_rotation_arcs
        rw [←Finset.sum_add_distrib]
        calc
          _ ≤ ∑ _y∈E, d := by
            apply Finset.sum_le_sum
            intro y hy
            have small : (((W\E)∩B).filter (G.Adj y)) ⊆ (C∩B)\E := by
              intro z hz
              obtain ⟨hz,hzy⟩ := Finset.mem_filter.mp hz
              obtain ⟨wd,b⟩ := Finset.mem_inter.mp hz
              obtain ⟨w,out⟩ := Finset.mem_sdiff.mp wd
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(neighbors y hy).1 (Finset.mem_filter.mpr ⟨w,hzy⟩),b⟩,out⟩
            have h1 := (neighbors y hy).2
            have h2 := Finset.card_le_card small
            have h3 := Finset.card_sdiff_add_card_eq_card es
            omega
          _ = _ := by simp [Nat.mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp nw]; simp [ds1321_rotation_arcs]

private theorem ds1321_rotation_marked_suffix {V : Type*} [DecidableEq V] (B : Finset V) (d : ℕ)
    (P : List V) (extra : d < (P.toFinset∩B).card) :
    ∃ L z Q, P=L++z::Q ∧ z∈B ∧ (Q.toFinset∩B).card=d := by
  induction P with
  | nil => simp at extra
  | cons a P ih =>
    by_cases rest : d < (P.toFinset∩B).card
    · obtain ⟨L,z,Q,eq,zb,h⟩ := ih rest
      exact ⟨a::L,z,Q,by simp [eq],zb,h⟩
    · have ab : a∈B := by
        by_contra no
        have eq : (a::P).toFinset∩B=P.toFinset∩B := by ext v; simp; aesop
        rw [eq] at extra; omega
      have eq : (a::P).toFinset∩B=insert a (P.toFinset∩B) := by ext v; simp; aesop
      have le := Finset.card_insert_le a (P.toFinset∩B)
      rw [eq] at extra
      exact ⟨[],a,P,rfl,ab,by omega⟩

private theorem ds1321_rotation_close_marked {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (B : Finset V) (d : ℕ) (hd : 2≤d)
    (avoid : ∀ v, ∀ c : G.Walk v v, c.IsCycle → (c.support.toFinset∩B).card≤d)
    (y : V) (K : List V) (x : V) (last : (y::K).getLast?=some x)
    (nd : (y::K).Nodup) (ch : (y::K).IsChain G.Adj) (edge : G.Adj x y) :
    ((y::K).toFinset∩B).card≤d := by
  by_contra! big
  have la : (y::K).getLast (List.cons_ne_nil y K) = x := by
    simpa [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y K)] using last
  subst x
  let P := Walk.ofSupport (y::K) (List.cons_ne_nil y K) ch
  have sp : P.support=y::K := Walk.support_ofSupport _ _
  have pp : P.IsPath := Walk.IsPath.mk' (by rw [sp]; exact nd)
  have len : 1<P.length := by
    have bound := Finset.card_le_card (show (y::K).toFinset∩B ⊆ (y::K).toFinset from Finset.inter_subset_left)
    have card : (y::K).toFinset.card=(y::K).length := List.toFinset_card_of_nodup nd
    have plen := P.length_support
    rw [sp] at plen; omega
  have dis : P.support.tail.Disjoint edge.toWalk.support.tail := by
    rw [sp]; simpa [List.disjoint_left] using (List.nodup_cons.mp nd).1
  have cyc := pp.isCycle_append edge.isPath_toWalk dis (Or.inl len)
  have small := avoid y (P.append edge.toWalk) cyc
  have sub : (y::K).toFinset∩B ⊆ (P.append edge.toWalk).support.toFinset∩B := by
    apply Finset.inter_subset_inter_right
    intro v hv
    rw [Walk.support_append, List.mem_toFinset, List.mem_append]
    exact Or.inl (by rw [sp]; exact List.mem_toFinset.mp hv)
  exact (not_lt_of_ge ((Finset.card_le_card sub).trans small)) big

private theorem ds1321_rotation_freeze_prefix {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (d : ℕ) (hd : 2≤d)
    (avoid : ∀ v, ∀ c : G.Walk v v, c.IsCycle → (c.support.toFinset∩B).card≤d)
    (W C : Finset V) (r : V) (cw : C⊆W)
    (outer : ∀ x, ds1321_rotation_endpoint G r C x → W.filter (G.Adj x) ⊆ C)
    (x : V) (ep : ds1321_rotation_endpoint G r C x) (big : d<(C∩B).card) :
    ∃ D E : Finset V, D⊆W ∧ (D∩B).card≤d ∧ E.Nonempty ∧ E⊆D ∧
      ∀ x∈E, W.filter (G.Adj x) ⊆ D ∧ (W.filter (G.Adj x)).card ≤ E.card := by
  classical
  obtain ⟨P,head,_,nd,ch,peq⟩ := ep
  obtain ⟨L,z,Q,rep,zb,count⟩ := ds1321_rotation_marked_suffix B d P (by rwa [peq])
  cases Q with
  | nil => simp at count; omega
  | cons o T =>
    let A := L++[z]
    let F := (o::T).toFinset
    have repr : P=A++(o::T) := by simpa [A] using rep
    have part : C=A.toFinset∪F := by simp [←peq,repr,F]
    have fw : F⊆W := by
      intro v hv; apply cw; rw [part]; exact Finset.mem_union_right _ hv
    have hnd : (A++(o::T)).Nodup := repr ▸ nd
    have hch : (A++(o::T)).IsChain G.Adj := repr ▸ ch
    have on := (List.nodup_append.mp hnd).2.1
    have oc := hch.right_of_append
    obtain ⟨D,E,df,en,ed,ends,largest,degs⟩ := ds1321_rotation_endpoint_set G F o (by simp [F])
    have feasible : ds1321_rotation_endpoint G o F ((o::T).getLast (List.cons_ne_nil o T)) :=
      ⟨o::T,rfl,List.getLast?_eq_getLast_of_ne_nil _,on,oc,rfl⟩
    have deq : D=F := Finset.eq_of_subset_of_card_le df (largest F (fun _ h=>h) _ feasible)
    subst D
    refine ⟨F,E,fw,count.le,en,ed,?_⟩
    intro y hy
    obtain ⟨Q,first,last,qn,qc,qe⟩ := (ends y).mp hy
    have qne : Q≠[] := by intro e; simp [e] at first
    have perm : Q.Perm (o::T) := (List.perm_ext_iff_of_nodup qn on).mpr (by
      intro v; change v∈Q ↔ v∈o::T
      simpa [F] using (Finset.ext_iff.mp qe v))
    have fullnd := (perm.append_left A).nodup_iff.mpr hnd
    have fullch : (A++Q).IsChain G.Adj := hch.left_of_append.append qc (by
      intro a ha b hb
      have bo : b=o := Eq.symm (by simpa [first] using hb)
      exact (List.isChain_append.mp hch).2.2 a ha _ (by simp [bo]))
    have full : ds1321_rotation_endpoint G r C y := by
      refine ⟨A++Q,?_,?_,fullnd,fullch,?_⟩
      · have ane : A≠[] := by simp [A]
        simpa [repr,List.head?_append_of_ne_nil _ ane] using head
      · rwa [List.getLast?_append_of_ne_nil _ qne]
      · rw [part,List.toFinset_append,qe]
    have small : W.filter (G.Adj y) ⊆ F := by
      intro a ha
      have mem := outer y full ha
      rw [part,Finset.mem_union] at mem
      rcases mem with pre|q
      · have ap : a∈A := List.mem_toFinset.mp pre
        obtain ⟨J,H,pref⟩ := List.mem_iff_append.mp ap
        have zmem : z∈a::H := by
          have alast : A.getLast?=some z := by simp [A]
          rw [pref,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a H)] at alast
          exact List.mem_of_mem_getLast? (by simp [alast])
        have decomp : A++Q = J++(a::(H++Q)) := by simp [pref,List.append_assoc]
        have suffixN : (a::(H++Q)).Nodup := (List.nodup_append.mp (decomp ▸ fullnd)).2.1
        have suffixC : (a::(H++Q)).IsChain G.Adj := (decomp ▸ fullch).right_of_append
        have suffixL : (a::(H++Q)).getLast?=some y := by
          change ((a::H)++Q).getLast?=some y; rwa [List.getLast?_append_of_ne_nil _ qne]
        have sz := ds1321_rotation_close_marked G B d hd avoid a (H++Q) y suffixL suffixN suffixC (Finset.mem_filter.mp ha).2
        have dis := (List.nodup_append'.mp hnd).2.2
        have zf : z∉F := fun zm => List.disjoint_left.mp dis (by simp [A]) (List.mem_toFinset.mp zm)
        have sub : insert z (F∩B) ⊆ (a::(H++Q)).toFinset∩B := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl|h
          · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left Q zmem),zb⟩
          · obtain ⟨vf,vb⟩ := Finset.mem_inter.mp h
            have vq := List.mem_toFinset.mp (qe.symm ▸ vf)
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ vq)),vb⟩
        have hbound := (Finset.card_le_card sub).trans sz
        rw [Finset.card_insert_of_notMem (fun h => zf (Finset.mem_inter.mp h).1)] at hbound
        change (F∩B).card=d at count
        omega
      · exact q
    refine ⟨small,le_trans (Finset.card_le_card ?_) (degs y hy).2⟩
    intro a ha; exact Finset.mem_filter.mpr ⟨small ha,(Finset.mem_filter.mp ha).2⟩

theorem marked_cycle_degree_sum_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (t : ℕ) (ht : 3 ≤ t)
    (h : ∀ v, ∀ c : G.Walk v v, c.IsCycle → (c.support.toFinset∩B).card < t) :
    (∑ b ∈ B, G.degree b) ≤ (t-1)*Fintype.card V := by
  classical
  have result := ds1321_rotation_degree_peel G B (t-1) Finset.univ (by
    intro W _ ne
    obtain ⟨r,hr⟩ := ne
    obtain ⟨C,E,cw,en,ec,ends,_,degs⟩ := ds1321_rotation_endpoint_set G W r hr
    by_cases small : (C∩B).card≤t-1
    · exact ⟨C,E,cw,small,en,ec,degs⟩
    · obtain ⟨x,hx⟩ := en
      exact ds1321_rotation_freeze_prefix G B (t-1) (by omega) (fun v c hc => by have := h v c hc; omega)
        W C r cw (fun y ey => (degs y ((ends y).mpr ey)).1) x ((ends x).mp hx) (by omega))
  have eq (b : V) : (Finset.univ.filter (G.Adj b)).card=G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1; ext v; simp
  simpa [ds1321_rotation_arcs,eq] using result
