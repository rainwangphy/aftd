import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleRetainedPairFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProperFanBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers

/-!
# two_weakly_compatible_four_outside_fan_obstruction

Topic: combinatorics   Node: 335cc987130a

Provenance: helper lemma. OP-3554. Extends the projected triangle count using the fan method of AFTD OP-2807 and the split obstruction in arXiv:2612.01710 section 2. See the two-point projection in campaign IN-3552.

Let S be a 2-weakly compatible split family representing every split with a side of size at most two. Suppose A has m ≥ 4 elements, P consists of three tags disjoint from A, and k ≥ 3 residual labels remain. Each tag together with A is represented. An i-step at one tag has two sides differing only at residual i, with just this tag and with the same set of labels in A. Its rank is the size of this set. Let m = 4. Suppose i-steps of ranks 2 and 3 occur at each of two tags. For some fixed label x of A and at each tag there is a side containing i with this tag alone and x alone among A. For another residual label j suppose one tag has j-steps of ranks 2 and 3, and a second tag has a j-step of rank 2 or 3. Then at the last tag there is no j-step of rank 2 or 3.
-/

set_option maxHeartbeats 2400000
namespace SplitFourFan
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d x y z t u : Fin n}
  {A P K B C D U V W H L : Finset (Fin n)}

structure Duo (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i j x : Fin n) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : A.card = 4
  hi : i ∈ (A ∪ P)ᶜ
  hj : j ∈ (A ∪ P)ᶜ
  ij : i ≠ j
  first : First S A P i x
  two : SplitFixed.Both S A P i
  per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V

def Bad (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (j p q r a b c d : Fin n) :=
  A = {a,b,c,d} ∧ [a,b,c,d].Nodup ∧
  Step S A P j p {a,b} ∧ Step S A P j p {a,b,c} ∧
  ((Step S A P j q {b,c} ∧ Step S A P j r {a,c}) ∨
   (Step S A P j q {b,c,d} ∧ Step S A P j r {a,c,d}))

def Tags (P : Finset (Fin n)) (p q r : Fin n) :=
  p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

def Alone (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i j x : Fin n) :=
  ∀ t ∈ P, ∃ U, Fib S A P t {x} U ∧ i ∈ U ∧ j ∉ U

def Clean (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i j x t : Fin n) :=
  (∀ B : Finset (Fin n), B.card = 2 → Hit S A P j t B → x ∉ B) ∧
  ∃ H U : Finset (Fin n), H.card = 3 ∧ x ∈ H ∧ Fib S A P t H U ∧ i ∉ U ∧ j ∉ U ∧ Side S (insert i U)

end SplitFourFan
namespace SplitFourFan
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed SplitThree SplitCredit
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d x y z t u : Fin n}
  {A P K B C D U V W H L : Finset (Fin n)}

private lemma step_single (hj : j ∈ (A ∪ P)ᶜ) (s : Step S A P j t B) :
    ∀ V ∈ ({B} : Finset (Finset (Fin n))), Lift S A P j t V := by
  intro V hv
  rw [mem_singleton.mp hv]
  refine ⟨s.hit hj,?_⟩
  obtain ⟨W,w,jw,_⟩ := s
  exact ⟨W,w,jw⟩

private lemma step_sub (s : Step S A P j t B) : B ⊆ A := by
  obtain ⟨W,w,_,_⟩ := s
  exact w.sub

private lemma step_chain (s : Step S A P j t B) :
    ChainOn A ({B} : Finset (Finset (Fin n))) := by
  constructor
  · intro V hv
    rw [mem_singleton.mp hv]
    exact step_sub s
  intro V hv W hw
  rw [mem_singleton.mp hv,mem_singleton.mp hw]
  exact Or.inl (Subset.refl _)

private lemma step_conflict (f : Data S A P K) (hj : j ∈ (A ∪ P)ᶜ)
    (tags : Tags P p q r)
    (sp : Step S A P j p D) (sq : Step S A P j q B) (sr : Step S A P j r C)
    (xd : x ∈ D) (yd : y ∉ D) (xb : x ∈ B) (yb : y ∉ B) (yc : y ∈ C) (xc : x ∉ C) :
    False := by
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  exact credit_conflict f hj hp hq hr pq pr qr (step_single hj sp) (step_single hj sq)
    (step_single hj sr) (step_sub sp xd) (step_sub sr yc)
    ⟨D,mem_singleton_self _,xd,yd⟩ ⟨B,mem_singleton_self _,xb,yb⟩ ⟨C,mem_singleton_self _,yc,xc⟩

private lemma step_block (f : Data S A P K) (hj : j ∈ (A ∪ P)ᶜ) (tags : Tags P p q r)
    (sp : Step S A P j p D) (sq : Step S A P j q B) (sr : Step S A P j r C)
    (xy : x ≠ y) (za : z ∈ A)
    (xd : x ∈ D) (yd : y ∈ D) (zd : z ∉ D)
    (xb : x ∈ B) (yb : y ∈ B) (zb : z ∉ B)
    (xc : x ∈ C) (yc : y ∈ C) (zc : z ∉ C) : False := by
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  exact credit_block f hj hp hq hr pq pr qr (step_chain sp) (step_chain sq) (step_chain sr)
    (step_single hj sp) (step_single hj sq) (step_single hj sr) (step_sub sp xd)
    (step_sub sp yd) za xy
    ⟨⟨D,mem_singleton_self _,xd,zd⟩,⟨B,mem_singleton_self _,xb,zb⟩,⟨C,mem_singleton_self _,xc,zc⟩⟩
    ⟨⟨D,mem_singleton_self _,yd,zd⟩,⟨B,mem_singleton_self _,yb,zb⟩,⟨C,mem_singleton_self _,yc,zc⟩⟩

private lemma one_gap (sub : D ⊆ L) (ds : D.card + 1 = L.card)
    (xl : x ∈ L) (xd : x ∉ D) (yl : y ∈ L) (yx : y ≠ x) : y ∈ D := by
  have eq := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨xl,sub⟩)
    (by rw [card_insert_of_notMem xd,ds])
  exact (mem_insert.mp (eq.symm.subset yl)).resolve_left yx

/-- Two common predecessors of a label outside both parts would either
give opposite comparisons or violate blocking. -/
private lemma no_nesting (f : Data S A P K) (hj : j ∈ (A ∪ P)ᶜ)
    (tags : Tags P p q r) (ha : A.card = 4)
    (dp : Step S A P j p D) (lp : Step S A P j p L)
    (ds : D.card = 2) (ls : L.card = 3) (dl : D ⊆ L)
    (sq : Step S A P j q B) (sr : Step S A P j r C)
    (sb : 2 ≤ B.card) (tc : C.card < 4) : ¬B ⊆ C := by
  intro bc
  obtain ⟨x,xb,y,yb,xy⟩ := one_lt_card.mp sb
  obtain ⟨z,za,zc⟩ := exists_mem_notMem_of_card_lt_card (show C.card < A.card by omega)
  have zb : z ∉ B := fun h => zc (bc h)
  have xz := ne_of_mem_of_not_mem xb zb
  have yz := ne_of_mem_of_not_mem yb zb
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  have rot : Tags P q r p := ⟨hq,hr,hp,qr,pq.symm,pr.symm⟩
  have prior {T : Finset (Fin n)} (s : Step S A P j p T) (zt : z ∈ T) : B ⊆ T := by
    intro w wb
    by_contra wt
    exact step_conflict f hj rot sq sr s wb zb (bc wb) zc zt wt
  have zd : z ∉ D := by
    intro m
    have sub : insert z B ⊆ D := insert_subset_iff.mpr ⟨m,prior dp m⟩
    have le := card_le_card sub
    rw [card_insert_of_notMem zb] at le
    omega
  by_cases zl : z ∈ L
  · have sub := prior lp zl
    have gap : D.card + 1 = L.card := by omega
    exact step_block f hj ⟨hp,hq,hr,pq,pr,qr⟩ dp sq sr xy za
      (one_gap dl gap zl zd (sub xb) xz) (one_gap dl gap zl zd (sub yb) yz) zd
      xb yb zb (bc xb) (bc yb) zc
  have sub : L ⊆ A := step_sub lp
  have gap : L.card + 1 = A.card := by omega
  exact step_block f hj ⟨hp,hq,hr,pq,pr,qr⟩ lp sq sr xy za
    (one_gap sub gap za zl (step_sub sq xb) xz) (one_gap sub gap za zl (step_sub sq yb) yz) zl
    xb yb zb (bc xb) (bc yb) zc

private lemma pick_part (sub : B ⊆ ({b,c,d} : Finset (Fin n))) (bb : b ∈ B) (cb : c ∈ B) :
    (d ∈ B → B = {b,c,d}) ∧ (d ∉ B → B = {b,c}) := by
  constructor
  · intro db
    exact Subset.antisymm sub (insert_subset_iff.mpr ⟨bb,insert_subset_iff.mpr
      ⟨cb,singleton_subset_iff.mpr db⟩⟩)
  intro db
  refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨bb,singleton_subset_iff.mpr cb⟩)
  intro y yb
  have h := sub yb
  simp only [mem_insert,mem_singleton] at h ⊢
  exact h.elim Or.inl (fun t => Or.inr (t.resolve_right (ne_of_mem_of_not_mem yb db)))

set_option maxHeartbeats 1600000 in
lemma classify (f : Duo S A P i j x) (tags : Tags P p q r) (hk : 3 ≤ (A ∪ P)ᶜ.card)
    (full : SyncFan.Full S A P j p)
    (sq : Step S A P j q B) (sb : 2 ≤ B.card) (tb : B.card < 4)
    (sr : Step S A P j r C) (sc : 2 ≤ C.card) (tc : C.card < 4) :
    ∃ a b c d, Bad S A P j p q r a b c d := by
  have ha := f.ha
  obtain ⟨D,ds,dp⟩ := full 2 (by simp)
  obtain ⟨L,ls,lp⟩ := full 3 (by simp [ha])
  have dl := hit_mono f.fan f.ok (Subset.refl A) f.hj (dp.hit f.hj) (lp.hit f.hj) (by omega)
  have la := step_sub lp
  have h : Data S A P D := ⟨f.fan,f.ok,ha.ge,hk,step_sub dp,ds⟩
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  have pqr : Tags P p q r := ⟨hp,hq,hr,pq,pr,qr⟩
  have prq : Tags P p r q := ⟨hp,hr,hq,pr,pq,qr.symm⟩
  obtain ⟨b,bb,bc⟩ := not_subset.mp (no_nesting h f.hj pqr ha dp lp ds ls dl sq sr sb tc)
  obtain ⟨a,ac,ab⟩ := not_subset.mp (no_nesting h f.hj prq ha dp lp ds ls dl sr sq sc tb)
  have ne := ne_of_mem_of_not_mem ac bc
  have aa := step_sub sr ac
  have ba := step_sub sq bb
  have tie {T : Finset (Fin n)} (st : Step S A P j p T) : a ∈ T ↔ b ∈ T := by
    constructor
    · intro at'
      by_contra bt
      exact step_conflict h f.hj prq st sr sq at' bt ac bc bb ab
    · intro bt
      by_contra at'
      exact step_conflict h f.hj pqr st sq sr bt at' bb ab ac bc
  have al : a ∈ L := by
    by_contra out
    exact out (one_gap la (by omega) ba (fun bl => out ((tie lp).mpr bl)) aa ne)
  have ad : a ∈ D := by
    by_contra out
    exact out (one_gap dl (by omega) ((tie lp).mp al) (fun bd => out ((tie dp).mpr bd)) al ne)
  have bd := (tie dp).mp ad
  have deq := pair_of_two ds ad bd ne
  obtain ⟨c,cl,cd⟩ := exists_mem_notMem_of_card_lt_card (show D.card < L.card by omega)
  obtain ⟨d,da,dl'⟩ := exists_mem_notMem_of_card_lt_card (show L.card < A.card by omega)
  have nac := ne_of_mem_of_not_mem ad cd
  have nbc := ne_of_mem_of_not_mem bd cd
  have nad := ne_of_mem_of_not_mem al dl'
  have nbd := ne_of_mem_of_not_mem (dl bd) dl'
  have ncd := ne_of_mem_of_not_mem cl dl'
  have leq : L = {a,b,c} := by
    have eq := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨cl,dl⟩)
      (by rw [card_insert_of_notMem cd]; omega)
    rw [← eq,deq]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  have aeq : A = {a,b,c,d} := by
    have eq := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨da,la⟩)
      (by rw [card_insert_of_notMem dl']; omega)
    rw [← eq,leq]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  have bsub : B ⊆ ({b,c,d} : Finset (Fin n)) := by
    intro y yb
    have m := step_sub sq yb
    rw [aeq] at m
    exact (mem_insert.mp m).resolve_left (ne_of_mem_of_not_mem yb ab)
  have csub : C ⊆ ({a,c,d} : Finset (Fin n)) := by
    intro y yc
    have m := step_sub sr yc
    rw [aeq,insert_comm a b] at m
    exact (mem_insert.mp m).resolve_left (ne_of_mem_of_not_mem yc bc)
  have agree (y) (yd : y ∉ D) : y ∈ B ↔ y ∈ C := by
    constructor
    · intro yb
      by_contra yc
      exact step_conflict h f.hj prq dp sr sq ad yd ac yc yb ab
    · intro yc
      by_contra yb
      exact step_conflict h f.hj pqr dp sq sr bd yd bb yb yc bc
  have same := agree d (fun m => dl' (dl m))
  have cb : c ∈ B := by
    by_contra miss
    have db : d ∈ B := by
      by_contra out
      have sub : B ⊆ ({b} : Finset (Fin n)) := by
        intro y yb
        have m := bsub yb
        simp only [mem_insert,mem_singleton] at m ⊢
        exact m.resolve_right (fun e => e.elim (ne_of_mem_of_not_mem yb miss)
          (ne_of_mem_of_not_mem yb out))
      have le := card_le_card sub
      rw [card_singleton] at le
      omega
    exact step_conflict h f.hj ⟨hq,hr,hp,qr,pq.symm,pr.symm⟩ sq sr lp db miss (same.mp db)
      (fun m => miss ((agree c cd).mpr m)) cl dl'
  have l := pick_part bsub bb cb
  have u := pick_part csub ac ((agree c cd).mp cb)
  refine ⟨a,b,c,d,aeq,by simp [ne,nac,nbc,nad,nbd,ncd],deq ▸ dp,leq ▸ lp,?_⟩
  by_cases db : d ∈ B
  · exact Or.inr ⟨l.1 db ▸ sq,u.1 (same.mp db) ▸ sr⟩
  exact Or.inl ⟨l.2 db ▸ sq,u.2 (fun m => db (same.mpr m)) ▸ sr⟩

end SplitFourFan
namespace SplitFourFan
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d x y z t u : Fin n}
  {A P K B C D U V W H L : Finset (Fin n)}

lemma against {m : Fin n} (f : Duo S A P m i t)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (e : Hit S A P i p B) (g : Hit S A P i q C) (h : Hit S A P i r D)
    (xb : x ∈ B) (yb : y ∉ B) (xc : x ∈ C) (yc : y ∉ C)
    (yd : y ∈ D) (xd : x ∉ D) : False := by
  have hi := f.hj
  obtain ⟨U,u,iu⟩ := e
  obtain ⟨V,v,iv⟩ := g
  obtain ⟨W,w,iw⟩ := h
  have hx := u.sub xb
  have hy := w.sub yd
  have ra := disjoint_left.mp f.fan.2.1.symm hr
  have noP : p ∉ insert r A := by simp [pr,disjoint_left.mp f.fan.2.1.symm hp]
  have noQ : q ∉ insert r A := by simp [qr,disjoint_left.mp f.fan.2.1.symm hq]
  have noI : i ∉ insert r A := by
    intro m
    rcases mem_insert.mp m with e|s
    · exact mem_compl.mp hi (mem_union_right _ (e.symm ▸ hr))
    · exact mem_compl.mp hi (mem_union_left _ s)
  have out {t : Fin n} {Z : Finset (Fin n)} (m : t ∈ Z) : t ∉ Zᶜ :=
    fun h => mem_compl.mp h m
  exact four (p := r) (q := y) (a := x) (b := q) (c := p) (d := i)
    f.ok (ne_of_mem_of_not_mem hy ra).symm
    (f.fan.2.2 r hr) u.1.flip v.1.flip w.1
    (mem_insert_self _ _) (mem_compl.mpr fun h => pr ((u.tag hr).mp h).symm)
    (mem_compl.mpr fun h => qr ((v.tag hr).mp h).symm) ((w.tag hr).mpr rfl)
    (mem_insert_of_mem hy) (mem_compl.mpr fun h => yb ((u.part hy).mp h))
    (mem_compl.mpr fun h => yc ((v.part hy).mp h)) ((w.part hy).mpr yd)
    (mem_insert_of_mem hx) (out ((u.part hx).mpr xb)) (out ((v.part hx).mpr xc))
    (fun h => xd ((w.part hx).mp h))
    noQ (mem_compl.mpr fun h => pq ((u.tag hq).mp h).symm)
    (out ((v.tag hq).mpr rfl)) (fun h => qr ((w.tag hq).mp h))
    noP (out ((u.tag hp).mpr rfl)) (mem_compl.mpr fun h => pq ((v.tag hp).mp h))
    (fun h => pr ((w.tag hp).mp h))
    noI (out iu) (out iv) iw

lemma solo (f : Duo S A P i j x) (tags : Tags P p q r) (bad : Bad S A P j p q r a b c d) :
    Alone S A P i j x := by
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  obtain ⟨_,nd,l,_,cases⟩ := bad
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [ne_eq,and_assoc] using nd
  have listP : P = {p,q,r} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr
      ⟨hq,singleton_subset_iff.mpr hr⟩⟩) (by simp [f.fan.1,pq,pr,qr])
  intro t ht
  obtain ⟨U,u,iu⟩ := f.first.2 t ht
  refine ⟨U,u,iu,?_⟩
  intro ju
  have J : Hit S A P j t {x} := ⟨U,u,ju⟩
  rw [listP] at ht
  simp only [mem_insert,mem_singleton] at ht
  have Pp := l.hit f.hj
  rcases cases with ⟨v,w⟩|⟨v,w⟩
  · have Pq := v.hit f.hj
    have Pr := w.hit f.hj
    rcases ht with e|e|e
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pp
        (by simp [ab]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e
      · subst x
        apply against (x := a) (y := b) f hp hr hq pr pq qr.symm J Pr Pq <;>
          simp [ab,ab.symm,ac,bc]
      · subst x
        apply against (x := b) (y := a) f hp hq hr pq pr qr J Pq Pr <;>
          simp [ab.symm,ab,bc,ac]
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pq
        (by simp [bc]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e
      · subst x
        apply against (x := b) (y := c) f hq hp hr pq.symm qr pr J Pp Pr <;>
          simp [bc,bc.symm,ab.symm,ac.symm]
      · subst x
        apply against (x := c) (y := b) f hq hr hp qr pq.symm pr.symm J Pr Pp <;>
          simp [bc.symm,bc,ac.symm,ab.symm]
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pr
        (by simp [ac]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e
      · subst x
        apply against (x := a) (y := c) f hr hp hq pr.symm qr.symm pq J Pp Pq <;>
          simp [ac,ac.symm,ab,bc.symm]
      · subst x
        apply against (x := c) (y := a) f hr hq hp qr.symm pr.symm pq.symm J Pq Pp <;>
          simp [ac.symm,ac,bc.symm,ab]
  · have Pq := v.hit f.hj
    have Pr := w.hit f.hj
    rcases ht with e|e|e
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pp
        (by simp [ab]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e
      · subst x
        apply against (x := a) (y := b) f hp hr hq pr pq qr.symm J Pr Pq <;>
          simp [ab,ab.symm,ac,bc,ad,bd]
      · subst x
        apply against (x := b) (y := a) f hp hq hr pq pr qr J Pq Pr <;>
          simp [ab.symm,ab,bc,ac,bd,ad]
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pq
        (by simp [bc,bd,cd]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e|e
      · subst x
        apply against (x := b) (y := c) f hq hp hr pq.symm qr pr J Pp Pr <;>
          simp [bc,bc.symm,ab.symm,ac.symm,bd,cd]
      · subst x
        apply against (x := c) (y := b) f hq hr hp qr pq.symm pr.symm J Pr Pp <;>
          simp [bc.symm,bc,ac.symm,ab.symm,cd,bd]
      · subst x
        apply against (x := d) (y := b) f hq hr hp qr pq.symm pr.symm J Pr Pp <;>
          simp [bd.symm,bd,ad.symm,ab.symm,cd.symm,bc]
    · subst t
      have m := hit_mono f.fan f.ok (Subset.refl A) f.hj J Pr
        (by simp [ac,ad,cd]) (mem_singleton_self x)
      simp only [mem_insert,mem_singleton] at m
      rcases m with e|e|e
      · subst x
        apply against (x := a) (y := c) f hr hp hq pr.symm qr.symm pq J Pp Pq <;>
          simp [ac,ac.symm,ab,bc.symm,ad,cd]
      · subst x
        apply against (x := c) (y := a) f hr hq hp qr.symm pr.symm pq.symm J Pq Pp <;>
          simp [ac.symm,ac,bc.symm,ab,cd,ad]
      · subst x
        apply against (x := d) (y := a) f hr hq hp qr.symm pr.symm pq.symm J Pq Pp <;>
          simp [ad.symm,ad,bd.symm,ab,cd.symm,ac]
end SplitFourFan
namespace SplitFourFan
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r w a b c d x : Fin n}
  {A P : Finset (Fin n)}

set_option maxHeartbeats 1400000 in
private lemma clean_full (duo : Duo S A P i j a) (solo : Alone S A P i j a)
    (tags : Tags P p q w) (ip : SyncFan.Full S A P i p) (iq : SyncFan.Full S A P i q) :
    Clean S A P i j a p := by
  obtain ⟨hp,hq,hw,pq,pw,qw⟩ := tags
  have fan := duo.fan
  have ok := duo.ok
  have hi := duo.hi
  have hj := duo.hj
  have ij := duo.ij
  have first := duo.first
  obtain ⟨U,f,iU,jU⟩ := solo w hw
  have aa := first.1
  have aU := (f.part aa).mpr (mem_singleton_self a)
  have wU := (f.tag hw).mpr rfl
  have ia : i ∈ Aᶜ := mem_compl.mpr (fun v => mem_compl.mp hi (mem_union_left _ v))
  have ja' : j ∈ Aᶜ := mem_compl.mpr (fun v => mem_compl.mp hj (mem_union_left _ v))
  have iw : i ≠ w := (ne_of_mem_of_not_mem hw
    (show i ∉ P from fun v => mem_compl.mp hi (mem_union_right _ v))).symm
  have outside {x p : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (hp : p ∈ P) :
      x ∉ insert p A := by
    intro m
    apply mem_compl.mp hx
    rcases mem_insert.mp m with rfl|v
    · exact mem_union_right _ hp
    · exact mem_union_left _ v
  have off {p q : Fin n} {B X : Finset (Fin n)} (g : Fib S A P p B X)
      (hq : q ∈ P) (qp : q ≠ p) : q ∉ X := fun v => qp ((g.tag hq).mp v)
  -- A rank-two hit on a through j must also pass through i. Otherwise
  -- either separating end at the other tag yields four private labels.
  have joint {B X : Finset (Fin n)} (bs : B.card = 2) (ab : a ∈ B)
      (g : Fib S A P p B X) (jx : j ∈ X) : i ∈ X := by
    by_contra ix
    obtain ⟨D,ds,step⟩ := iq 3 (by simp [duo.ha])
    have ad := (step.hit hi).contains fan ok hi first (card_pos.mp (by rw [ds]; decide))
    have sep : ∃ Y, Fib S A P q D Y ∧ ((i ∈ Y ∧ j ∉ Y) ∨ (j ∈ Y ∧ i ∉ Y)) := by
      obtain ⟨Z,h,iz,up⟩ := step
      by_cases jz : j ∈ Z
      · exact ⟨Z,h,.inr ⟨jz,iz⟩⟩
      exact ⟨insert i Z,h.add hi up,.inl ⟨mem_insert_self _ _,
        fun v => (mem_insert.mp v).elim ij.symm jz⟩⟩
    obtain ⟨Y,k,sep⟩ := sep
    obtain ⟨c,cd,cb⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < D.card by rw [bs,ds]; decide)
    have ca := k.sub cd
    have cx : c ∉ X := fun v => cb ((g.part ca).mp v)
    have cy := (k.part ca).mpr cd
    have cu : c ∉ U := fun v => cb ((singleton_subset_iff.mpr ab) ((f.part ca).mp v))
    have ax := (g.part aa).mpr ab
    have ay := (k.part aa).mpr ad
    have px := (g.tag hp).mpr rfl
    rcases sep with ⟨iy,jy⟩|⟨jy,iy⟩
    · have jp : j ≠ p := (ne_of_mem_of_not_mem hp
        (show j ∉ P from fun v => mem_compl.mp hj (mem_union_right _ v))).symm
      exact four (p := j) (q := p) (a := i) (b := w) (c := a) (d := c)
        ok jp (fan.2.2 w hw).flip k.1.flip g.1 f.1.flip
        (mem_compl.mpr (outside hj hw)) (mem_compl.mpr jy) jx (mem_compl.mpr jU)
        (mem_compl.mpr (by simp [pw,disjoint_left.mp fan.2.1.symm hp]))
        (mem_compl.mpr (off k hp pq)) px (mem_compl.mpr (off f hp pw))
        (mem_compl.mpr (outside hi hw)) (fun v => mem_compl.mp v iy) ix
        (fun v => mem_compl.mp v iU)
        (fun v => mem_compl.mp v (mem_insert_self _ _)) (mem_compl.mpr (off k hw qw.symm))
        (off g hw pw.symm) (fun v => mem_compl.mp v wU)
        (fun v => mem_compl.mp v (mem_insert_of_mem aa)) (fun v => mem_compl.mp v ay)
        ax (fun v => mem_compl.mp v aU)
        (fun v => mem_compl.mp v (mem_insert_of_mem ca)) (fun v => mem_compl.mp v cy)
        cx (mem_compl.mpr cu)
    exact four (p := i) (q := w) (a := j) (b := p) (c := a) (d := c)
      ok iw (fan.2.2 p hp).flip k.1.flip f.1 g.1.flip
      (mem_compl.mpr (outside hi hp)) (mem_compl.mpr iy) iU (mem_compl.mpr ix)
      (mem_compl.mpr (by simp [pw.symm,disjoint_left.mp fan.2.1.symm hw]))
      (mem_compl.mpr (off k hw qw.symm)) wU (mem_compl.mpr (off g hw pw.symm))
      (mem_compl.mpr (outside hj hp)) (fun v => mem_compl.mp v jy) jU
      (fun v => mem_compl.mp v jx)
      (fun v => mem_compl.mp v (mem_insert_self _ _)) (mem_compl.mpr (off k hp pq))
      (off f hp pw) (fun v => mem_compl.mp v px)
      (fun v => mem_compl.mp v (mem_insert_of_mem aa)) (fun v => mem_compl.mp v ay)
      aU (fun v => mem_compl.mp v ax)
      (fun v => mem_compl.mp v (mem_insert_of_mem ca)) (fun v => mem_compl.mp v cy)
      cu (mem_compl.mpr cx)
  -- Nesting propagates the exclusion of j from the lower end of
  -- the rank-two i-step to the lower end of the rank-three i-step.
  obtain ⟨C,cs,cp⟩ := ip 2 (by simp)
  obtain ⟨H,hs,hp'⟩ := ip 3 (by simp [duo.ha])
  have ac := (cp.hit hi).contains fan ok hi first (card_pos.mp (by rw [cs]; decide))
  have ch := hit_mono fan ok (Subset.refl A) hi (cp.hit hi) (hp'.hit hi)
    (by rw [cs,hs]; decide)
  have ah := ch ac
  obtain ⟨Z,gz,iz,upz⟩ := cp
  have jz : j ∉ Z := fun m => iz (joint cs ac gz m)
  obtain ⟨W,gw,iw',upw⟩ := hp'
  have jw : j ∉ W := by
    intro m
    have big : 2 ≤ (C ∩ H).card := by rw [inter_eq_left.mpr ch]; exact cs.ge
    rcases (gz.add hi upz).nestR gw fan ok big with s|s
    · exact iw' (mem_inter.mp (s (mem_inter.mpr ⟨mem_insert_self _ _,ia⟩))).1
    exact (mem_insert.mp (mem_inter.mp (s (mem_inter.mpr ⟨m,ja'⟩))).1).elim ij.symm jz
  refine ⟨?_,H,W,hs,ah,gw,iw',jw,upw⟩
  -- The joint row is also impossible, using the isolated singleton
  -- rows at q and w and the upper end of the rank-three step at p.
  rintro B bs ⟨X,g,jx⟩ ab
  have ix := joint bs ab g jx
  obtain ⟨V,h,iv,jv⟩ := solo q hq
  have k := gw.add hi upw
  have jk : j ∉ insert i W := fun v => (mem_insert.mp v).elim ij.symm jw
  obtain ⟨y,yh,yb⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < H.card by rw [bs,hs]; decide)
  have ya := k.sub yh
  have single := singleton_subset_iff.mpr ab
  have ne : i ≠ a := (ne_of_mem_of_not_mem aa (mem_compl.mp ia)).symm
  exact four (p := i) (q := a) (a := j) (b := q) (c := w) (d := y)
    ok ne g.1 h.1 f.1 k.1
    ix iv iU (mem_insert_self _ _) ((g.part aa).mpr ab)
    ((h.part aa).mpr (mem_singleton_self _)) aU ((k.part aa).mpr ah)
    jx jv jU jk
    (off g hq pq.symm) ((h.tag hq).mpr rfl) (off f hq qw) (off k hq pq.symm)
    (off g hw pw.symm) (off h hw qw.symm) wU (off k hw pw.symm)
    (fun m => yb ((g.part ya).mp m)) (fun m => yb (single ((h.part ya).mp m)))
    (fun m => yb (single ((f.part ya).mp m))) ((k.part ya).mpr yh)

lemma clean (f : Duo S A P i j x) (tags : Tags P p q r)
    (bad : Bad S A P j p q r a b c d) (solo : Alone S A P i j x) :
    Clean S A P i j x q ∧ Clean S A P i j x r := by
  obtain ⟨s,hs,t,ht,u,hu,nd,isFull,itFull⟩ := f.two
  obtain ⟨st,su,tu⟩ : s ≠ t ∧ s ≠ u ∧ t ≠ u := by simpa [ne_eq,and_assoc] using nd
  have cs := clean_full (w := u) f solo ⟨hs,ht,hu,st,su,tu⟩ isFull itFull
  have ct := clean_full (w := u) f solo ⟨ht,hs,hu,st.symm,tu,su⟩ itFull isFull
  have jp : SyncFan.Full S A P j p := by
    obtain ⟨ab,ac,_,bc,_,_⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simpa [ne_eq,and_assoc] using bad.2.1
    intro k hk
    rw [f.ha,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨{a,b},by simp [ab],bad.2.2.1⟩
    exact ⟨{a,b,c},by simp [ab,ac,bc],bad.2.2.2.1⟩
  have not_p {z : Fin n} (iz : SyncFan.Full S A P i z) (cz : Clean S A P i j x z) :
      z ≠ p := by
    intro h
    subst z
    obtain ⟨B,bs,bi,bj⟩ := common_two f.fan f.ok f.ha.ge f.hi f.hj f.ij iz jp
    exact cz.1 B bs (bj.hit f.hj)
      ((bi.hit f.hi).contains f.fan f.ok f.hi f.first (card_pos.mp (by rw [bs]; decide)))
  have sp := not_p isFull cs
  have tp := not_p itFull ct
  obtain ⟨hp,hq,hr,pq,pr,_⟩ := tags
  have cover : P = {s,t,p} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hs,insert_subset_iff.mpr
      ⟨ht,singleton_subset_iff.mpr hp⟩⟩) (by simp [f.fan.1,st,sp,tp])
  have other {z : Fin n} (hz : z ∈ P) (pz : p ≠ z) : Clean S A P i j x z := by
    rw [cover,mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e
    · subst z; exact cs
    · subst z; exact ct
    exact (pz e.symm).elim
  exact ⟨other hq pq,other hr pr⟩

end SplitFourFan
namespace SplitFourFan
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d x : Fin n}
  {A P : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
lemma close (f : Duo S A P i j x) (tags : Tags P p q r)
    (bad : Bad S A P j p q r a b c d) (solo : Alone S A P i j x)
    (cq : Clean S A P i j x q) (cr : Clean S A P i j x r) : False := by
  obtain ⟨hp,hq,hr,pq,pr,qr⟩ := tags
  obtain ⟨cover,nd,p₂,p₃,profile⟩ := bad
  obtain ⟨noA,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨noB,nd''⟩ := List.nodup_cons.mp nd'
  have ab : a ≠ b := fun e => noA (by simp [e])
  have ac : a ≠ c := fun e => noA (by simp [e])
  have ad : a ≠ d := fun e => noA (by simp [e])
  have bc : b ≠ c := fun e => noB (by simp [e])
  have bd : b ≠ d := fun e => noB (by simp [e])
  have cd : c ≠ d := fun e => (List.nodup_cons.mp nd'').1 (by simp [e])
  have aa : a ∈ A := by rw [cover]; simp
  have ba : b ∈ A := by rw [cover]; simp
  have ca : c ∈ A := by rw [cover]; simp
  have xa := f.first.1
  have ia : i ∈ Aᶜ := mem_compl.mpr (fun h => mem_compl.mp f.hi (mem_union_left _ h))
  have ja : j ∈ Aᶜ := mem_compl.mpr (fun h => mem_compl.mp f.hj (mem_union_left _ h))
  have ix : i ≠ x := (ne_of_mem_of_not_mem xa (mem_compl.mp ia)).symm
  obtain ⟨X,gx,ix',jx⟩ := solo p hp
  obtain ⟨nq,H,U,hs,xh,gu,iu,ju,su⟩ := cq
  obtain ⟨nr,L,V,ls,xl,gv,iv,jv,sv⟩ := cr
  have gq := gu.add f.hi su
  have gr := gv.add f.hi sv
  have iq := mem_insert_self i U
  have ir := mem_insert_self i V
  have jq : j ∉ insert i U := fun m => (mem_insert.mp m).elim f.ij.symm ju
  have jr : j ∉ insert i V := fun m => (mem_insert.mp m).elim f.ij.symm jv
  have off {t u : Fin n} {B W : Finset (Fin n)} (g : Fib S A P t B W)
      (hu : u ∈ P) (ut : u ≠ t) : u ∉ W := fun m => ut ((g.tag hu).mp m)
  have bare {B : Finset (Fin n)} (step : Step S A P j p B)
      (ne : B.Nonempty) (miss : x ∉ B) :
      ∃ W, Fib S A P p B W ∧ i ∉ W ∧ j ∉ W := by
    obtain ⟨W,g,jw,_⟩ := step
    refine ⟨W,g,?_,jw⟩
    intro m
    exact miss ((show Hit S A P i p B from ⟨W,g,m⟩).contains f.fan f.ok f.hi f.first ne)
  -- Inside a bare p-part missing x the two penultimate parts cannot
  -- separate a pair in opposite orders.
  have conflict {B : Finset (Fin n)} {y z : Fin n} (step : Step S A P j p B)
      (miss : x ∉ B) (yb : y ∈ B) (zb : z ∈ B) (yh : y ∈ H) (yl : y ∉ L)
      (zl : z ∈ L) (zh : z ∉ H) : False := by
    obtain ⟨W,g,iw,jw⟩ := bare step ⟨y,yb⟩ miss
    have ya := g.sub yb
    have za := g.sub zb
    have yx : y ∉ X := fun v => miss ((mem_singleton.mp ((gx.part ya).mp v)) ▸ yb)
    have zx : z ∉ X := fun v => miss ((mem_singleton.mp ((gx.part za).mp v)) ▸ zb)
    exact four (p := i) (q := x) (a := p) (b := j) (c := y) (d := z)
      f.ok ix gx.1 g.1.flip su sv
      ix' (mem_compl.mpr iw) iq ir
      ((gx.part xa).mpr (mem_singleton_self _))
      (mem_compl.mpr fun v => miss ((g.part xa).mp v))
      ((gq.part xa).mpr xh) ((gr.part xa).mpr xl)
      ((gx.tag hp).mpr rfl) (fun v => mem_compl.mp v ((g.tag hp).mpr rfl))
      (off gq hp pq) (off gr hp pr)
      jx (mem_compl.mpr jw) jq jr
      yx (fun v => mem_compl.mp v ((g.part ya).mpr yb))
      ((gq.part ya).mpr yh) (fun v => yl ((gr.part ya).mp v))
      zx (fun v => mem_compl.mp v ((g.part za).mpr zb))
      (fun v => zh ((gq.part za).mp v)) ((gr.part za).mpr zl)
  -- A j-hit meeting an i-only part in two labels must contain i as well.
  have join {t : Fin n} {B D W : Finset (Fin n)}
      (g : Fib S A P t D W) (iw : i ∈ W) (jw : j ∉ W) (step : Step S A P j t B)
      (big : 2 ≤ (D ∩ B).card) : Hit S A P i t B := by
    obtain ⟨T,k,jt⟩ := step.hit f.hj
    rcases g.nestR k f.fan f.ok big with s|s
    · exact ⟨T,k,(mem_inter.mp (s (mem_inter.mpr ⟨iw,ia⟩))).1⟩
    exact (jw (mem_inter.mp (s (mem_inter.mpr ⟨jt,ja⟩))).1).elim
  rcases profile with ⟨q₂,r₂⟩|⟨q₃,r₃⟩
  · have nb := nq {b,c} (by simp [bc]) (q₂.hit f.hj)
    have na := nr {a,c} (by simp [ac]) (r₂.hit f.hj)
    have out : x ∉ ({a,b,c} : Finset (Fin n)) := by
      intro h
      rcases mem_insert.mp h with e|m
      · exact na (mem_insert.mpr (.inl e))
      exact nb m
    have xd : x = d := by
      have h := xa
      rw [cover] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with e|e|e|e
      · exact (na (by simp [e])).elim
      · exact (nb (by simp [e])).elim
      · exact (nb (by simp [e])).elim
      exact e
    have inside {z : Fin n} (az : z ∈ A) (ne : z ≠ x) :
        z ∈ ({a,b,c} : Finset (Fin n)) := by
      rw [cover] at az
      rw [xd] at ne
      simp only [mem_insert,mem_singleton] at az ⊢
      rcases az with e|e|e|e
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      exact (ne e).elim
    have eq : H = L := by
      by_contra diff
      obtain ⟨y,yh,yl⟩ := not_subset.mp (show ¬ H ⊆ L from
        fun s => diff (eq_of_subset_of_card_le s (ls.trans hs.symm).le))
      obtain ⟨z,zl,zh⟩ := not_subset.mp (show ¬ L ⊆ H from
        fun s => diff (eq_of_subset_of_card_le s (hs.trans ls.symm).le).symm)
      exact conflict p₃ out (inside (gu.sub yh) (fun e => yl (e.symm ▸ xl)))
        (inside (gv.sub zl) (fun e => zh (e.symm ▸ xh))) yh yl zl zh
    subst L
    have small : (A \ H).card ≤ 1 := by
      simp [card_sdiff_of_subset gu.sub,f.ha,hs]
    have gap {y z : Fin n} (ya : y ∈ A) (za : z ∈ A) (yh : y ∉ H) (zh : z ∉ H) :
        y = z := card_le_one_iff.mp small (mem_sdiff.mpr ⟨ya,yh⟩) (mem_sdiff.mpr ⟨za,zh⟩)
    have ch : c ∉ H := by
      intro m
      have bh : b ∉ H := by
        intro h
        have s : ({b,c} : Finset (Fin n)) ⊆ H :=
          insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr m⟩
        have hit := join gq iq jq q₂ (by rw [inter_eq_right.mpr s]; simp [bc])
        exact nb (hit.contains f.fan f.ok f.hi f.first ⟨b,by simp⟩)
      have ah : a ∉ H := by
        intro h
        have s : ({a,c} : Finset (Fin n)) ⊆ H :=
          insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr m⟩
        have hit := join gr ir jr r₂ (by rw [inter_eq_right.mpr s]; simp [ac])
        exact na (hit.contains f.fan f.ok f.hi f.first ⟨a,by simp⟩)
      exact ab (gap aa ba ah bh)
    have ah : a ∈ H := by by_contra h; exact ac (gap aa ca h ch)
    have bh : b ∈ H := by by_contra h; exact bc (gap ba ca h ch)
    obtain ⟨W,g,iw,_⟩ := bare p₂ ⟨a,by simp⟩ (by simp [xd,ad.symm,bd.symm])
    exact four (p := a) (q := b) (a := c) (b := p) (c := r) (d := i)
      f.ok ab (f.fan.2.2 q hq) g.1 gv.1 su
      (mem_insert_of_mem aa) ((g.part aa).mpr (by simp)) ((gv.part aa).mpr ah) ((gq.part aa).mpr ah)
      (mem_insert_of_mem ba) ((g.part ba).mpr (by simp)) ((gv.part ba).mpr bh) ((gq.part ba).mpr bh)
      (mem_insert_of_mem ca) (fun m => (show c ∉ ({a,b} : Finset (Fin n)) by
        simp [ac.symm,bc.symm]) ((g.part ca).mp m))
      (fun m => ch ((gv.part ca).mp m)) (fun m => ch ((gq.part ca).mp m))
      (by simp [pq,disjoint_left.mp f.fan.2.1.symm hp]) ((g.tag hp).mpr rfl)
      (off gv hp pr) (off gq hp pq)
      (by simp [qr.symm,disjoint_left.mp f.fan.2.1.symm hr]) (off g hr pr.symm)
      ((gv.tag hr).mpr rfl) (off gq hr qr.symm)
      (fun m => (mem_insert.mp m).elim
        (fun e => mem_compl.mp f.hi (mem_union_right _ (e.symm ▸ hq))) (mem_compl.mp ia))
      iw iv iq
  have same {t : Fin n} {B D W : Finset (Fin n)}
      (g : Fib S A P t D W) (iw : i ∈ W) (jw : j ∉ W) (ds : D.card = 3)
      (step : Step S A P j t B) (bs : B.card = 3) : D = B := by
    obtain ⟨T,k,_⟩ := step.hit f.hj
    have big : 2 ≤ (D ∩ B).card := by
      have bound := card_le_card (union_subset g.sub k.sub)
      have m := card_union_add_card_inter D B
      have size := f.ha
      omega
    exact hit_unique f.fan f.ok (Subset.refl A) f.hi ⟨W,g,iw⟩
      (join g iw jw step big) (ds.trans bs.symm)
  have eh := same gq iq jq hs q₃ (by simp [bc,bd,cd])
  have el := same gr ir jr ls r₃ (by simp [ac,ad,cd])
  have ah : a ∉ H := by rw [eh]; simp [ab,ac,ad]
  have bl : b ∉ L := by rw [el]; simp [ab.symm,bc,bd]
  have out : x ∉ ({a,b} : Finset (Fin n)) := by
    intro h
    rcases mem_insert.mp h with e|e
    · exact ah (e ▸ xh)
    exact bl ((mem_singleton.mp e) ▸ xl)
  exact conflict p₂ out (y := b) (z := a) (by simp) (by simp)
    (by rw [eh]; simp) bl (by rw [el]; simp) ah

end SplitFourFan

theorem two_weakly_compatible_four_outside_fan_obstruction {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P B : Finset (Fin n)} {i j x p q r : Fin n}
    (f : SplitFourFan.Duo S A P i j x) (tags : SplitFourFan.Tags P p q r)
    (hk : 3 ≤ (A ∪ P)ᶜ.card) (full : SyncFan.Full S A P j p)
    (sq : SyncFan.Step S A P j q B) (sb : 2 ≤ B.card) (tb : B.card < 4) :
    ∀ C : Finset (Fin n), SyncFan.Step S A P j r C → 2 ≤ C.card → 4 ≤ C.card := by
  intro C sr sc
  by_contra! tc
  obtain ⟨a,b,c,d,bad⟩ := SplitFourFan.classify f tags hk full sq sb tb sr sc tc
  have h := SplitFourFan.solo f tags bad
  obtain ⟨cq,cr⟩ := SplitFourFan.clean f tags bad h
  exact SplitFourFan.close f tags bad h cq cr
