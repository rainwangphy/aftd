import AFTD.Prelude

/-!
# balanced_triangle_proposals

Topic: fair_division   Node: 27fabf64d23c

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Partial assignments with overlapping supporting triples. Key step for balanced_pair_single_bad.

Take a finite nonempty population, a finite ground set and a family of allowed triples. Suppose every set of at most twice the population minus two points is disjoint from an allowed triple. Give each observer arbitrary real scores on sets. There are disjoint assigned pairs and an allowed supporting triple containing each pair. For every pair, extending it by any point outside all pairs to an allowed triple other than its own support gives a score for each observer no larger than that observer’s own support score. For at least one pair this also holds without excluding the support.
-/

open Finset
set_option maxHeartbeats 1500000
namespace Prop3290
variable {A B : Type} [DecidableEq A] [DecidableEq B]
abbrev Rows (A B : Type) := A → Finset B

def free (C : Rows A B) (x : B) := ∀ j, x ∉ C j

def fresh (C : Rows A B) (T : Finset B) :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ free C x ∧ free C y

def live (ok : Finset B → Prop) (C W : Rows A B) (T : Finset B) :=
  ok T ∧ T.card = 3 ∧
   (fresh C T ∨ ∃ j d, C j ≠ ∅ ∧ free C d ∧ T = insert d (C j) ∧ T ≠ W j)

def row (ok : Finset B → Prop) (D U : Finset B) :=
  D = ∅ ∨ D.card = 2 ∧ ∃ e, e ∉ D ∧ U = insert e D ∧ ok U

structure Legal (ok : Finset B → Prop) (C W : Rows A B) : Prop where
  rows : ∀ j, row ok (C j) (W j)
  apart : ∀ j k, j ≠ k → Disjoint (C j) (C k)

def stable (ok : Finset B → Prop) (v : A → Finset B → ℝ) (C W : Rows A B) :=
  Legal ok C W ∧ ∀ j, C j ≠ ∅ → ∀ T, live ok C W T → v j T ≤ v j (W j)

def follows (C W : Rows A B) (D U : Finset B) :=
  (∃ x ∈ D, free C x) ∨
    ∃ j, D = C j ∧ ∀ d, free C d → insert d D = W j → insert d D = U

structure Move (ok : Finset B → Prop) (C W : Rows A B) (i : A) (T : Finset B)
    (D U : Rows A B) : Prop where
  legal : Legal ok D U
  assigned : D i ≠ ∅ ∧ U i = T
  kept : ∀ j, j ≠ i → D j ≠ ∅ → C j ≠ ∅ ∧ U j = W j
  mono : ∀ x, free D x → free C x
  trace : ∀ j, D j ≠ ∅ → follows C W (D j) (U j)
  finalStep : (∀ j, D j ≠ ∅) → ∃ j x a y b, D i = {x,a} ∧ D j = {y,b} ∧
    free C x ∧ free C y ∧ a ≠ b ∧ ∃ R, ok R ∧ a ∈ R ∧ b ∈ R

variable {C W D U : Rows A B} {i j : A} {x y d e : B}
  {T : Finset B} {ok : Finset B → Prop} {v : A → Finset B → ℝ}

omit [DecidableEq A] in
lemma unchanged (C W : Rows A B) (j : A) : follows C W (C j) (W j) :=
  .inr ⟨j,rfl,fun _ _ h => h⟩

omit [DecidableEq A] in
lemma before (m : Move ok C W i T D U) {R} (hr : live ok D U R) : live ok C W R := by
  refine ⟨hr.1,hr.2.1,?_⟩
  rcases hr.2.2 with ⟨a,ha,b,hb,ab,fa,fb⟩ | ⟨l,z,hl,fz,rfl,ne⟩
  · exact .inl ⟨a,ha,b,hb,ab,m.mono _ fa,m.mono _ fb⟩
  rcases m.trace l hl with ⟨a,ha,fa⟩ | ⟨k,hk,h⟩
  · exact .inl ⟨a,mem_insert_of_mem ha,z,mem_insert_self ..,
      fun eq => fz l (eq ▸ ha),fa,m.mono _ fz⟩
  · exact .inr ⟨k,z,hk ▸ hl,m.mono _ fz,by rw [hk],fun eq => ne (h z (m.mono _ fz) eq)⟩

lemma deadSupport (h : Legal ok C W) (hi : C i ≠ ∅) : ¬live ok C W (W i) := by
  obtain ⟨_,e,he,eq,_⟩ := (h.rows i).resolve_left hi
  have only (z) (hz : z ∈ W i) (f : free C z) : z = e :=
    (mem_insert.mp (eq ▸ hz : z ∈ insert e (C i))).resolve_right (f i)
  rintro ⟨_,_,⟨a,ha,b,hb,ab,fa,fb⟩ | ⟨k,z,hk,fz,hz,ne⟩⟩
  · exact ab ((only _ ha fa).trans (only _ hb fb).symm)
  by_cases ki : k = i
  · exact ne (by rw [ki])
  obtain ⟨a,b,ab,hab⟩ := card_eq_two.mp ((h.rows k).resolve_left hk).1
  have both (t) (ht : t ∈ C k) : t = e := by
    have mem : t ∈ W i := hz.symm ▸ mem_insert_of_mem ht
    rw [eq] at mem
    exact (mem_insert.mp mem).resolve_right (disjoint_left.mp (h.apart k i ki) ht)
  exact ab ((both a (by simp [hab])).trans (both b (by simp [hab])).symm)

lemma advance (h : stable ok v C W) (m : Move ok C W i T D U)
    (best : ∀ R, live ok C W R → v i R ≤ v i T) : stable ok v D U := by
  refine ⟨m.legal,fun j hj R hr => ?_⟩
  by_cases ji : j = i
  · subst j
    rw [m.assigned.2]
    exact best _ (before m hr)
  obtain ⟨hj',he⟩ := m.kept j ji hj
  rw [he]
  exact h.2 _ hj' _ (before m hr)

lemma extra (ss : T.card = 3) {P : Finset B} (sub : P ⊆ T) (sz : P.card = 2) :
    ∃ e, e ∉ P ∧ T = insert e P := by
  obtain ⟨e,he⟩ := card_eq_one.mp (show (T \ P).card = 1 by
    rw [card_sdiff_of_subset sub,ss,sz])
  have em : e ∈ T \ P := by simp [he]
  obtain ⟨eT,ep⟩ := mem_sdiff.mp em
  exact ⟨e,ep,(eq_of_subset_of_card_le (insert_subset eT sub)
    (by rw [ss,card_insert_of_notMem ep,sz])).symm⟩

lemma appendPair (h : Legal ok C W) (hi : C i = ∅)
    (ot : ok T) (ss : T.card = 3) (ft : fresh C T) :
    ∃ D U, Move ok C W i T D U := by
  obtain ⟨a,ha,b,hb,ab,fa,fb⟩ := ft
  let P : Finset B := {a,b}
  have sz : P.card = 2 := card_eq_two.mpr ⟨a,b,ab,rfl⟩
  have nz : P ≠ ∅ := by simp [P]
  obtain ⟨z,hz,eq⟩ := extra ss (show P ⊆ T from insert_subset ha (singleton_subset_iff.mpr hb)) sz
  have sep (l) : Disjoint P (C l) := by
    simp [P,fa l,fb l,disjoint_insert_left]
  let D := Function.update C i P
  let U := Function.update W i T
  have di : D i = P := Function.update_self ..
  have ui : U i = T := Function.update_self ..
  have dl (l) (ne : l ≠ i) : D l = C l := Function.update_of_ne ne ..
  have ul (l) (ne : l ≠ i) : U l = W l := Function.update_of_ne ne ..
  refine ⟨D,U,⟨?_,?_⟩,⟨by rwa [di],ui⟩,?_,?_,?_,?_⟩
  · intro l
    by_cases ne : l = i
    · subst l; rw [di,ui]; exact .inr ⟨sz,z,hz,eq,ot⟩
    rw [dl l ne,ul l ne]; exact h.rows l
  · intro l k lk
    by_cases li : l = i
    · subst l; rw [di,dl k lk.symm]; exact sep k
    rw [dl l li]
    by_cases ki : k = i
    · subst k; rw [di]; exact (sep l).symm
    rw [dl k ki]; exact h.apart l k lk
  · intro l ne hl; exact ⟨by rwa [← dl l ne],ul l ne⟩
  · intro z f l
    by_cases li : l = i
    · simp [li,hi]
    rw [← dl l li]; exact f l
  · intro l _
    by_cases li : l = i
    · subst l; exact .inl ⟨a,by simp [di,P],fa⟩
    rw [dl l li,ul l li]; exact unchanged ..
  · exact fun _ => ⟨i,a,b,b,a,di,by rw [di]; exact pair_comm ..,
      fa,fb,ab.symm,T,ot,hb,ha⟩

lemma twoRows (h : Legal ok C W) (hi : C i = ∅) (hj : C j ≠ ∅)
    {P Q : Finset B}
    (pi : P ≠ ∅) (p : row ok P T) (q : row ok Q (W j)) (pq : Disjoint P Q)
    (sep : ∀ l, l ≠ j → Disjoint P (C l) ∧ Disjoint Q (C l))
    (cover : C j ⊆ P ∪ Q)
    (tp : follows C W P T) (tq : Q ≠ ∅ → follows C W Q (W j))
    (last : Q ≠ ∅ → ∃ x a y b, P = {x,a} ∧ Q = {y,b} ∧
      free C x ∧ free C y ∧ a ≠ b ∧ ∃ R, ok R ∧ a ∈ R ∧ b ∈ R) : ∃ D U, Move ok C W i T D U := by
  have ji : j ≠ i := fun e => hj (e.symm ▸ hi)
  let D := Function.update (Function.update C j Q) i P
  let U := Function.update W i T
  have di : D i = P := Function.update_self ..
  have dj : D j = Q := by simp [D,ji]
  have ui : U i = T := Function.update_self ..
  have dl (l) (li : l ≠ i) (lj : l ≠ j) : D l = C l := by simp [D,li,lj]
  have ul (l) (ne : l ≠ i) : U l = W l := Function.update_of_ne ne ..
  have sep1 (l) (li : l ≠ i) : Disjoint P (D l) := by
    by_cases lj : l = j
    · rwa [lj,dj]
    rw [dl l li lj]; exact (sep l lj).1
  have sep2 (l) (li : l ≠ i) (lj : l ≠ j) : Disjoint Q (D l) := by
    rw [dl l li lj]; exact (sep l lj).2
  refine ⟨D,U,⟨?_,?_⟩,⟨by rwa [di],ui⟩,?_,?_,?_,?_⟩
  · intro l
    by_cases li : l = i
    · rwa [li,di,ui]
    rw [ul l li]
    by_cases lj : l = j
    · rwa [lj,dj]
    rw [dl l li lj]; exact h.rows l
  · intro l k lk
    by_cases li : l = i
    · subst l; rw [di]; exact sep1 k lk.symm
    by_cases ki : k = i
    · subst k; rw [di]; exact (sep1 l li).symm
    by_cases lj : l = j
    · subst l; rw [dj]; exact sep2 k ki lk.symm
    by_cases kj : k = j
    · subst k; rw [dj]; exact (sep2 l li lj).symm
    rw [dl l li lj,dl k ki kj]; exact h.apart l k lk
  · intro l li hl
    refine ⟨?_,ul l li⟩
    by_cases lj : l = j
    · rwa [lj]
    rwa [← dl l li lj]
  · intro z f l hz
    by_cases li : l = i
    · simp [li,hi] at hz
    by_cases lj : l = j
    · subst l
      rcases mem_union.mp (cover hz) with hm | hm
      · exact f i (di.symm ▸ hm)
      · exact f j (dj.symm ▸ hm)
    exact f l (by rwa [dl l li lj])
  · intro l hl
    by_cases li : l = i
    · rwa [li,di,ui]
    rw [ul l li]
    by_cases lj : l = j
    · subst l; rw [dj]; exact tq (by rwa [← dj])
    rw [dl l li lj]; exact unchanged ..
  · intro all
    refine ⟨j,?_⟩
    rw [di,dj]; exact last (by rw [← dj]; exact all _)

lemma displace (h : Legal ok C W) (hi : C i = ∅) (hj : C j ≠ ∅)
    (fd : free C d) (ot : ok (insert d (C j)))
    (eq : W j = insert e (C j)) (fe : ¬free C e) (ne : e ∉ C j) :
    ∃ D U, Move ok C W i (insert d (C j)) D U := by
  refine twoRows (Q := ∅) h hi hj hj (.inr ⟨((h.rows j).resolve_left hj).1,d,fd j,rfl,ot⟩)
    (.inl rfl) (by simp) (fun l lj => ⟨h.apart j l lj.symm,by simp⟩)
    (by simp) (.inr ⟨j,rfl,?_⟩) (fun no => (no rfl).elim) (fun no => (no rfl).elim)
  intro z fz hz
  have mem : e ∈ insert z (C j) := by rw [hz,eq]; simp
  exact (fe (((mem_insert.mp mem).resolve_right ne).symm ▸ fz)).elim

lemma divide (h : Legal ok C W) (hi : C i = ∅) (hj : C j ≠ ∅)
    (fd : free C d) (ot : ok (insert d (C j)))
    (eq : W j = insert e (C j)) (fe : free C e) (de : d ≠ e) :
    ∃ D U, Move ok C W i (insert d (C j)) D U := by
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp ((h.rows j).resolve_left hj).1
  have am : a ∈ C j := by simp [pair]
  have bm : b ∈ C j := by simp [pair]
  have da : d ≠ a := fun u => fd j (u.symm ▸ am)
  have db : d ≠ b := fun u => fd j (u.symm ▸ bm)
  have ea : e ≠ a := fun u => fe j (u.symm ▸ am)
  have eb : e ≠ b := fun u => fe j (u.symm ▸ bm)
  have p : row ok {d,a} (insert d (C j)) := by
    refine .inr ⟨card_eq_two.mpr ⟨d,a,da,rfl⟩,b,by simp [db.symm,ab.symm],?_,ot⟩
    rw [pair]; ext; simp; tauto
  have ow := ((h.rows j).resolve_left hj).2
  obtain ⟨_,_,_,ow⟩ := ow
  have q : row ok {e,b} (W j) := by
    refine .inr ⟨card_eq_two.mpr ⟨e,b,eb,rfl⟩,a,by simp [ea.symm,ab],?_,ow⟩
    rw [eq,pair]; ext; simp; tauto
  have newp : ∃ x ∈ ({d,a} : Finset B), free C x := ⟨d,by simp,fd⟩
  refine twoRows h hi hj (by simp) p q ?_ ?_ ?_ (.inl newp)
    (fun _ => .inl ⟨e,by simp,fe⟩) (fun _ =>
      ⟨d,a,e,b,rfl,rfl,fd,fe,ab,_,ot,mem_insert_of_mem am,mem_insert_of_mem bm⟩)
  · simp
    exact ⟨⟨de.symm,ea⟩,db.symm,ab.symm⟩
  · intro l lj
    have al : a ∉ C l := disjoint_left.mp (h.apart j l lj.symm) am
    have bl : b ∉ C l := disjoint_left.mp (h.apart j l lj.symm) bm
    simp [disjoint_insert_left,fd l,fe l,al,bl]
  · rw [pair]
    exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))

lemma step (h : Legal ok C W) (hi : C i = ∅) (ht : live ok C W T) :
    ∃ D U, Move ok C W i T D U := by
  rcases ht with ⟨ot,ss,ft | ⟨j,d,hj,fd,rfl,ne⟩⟩
  · exact appendPair h hi ot ss ft
  obtain ⟨_,e,em,eq,_⟩ := (h.rows j).resolve_left hj
  by_cases fe : free C e
  · exact divide h hi hj fd ot eq fe (fun u => ne (by rw [eq,u]))
  exact displace h hi hj fd ot eq fe em

variable [Fintype A] [Fintype B]

noncomputable def candidates (ok : Finset B → Prop) (C W : Rows A B) := by
  classical
  exact univ.filter (live ok C W)

omit [DecidableEq A] [Fintype A] in
lemma cand {R : Finset B} : R ∈ candidates ok C W ↔ live ok C W R := by
  classical simp [candidates]

lemma descent (m : Move ok C W i T D U) (h : live ok C W T) :
    (candidates ok D U).card < (candidates ok C W).card := by
  have dead : ¬ live ok D U T := by
    rw [← m.assigned.2]
    exact deadSupport m.legal m.assigned.1
  have sub : candidates ok D U ⊆ (candidates ok C W).erase T := by
    intro t ht
    have k := cand.mp ht
    exact mem_erase.mpr ⟨fun eq => dead (eq ▸ k),cand.mpr (before m k)⟩
  exact lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem (cand.mpr h))

lemma existsLive (h : Legal ok C W) (hi : C i = ∅)
    (rich : ∀ S : Finset B, S.card ≤ 2 * (Fintype.card A - 1) →
      ∃ R : Finset B, ok R ∧ R.card = 3 ∧ Disjoint R S) :
    (candidates ok C W).Nonempty := by
  let J := univ.erase i
  let S := J.biUnion C
  have le : S.card ≤ 2 * J.card := by
    rw [show S = J.biUnion C from rfl,card_biUnion (fun j _ k _ ne => h.apart j k ne)]
    calc
      _ ≤ ∑ _j ∈ J, 2 := by
        refine sum_le_sum (fun j _ => ?_)
        rcases h.rows j with emp | ⟨sz,_⟩
        · simp [emp]
        · exact sz.le
      _ = _ := by simp [Nat.mul_comm]
  have jj : J.card < Fintype.card A := by
    simpa only [card_univ] using card_erase_lt_of_mem (mem_univ i)
  obtain ⟨R,okR,sz,dis⟩ := rich S (by omega)
  have f (z) (hz : z ∈ R) : free C z := by
    intro j hj
    by_cases ji : j = i
    · simp [ji,hi] at hj
    exact disjoint_left.mp dis hz (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,hj⟩)
  obtain ⟨a,b,c,ab,_,_,eq⟩ := card_eq_three.mp sz
  have ha : a ∈ R := by simp [eq]
  have hb : b ∈ R := by simp [eq]
  exact ⟨R,cand.mpr ⟨okR,sz,.inl ⟨a,ha,b,hb,ab,f a ha,f b hb⟩⟩⟩

def safeAt (v : A → Finset B → ℝ) (U : Rows A B) (R : Finset B) :=
  ∀ k, v k R ≤ v k (U k)

structure Finish (ok : Finset B → Prop) (v : A → Finset B → ℝ) (D U : Rows A B)
    (F : B → Prop) : Prop where
  spare : ∀ z, free D z → F z
  boundary : ∀ j d, F d → d ∉ D j → ok (insert d (D j)) →
    ((∃ x ∈ D j, F x) ∨ insert d (D j) ≠ U j) → safeAt v U (insert d (D j))
  last : ∃ i j x a y b, D i = {x,a} ∧ D j = {y,b} ∧
    F x ∧ F y ∧ a ≠ b ∧ ∃ R, ok R ∧ a ∈ R ∧ b ∈ R

lemma full [Nonempty A] (v : A → Finset B → ℝ)
    (rich : ∀ S : Finset B, S.card ≤ 2 * (Fintype.card A - 1) →
      ∃ R : Finset B, ok R ∧ R.card = 3 ∧ Disjoint R S) :
    ∃ D U, stable ok v D U ∧ (∀ j, D j ≠ ∅) ∧
      ∃ F, Finish ok v D U F := by
  classical
  let F := (univ : Finset (Rows A B × Rows A B)).filter
    fun s => stable ok v s.1 s.2 ∧ ∃ i, s.1 i = ∅
  have start : F.Nonempty := by
    let E : Rows A B := fun _ => ∅
    have g : Legal ok E E := ⟨fun _ => .inl rfl,fun _ _ _ => by simp [E]⟩
    exact ⟨(E,E),mem_filter.mpr ⟨mem_univ _,
      ⟨g,fun _ no => (no rfl).elim⟩,Classical.arbitrary A,rfl⟩⟩
  obtain ⟨⟨C,W⟩,s,minimal⟩ := exists_min_image F
    (fun r => (candidates ok r.1 r.2).card) start
  obtain ⟨h,i,hi⟩ := (mem_filter.mp s).2
  change stable ok v C W at h
  change C i = ∅ at hi
  obtain ⟨T,ht,mx⟩ := exists_max_image _ (v i) (existsLive h.1 hi rich)
  obtain ⟨D,U,m⟩ := step h.1 hi (cand.mp ht)
  have best (R) (hr : live ok C W R) := mx R (cand.mpr hr)
  have st := advance h m best
  have done (k) : D k ≠ ∅ := by
    intro zero
    have inF : (D,U) ∈ F := mem_filter.mpr ⟨mem_univ _,st,k,zero⟩
    exact (descent m (cand.mp ht)).not_ge (minimal (D,U) inF)
  refine ⟨D,U,st,done,free C,m.mono,?_,⟨i,m.finalStep done⟩⟩
  intro j d fd off ot hyp k
  have lt : live ok C W (insert d (D j)) := by
    refine ⟨ot,?_,?_⟩
    · rw [card_insert_of_notMem off,((st.1.rows j).resolve_left (done j)).1]
    by_cases new : ∃ a ∈ D j, free C a
    · obtain ⟨a,ha,fa⟩ := new
      exact .inl ⟨a,mem_insert_of_mem ha,d,mem_insert_self ..,
        fun eq => off (eq ▸ ha),fa,fd⟩
    obtain ⟨l,eq,pre⟩ := (m.trace j (done j)).resolve_left new
    exact .inr ⟨l,d,by rw [← eq]; exact done j,fd,by rw [eq],
      fun h0 => hyp.resolve_left new (pre d fd h0)⟩
  by_cases ki : k = i
  · subst k; rw [m.assigned.2]; exact best _ lt
  obtain ⟨old,eq⟩ := m.kept k ki (done k)
  rw [eq]; exact h.2 _ old _ lt
end Prop3290

open Prop3290

theorem balanced_triangle_proposals {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    [DecidableEq A] [DecidableEq B] (ok : Finset B → Prop) (v : A → Finset B → ℝ)
    (rich : ∀ S : Finset B, S.card ≤ 2 * (Fintype.card A - 1) →
      ∃ R : Finset B, ok R ∧ R.card = 3 ∧ Disjoint R S) :
    ∃ C W : A → Finset B,
      (∀ j, (C j).card = 2 ∧ C j ⊆ W j ∧ (W j).card = 3 ∧ ok (W j)) ∧
      (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧
      (∃ j, ∀ d, (∀ l, d ∉ C l) → ok (insert d (C j)) →
        ∀ k, v k (insert d (C j)) ≤ v k (W k)) ∧
      ∀ j d, (∀ l, d ∉ C l) → ok (insert d (C j)) →
        insert d (C j) ≠ W j → ∀ k, v k (insert d (C j)) ≤ v k (W k) := by
  obtain ⟨C,W,st,all,F,fin⟩ := full v rich
  obtain ⟨i,j,x,a,_,_,eq,_,fx,_⟩ := fin.last
  refine ⟨C,W,?_,st.1.apart,⟨i,?_⟩,?_⟩
  · intro j
    obtain ⟨sz,e,ne,eq,o⟩ := (st.1.rows j).resolve_left (all j)
    exact ⟨sz,by rw [eq]; exact subset_insert ..,by rw [eq,card_insert_of_notMem ne,sz],o⟩
  · intro d fd ot
    exact fin.boundary i d (fin.spare d fd) (fd i) ot (.inl ⟨x,by simp [eq],fx⟩)
  · intro j d fd ot ne k
    apply st.2 k (all k)
    exact ⟨ot,by rw [card_insert_of_notMem (fd j),((st.1.rows j).resolve_left (all j)).1],
      .inr ⟨j,d,all j,fd,rfl,ne⟩⟩
