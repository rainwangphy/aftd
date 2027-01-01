import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSingleExtensionTripleBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_fan_marker_synchronization

Topic: combinatorics   Node: a37cb86ad7b9

Provenance: original. Related work: OP-3554. Extends the fan method and dual nesting in AFTD 2026-12-13-op-2807-3. Uses the six-label obstruction in arXiv:2612.01710 §2. The local prefix tests in AFTD experiments 93782, 93784, 94090 and 94093 motivated the hypotheses.

Let S be a 2-weakly compatible system on Fin n. Call U a side if U or its complement belongs to S. Let A contain at least four labels, P three other labels, and J be a nonempty subset of the remaining labels. Suppose A plus p is a side for each p in P. For every x in J assume there is a label d in A such that for each p in P some side contains x, meets P just in p, and meets A just in d. Also assume that at least two tags p in P (depending on x) have the following property at both ranks 2 and |A|−1. At each rank there is a side U missing x, meeting P just in p and meeting A in that many labels, with U plus x also a side. Then a single d in A works simultaneously. For every p in P one side contains all of J, meets P just in p and meets A just in d.
-/

set_option maxHeartbeats 1600000

namespace SyncFan
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P J B C U V : Finset (Fin n)} {x y p q r d e : Fin n}

def Fib (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (p : Fin n)
    (B U : Finset (Fin n)) := Side S U ∧ U ∩ P = {p} ∧ U ∩ A = B

def Hit (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x p : Fin n)
    (B : Finset (Fin n)) := ∃ U, Fib S A P p B U ∧ x ∈ U

def Step (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x p : Fin n)
    (B : Finset (Fin n)) := ∃ U, Fib S A P p B U ∧ x ∉ U ∧ Side S (insert x U)

def Full (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x p : Fin n) :=
  ∀ k ∈ ({2,A.card-1} : Finset ℕ), ∃ B, B.card = k ∧ Step S A P x p B

def First (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x d : Fin n) :=
  d ∈ A ∧ ∀ p ∈ P, Hit S A P x p {d}

open scoped Classical in
def Rich (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x : Fin n) :=
  (∃ d, First S A P x d) ∧ 2 ≤ (P.filter (Full S A P x)).card

end SyncFan

namespace SyncFan
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P J B C U V : Finset (Fin n)} {x y p q r d e : Fin n}

lemma Fib.tag (f : Fib S A P p B U) (hq : q ∈ P) : q ∈ U ↔ q = p := by
  have k : q ∈ U ∩ P ↔ q ∈ ({p} : Finset (Fin n)) := by rw [f.2.1]
  simpa [hq] using k

lemma Fib.part (f : Fib S A P p B U) (hd : d ∈ A) : d ∈ U ↔ d ∈ B := by
  rw [← f.2.2,mem_inter,and_iff_left hd]

lemma Fib.sub (f : Fib S A P p B U) : B ⊆ A := f.2.2 ▸ inter_subset_right

lemma Fib.label (f : Fib S A P p B U) : p ∈ U ∩ P := by rw [f.2.1]; simp

lemma Fib.add (f : Fib S A P p B U) (hx : x ∈ (A ∪ P)ᶜ)
    (s : Side S (insert x U)) : Fib S A P p B (insert x U) := by
  simp only [mem_compl,mem_union] at hx
  refine ⟨s,?_,?_⟩
  · rw [← f.2.1]
    ext i; simp only [mem_inter,mem_insert]; grind
  · rw [← f.2.2]
    ext i; simp only [mem_inter,mem_insert]; grind

lemma Fib.miss (f : Fib S A P p B U) (fan : Fan S A P) : 1 < (P \ U).card := by
  have := card_sdiff_add_card_inter P U
  rw [inter_comm,f.2.1,card_singleton,fan.1] at this
  omega

lemma Fib.nestA (f : Fib S A P p B U) (g : Fib S A P p C V)
    (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (hx : x ∈ (A ∪ P)ᶜ) (u : x ∈ U) (v : x ∈ V) : B ⊆ C ∨ C ⊆ B := by
  obtain ⟨hu,hp⟩ := mem_inter.mp f.label
  have hv := (mem_inter.mp g.label).1
  have na : x ∉ A := fun k => mem_compl.mp hx (mem_union_left _ k)
  have pa := disjoint_left.mp fan.2.1.symm hp
  have xp := ne_of_mem_of_not_mem hp (fun k => mem_compl.mp hx (mem_union_right _ k))
  rw [← f.2.2,← g.2.2]
  exact OP2807.One.dual fan ok f.1 g.1 (f.2.1.trans g.2.1.symm) (f.miss fan)
    (mem_inter.mpr ⟨hu,mem_compl.mpr pa⟩) hv (mem_inter.mpr ⟨u,mem_compl.mpr na⟩) v xp

lemma Fib.nestR (f : Fib S A P p B U) (g : Fib S A P p C V)
    (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (big : 2 ≤ (B ∩ C).card) : U ∩ Aᶜ ⊆ V ∩ Aᶜ ∨ V ∩ Aᶜ ⊆ U ∩ Aᶜ := by
  rw [← f.2.2,← g.2.2] at big
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  exact fan.chain ok f.1 g.1 (f.2.1.trans g.2.1.symm) (f.miss fan)
    (mem_inter.mp ha).1 (mem_inter.mp (mem_inter.mp ha).2).1
    (mem_inter.mp hb).1 (mem_inter.mp (mem_inter.mp hb).2).1 ab

lemma Step.hit (s : Step S A P x p B) (hx : x ∈ (A ∪ P)ᶜ) : Hit S A P x p B := by
  obtain ⟨U,f,_,g⟩ := s
  exact ⟨_,f.add hx g,mem_insert_self _ _⟩

lemma Hit.contains (s : Hit S A P x p B) (fan : Fan S A P)
    (ok : split_sides_two_weakly_compatible S) (hx : x ∈ (A ∪ P)ᶜ)
    (f : First S A P x d) (ne : B.Nonempty) : d ∈ B := by
  obtain ⟨U,u,m⟩ := s
  obtain ⟨V,v,l⟩ := f.2 _ (mem_inter.mp u.label).2
  rcases v.nestA u fan ok hx l m with k|k
  · exact k (mem_singleton_self _)
  obtain ⟨a,ha⟩ := ne
  exact mem_singleton.mp (k ha) ▸ ha

end SyncFan

namespace SyncFan
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P J B C U V : Finset (Fin n)} {x y p q r d e : Fin n}

/-- The two outside parts agree at the penultimate rank because their
intersection contains two points. A step at that rank separates x and y.
Nesting against the separating row forces agreement at rank two. -/
lemma common_two (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (xy : x ≠ y)
    (fx : Full S A P x p) (fy : Full S A P y p) :
    ∃ B, B.card = 2 ∧ Step S A P x p B ∧ Step S A P y p B := by
  have nest {i : Fin n} {D E : Finset (Fin n)} (hi : i ∈ (A ∪ P)ᶜ)
      (u : Hit S A P i p D) (v : Hit S A P i p E) (le : D.card ≤ E.card) :
      D ⊆ E := by
    obtain ⟨L,f,l⟩ := u
    obtain ⟨M,g,m⟩ := v
    rcases f.nestA g fan ok hi l m with a|a
    · exact a
    exact (eq_of_subset_of_card_le a le).symm.subset
  have same {i : Fin n} {D E : Finset (Fin n)} (hi : i ∈ (A ∪ P)ᶜ)
      (u : Hit S A P i p D) (v : Hit S A P i p E) (eq : D.card = E.card) : D = E :=
    eq_of_subset_of_card_le (nest hi u v eq.le) eq.ge
  have off {i : Fin n} (hi : i ∈ (A ∪ P)ᶜ) : i ∈ Aᶜ :=
    mem_compl.mpr fun h => mem_compl.mp hi (mem_union_left _ h)
  have force {i j : Fin n} {D E L : Finset (Fin n)}
      (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
      (f : Fib S A P p D L) (il : i ∈ L) (jl : j ∉ L)
      (u : Hit S A P j p E) (sub : E ⊆ D) (sz : E.card = 2) : Hit S A P i p E := by
    obtain ⟨M,g,jm⟩ := u
    have big : 2 ≤ (D ∩ E).card := by rw [inter_eq_right.mpr sub,sz]
    rcases f.nestR g fan ok big with a|a
    · exact ⟨M,g,(mem_inter.mp (a (mem_inter.mpr ⟨il,off hi⟩))).1⟩
    exact (jl (mem_inter.mp (a (mem_inter.mpr ⟨jm,off hj⟩))).1).elim
  obtain ⟨D,ds,dx⟩ := fx (A.card-1) (by simp)
  obtain ⟨E,es,ey⟩ := fy (A.card-1) (by simp)
  have top : D = E := by
    obtain ⟨L,f,l⟩ := dx.hit hx
    obtain ⟨M,g,m⟩ := ey.hit hy
    have big : 2 ≤ (D ∩ E).card := by
      have u := card_le_card (union_subset f.sub g.sub)
      have v := card_union_add_card_inter D E
      omega
    rcases f.nestR g fan ok big with a|a
    · exact same hx ⟨L,f,l⟩ ⟨M,g,(mem_inter.mp (a (mem_inter.mpr ⟨l,off hx⟩))).1⟩
        (ds.trans es.symm)
    exact same hy ⟨L,f,(mem_inter.mp (a (mem_inter.mpr ⟨m,off hy⟩))).1⟩ ⟨M,g,m⟩
      (ds.trans es.symm)
  subst E
  obtain ⟨B,bs,bx⟩ := fx 2 (by simp)
  obtain ⟨C,cs,cy⟩ := fy 2 (by simp)
  have bd := nest hx (bx.hit hx) (dx.hit hx) (by omega)
  have cd := nest hy (cy.hit hy) (ey.hit hy) (by omega)
  have eq : B = C := by
    obtain ⟨L,f,xl,h⟩ := dx
    by_cases yl : y ∈ L
    · exact same hy (force hy hx f yl xl (bx.hit hx) bd bs) (cy.hit hy) (bs.trans cs.symm)
    have yn : y ∉ insert x L := by simp [xy.symm,yl]
    exact same hx (bx.hit hx)
      (force hx hy (f.add hx h) (mem_insert_self _ _) yn (cy.hit hy) cd cs)
      (bs.trans cs.symm)
  subst C
  exact ⟨B,bs,bx,cy⟩

end SyncFan

namespace SyncFan
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P J B C U V : Finset (Fin n)} {x y p q r d e : Fin n}

lemma pair_of_two (sz : B.card = 2) (hd : d ∈ B) (he : e ∈ B) (de : d ≠ e) :
    B = {d,e} :=
  (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hd,singleton_subset_iff.mpr he⟩)
    (by simp [sz,de])).symm

/-- At the common tag orient the two directions so that a lift through
the common pair contains the first direction and misses the second. -/
structure FirstGap (S : Finset (Finset (Fin n))) (A P : Finset (Fin n))
    (x y p d e : Fin n) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : 4 ≤ A.card
  hx : x ∈ (A ∪ P)ᶜ
  hy : y ∈ (A ∪ P)ᶜ
  xy : x ≠ y
  dx : First S A P x d
  ey : First S A P y e
  hp : p ∈ P
  de : d ≠ e
  mid : ∃ W, Fib S A P p {d,e} W ∧ x ∈ W ∧ y ∉ W

namespace FirstGap

variable (z : FirstGap S A P x y p d e)

include z

lemma fresh : ∃ s ∈ A, s ≠ d ∧ s ≠ e := by
  have lt : ({d,e} : Finset (Fin n)) ⊂ A := by
    refine ⟨insert_subset_iff.mpr ⟨z.dx.1,singleton_subset_iff.mpr z.ey.1⟩,?_⟩
    intro sub
    have h := card_le_card sub
    have ha := z.ha
    simp [z.de] at h
    omega
  obtain ⟨s,hs,hs'⟩ := exists_of_ssubset lt
  exact ⟨s,hs,by simpa using hs'⟩

lemma noX (v : Fib S A P q {e} V) : x ∉ V := by
  intro h
  have t : Hit S A P x q {e} := ⟨V,v,h⟩
  exact z.de (mem_singleton.mp (t.contains z.fan z.ok z.hx z.dx (singleton_nonempty _)))

lemma noY (u : Fib S A P q {d} U) : y ∉ U := by
  intro h
  have t : Hit S A P y q {d} := ⟨U,u,h⟩
  exact z.de.symm (mem_singleton.mp (t.contains z.fan z.ok z.hy z.ey (singleton_nonempty _)))

lemma xA : x ∉ A := fun h => mem_compl.mp z.hx (mem_union_left _ h)
lemma yA : y ∉ A := fun h => mem_compl.mp z.hy (mem_union_left _ h)
lemma xP : x ∉ P := fun h => mem_compl.mp z.hx (mem_union_right _ h)
lemma yP : y ∉ P := fun h => mem_compl.mp z.hy (mem_union_right _ h)

/- At any other tag, the two residual labels cannot occur together
at rank two. A spare outside label provides the second anchor. -/
set_option linter.unusedSimpArgs false in
lemma noBoth (hq : q ∈ P) (pq : p ≠ q) (sb : B.card = 2)
    (u : Fib S A P q B U) (xu : x ∈ U) (yu : y ∈ U) : False := by
  have ne := card_pos.mp (show 0 < B.card by omega)
  have a : Hit S A P x q B := ⟨U,u,xu⟩
  have b : Hit S A P y q B := ⟨U,u,yu⟩
  have be := pair_of_two sb (a.contains z.fan z.ok z.hx z.dx ne)
    (b.contains z.fan z.ok z.hy z.ey ne) z.de
  subst B
  obtain ⟨r,hr,rp,rq⟩ := SplitFive.other z.fan.1 z.hp hq pq
  obtain ⟨s,hs,sd,se⟩ := z.fresh
  obtain ⟨M,m,ym⟩ := z.ey.2 p z.hp
  obtain ⟨W,w,xw,yw⟩ := z.mid
  have na := disjoint_left.mp z.fan.2.1.symm
  refine four (p := r) (q := s) (a := p) (b := x) (c := y) (d := e)
    z.ok (ne_of_mem_of_not_mem hs (na hr)).symm
    u.1.flip m.1.flip w.1.flip (z.fan.2.2 r hr)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [u.tag hr,m.tag hr,w.tag hr,rp,rq,u.part hs,m.part hs,w.part hs,
    sd,se,hs,u.tag z.hp,m.tag z.hp,w.tag z.hp,pq,rp.symm,na z.hp,xu,z.noX m,xw,
    z.xA,(ne_of_mem_of_not_mem hr z.xP).symm,yu,ym,yw,z.yA,(ne_of_mem_of_not_mem hr z.yP).symm,
    u.part z.ey.1,m.part z.ey.1,w.part z.ey.1,z.ey.1]

/- The other full tag of the second direction must also use the first
marker. Its upper step already excludes the first residual label. -/
set_option linter.unusedSimpArgs false in
lemma forceR (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (sb : B.card = 2) (v : Fib S A P r B V) (xv : x ∉ V) (yv : y ∈ V) :
    B = {d,e} := by
  have h : Hit S A P y r B := ⟨V,v,yv⟩
  have he := h.contains z.fan z.ok z.hy z.ey (card_pos.mp (by omega))
  refine pair_of_two sb ?_ he z.de
  by_contra nd
  have ns : 0 < (B.erase e).card := by rw [card_erase_of_mem he,sb]; decide
  obtain ⟨g,hg⟩ := card_pos.mp ns
  obtain ⟨ge,gb⟩ := mem_erase.mp hg
  have ga := v.sub gb
  have gd := ne_of_mem_of_not_mem gb nd
  obtain ⟨W,w,xw,yw⟩ := z.mid
  obtain ⟨M,m,ym⟩ := z.ey.2 q hq
  refine four (p := p) (q := x) (a := q) (b := y) (c := e) (d := g)
    z.ok (ne_of_mem_of_not_mem z.hp z.xP)
    v.1.flip (z.fan.2.2 q hq).flip w.1 m.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [v.tag z.hp,w.tag z.hp,m.tag z.hp,pr,pq,
    disjoint_left.mp z.fan.2.1.symm z.hp,xv,xw,z.noX m,z.xA,(ne_of_mem_of_not_mem hq z.xP).symm,
    v.tag hq,w.tag hq,m.tag hq,qr,pq.symm,yv,yw,ym,z.yA,(ne_of_mem_of_not_mem hq z.yP).symm,
    v.part z.ey.1,w.part z.ey.1,m.part z.ey.1,z.ey.1,he,
    v.part ga,w.part ga,m.part ga,ga,gb,gd,ge]

/- The other full tag of the first direction now has the same pair. -/
set_option linter.unusedSimpArgs false in
lemma forceQ (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (sb : B.card = 2) (u : Fib S A P q B U) (xu : x ∈ U) (yu : y ∉ U)
    (v : Fib S A P r {d,e} V) (xv : x ∉ V) (yv : y ∈ V) : B = {d,e} := by
  have h : Hit S A P x q B := ⟨U,u,xu⟩
  have hd := h.contains z.fan z.ok z.hx z.dx (card_pos.mp (by omega))
  refine pair_of_two sb hd ?_ z.de
  by_contra ne
  have ns : 0 < (B.erase d).card := by rw [card_erase_of_mem hd,sb]; decide
  obtain ⟨f,hf⟩ := card_pos.mp ns
  obtain ⟨fd,fb⟩ := mem_erase.mp hf
  have fa := u.sub fb
  have fe := ne_of_mem_of_not_mem fb ne
  obtain ⟨L,l,xl⟩ := z.dx.2 p z.hp
  refine four (p := r) (q := y) (a := p) (b := x) (c := d) (d := f)
    z.ok (ne_of_mem_of_not_mem hr z.yP)
    u.1.flip (z.fan.2.2 p z.hp).flip v.1 l.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [u.tag hr,v.tag hr,l.tag hr,qr.symm,pr.symm,
    disjoint_left.mp z.fan.2.1.symm hr,yu,yv,z.noY l,z.yA,(ne_of_mem_of_not_mem z.hp z.yP).symm,
    u.tag z.hp,v.tag z.hp,l.tag z.hp,pq,pr,xu,xv,xl,z.xA,(ne_of_mem_of_not_mem z.hp z.xP).symm,
    u.part z.dx.1,v.part z.dx.1,l.part z.dx.1,z.dx.1,hd,
    u.part fa,v.part fa,l.part fa,fa,fb,fd,fe]

set_option linter.unusedSimpArgs false in
lemma finish (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (w : Fib S A P p {d,e} J) (yw : y ∉ J)
    (u : Fib S A P q {d,e} U) (yu : y ∉ U)
    (v : Fib S A P r {d,e} V) (yv : y ∈ V) : False := by
  obtain ⟨s,hs,sd,se⟩ := z.fresh
  refine four (p := d) (q := e) (a := p) (b := q) (c := y) (d := s)
    z.ok z.de w.1 u.1 v.1 (z.fan.2.2 r hr)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [w.part z.dx.1,u.part z.dx.1,v.part z.dx.1,z.dx.1,
    w.part z.ey.1,u.part z.ey.1,v.part z.ey.1,z.ey.1,w.tag z.hp,u.tag z.hp,v.tag z.hp,pq,pr,
    disjoint_left.mp z.fan.2.1.symm z.hp,w.tag hq,u.tag hq,v.tag hq,pq.symm,qr,
    disjoint_left.mp z.fan.2.1.symm hq,yw,yu,yv,z.yA,(ne_of_mem_of_not_mem hr z.yP).symm,
    w.part hs,u.part hs,v.part hs,hs,sd,se]

lemma impossible (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r)
    (fx : Full S A P x q) (fy : Full S A P y r) : False := by
  by_cases qr : q = r
  · subst r
    obtain ⟨D,sz,left,right⟩ := common_two z.fan z.ok z.ha z.hx z.hy z.xy fx fy
    obtain ⟨L,l,xl⟩ := left.hit z.hx
    obtain ⟨R,t,yr⟩ := right.hit z.hy
    have big : 2 ≤ (D ∩ D).card := by simp [sz]
    rcases l.nestR t z.fan z.ok big with a|a
    · have xr := (mem_inter.mp (a (mem_inter.mpr ⟨xl,mem_compl.mpr z.xA⟩))).1
      exact z.noBoth hq pq sz t xr yr
    · have yl := (mem_inter.mp (a (mem_inter.mpr ⟨yr,mem_compl.mpr z.yA⟩))).1
      exact z.noBoth hq pq sz l xl yl
  obtain ⟨B,sb,U,u,_,su⟩ := fx 2 (by simp)
  obtain ⟨C,sc,V,v,_,sv⟩ := fy 2 (by simp)
  have u' := u.add z.hx su
  have v' := v.add z.hy sv
  have xu := mem_insert_self x U
  have yv := mem_insert_self y V
  have yu : y ∉ insert x U := fun h => z.noBoth hq pq sb u' xu h
  have xv : x ∉ insert y V := fun h => z.noBoth hr pr sc v' h yv
  have ec := z.forceR hq hr pq pr qr sc v' xv yv
  subst C
  have eb := z.forceQ hq hr pq pr qr sb u' xu yu v' xv yv
  subst B
  obtain ⟨W,w,_,yw⟩ := z.mid
  exact z.finish hq hr pq pr qr w yw u (fun h => yu (mem_insert_of_mem h)) v' yv

end FirstGap

lemma markers_eq (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (xy : x ≠ y)
    (dx : First S A P x d) (ey : First S A P y e)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r)
    (sb : B.card = 2) (sx : Step S A P x p B) (sy : Step S A P y p B)
    (fx : Full S A P x q) (fy : Full S A P y r) : d = e := by
  by_contra de
  have ne := card_pos.mp (show 0 < B.card by omega)
  have eq := pair_of_two sb ((sx.hit hx).contains fan ok hx dx ne)
    ((sy.hit hy).contains fan ok hy ey ne) de
  subst B
  obtain ⟨U,u,xu,su⟩ := sx
  by_cases yu : y ∈ U
  · have gap : FirstGap S A P y x p e d :=
      ⟨fan,ok,ha,hy,hx,xy.symm,ey,dx,hp,Ne.symm de,U,by rw [pair_comm e d]; exact u,yu,xu⟩
    exact gap.impossible hr hq pr pq fy fx
  · have gap : FirstGap S A P x y p d e :=
      ⟨fan,ok,ha,hx,hy,xy,dx,ey,hp,de,insert x U,u.add hx su,mem_insert_self _ _,
        fun h => (mem_insert.mp h).elim xy.symm yu⟩
    exact gap.impossible hq hr pq pr fx fy

end SyncFan

namespace SyncFan
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P J B C U V : Finset (Fin n)} {x y p q r d e : Fin n}

lemma active_pair (fan : Fan S A P) (fx : Rich S A P x) (fy : Rich S A P y) :
    ∃ p ∈ P, Full S A P x p ∧ Full S A P y p := by
  classical
  let L := P.filter (Full S A P x)
  let R := P.filter (Full S A P y)
  have h : (L ∩ R).Nonempty := by
    have z : (L ∪ R).card ≤ P.card := card_le_card
      (union_subset (filter_subset _ _) (filter_subset _ _))
    have u : 2 ≤ L.card := fx.2
    have v : 2 ≤ R.card := fy.2
    have := card_union_add_card_inter L R
    have := fan.1
    exact card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hp
  exact ⟨p,(mem_filter.mp a).1,(mem_filter.mp a).2,(mem_filter.mp b).2⟩

lemma Rich.another (fx : Rich S A P x) (p : Fin n) :
    ∃ q ∈ P, p ≠ q ∧ Full S A P x q := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp fx.2
  by_cases g : p = a
  · exact ⟨b,(mem_filter.mp hb).1,g.symm ▸ ab,(mem_filter.mp hb).2⟩
  exact ⟨a,(mem_filter.mp ha).1,g,(mem_filter.mp ha).2⟩

lemma agree (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (xy : x ≠ y)
    (fx : Rich S A P x) (fy : Rich S A P y)
    (dx : First S A P x d) (ey : First S A P y e) : d = e := by
  obtain ⟨p,hp,xp,yp⟩ := active_pair fan fx fy
  obtain ⟨q,hq,pq,xq⟩ := fx.another p
  obtain ⟨r,hr,pr,yr⟩ := fy.another p
  obtain ⟨B,sb,sx,sy⟩ := common_two fan ok ha hx hy xy xp yp
  exact markers_eq fan ok ha hx hy xy dx ey hp hq hr pq pr sb sx sy xq yr

def Joint (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (x y d p : Fin n) :=
  ∃ B U, Fib S A P p B U ∧ x ∈ U ∧ y ∈ U ∧ d ∈ B ∧ B.card < A.card

lemma have_joint (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (xy : x ≠ y)
    (fx : Rich S A P x) (fy : Rich S A P y) (dx : First S A P x d) :
    ∃ p ∈ P, Joint S A P x y d p := by
  obtain ⟨p,hp,xp,yp⟩ := active_pair fan fx fy
  obtain ⟨B,sb,sx,sy⟩ := common_two fan ok ha hx hy xy xp yp
  have xm : x ∈ Aᶜ := mem_compl.mpr fun m => mem_compl.mp hx (mem_union_left _ m)
  have ym : y ∈ Aᶜ := mem_compl.mpr fun m => mem_compl.mp hy (mem_union_left _ m)
  have hd := (sx.hit hx).contains fan ok hx dx (card_pos.mp (by omega))
  obtain ⟨U,f,u⟩ := sx.hit hx
  obtain ⟨V,g,v⟩ := sy.hit hy
  refine ⟨p,hp,B,?_⟩
  rcases f.nestR g fan ok (by rw [inter_self,sb]) with k|k
  · exact ⟨V,g,(mem_inter.mp (k (mem_inter.mpr ⟨u,xm⟩))).1,v,hd,by omega⟩
  exact ⟨U,f,u,(mem_inter.mp (k (mem_inter.mpr ⟨v,ym⟩))).1,hd,by omega⟩

lemma joint_no_cross (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (j : Joint S A P x y d p)
    (f : Fib S A P q {d} U) (g : Fib S A P q {d} V)
    (xu : x ∈ U) (yv : y ∈ V) (xv : x ∉ V) (yu : y ∉ U) : False := by
  obtain ⟨B,W,w,xw,yw,db,lt⟩ := j
  have hd := w.sub db
  obtain ⟨s,hs,sb⟩ := not_subset.mp (show ¬ A ⊆ B from fun h => lt.not_ge (card_le_card h))
  have sd := ne_of_mem_of_not_mem db sb
  have size := fan.1
  have nr : ¬ P ⊆ ({p,q} : Finset (Fin n)) := by
    intro k
    have := card_le_card k
    rw [size] at this
    have : ({p,q} : Finset (Fin n)).card ≤ 2 := card_le_two
    omega
  obtain ⟨r,hr,rn⟩ := not_subset.mp nr
  have rs := ne_of_mem_of_not_mem hr (disjoint_left.mp fan.2.1 hs)
  have noA := disjoint_left.mp fan.2.1.symm hr
  have noQ := disjoint_left.mp fan.2.1.symm hq
  simp only [mem_insert, mem_singleton] at rn
  simp only [mem_compl,mem_union] at hx hy
  refine four (a := q) (b := x) (c := y) (d := d) ok rs w.1.flip g.1.flip f.1.flip
    (fan.2.2 r hr) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [mem_compl,mem_insert,mem_singleton,w.tag hr,w.tag hq,w.part hd,w.part hs,
      f.tag hr,f.tag hq,f.part hd,f.part hs,g.tag hr,g.tag hq,g.part hd,g.part hs] <;> grind


lemma chain_at (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ) (xy : x ≠ y)
    (fx : Rich S A P x) (fy : Rich S A P y) (dx : First S A P x d) (dy : First S A P y d)
    (hq : q ∈ P) (f : Fib S A P q {d} U) (g : Fib S A P q {d} V)
    (xu : x ∈ U) (yv : y ∈ V) (xv : x ∉ V) (yu : y ∉ U) : False := by
  obtain ⟨p,hp,t⟩ := have_joint fan ok ha hx hy xy fx fy dx
  by_cases pq : p = q
  · subst q
    obtain ⟨a,ap,b,bp,ab⟩ := one_lt_card.mp (show 1 < P.card from by rw [fan.1]; decide)
    have av : ∃ s ∈ P, s ≠ p := by
      by_cases k : a = p
      · exact ⟨b,bp,by grind⟩
      exact ⟨a,ap,k⟩
    obtain ⟨s,ms,sp⟩ := av
    obtain ⟨L,l,xl⟩ := dx.2 s ms
    obtain ⟨R,r,yr⟩ := dy.2 s ms
    have jt : Joint S A P x y d s := by
      refine ⟨{d},?_⟩
      have sz : ({d} : Finset (Fin n)).card < A.card := by rw [card_singleton]; omega
      by_cases yl : y ∈ L
      · exact ⟨L,l,xl,yl,mem_singleton_self _,sz⟩
      by_cases xr : x ∈ R
      · exact ⟨R,r,xr,yr,mem_singleton_self _,sz⟩
      exact (joint_no_cross fan ok hx hy hp ms sp.symm t l r xl yr xr yl).elim
    exact joint_no_cross fan ok hx hy ms hp sp jt f g xu yv xv yu
  exact joint_no_cross fan ok hx hy hp hq pq t f g xu yv xv yu

lemma synchronize (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (sub : J ⊆ (A ∪ P)ᶜ) (ne : J.Nonempty)
    (rich : ∀ x ∈ J, Rich S A P x) :
    ∃ d ∈ A, ∀ p ∈ P, ∃ U, Fib S A P p {d} U ∧ J ⊆ U := by
  classical
  obtain ⟨x,hx⟩ := ne
  obtain ⟨d,dx⟩ := (rich x hx).1
  have aff (y) (hy : y ∈ J) : First S A P y d := by
    by_cases xy : x = y
    · exact xy ▸ dx
    obtain ⟨e,ey⟩ := (rich y hy).1
    have := agree fan ok ha (sub hx) (sub hy) xy (rich x hx) (rich y hy) dx ey
    exact this.symm ▸ ey
  refine ⟨d,dx.1,?_⟩
  intro p hp
  let R := univ.filter (Fib S A P p {d})
  have m (U) (f : Fib S A P p {d} U) : U ∈ R := mem_filter.mpr ⟨mem_univ _,f⟩
  obtain ⟨W,w,_⟩ := dx.2 p hp
  obtain ⟨U,u,top⟩ := exists_max_image R (fun U => (J ∩ U).card) ⟨_,m _ w⟩
  have f : Fib S A P p {d} U := (mem_filter.mp u).2
  refine ⟨U,f,?_⟩
  intro i hi
  by_contra iU
  obtain ⟨V,g,iV⟩ := (aff i hi).2 p hp
  have le : J ∩ U ⊆ J ∩ V := by
    intro j hj
    obtain ⟨hj,jU⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨hj,?_⟩
    by_contra jV
    exact chain_at fan ok ha (sub hj) (sub hi) (ne_of_mem_of_not_mem jU iU)
      (rich j hj) (rich i hi) (aff j hj) (aff i hi) hp f g jU iV jV iU
  have e := eq_of_subset_of_card_le le (top V (m _ g))
  exact iU (mem_inter.mp (e.symm ▸ (mem_inter.mpr ⟨hi,iV⟩ : i ∈ J ∩ V) : i ∈ J ∩ U)).2

end SyncFan

theorem two_weakly_compatible_fan_marker_synchronization {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P J : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (sub : J ⊆ (A ∪ P)ᶜ) (ne : J.Nonempty)
    (rich : ∀ x ∈ J, SyncFan.Rich S A P x) :
    ∃ d ∈ A, ∀ p ∈ P, ∃ U, OP2807.Bridge.Side S U ∧ U ∩ P = {p} ∧
      U ∩ A = {d} ∧ J ⊆ U := by
  obtain ⟨d,hd,hit⟩ := SyncFan.synchronize fan ok ha sub ne rich
  refine ⟨d,hd,?_⟩
  intro p hp
  obtain ⟨U,f,h⟩ := hit p hp
  exact ⟨U,f.1,f.2.1,f.2.2,h⟩
