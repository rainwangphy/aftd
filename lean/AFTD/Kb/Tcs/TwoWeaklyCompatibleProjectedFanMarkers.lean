import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_projected_fan_markers

Topic: combinatorics   Node: 8ed8842bbca6

Provenance: helper lemma. OP-3554, projected triangle method of AFTD OP-2807. Experiments 100920, 100937, 100954, 100961, 100971, 100972 and 101012. See arXiv:2612.01710, section 2 for the forbidden configuration.

Let S be a 2-weakly compatible split system. A and P are disjoint, P has three tags and A at least four elements, and every A plus one tag is a side. For a residual label i outside A and P, call a in A a first marker if for every tag t there is a side containing i with tag part {t} and A-part {a}. A tag is complete at i if for every k from 1 through the size of A there is a single k-subset of A used as the A-part of two sides with that tag alone, one containing i and one missing i. Among residual labels with at least two complete tags, there are at most two distinct first markers. The two sides of a given rank may differ at any of the remaining residual labels.
-/

set_option maxHeartbeats 2200000
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A C P B D : Finset (Fin n)} {i j k p q r a b c d t : Fin n}

def Lift (S : Finset (Finset (Fin n))) (C P : Finset (Fin n)) (i p : Fin n)
    (B : Finset (Fin n)) :=
  Hit S C P i p B ∧ ∃ U, Fib S C P p B U ∧ i ∉ U

def Runs (S : Finset (Finset (Fin n))) (C P : Finset (Fin n)) (i p : Fin n) :=
  ∀ k ∈ ({2,3} : Finset ℕ), ∃ B : Finset (Fin n), B.card = k ∧ Lift S C P i p B

lemma cut {U : Finset (Fin n)} (sub : C ⊆ A) (f : Fib S C P p B U) :
    Fib S A P p (U ∩ A) U ∧ (U ∩ A) ∩ C = B := by
  exact ⟨⟨f.1,f.2.1,rfl⟩,by rw [inter_assoc,inter_eq_right.mpr sub,f.2.2]⟩

lemma hit_mono (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (hi : i ∈ (A ∪ P)ᶜ)
    (u : Hit S C P i p B) (v : Hit S C P i p D) (e : B.card ≤ D.card) : B ⊆ D := by
  obtain ⟨U,f,m⟩ := u
  obtain ⟨V,g,l⟩ := v
  obtain ⟨f',rfl⟩ := cut sub f
  obtain ⟨g',rfl⟩ := cut sub g
  rcases f'.nestA g' fan ok hi m l with s|s
  · exact inter_subset_inter s (Subset.refl _)
  exact (eq_of_subset_of_card_le (inter_subset_inter s (Subset.refl C)) e).symm.subset

lemma hit_unique (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (hi : i ∈ (A ∪ P)ᶜ) (u : Hit S C P i p B)
    (v : Hit S C P i p D) (e : B.card = D.card) : B = D :=
  eq_of_subset_of_card_le (hit_mono fan ok sub hi u v e.le) e.ge

lemma shared (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (u : Hit S C P i p B) (v : Hit S C P j p D) (e : B.card = D.card)
    (big : 2 ≤ (B ∩ D).card) :
    B = D ∧ ∃ U, Fib S C P p B U ∧ i ∈ U ∧ j ∈ U := by
  have a : i ∈ Aᶜ := mem_compl.mpr fun h => mem_compl.mp hi (mem_union_left _ h)
  have b : j ∈ Aᶜ := mem_compl.mpr fun h => mem_compl.mp hj (mem_union_left _ h)
  obtain ⟨U,f,m⟩ := u
  obtain ⟨V,g,l⟩ := v
  have h : 2 ≤ ((U ∩ A) ∩ (V ∩ A)).card := by
    refine big.trans (card_le_card (inter_subset_inter ?_ ?_))
    · rw [← f.2.2]; exact inter_subset_inter (Subset.refl U) sub
    · rw [← g.2.2]; exact inter_subset_inter (Subset.refl V) sub
  rcases (cut sub f).1.nestR (cut sub g).1 fan ok h with s|s
  · have t := (mem_inter.mp (s (mem_inter.mpr ⟨m,a⟩))).1
    have bd := hit_unique fan ok sub hi (p := p) (B := B) (D := D)
      ⟨U,f,m⟩ ⟨V,g,t⟩ e
    exact ⟨bd,V,bd.symm ▸ g,t,l⟩
  have t := (mem_inter.mp (s (mem_inter.mpr ⟨l,b⟩))).1
  exact ⟨hit_unique fan ok sub hj (p := p) (B := B) (D := D)
    ⟨U,f,t⟩ ⟨V,g,l⟩ e,U,f,m,t⟩

lemma top_pair (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (sz : C.card = 4) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (ip : Runs S C P i p) (jp : Runs S C P j p) :
    ∃ B : Finset (Fin n), B.card = 3 ∧ ∃ U, Fib S C P p B U ∧ i ∈ U ∧ j ∈ U := by
  obtain ⟨B,b,u,_⟩ := ip 3 (by simp)
  obtain ⟨D,d,v,_⟩ := jp 3 (by simp)
  have s : B ∪ D ⊆ C := union_subset u.choose_spec.1.sub v.choose_spec.1.sub
  have big : 2 ≤ (B ∩ D).card := by
    have := card_le_card s
    have := card_union_add_card_inter B D
    omega
  exact ⟨B,b,(shared fan ok sub hi hj u v (b.trans d.symm) big).2⟩

def Word (S : Finset (Finset (Fin n))) (C P : Finset (Fin n))
    (i j p : Fin n) (B : Finset (Fin n)) (x y : Bool) :=
  ∃ U, Fib S C P p B U ∧ (i ∈ U ↔ x = true) ∧ (j ∈ U ↔ y = true)

lemma Word.swap {x y : Bool} (w : Word S C P i j p B x y) : Word S C P j i p B y x := by
  obtain ⟨U,f,l,m⟩ := w
  exact ⟨U,f,m,l⟩

structure Pair (S : Finset (Finset (Fin n))) (A C P : Finset (Fin n)) (i j a b : Fin n) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  sub : C ⊆ A
  sz : C.card = 4
  hi : i ∈ (A ∪ P)ᶜ
  hj : j ∈ (A ∪ P)ᶜ
  ij : i ≠ j
  fa : First S C P i a
  fb : First S C P j b
  ab : a ≠ b

lemma Pair.rev (z : Pair S A C P i j a b) : Pair S A C P j i b a :=
  ⟨z.fan,z.ok,z.sub,z.sz,z.hj,z.hi,z.ij.symm,z.fb,z.fa,z.ab.symm⟩

lemma Pair.has (z : Pair S A C P i j a b) (ht : t ∈ P)
    (w : Hit S C P i t B) (ne : B.Nonempty) : a ∈ B :=
  hit_mono z.fan z.ok z.sub z.hi (z.fa.2 t ht) w
    (by rw [card_singleton]; exact card_pos.mpr ne) (mem_singleton_self _)

lemma Pair.first (z : Pair S A C P i j a b) (ht : t ∈ P) :
    Word S C P i j t {a} true false := by
  obtain ⟨U,f,h⟩ := z.fa.2 t ht
  have m : j ∉ U := fun l => z.ab.symm (mem_singleton.mp
    (z.rev.has ht ⟨U,f,l⟩ (singleton_nonempty _)))
  exact ⟨U,f,by simp [h],by simp [m]⟩

lemma Pair.off (z : Pair S A C P i j a b) (u : Lift S C P i p B)
    (v : Hit S C P j p D) (ne : B ≠ D) (e : B.card = D.card) :
    Word S C P i j p B true false ∧ Word S C P i j p B false false := by
  have miss (U) (f : Fib S C P p B U) : j ∉ U :=
    fun l => ne (hit_unique z.fan z.ok z.sub z.hj ⟨U,f,l⟩ v e)
  obtain ⟨⟨U,f,h⟩,V,g,m⟩ := u
  exact ⟨⟨U,f,by simp [h],by simp [miss U f]⟩,⟨V,g,by simp [m],by simp [miss V g]⟩⟩

structure Table (S : Finset (Finset (Fin n))) (A C P : Finset (Fin n))
    (i j a b c d p q r : Fin n) : Prop extends Pair S A C P i j a b where
  hc : c ∈ C
  hd : d ∈ C
  neq : [a,b,c,d].Nodup
  hp : p ∈ P
  hq : q ∈ P
  hr : r ∈ P
  np : [p,q,r].Nodup

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan

variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A B C P U : Finset (Fin n)} {i p a : Fin n}

def Complete (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i p : Fin n) :=
  ∀ k ∈ Icc 1 A.card, ∃ B : Finset (Fin n), B.card = k ∧ Lift S A P i p B

private lemma restrictFib (f : Fib S A P p B U) (sub : C ⊆ A) :
    Fib S C P p (B ∩ C) U := by
  refine ⟨f.1, f.2.1, ?_⟩
  rw [← f.2.2, inter_assoc, inter_eq_right.mpr sub]

lemma restrictFirst (f : First S A P i a) (sub : C ⊆ A) (ha : a ∈ C) :
    First S C P i a := by
  refine ⟨ha, ?_⟩
  intro t ht
  obtain ⟨V, g, hv⟩ := f.2 t ht
  have u := restrictFib g sub
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr ha)] at u
  exact ⟨V, u, hv⟩

private lemma restrictLift (f : Lift S A P i p B) (sub : C ⊆ A) :
    Lift S C P i p (B ∩ C) := by
  obtain ⟨⟨V, g, hv⟩, W, h, hw⟩ := f
  exact ⟨⟨V, restrictFib g sub, hv⟩, W, restrictFib h sub, hw⟩

/-- Adjacent ranks are nested, so their intersections with C differ
in size by at most one. Descend until the requested size is attained. -/
lemma Complete.restrict (h : Complete S A P i p) (fan : Fan S A P)
    (ok : split_sides_two_weakly_compatible S) (hi : i ∈ (A ∪ P)ᶜ)
    (sub : C ⊆ A) (sz : C.card = 4) : Runs S C P i p := by
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  have descend : ∀ (r : ℕ) (B : Finset (Fin n)), B.card = r →
      Lift S A P i p B → k ≤ (B ∩ C).card →
      ∃ D : Finset (Fin n), D.card = k ∧ Lift S C P i p D := by
    intro r
    induction r with
    | zero =>
      intro B hb _ le
      have bound : (B ∩ C).card ≤ B.card := card_le_card inter_subset_left
      omega
    | succ r ih =>
      intro B hb liftB le
      by_cases e : (B ∩ C).card = k
      · exact ⟨B ∩ C, e, restrictLift liftB sub⟩
      obtain ⟨V, f, hv⟩ := liftB.1
      have bound : (B ∩ C).card ≤ B.card := card_le_card inter_subset_left
      have top := card_le_card f.sub
      obtain ⟨D, hd, liftD⟩ := h r (mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨W, g, hw⟩ := liftD.1
      have db : D ⊆ B := by
        rcases g.nestA f fan ok hi hw hv with u | u
        · exact u
        have := card_le_card u
        omega
      apply ih D hd liftD
      have inc : (D ∪ C).card ≤ (B ∪ C).card :=
        card_le_card (union_subset_union db (Subset.refl C))
      have left := card_union_add_card_inter D C
      have right := card_union_add_card_inter B C
      omega
  have size := card_le_card sub
  obtain ⟨B, hb, liftB⟩ := h A.card (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  obtain ⟨V, f, _⟩ := liftB.1
  have eq : B = A := eq_of_subset_of_card_le f.sub hb.ge
  apply descend A.card B hb liftB
  rw [eq, inter_eq_right.mpr sub, sz]
  omega

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A C P B D : Finset (Fin n)} {i j k p q r a b c d t : Fin n}

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.cross (z : Table S A C P i j a b c d p q r)
    (wpbc : Word S C P i j p {b,c} false false)
    (wpab : Word S C P i j p {a,b} false false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U1,f1,u1,v1⟩ := wpbc
  obtain ⟨U2,f2,u2,v2⟩ := (z.toPair.rev.first z.hq).swap
  obtain ⟨U3,f3,u3,v3⟩ := wpab
  refine four (p := j) (q := q) (a := p) (b := a) (c := b) (d := c) z.ok (ne_of_mem_of_not_mem z.hq jp).symm
    (z.fan.2.2 r z.hr).flip f1.1.flip f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u1,v1,f1.tag z.hp,
    f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,v2,
    f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,u3,
    v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,f3.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.topC (z : Table S A C P i j a b c d p q r)
    (wjpbc : Word S C P i j p {b,c} false true)
    (wipac : Word S C P i j p {a,c} true false)
    (wijqabc : Word S C P i j q {a,b,c} true true) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wjpbc
  obtain ⟨U1,f1,u1,v1⟩ := wipac
  obtain ⟨U2,f2,u2,v2⟩ := wijqabc
  refine four (p := r) (q := d) (a := i) (b := j) (c := p) (d := c) z.ok (ne_of_mem_of_not_mem (z.sub z.hd) ra).symm
    f0.1.flip f1.1.flip f2.1.flip (z.fan.2.2 r z.hr)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.topD (z : Table S A C P i j a b c d p q r)
    (wipac : Word S C P i j p {a,c} true false)
    (wjpbc : Word S C P i j p {b,c} false true)
    (wijqabd : Word S C P i j q {a,b,d} true true) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wipac
  obtain ⟨U1,f1,u1,v1⟩ := wjpbc
  obtain ⟨U2,f2,u2,v2⟩ := wijqabd
  refine four (p := p) (q := c) (a := i) (b := j) (c := r) (d := d) z.ok (ne_of_mem_of_not_mem (z.sub z.hc) pa).symm
    f0.1 f1.1 f2.1.flip (z.fan.2.2 p z.hp)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.loneB (z : Table S A C P i j a b c d p q r)
    (wpbc : Word S C P i j p {b,c} false false)
    (wiqab : Word S C P i j q {a,b} true false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wpbc
  obtain ⟨U1,f1,u1,v1⟩ := z.toPair.first z.hp
  obtain ⟨U2,f2,u2,v2⟩ := wiqab
  obtain ⟨U3,f3,u3,v3⟩ := (z.toPair.rev.first z.hp).swap
  refine four (p := i) (q := a) (a := j) (b := p) (c := b) (d := c) z.ok (ne_of_mem_of_not_mem (z.sub z.fa.1) ia).symm
    f0.1.flip f1.1 f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.bothC (z : Table S A C P i j a b c d p q r)
    (wijqab : Word S C P i j q {a,b} true true)
    (wjpbc : Word S C P i j p {b,c} false true)
    (wiqabc : Word S C P i j q {a,b,c} true false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wijqab
  obtain ⟨U1,f1,u1,v1⟩ := z.toPair.first z.hp
  obtain ⟨U2,f2,u2,v2⟩ := wjpbc
  obtain ⟨U3,f3,u3,v3⟩ := wiqabc
  refine four (p := i) (q := a) (a := j) (b := p) (c := r) (d := c) z.ok (ne_of_mem_of_not_mem (z.sub z.fa.1) ia).symm
    f0.1 f1.1 f2.1.flip f3.1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.bothD (z : Table S A C P i j a b c d p q r)
    (wijqab : Word S C P i j q {a,b} true true)
    (wiqabd : Word S C P i j q {a,b,d} true false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wijqab
  obtain ⟨U1,f1,u1,v1⟩ := z.toPair.first z.hp
  obtain ⟨U2,f2,u2,v2⟩ := z.toPair.first z.hr
  obtain ⟨U3,f3,u3,v3⟩ := wiqabd
  refine four (p := i) (q := a) (a := j) (b := p) (c := r) (d := d) z.ok (ne_of_mem_of_not_mem (z.sub z.fa.1) ia).symm
    f0.1 f1.1 f2.1 f3.1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.nextAB (z : Table S A C P i j a b c d p q r)
    (wiqac : Word S C P i j q {a,c} true false)
    (wjrabc : Word S C P i j r {a,b,c} false true)
    (wpac : Word S C P i j p {a,c} false false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wiqac
  obtain ⟨U1,f1,u1,v1⟩ := wjrabc
  obtain ⟨U2,f2,u2,v2⟩ := wpac
  refine four (p := a) (q := c) (a := i) (b := j) (c := p) (d := d) z.ok ac
    f0.1 f1.1 f2.1 (z.fan.2.2 r z.hr)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.nextAD (z : Table S A C P i j a b c d p q r)
    (wiqac : Word S C P i j q {a,c} true false)
    (wjrabd : Word S C P i j r {a,b,d} false true) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U1,f1,u1,v1⟩ := wiqac
  obtain ⟨U2,f2,u2,v2⟩ := wjrabd
  obtain ⟨U3,f3,u3,v3⟩ := z.toPair.first z.hp
  refine four (p := j) (q := r) (a := i) (b := p) (c := a) (d := c) z.ok (ne_of_mem_of_not_mem z.hr jp).symm
    (z.fan.2.2 p z.hp).flip f1.1.flip f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u1,v1,f1.tag z.hp,
    f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,v2,
    f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,u3,
    v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,f3.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.nextCD (z : Table S A C P i j a b c d p q r)
    (wjrbcd : Word S C P i j r {b,c,d} false true)
    (wiqac : Word S C P i j q {a,c} true false)
    (wjpbc : Word S C P i j p {b,c} false true) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U1,f1,u1,v1⟩ := wjrbcd
  obtain ⟨U2,f2,u2,v2⟩ := wiqac
  obtain ⟨U3,f3,u3,v3⟩ := wjpbc
  refine four (p := i) (q := q) (a := j) (b := p) (c := c) (d := d) z.ok (ne_of_mem_of_not_mem z.hq ip).symm
    (z.fan.2.2 p z.hp).flip f1.1.flip f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u1,v1,f1.tag z.hp,
    f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,v2,
    f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,u3,
    v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,f3.part z.hd,
    npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.lastCD (z : Table S A C P i j a b c d p q r)
    (wqacd : Word S C P i j q {a,c,d} false false)
    (wjpbc : Word S C P i j p {b,c} false true)
    (wjrbd : Word S C P i j r {b,d} false true) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wqacd
  obtain ⟨U1,f1,u1,v1⟩ := (z.toPair.rev.first z.hq).swap
  obtain ⟨U2,f2,u2,v2⟩ := wjpbc
  obtain ⟨U3,f3,u3,v3⟩ := wjrbd
  refine four (p := j) (q := b) (a := i) (b := q) (c := c) (d := d) z.ok (ne_of_mem_of_not_mem (z.sub z.fb.1) ja).symm
    f0.1.flip f1.1 f2.1 f3.1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.lastBD (z : Table S A C P i j a b c d p q r)
    (wpbc : Word S C P i j p {b,c} false false)
    (wiqabd : Word S C P i j q {a,b,d} true false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wpbc
  obtain ⟨U1,f1,u1,v1⟩ := z.toPair.first z.hp
  obtain ⟨U2,f2,u2,v2⟩ := wiqabd
  obtain ⟨U3,f3,u3,v3⟩ := (z.toPair.rev.first z.hp).swap
  refine four (p := i) (q := a) (a := j) (b := p) (c := b) (d := c) z.ok (ne_of_mem_of_not_mem (z.sub z.fa.1) ia).symm
    f0.1.flip f1.1 f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
lemma Table.noClock (z : Table S A C P i j a b c d p q r)
    (wijpab : Word S C P i j p {a,b} true true)
    (wjrbc : Word S C P i j r {b,c} false true)
    (wiqac : Word S C P i j q {a,c} true false) : False := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc,ne_eq] using z.neq
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    simpa [and_assoc,ne_eq] using z.np
  have pa := disjoint_left.mp z.fan.2.1.symm z.hp
  have qa := disjoint_left.mp z.fan.2.1.symm z.hq
  have ra := disjoint_left.mp z.fan.2.1.symm z.hr
  have ia : i ∉ A := fun h => mem_compl.mp z.hi (mem_union_left _ h)
  have ja : j ∉ A := fun h => mem_compl.mp z.hj (mem_union_left _ h)
  have ip : i ∉ P := fun h => mem_compl.mp z.hi (mem_union_right _ h)
  have jp : j ∉ P := fun h => mem_compl.mp z.hj (mem_union_right _ h)
  have npi := ne_of_mem_of_not_mem z.hp ip
  have nqi := ne_of_mem_of_not_mem z.hq ip
  have nri := ne_of_mem_of_not_mem z.hr ip
  have npj := ne_of_mem_of_not_mem z.hp jp
  have nqj := ne_of_mem_of_not_mem z.hq jp
  have nrj := ne_of_mem_of_not_mem z.hr jp
  obtain ⟨U0,f0,u0,v0⟩ := wijpab
  obtain ⟨U1,f1,u1,v1⟩ := (z.toPair.rev.first z.hq).swap
  obtain ⟨U2,f2,u2,v2⟩ := wjrbc
  obtain ⟨U3,f3,u3,v3⟩ := wiqac
  refine four (p := j) (q := b) (a := i) (b := q) (c := c) (d := d) z.ok (ne_of_mem_of_not_mem (z.sub z.fb.1) ja).symm
    f0.1 f1.1 f2.1 f3.1.flip
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [pq,pr,qr,pq.symm,pr.symm,qr.symm,ab,ac,
    ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,
    bd.symm,cd.symm,pa,qa,ra,ia,ja,ip,
    jp,z.sub z.fa.1,z.sub z.fb.1,z.sub z.hc,z.sub z.hd,u0,v0,f0.tag z.hp,
    f0.tag z.hq,f0.tag z.hr,f0.part z.fa.1,f0.part z.fb.1,f0.part z.hc,f0.part z.hd,u1,v1,
    f1.tag z.hp,f1.tag z.hq,f1.tag z.hr,f1.part z.fa.1,f1.part z.fb.1,f1.part z.hc,f1.part z.hd,u2,
    v2,f2.tag z.hp,f2.tag z.hq,f2.tag z.hr,f2.part z.fa.1,f2.part z.fb.1,f2.part z.hc,f2.part z.hd,
    u3,v3,f3.tag z.hp,f3.tag z.hq,f3.tag z.hr,f3.part z.fa.1,f3.part z.fb.1,f3.part z.hc,
    f3.part z.hd,npi.symm,npj.symm,nqi.symm,nqj.symm,nri.symm,nrj.symm]

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A C P B D : Finset (Fin n)} {i j k p q r a b c d t : Fin n}

lemma Table.exchange (z : Table S A C P i j a b c d p q r) :
    Table S A C P j i b a c d p r q := by
  refine ⟨z.toPair.rev,z.hc,z.hd,?_,z.hp,z.hr,z.hq,?_⟩
  · have h := z.neq
    simp at h ⊢
    grind only
  · have h := z.np
    simp at h ⊢
    grind only

lemma Table.listed (z : Table S A C P i j a b c d p q r) : C = {a,b,c,d} := by
  have h := z.neq
  simp at h
  symm
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨z.fa.1,
    insert_subset_iff.mpr ⟨z.fb.1,insert_subset_iff.mpr ⟨z.hc,
    singleton_subset_iff.mpr z.hd⟩⟩⟩) (by simp [z.sz,h])

lemma Table.second (z : Table S A C P i j a b c d p q r)
    (hit : Hit S C P i q B) (sz : B.card = 2) :
    B = {a,b} ∨ B = {a,c} ∨ B = {a,d} := by
  have aa := z.toPair.has z.hq hit (card_pos.mp (by omega))
  obtain ⟨u,hu⟩ := card_eq_one.mp
    (show (B.erase a).card = 1 by rw [card_erase_of_mem aa,sz])
  have eq : B = {a,u} := by rw [← hu,insert_erase aa]
  have hu' : u ∈ C := hit.choose_spec.1.sub (by rw [eq]; simp)
  have ua : u ≠ a := (mem_erase.mp (show u ∈ B.erase a by rw [hu]; simp)).1
  rw [z.listed] at hu'
  simp only [mem_insert,mem_singleton] at hu'
  grind only

lemma Table.third (z : Table S A C P i j a b c d p q r)
    (hit : Hit S C P i q B) (sz : B.card = 3) :
    B = {a,b,c} ∨ B = {a,b,d} ∨ B = {a,c,d} := by
  have aa := z.toPair.has z.hq hit (card_pos.mp (by omega))
  have sub := hit.choose_spec.1.sub
  have h := z.neq
  simp at h
  by_cases e : b ∈ B
  · by_cases f : c ∈ B
    · left; symm
      have u : ({a,b,c} : Finset (Fin n)) ⊆ B :=
        insert_subset_iff.mpr ⟨aa,insert_subset_iff.mpr ⟨e,singleton_subset_iff.mpr f⟩⟩
      exact eq_of_subset_of_card_le u (by simp [h,sz])
    have g : B ⊆ {a,b,d} := by
      rw [z.listed] at sub
      intro w hw
      have := sub hw
      simp only [mem_insert,mem_singleton] at this ⊢
      grind only
    exact .inr (.inl (eq_of_subset_of_card_le g (by simp [sz,h])))
  have g : B ⊆ {a,c,d} := by
    rw [z.listed] at sub
    intro w hw
    have := sub hw
    simp only [mem_insert,mem_singleton] at this ⊢
    grind only
  exact .inr (.inr (eq_of_subset_of_card_le g (by simp [sz,h])))

lemma Pair.alone (z : Pair S A C P i j a b) (hp : p ∈ P)
    (u : Hit S C P i p B) (ne : B.Nonempty) (miss : b ∉ B) :
    Word S C P i j p B true false := by
  obtain ⟨U,f,h⟩ := u
  have t : j ∉ U := fun m => miss (z.rev.has hp ⟨U,f,m⟩ ne)
  exact ⟨U,f,by simp [h],by simp [t]⟩

structure Fork (S : Finset (Finset (Fin n))) (A C P : Finset (Fin n))
    (i j a b c d p q r : Fin n) : Prop extends Table S A C P i j a b c d p q r where
  up : Word S C P i j p {a,c} true false
  down : Word S C P i j p {a,c} false false
  other : Word S C P i j p {b,c} false true
  low : Word S C P i j p {b,c} false false

lemma Fork.turn (z : Fork S A C P i j a b c d p q r) :
    Fork S A C P j i b a c d p r q :=
  ⟨z.toTable.exchange,z.other.swap,z.low.swap,z.up.swap,z.down.swap⟩

lemma Fork.third_misses (z : Fork S A C P i j a b c d p q r)
    {U : Finset (Fin n)} (u : Fib S C P q B U) (sz : B.card = 3)
    (m : i ∈ U) (l : j ∈ U) : False := by
  have f := z.toTable
  have bB := f.toPair.rev.has z.hq (B := B) ⟨U,u,l⟩ (card_pos.mp (by omega))
  have w : Word S C P i j q B true true := ⟨U,u,by simp [m],by simp [l]⟩
  rcases f.third (B := B) ⟨U,u,m⟩ sz with e|e|e
  · exact f.topC z.other z.up (e ▸ w)
  · exact f.topD z.up z.other (e ▸ w)
  have h := z.neq
  simp at h
  simp [e,h,Ne.symm h.1.1] at bB

lemma Fork.single (z : Fork S A C P i j a b c d p q r)
    (hit : Hit S C P i q B) (sz : B.card = 3) :
    Word S C P i j q B true false := by
  obtain ⟨U,u,h⟩ := hit
  have miss : j ∉ U := z.third_misses u sz h
  exact ⟨U,u,by simp [h],by simp [miss]⟩


lemma Fork.second_d (z : Fork S A C P i j a b c d p q r)
    (iq : Runs S C P i q) (jr : Runs S C P j r) :
    Hit S C P i q {a,d} := by
  obtain ⟨B,sz,w,_⟩ := iq 2 (by simp)
  have v := z.toTable
  have h := z.neq
  simp at h
  rcases v.second w sz with e|e|e
  · subst B
    obtain ⟨U,u,m⟩ := w
    by_cases l : j ∈ U
    · have both : Word S C P i j q {a,b} true true := ⟨U,u,by simp [m],by simp [l]⟩
      obtain ⟨T,st,hit,_⟩ := iq 3 (by simp)
      have only := z.single hit st
      have sub := hit_mono z.fan z.ok z.sub z.hi (p := q) (B := {a,b}) ⟨U,u,m⟩ hit (by omega)
      have hb := sub (show b ∈ ({a,b} : Finset (Fin n)) by simp)
      rcases v.third hit st with eq|eq|eq
      · exact (v.bothC both z.other (eq ▸ only)).elim
      · exact (v.bothD both (eq ▸ only)).elim
      simp [eq,h,Ne.symm h.1.1] at hb
    exact (v.loneB z.low ⟨U,u,by simp [m],by simp [l]⟩).elim
  · subst B
    have alone := v.toPair.alone v.hq w (by simp) (by simp [h,Ne.symm h.1.1])
    obtain ⟨T,st,hit,_⟩ := jr 3 (by simp)
    have other := (z.turn.single hit st).swap
    rcases v.exchange.third hit st with eq|eq|eq
    · rw [eq,insert_comm b a] at other
      exact (v.nextAB alone other z.down).elim
    · rw [eq,insert_comm b a] at other
      exact (v.nextAD alone other).elim
    exact (v.nextCD (eq ▸ other) alone z.other).elim
  exact e ▸ w

lemma Fork.both_runs (z : Fork S A C P i j a b c d p q r)
    (iq : Runs S C P i q) (jr : Runs S C P j r) : False := by
  have aD := z.second_d iq jr
  have bD := z.turn.second_d jr iq
  have h := z.neq
  simp at h
  have v := z.toTable
  have atD := (v.toPair.rev.alone v.hr bD (by simp) (by simp [h])).swap
  obtain ⟨T,st,hit,U,f,m⟩ := iq 3 (by simp)
  have only := z.single hit st
  have sub := hit_mono z.fan z.ok z.sub z.hi aD hit (by simp [st,h])
  have dm := sub (show d ∈ ({a,d} : Finset (Fin n)) by simp)
  rcases v.third hit st with eq|eq|eq
  · simp [eq,Ne.symm h.1.2.2,Ne.symm h.2.1.2,Ne.symm h.2.2] at dm
  · exact v.lastBD z.low (eq ▸ only)
  subst T
  have miss : j ∉ U := by
    intro e
    have w := v.toPair.rev.has v.hq (B := {a,c,d}) ⟨U,f,e⟩ (by simp)
    simp [h,Ne.symm h.1.1] at w
  exact v.lastCD ⟨U,f,by simp [m],by simp [miss]⟩ z.other atD

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A C P B D : Finset (Fin n)} {i j k p q r a b c d t : Fin n}

lemma Pair.form (z : Pair S A C P i j a b) (hc : c ∈ C) (ca : c ≠ a) (cb : c ≠ b)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) : ∃ d, Table S A C P i j a b c d p q r := by
  have lt : ({a,b,c} : Finset (Fin n)) ⊂ C := by
    refine ⟨insert_subset_iff.mpr ⟨z.fa.1,
      insert_subset_iff.mpr ⟨z.fb.1,singleton_subset_iff.mpr hc⟩⟩,?_⟩
    intro e
    have k := card_le_card e
    simp [z.sz,z.ab,ca.symm,cb.symm] at k
  obtain ⟨d,hd,miss⟩ := exists_of_ssubset lt
  refine ⟨d,z,hc,hd,?_,hp,hq,hr,?_⟩
  · simp at miss ⊢
    have := z.ab
    grind only
  · simp [pq,pr,qr]

lemma Pair.no_cross (z : Pair S A C P i j a b) (hp : p ∈ P)
    (sz : D.card = 2) (bb : b ∈ D) (sub : D ⊆ C) (ne : {a,b} ≠ D)
    (low : Word S C P i j p {a,b} false false)
    (other : Word S C P i j p D false false) : False := by
  obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := SplitFive.others z.fan.1 hp
  obtain ⟨c,e⟩ := card_eq_one.mp (show (D.erase b).card = 1 by
    rw [card_erase_of_mem bb,sz])
  have eq : D = {b,c} := by rw [← e,insert_erase bb]
  obtain ⟨cb,cd⟩ := mem_erase.mp (show c ∈ D.erase b by rw [e]; simp)
  have ca : c ≠ a := fun m => ne (by rw [eq,m,pair_comm a b])
  obtain ⟨d,h⟩ := z.form (sub cd) ca cb hp hq hr qp.symm rp.symm qr
  exact h.cross (eq ▸ other) low

lemma Pair.first_two (z : Pair S A C P i j a b) (hp : p ∈ P)
    (ip : Runs S C P i p) (jp : Runs S C P j p)
    (hq : q ∈ P) (pq : p ≠ q) (iq : Runs S C P i q)
    (hr : r ∈ P) (pr : p ≠ r) (jr : Runs S C P j r) :
    Word S C P i j p {a,b} true true := by
  obtain ⟨B,sb,l⟩ := ip 2 (by simp)
  obtain ⟨D,sd,m⟩ := jp 2 (by simp)
  have hB := l.1.choose_spec.1.sub
  have hD := m.1.choose_spec.1.sub
  have aa := z.has hp l.1 (card_pos.mp (by omega))
  have bb := z.rev.has hp m.1 (card_pos.mp (by omega))
  by_cases same : B = D
  · subst D
    obtain ⟨_,U,f,h,k⟩ := shared z.fan z.ok z.sub z.hi z.hj l.1 m.1 rfl
      (by simp [sb])
    have eq := SyncFan.pair_of_two sb aa bb z.ab
    exact ⟨U,eq ▸ f,by simp [h],by simp [k]⟩
  obtain ⟨u,t⟩ := z.off l m.1 same (sb.trans sd.symm)
  obtain ⟨v,w⟩ := z.rev.off m l.1 (Ne.symm same) (sd.trans sb.symm)
  have nb : b ∉ B := by
    intro h
    have e := SyncFan.pair_of_two sb aa h z.ab
    exact z.no_cross hp sd bb hD (e ▸ same) (e ▸ t) w.swap
  have na : a ∉ D := by
    intro h
    have e := SyncFan.pair_of_two sd bb h z.ab.symm
    exact z.rev.no_cross hp sb aa hB (e ▸ Ne.symm same) (e ▸ w) t.swap
  obtain ⟨c,e⟩ := card_eq_one.mp (show (B.erase a).card = 1 by
    rw [card_erase_of_mem aa,sb])
  obtain ⟨ca,bc⟩ := mem_erase.mp (show c ∈ B.erase a by rw [e]; simp)
  have cb := ne_of_mem_of_not_mem bc nb
  have eqB := SyncFan.pair_of_two sb aa bc ca.symm
  have dc : c ∈ D := by
    obtain ⟨T,k,U,f,xi,xj⟩ := top_pair z.fan z.ok z.sub z.sz z.hi z.hj ip jp
    have BT := hit_mono z.fan z.ok z.sub z.hi l.1 (D := T) ⟨U,f,xi⟩ (by omega)
    have DT := hit_mono z.fan z.ok z.sub z.hj m.1 (D := T) ⟨U,f,xj⟩ (by omega)
    have eq : insert a D = T := eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨BT aa,DT⟩) (by rw [card_insert_of_notMem na,sd,k])
    exact (mem_insert.mp (show c ∈ insert a D by rw [eq]; exact BT bc)).resolve_left ca
  have eqD := SyncFan.pair_of_two sd bb dc cb.symm
  have fork {s} (hs : s ∈ P) (ps : p ≠ s) (qs : q ≠ s) :
      ∃ d, Fork S A C P i j a b c d p q s := by
    obtain ⟨d,h⟩ := z.form (hB bc) ca cb hp hq hs pq ps qs
    exact ⟨d,h,eqB ▸ u,eqB ▸ t,eqD ▸ v.swap,eqD ▸ w.swap⟩
  exfalso
  by_cases qr : q = r
  · subst r
    obtain ⟨s,hs,sp,sq⟩ := SplitFive.other z.fan.1 hp hq pq
    obtain ⟨d,y⟩ := fork hs sp.symm sq.symm
    obtain ⟨T,k,U,f,xi,xj⟩ := top_pair z.fan z.ok z.sub z.sz z.hi z.hj iq jr
    exact y.third_misses f k xi xj
  obtain ⟨d,y⟩ := fork hr pr qr
  exact y.both_runs iq jr

lemma strong_pair (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (sz : C.card = 4) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (ij : i ≠ j) (fa : First S C P i a) (fb : First S C P j b) (ab : a ≠ b)
    (hp : p ∈ P) (ip : Runs S C P i p) (jp : Runs S C P j p)
    (hq : q ∈ P) (pq : p ≠ q) (iq : Runs S C P i q)
    (hr : r ∈ P) (pr : p ≠ r) (jr : Runs S C P j r) :
    Hit S C P i p {a,b} ∧ Hit S C P j p {a,b} ∧
    (∀ c ∈ C, c ≠ a → c ≠ b → q ≠ r →
      Hit S C P i q {a,c} → Hit S C P j r {b,c} → False) := by
  have z : Pair S A C P i j a b := ⟨fan,ok,sub,sz,hi,hj,ij,fa,fb,ab⟩
  have w := z.first_two hp ip jp hq pq iq hr pr jr
  obtain ⟨U,f,xi,xj⟩ := w
  refine ⟨⟨U,f,xi.mpr rfl⟩,⟨U,f,xj.mpr rfl⟩,?_⟩
  intro c hc ca cb qr u v
  obtain ⟨d,h⟩ := z.form hc ca cb hp hq hr pq pr qr
  exact h.noClock ⟨U,f,xi,xj⟩ (z.rev.alone hr v (by simp) (by simp [ab,ca.symm])).swap
    (z.alone hq u (by simp) (by simp [ab.symm,cb.symm]))

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan

variable {n : ℕ} {S : Finset (Finset (Fin n))} {A C P : Finset (Fin n)}
  {i j k a b c : Fin n}

def Two (S : Finset (Finset (Fin n))) (C P : Finset (Fin n)) (i : Fin n) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Runs S C P i p ∧ Runs S C P i q

lemma Two.other (ri : Two S C P i) (p : Fin n) :
    ∃ q ∈ P, p ≠ q ∧ Runs S C P i q := by
  obtain ⟨u,hu,v,hv,uv,iu,iv⟩ := ri
  by_cases e : p = u
  · exact ⟨v,hv,e.symm ▸ uv,iv⟩
  exact ⟨u,hu,e,iu⟩

lemma Two.shared (ri : Two S C P i) (rj : Two S C P j) (sz : P.card = 3) :
    ∃ p ∈ P, Runs S C P i p ∧ Runs S C P j p := by
  classical
  have many {x : Fin n} (rx : Two S C P x) : 2 ≤ (P.filter (Runs S C P x)).card := by
    obtain ⟨u,hu,v,hv,uv,xu,xv⟩ := rx
    exact one_lt_card.mpr
      ⟨u,mem_filter.mpr ⟨hu,xu⟩,v,mem_filter.mpr ⟨hv,xv⟩,uv⟩
  let L := P.filter (Runs S C P i)
  let R := P.filter (Runs S C P j)
  have h : (L ∩ R).Nonempty := by
    have le : (L ∪ R).card ≤ P.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have l : 2 ≤ L.card := many ri
    have r : 2 ≤ R.card := many rj
    have both := card_union_add_card_inter L R
    exact card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := h
  obtain ⟨u,v⟩ := mem_inter.mp hp
  exact ⟨p,(mem_filter.mp u).1,(mem_filter.mp u).2,(mem_filter.mp v).2⟩

/-- Three distinct first markers force three distinct shared tags.
The two tags shared with the third direction then violate the pair exclusion. -/
lemma no_three (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (sub : C ⊆ A) (sz : C.card = 4) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (hk : k ∈ (A ∪ P)ᶜ) (nd : [i,j,k].Nodup) (fa : First S C P i a)
    (fb : First S C P j b) (fc : First S C P k c) (nm : [a,b,c].Nodup)
    (ri : Two S C P i) (rj : Two S C P j) (rk : Two S C P k) : False := by
  obtain ⟨ij,ik,jk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by simpa [ne_eq,and_assoc] using nd
  obtain ⟨ab,ac,bc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [ne_eq,and_assoc] using nm
  obtain ⟨p,hp,ip,jp⟩ := ri.shared rj fan.1
  obtain ⟨q,hq,iq,kq⟩ := ri.shared rk fan.1
  obtain ⟨r,hr,jr,kr⟩ := rj.shared rk fan.1
  have pair {x y d e t : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (hy : y ∈ (A ∪ P)ᶜ)
      (xy : x ≠ y) (fd : First S C P x d) (fe : First S C P y e) (de : d ≠ e)
      (rx : Two S C P x) (ry : Two S C P y) (ht : t ∈ P)
      (xt : Runs S C P x t) (yt : Runs S C P y t) :
      Hit S C P x t {d,e} ∧ Hit S C P y t {d,e} := by
    obtain ⟨u,hu,tu,xu⟩ := rx.other t
    obtain ⟨v,hv,tv,yv⟩ := ry.other t
    obtain ⟨left,right,_⟩ := strong_pair fan ok sub sz hx hy xy fd fe de ht xt yt
      hu tu xu hv tv yv
    exact ⟨left,right⟩
  obtain ⟨hitIP,hitJP⟩ := pair hi hj ij fa fb ab ri rj hp ip jp
  obtain ⟨hitIQ,hitKQ⟩ := pair hi hk ik fa fc ac ri rk hq iq kq
  obtain ⟨hitJR,hitKR⟩ := pair hj hk jk fb fc bc rj rk hr jr kr
  have pq : p ≠ q := by
    intro e
    rw [← e] at hitIQ
    have eq := hit_unique fan ok sub hi hitIP hitIQ (by simp [ab,ac])
    have mem : b ∈ ({a,c} : Finset (Fin n)) := by rw [← eq]; simp
    simp [ab.symm,bc] at mem
  have pr : p ≠ r := by
    intro e
    rw [← e] at hitJR
    have eq := hit_unique fan ok sub hj hitJP hitJR (by simp [ab,bc])
    have mem : a ∈ ({b,c} : Finset (Fin n)) := by rw [← eq]; simp
    simp [ab,ac] at mem
  have qr : q ≠ r := by
    intro e
    rw [← e] at hitKR
    have eq := hit_unique fan ok sub hk hitKQ hitKR (by simp [ac,bc])
    have mem : a ∈ ({b,c} : Finset (Fin n)) := by rw [← eq]; simp
    simp [ab,ac] at mem
  have exclude := (strong_pair fan ok sub sz hi hj ij fa fb ab hp ip jp
    hq pq iq hr pr jr).2.2
  exact exclude c fc.1 ac.symm bc.symm qr hitIQ hitJR

end SplitMarkers
namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A C P B D : Finset (Fin n)} {i j k p q r a b c d t : Fin n}

def Good (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i a : Fin n) :=
  First S A P i a ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Complete S A P i p ∧ Complete S A P i q

lemma Good.restrict (h : Good S A P i a) (fan : Fan S A P)
    (ok : split_sides_two_weakly_compatible S) (hi : i ∈ (A ∪ P)ᶜ)
    (sub : C ⊆ A) (sz : C.card = 4) : Two S C P i := by
  obtain ⟨_,p,hp,q,hq,pq,u,v⟩ := h
  exact ⟨p,hp,q,hq,pq,u.restrict fan ok hi sub sz,v.restrict fan ok hi sub sz⟩

lemma Good.unique (h : Good S A P i a) (g : Good S A P i b) (fan : Fan S A P)
    (ok : split_sides_two_weakly_compatible S) (hi : i ∈ (A ∪ P)ᶜ) : a = b := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by rw [fan.1]; decide)
  exact singleton_inj.mp (hit_unique fan ok (Subset.refl A) hi
    (h.1.2 p hp) (g.1.2 p hp) (by simp))

open scoped Classical in
noncomputable def support (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) :=
  A.filter fun a => ∃ i ∈ (A ∪ P)ᶜ, Good S A P i a

end SplitMarkers

namespace SplitMarkers
open Finset OP2807.Bridge SyncFan
variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P W : Finset (Fin n)} {i j a b c : Fin n}

/-- A side through two good directions that misses all tags and meets
the fan base just once must use a first marker of one of those directions. -/
lemma untagged (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (ij : i ≠ j) (gi : Good S A P i a) (gj : Good S A P j b)
    (w : Side S W) (wi : i ∈ W) (wj : j ∈ W) (wp : Disjoint W P)
    (wc : W ∩ A = {c}) : c = a ∨ c = b := by
  by_contra bad
  obtain ⟨ca,cb⟩ := not_or.mp bad
  have aa := gi.1.1
  have ba := gj.1.1
  have h : c ∈ W ∩ A := by rw [wc]; simp
  obtain ⟨cw,ca'⟩ := mem_inter.mp h
  have aw : a ∉ W := by
    intro u
    have e : a ∈ W ∩ A := mem_inter.mpr ⟨u,aa⟩
    rw [wc] at e
    exact ca (mem_singleton.mp e).symm
  have outside {x t : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (ht : t ∈ P) :
      x ∉ insert t A := by
    intro hx'
    apply mem_compl.mp hx
    rcases mem_insert.mp hx' with rfl|v
    · exact mem_union_right _ ht
    · exact mem_union_left _ v
  have force {p : Fin n} {U : Finset (Fin n)} (hp : p ∈ P)
      (s : Side S U) (up : U ∩ P = {p}) (iu : i ∈ U) (ju : j ∈ U)
      (au : a ∈ U) : c ∈ U := by
    by_contra cu
    obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := SplitFive.others fan.1 hp
    have off {t : Fin n} (ht : t ∈ P) (ne : t ≠ p) : t ∉ U := by
      intro u
      have e : t ∈ U ∩ P := mem_inter.mpr ⟨u,ht⟩
      rw [up] at e
      exact ne (mem_singleton.mp e)
    exact four (p := i) (q := j) (a := q) (b := r) (c := c) (d := a)
      ok ij (fan.2.2 r hr).flip (fan.2.2 q hq).flip w s
      (mem_compl.mpr (outside hi hr)) (mem_compl.mpr (outside hi hq)) wi iu
      (mem_compl.mpr (outside hj hr)) (mem_compl.mpr (outside hj hq)) wj ju
      (mem_compl.mpr (by simp [qr, disjoint_left.mp fan.2.1.symm hq]))
      (fun v => mem_compl.mp v (mem_insert_self _ _))
      (disjoint_left.mp wp.symm hq) (off hq qp)
      (fun v => mem_compl.mp v (mem_insert_self _ _))
      (mem_compl.mpr (by simp [qr.symm, disjoint_left.mp fan.2.1.symm hr]))
      (disjoint_left.mp wp.symm hr) (off hr rp)
      (fun v => mem_compl.mp v (mem_insert_of_mem ca'))
      (fun v => mem_compl.mp v (mem_insert_of_mem ca')) cw cu
      (fun v => mem_compl.mp v (mem_insert_of_mem aa))
      (fun v => mem_compl.mp v (mem_insert_of_mem aa)) aw au
  by_cases ab : a = b
  · subst b
    obtain ⟨p,hp,q,hq,pq,_,_⟩ := gi.2
    obtain ⟨U,f,iu⟩ := gi.1.2 p hp
    obtain ⟨V,g,jv⟩ := gj.1.2 p hp
    have au : a ∈ U := (f.part aa).mpr (mem_singleton_self _)
    have av : a ∈ V := (g.part aa).mpr (mem_singleton_self _)
    have cu : c ∉ U := fun v => ca (mem_singleton.mp ((f.part ca').mp v))
    have cv : c ∉ V := fun u => ca (mem_singleton.mp ((g.part ca').mp u))
    have ju : j ∉ U := fun u => cu (force hp f.1 f.2.1 iu u au)
    have iv : i ∉ V := fun v => cv (force hp g.1 g.2.1 v jv av)
    have pa : p ≠ a := ne_of_mem_of_not_mem hp (disjoint_left.mp fan.2.1 aa)
    exact four (p := p) (q := a) (a := i) (b := j) (c := q) (d := c)
      ok pa f.1 g.1 w.flip (fan.2.2 p hp)
      ((f.tag hp).mpr rfl) ((g.tag hp).mpr rfl)
      (mem_compl.mpr (disjoint_left.mp wp.symm hp)) (mem_insert_self _ _)
      au av (mem_compl.mpr aw) (mem_insert_of_mem aa)
      iu iv (fun v => mem_compl.mp v wi) (outside hi hp)
      ju jv (fun v => mem_compl.mp v wj) (outside hj hp)
      (fun v => pq ((f.tag hq).mp v).symm) (fun v => pq ((g.tag hq).mp v).symm)
      (mem_compl.mpr (disjoint_left.mp wp.symm hq))
      (by simp [pq.symm, disjoint_left.mp fan.2.1.symm hq])
      cu cv (fun v => mem_compl.mp v cw) (mem_insert_of_mem ca')
  have sub3 : ({a,b,c} : Finset (Fin n)) ⊆ A :=
    insert_subset_iff.mpr ⟨aa,insert_subset_iff.mpr ⟨ba,singleton_subset_iff.mpr ca'⟩⟩
  obtain ⟨C,inC,sub,sz⟩ := exists_subsuperset_card_eq sub3
    (by simp [ab,Ne.symm ca,Ne.symm cb]) ha
  have ac : a ∈ C := inC (by simp)
  have bc : b ∈ C := inC (by simp)
  have cc : c ∈ C := inC (by simp)
  have ri := gi.restrict fan ok hi sub sz
  have rj := gj.restrict fan ok hj sub sz
  obtain ⟨p,hp,ip,jp⟩ := ri.shared rj fan.1
  obtain ⟨q,hq,pq,iq⟩ := ri.other p
  obtain ⟨r,hr,pr,jr⟩ := rj.other p
  obtain ⟨u,v,_⟩ := strong_pair fan ok sub sz hi hj ij
    (restrictFirst gi.1 sub ac) (restrictFirst gj.1 sub bc) ab
    hp ip jp hq pq iq hr pr jr
  obtain ⟨U,f,iu,ju⟩ := (shared fan ok sub hi hj u v rfl (by simp [ab])).2
  have au : a ∈ U := (f.part ac).mpr (by simp)
  have cu : c ∈ U := force hp f.1 f.2.1 iu ju au
  have e := (f.part cc).mp cu
  simp [ca,cb] at e

end SplitMarkers

theorem two_weakly_compatible_projected_fan_markers {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) : (SplitMarkers.support S A P).card ≤ 2 := by
  classical
  open Finset SplitMarkers in
    by_contra! big
    obtain ⟨B,subB,szB⟩ := exists_subset_card_eq
      (show 3 ≤ (support S A P).card from big)
    have s : B ⊆ A := subB.trans (filter_subset _ _)
    obtain ⟨d,hd,notB⟩ := exists_of_ssubset
      (show B ⊂ A from ⟨s,fun t => by have := card_le_card t; omega⟩)
    let C := insert d B
    have sub : C ⊆ A := insert_subset_iff.mpr ⟨hd,s⟩
    have size : C.card = 4 := by rw [show C = insert d B from rfl,card_insert_of_notMem notB,szB]
    obtain ⟨a,b,c,ab,ac,bc,list⟩ := card_eq_three.mp szB
    have inside (x) (hx : x ∈ B) : x ∈ C := mem_insert_of_mem hx
    have aa : a ∈ B := by rw [list]; simp
    have bb : b ∈ B := by rw [list]; simp
    have cc : c ∈ B := by rw [list]; simp
    obtain ⟨i,hi,gi⟩ := (mem_filter.mp (show a ∈ support S A P from subB aa)).2
    obtain ⟨j,hj,gj⟩ := (mem_filter.mp (show b ∈ support S A P from subB bb)).2
    obtain ⟨k,hk,gk⟩ := (mem_filter.mp (show c ∈ support S A P from subB cc)).2
    have ij : i ≠ j := fun e => ab (gi.unique (e.symm ▸ gj) fan ok hi)
    have ik : i ≠ k := fun e => ac (gi.unique (e.symm ▸ gk) fan ok hi)
    have jk : j ≠ k := fun e => bc (gj.unique (e.symm ▸ gk) fan ok hj)
    exact no_three fan ok sub size hi hj hk (by simp [ij,ik,jk])
      (restrictFirst gi.1 sub (inside a aa)) (restrictFirst gj.1 sub (inside b bb))
      (restrictFirst gk.1 sub (inside c cc)) (by simp [ab,ac,bc])
      (gi.restrict fan ok hi sub size) (gj.restrict fan ok hj sub size)
      (gk.restrict fan ok hk sub size)
