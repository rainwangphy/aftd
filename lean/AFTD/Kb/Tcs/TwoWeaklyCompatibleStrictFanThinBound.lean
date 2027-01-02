import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUntaggedFanRank
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers

/-!
# two_weakly_compatible_strict_fan_thin_bound

Topic: combinatorics   Node: d5eb6f3b96fe

Provenance: original. Related work: OP-3554. Three strict orders from the endpoint chains in the AFTD OP-2807 fan argument. The four-private obstruction is from arXiv:2612.01710, section 2. See IN-3552 experiments 101534, 101537, 101552, 101558, 101575 and 101750.

Let n be a natural number and let S be a 2-weakly compatible family of subsets of Fin n. Write Side S W when W or its complement belongs to S. Assume the empty side is represented. Let A,P be sets of labels with OP2807.Bridge.Fan S A P, meaning that P has size three, A and P are disjoint, and A with each single element of P added is a represented side. Suppose A has at least four elements and the complement X of A ∪ P has k ≥ 3 elements. For each t in P and any distinct x,y in X, require some represented side containing A, meeting P exactly at t and containing exactly one of x,y. Also require for each t in P and each x in X that some a in A makes {t,x,a} a represented side. Write T for the cardinality of SplitSharp.thin S A P, the represented sides with at least three elements on both shores, at most one element of P, and either at most one element of A or all of A and one element of P. Then T+1 ≤ 7k+3 floor(k/2) and T ≤ k²+4k+2.
-/

set_option maxHeartbeats 2400000
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

abbrev res (A P : Finset (Fin n)) := (A ∪ P)ᶜ

structure Frame (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : 4 ≤ A.card
  hk : 3 ≤ (res A P).card
  zero : Side S ∅
  sep : ∀ t ∈ P, ∀ x ∈ res A P, ∀ y ∈ res A P, x ≠ y →
    ∃ B, Cut S A P t B ∧ (x ∈ B ↔ y ∉ B)
  hit : ∀ t ∈ P, ∀ x ∈ res A P, ∃ a ∈ A, Side S ({t,x,a} : Finset (Fin n))

lemma Frame.base (m : Frame S A P) : Setting S A P ∅ ∅ :=
  ⟨m.fan,m.ok,by have := m.ha; omega,m.zero,empty_subset _,Subset.refl _,
    fun _ _ _ hx => False.elim (notMem_empty _ hx)⟩

lemma Frame.strict (m : Frame S A P) (ht : t ∈ P) :
    Set.InjOn (rank S A P t) (res A P : Set (Fin n)) := by
  intro x hx y hy eq
  by_contra ne
  obtain ⟨B,b,h⟩ := m.sep t ht x hx y hy ne
  by_cases xB : x ∈ B
  · exact (m.base.earlier b xB (h.mp xB)).ne eq
  exact (m.base.earlier b (show y ∈ B by by_contra yB; exact xB (h.mpr yB)) xB).ne eq.symm

noncomputable def tagged (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (t : Fin n) :=
  (SplitSharp.thin S A P).filter fun W => W ∩ P = {t} ∧ (W ∩ A).card ≤ 1

noncomputable def plain (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) :=
  (SplitSharp.thin S A P).filter fun W => W ∩ P = ∅

end SplitDense
namespace SplitDense
set_option synthInstance.maxSize 4096
abbrev Votes := Bool × Bool × Bool

def flipVotes (a : Votes) : Votes := (!a.1,!a.2.1,!a.2.2)
def allYes (a : Votes) : Bool := a.1 && a.2.1 && a.2.2
def mixed (a : Votes) : Bool := !(allYes a || allYes (flipVotes a))
def win (a : Votes) : Bool :=
  mixed a && ((a.1 && a.2.1) || (a.2.1 && a.2.2) || (a.2.2 && a.1))

def acyclic (a b c : Bool) := !(a && b && c) && (a || b || c)
def straight (a b c : Votes) : Prop :=
  acyclic a.1 b.1 c.1 = true ∧ acyclic a.2.1 b.2.1 c.2.1 = true ∧
    acyclic a.2.2 b.2.2 c.2.2 = true

def legal (a b c d e f : Bool) : Prop :=
  c = true → d = false → e = false → f = true → a = false ∧ b = true

def valid (a b : Votes) : Prop :=
  legal a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 ∧
  legal a.1 b.1 a.2.2 b.2.2 a.2.1 b.2.1 ∧
  legal a.2.1 b.2.1 a.1 b.1 a.2.2 b.2.2 ∧
  legal a.2.1 b.2.1 a.2.2 b.2.2 a.1 b.1 ∧
  legal a.2.2 b.2.2 a.1 b.1 a.2.1 b.2.1 ∧
  legal a.2.2 b.2.2 a.2.1 b.2.1 a.1 b.1

def allowed (a b c : Votes) : Prop :=
  straight a b c ∧ valid a b ∧ valid b c ∧ valid c a

def clash (a b c d e f : Bool) : Prop :=
  a = false → b = true → c = false → d = true → e = true → f = false → False

def safe (a b : Votes) : Prop :=
  (a.1 = true → b.1 = false → a.2.1 = true → b.2.1 = false →
    a.2.2 = true → b.2.2 = false → False) ∧
  clash a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 ∧
  clash a.2.1 b.2.1 a.2.2 b.2.2 a.1 b.1 ∧
  clash a.2.2 b.2.2 a.1 b.1 a.2.1 b.2.1

instance (a b c d e f : Bool) : Decidable (legal a b c d e f) := by
  unfold legal
  infer_instance
instance (a b c d e f : Bool) : Decidable (clash a b c d e f) := by
  unfold clash
  infer_instance
instance (a b : Votes) : Decidable (valid a b) := by
  unfold valid
  infer_instance
instance (a b c : Votes) : Decidable (allowed a b c) := by
  unfold allowed straight
  infer_instance
instance (a b : Votes) : Decidable (safe a b) := by
  unfold safe
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma finite_vote : ∀ a b c : Votes, allowed a b c →
    (win a = true → mixed b = false) ∧
    (safe a b → safe b c → safe c a →
      (mixed a = true ∨ mixed b = true ∨ mixed c = true) ∧
      (win a = true → allYes c = true ∧ allYes (flipVotes b) = true)) := by
  decide +kernel

lemma alternatives : ∀ a : Votes, mixed a = true → win a = true ∨ win (flipVotes a) = true := by
  decide +kernel

lemma winning : ∀ a : Votes, win a = true → mixed a = true ∧ mixed (flipVotes a) = true := by
  decide +kernel

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

private lemma off_compl (h : x ∈ W) : x ∉ Wᶜ := fun k => mem_compl.mp k h

private lemma tag_ne_res (ht : t ∈ P) (hx : x ∈ res A P) : t ≠ x :=
  ne_of_mem_of_not_mem ht (fun h => mem_compl.mp hx (mem_union_right A h))

private lemma Frame.off_mark_tag (m : Frame S A P) (ht : t ∈ P) (hy : y ∈ res A P)
    (ha : a ∈ A) (ne : t ≠ p) : t ∉ ({p,y,a} : Finset (Fin n)) := by
  have ta : t ≠ a := ne_of_mem_of_not_mem ht (disjoint_left.mp m.fan.2.1 ha)
  simp [ne,tag_ne_res ht hy,ta]

private lemma off_mark_res (hp : p ∈ P) (hx : x ∈ res A P)
    (ha : a ∈ A) (xy : x ≠ y) : x ∉ ({p,y,a} : Finset (Fin n)) := by
  have ax : a ≠ x := ne_of_mem_of_not_mem ha (fun h => mem_compl.mp hx (mem_union_left P h))
  simp [(tag_ne_res hp hx).symm,xy,ax.symm]

lemma Frame.cover (m : Frame S A P) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (hz : z ∈ res A P) (xy : x ≠ y)
    (u : rank S A P p x < rank S A P p z)
    (v : rank S A P q x < rank S A P q z)
    (v' : rank S A P q y < rank S A P q z)
    (w : rank S A P r z < rank S A P r x)
    (w' : rank S A P r z < rank S A P r y)
    (d : rank S A P p x < rank S A P p y) : False := by
  obtain ⟨a,ha,mark⟩ := m.hit p hp y hy
  obtain ⟨B,hB,xB,yB,zB⟩ := m.base.early d u
  obtain ⟨C,hC,xC,yC,zC⟩ := m.base.late v v'
  obtain ⟨D,hD,zD,xD,yD⟩ := m.base.early w w'
  have zy : z ≠ y := fun e => w'.ne (congrArg (rank S A P r) e)
  exact four (p := r) (q := z) (a := x) (b := y) (c := p) (d := a)
    m.ok (tag_ne_res hr hz) mark.flip hB.side.flip hC.side.flip hD.side
    (mem_compl.mpr (m.off_mark_tag hr hy ha pr.symm))
    (mem_compl.mpr fun h => pr.symm ((hB.at_tag hr).mp h))
    (mem_compl.mpr fun h => qr.symm ((hC.at_tag hr).mp h)) ((hD.at_tag hr).mpr rfl)
    (mem_compl.mpr (off_mark_res hp hz ha zy)) (mem_compl.mpr zB) (mem_compl.mpr zC) zD
    (mem_compl.mpr (off_mark_res hp hx ha xy)) (off_compl xB) (off_compl xC) xD
    (off_compl (by simp)) (mem_compl.mpr yB) (off_compl yC) yD
    (off_compl (by simp)) (off_compl ((hB.at_tag hp).mpr rfl))
    (mem_compl.mpr fun h => pq ((hC.at_tag hp).mp h)) (fun h => pr ((hD.at_tag hp).mp h))
    (off_compl (by simp)) (off_compl (hB.sub ha)) (off_compl (hC.sub ha)) (hD.sub ha)

private lemma Frame.bare_agree (m : Frame S A P) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y)
    (sw : Side S W) (pW : p ∈ W) (qW : q ∉ W) (rW : r ∉ W)
    (xW : x ∈ W) (yW : y ∈ W) (aw : ∀ a ∈ A, a ∉ W)
    (v : rank S A P q x < rank S A P q y)
    (w : rank S A P r x < rank S A P r y) : False := by
  obtain ⟨a,ha,mark⟩ := m.hit p hp y hy
  obtain ⟨B,hB,xB,yB⟩ := SplitStrict.cross v
  obtain ⟨C,hC,xC,yC⟩ := SplitStrict.cross w
  exact four (p := p) (q := y) (a := x) (b := q) (c := r) (d := a)
    m.ok (tag_ne_res hp hy) sw hC.side.flip hB.side.flip mark
    pW (mem_compl.mpr fun h => pr ((hC.at_tag hp).mp h))
    (mem_compl.mpr fun h => pq ((hB.at_tag hp).mp h)) (by simp)
    yW (mem_compl.mpr yC) (mem_compl.mpr yB) (by simp)
    xW (off_compl xC) (off_compl xB) (off_mark_res hp hx ha xy)
    qW (mem_compl.mpr fun h => qr ((hC.at_tag hq).mp h))
    (off_compl ((hB.at_tag hq).mpr rfl)) (m.off_mark_tag hq hy ha pq.symm)
    rW (off_compl ((hC.at_tag hr).mpr rfl))
    (mem_compl.mpr fun h => qr.symm ((hB.at_tag hr).mp h)) (m.off_mark_tag hr hy ha pr.symm)
    (aw a ha) (off_compl (hC.sub ha)) (off_compl (hB.sub ha)) (by simp)

private lemma Frame.bare_opposite (m : Frame S A P) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y)
    (sw : Side S W) (pW : p ∈ W) (qW : q ∉ W) (rW : r ∉ W)
    (xW : x ∈ W) (yW : y ∈ W) (aw : ∀ a ∈ A, a ∉ W)
    (u : rank S A P p y < rank S A P p x)
    (w : rank S A P r x < rank S A P r y) : False := by
  obtain ⟨a,ha,mark⟩ := m.hit q hq x hx
  obtain ⟨B,hB,yB,xB⟩ := SplitStrict.cross u
  obtain ⟨C,hC,xC,yC⟩ := SplitStrict.cross w
  exact four (p := p) (q := y) (a := x) (b := q) (c := r) (d := a)
    m.ok (tag_ne_res hp hy) sw hC.side.flip mark.flip hB.side
    pW (mem_compl.mpr fun h => pr ((hC.at_tag hp).mp h))
    (mem_compl.mpr (m.off_mark_tag hp hx ha pq)) ((hB.at_tag hp).mpr rfl)
    yW (mem_compl.mpr yC) (mem_compl.mpr (off_mark_res hq hy ha xy.symm)) yB
    xW (off_compl xC) (off_compl (by simp)) xB
    qW (mem_compl.mpr fun h => qr ((hC.at_tag hq).mp h))
    (off_compl (by simp)) (fun h => pq.symm ((hB.at_tag hq).mp h))
    rW (off_compl ((hC.at_tag hr).mpr rfl))
    (mem_compl.mpr (m.off_mark_tag hr hx ha qr.symm)) (fun h => pr.symm ((hB.at_tag hr).mp h))
    (aw a ha) (off_compl (hC.sub ha)) (off_compl (by simp)) (hB.sub ha)

lemma Frame.no_bare (m : Frame S A P) (ht : t ∈ P) (hw : W ∈ tagged S A P t) :
    (W ∩ A).card = 1 := by
  obtain ⟨thin,tag,small⟩ := mem_filter.mp hw
  obtain ⟨sw,_,large,_⟩ := (SplitSharp.mem_thin.mp thin).1
  by_contra neq
  have void : W ∩ A = ∅ := card_eq_zero.mp (by omega)
  have aw : ∀ a ∈ A, a ∉ W := fun a ha wa =>
    notMem_empty a (void ▸ (mem_inter.mpr ⟨wa,ha⟩ : a ∈ W ∩ A))
  have many : 1 < (W \ P).card := by
    have h := card_sdiff_add_card_inter W P
    rw [tag,card_singleton] at h
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp many
  have keep {j : Fin n} (hj : j ∈ W \ P) : j ∈ res A P := by
    obtain ⟨jw,jp⟩ := mem_sdiff.mp hj
    exact mem_compl.mpr fun e => (mem_union.mp e).elim (fun ja => aw j ja jw) jp
  have xW := (mem_sdiff.mp hx).1
  have yW := (mem_sdiff.mp hy).1
  have tx := keep hx
  have ty := keep hy
  obtain ⟨q,hq,r,hr,qr⟩ := one_lt_card.mp
    (show 1 < (P.erase t).card by rw [card_erase_of_mem ht,m.fan.1]; decide)
  obtain ⟨qt,qp⟩ := mem_erase.mp hq
  obtain ⟨rt,rp⟩ := mem_erase.mp hr
  have test {a : Fin n} (ha : a ∈ P) : a ∈ W ↔ a = t := by
    rw [← mem_singleton,← tag,mem_inter,and_iff_left ha]
  have tw := (test ht).mpr rfl
  have qw := mt (test qp).mp qt
  have rw' := mt (test rp).mp rt
  have cmp {p : Fin n} (hp : p ∈ P) :
      rank S A P p x < rank S A P p y ∨ rank S A P p y < rank S A P p x :=
    lt_or_gt_of_ne fun e => xy (m.strict hp tx ty e)
  rcases cmp ht with u|u
  · rcases cmp qp with v|v
    · rcases cmp rp with w|w
      · exact m.bare_agree ht qp rp qt.symm rt.symm qr tx ty xy sw tw qw rw' xW yW aw v w
      exact m.bare_opposite ht qp rp qt.symm rt.symm qr ty tx xy.symm sw tw qw rw' yW xW aw u w
    exact m.bare_opposite ht rp qp rt.symm qt.symm qr.symm ty tx xy.symm sw tw rw' qw yW xW aw u v
  rcases cmp qp with v|v
  · exact m.bare_opposite ht rp qp rt.symm qt.symm qr.symm tx ty xy sw tw rw' qw xW yW aw u v
  rcases cmp rp with w|w
  · exact m.bare_opposite ht qp rp qt.symm rt.symm qr tx ty xy sw tw qw rw' xW yW aw u w
  exact m.bare_agree ht qp rp qt.symm rt.symm qr ty tx xy.symm sw tw qw rw' yW xW aw v w

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

structure Trio (P : Finset (Fin n)) (p q r : Fin n) : Prop where
  hp : p ∈ P
  hq : q ∈ P
  hr : r ∈ P
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r

lemma Trio.rot (h : Trio P p q r) : Trio P q r p :=
  ⟨h.hq,h.hr,h.hp,h.qr,h.pq.symm,h.pr.symm⟩

lemma Trio.rev (h : Trio P p q r) : Trio P p r q :=
  ⟨h.hp,h.hr,h.hq,h.pr,h.pq,h.qr.symm⟩

noncomputable def ltB (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (p x y : Fin n) :=
  decide (rank S A P p x < rank S A P p y)

noncomputable def vote (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (p q r x y : Fin n) :
    Votes := (ltB S A P p x y, ltB S A P q x y, ltB S A P r x y)

lemma Frame.lt_of (m : Frame S A P) (hp : p ∈ P)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y)
    (h : ltB S A P p x y = false) : rank S A P p y < rank S A P p x := by
  have ne : rank S A P p x ≠ rank S A P p y := fun h => xy (m.strict hp hx hy h)
  simp only [ltB,decide_eq_false_iff_not] at h
  omega

lemma Frame.legalAt (m : Frame S A P) (k : Trio P p q r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (hz : z ∈ res A P)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    legal (ltB S A P p x y) (ltB S A P p y z) (ltB S A P q x y) (ltB S A P q y z)
      (ltB S A P r x y) (ltB S A P r y z) := by
  intro u v w l
  have a : rank S A P q x < rank S A P q y := of_decide_eq_true u
  have b := m.lt_of k.hq hy hz yz v
  have c := m.lt_of k.hr hx hy xy w
  have d : rank S A P r y < rank S A P r z := of_decide_eq_true l
  have ne : rank S A P p z ≠ rank S A P p x := fun h => zx (m.strict k.hp hz hx h)
  have ney : rank S A P p y ≠ rank S A P p z := fun h => yz (m.strict k.hp hy hz h)
  simp only [ltB,decide_eq_false_iff_not,decide_eq_true_eq]
  rcases lt_or_gt_of_ne ne with e|e
  · have g : ¬ rank S A P p z < rank S A P p y :=
      fun v => m.cover k.hp k.hq k.hr k.pq k.pr k.qr hz hx hy zx v b a d c e
    omega
  have g : ¬ rank S A P p x < rank S A P p y :=
    fun v => m.cover k.hp k.hq k.hr k.pq k.pr k.qr hx hz hy zx.symm v a b c d e
  omega

lemma Frame.validAt (m : Frame S A P) (k : Trio P p q r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (hz : z ∈ res A P)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    valid (vote S A P p q r x y) (vote S A P p q r y z) :=
  ⟨m.legalAt k hx hy hz xy yz zx,m.legalAt k.rev hx hy hz xy yz zx,
    m.legalAt k.rot.rev hx hy hz xy yz zx,m.legalAt k.rot hx hy hz xy yz zx,
    m.legalAt k.rot.rot hx hy hz xy yz zx,m.legalAt k.rot.rot.rev hx hy hz xy yz zx⟩

lemma Frame.acyc (m : Frame S A P) (ht : t ∈ P)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y) (z : Fin n) :
    acyclic (ltB S A P t x y) (ltB S A P t y z) (ltB S A P t z x) = true := by
  have ne : rank S A P t x ≠ rank S A P t y := fun h => xy (m.strict ht hx hy h)
  simp [acyclic,ltB]
  omega

lemma Frame.valid_triple (m : Frame S A P) (k : Trio P p q r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (hz : z ∈ res A P)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    allowed (vote S A P p q r x y) (vote S A P p q r y z) (vote S A P p q r z x) :=
  ⟨⟨m.acyc k.hp hx hy xy z,m.acyc k.hq hx hy xy z,m.acyc k.hr hx hy xy z⟩,
   m.validAt k hx hy hz xy yz zx,m.validAt k hy hz hx yz zx xy,m.validAt k hz hx hy zx xy yz⟩

lemma Frame.swap (m : Frame S A P) (k : Trio P p q r)
    (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y) :
    vote S A P p q r y x = flipVotes (vote S A P p q r x y) := by
  have lt (t) (ht : t ∈ P) : ltB S A P t y x = !ltB S A P t x y := by
    have ne : rank S A P t x ≠ rank S A P t y := fun h => xy (m.strict ht hx hy h)
    rcases lt_or_gt_of_ne ne with a|a
    · simp [ltB,a,not_lt_of_ge a.le]
    simp [ltB,a,not_lt_of_ge a.le]
  exact congrArg₂ Prod.mk (lt p k.hp) (congrArg₂ Prod.mk (lt q k.hq) (lt r k.hr))

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

lemma Frame.pure (m : Frame S A P) (hw : W ∈ plain S A P)
    (s : W ⊆ res A P) : Setting S A P W W :=
  ⟨m.fan,m.ok,by have := m.ha; omega,(SplitSharp.mem_thin.mp (mem_filter.mp hw).1).1.1,
    s,Subset.refl _,fun t ht x hx y hy => m.sep t ht x (s hx) y (s hy)⟩

lemma Frame.last (m : Frame S A P) (k : Trio P p q r)
    (hw : W ∈ plain S A P) (xw : x ∈ W) (yw : y ∈ W) (zw : z ∈ W) (xz : x ≠ z)
    (a : rank S A P p x < rank S A P p y) (b : rank S A P p z < rank S A P p y)
    (c : rank S A P q x < rank S A P q y) (d : rank S A P q z < rank S A P q y)
    (e : rank S A P r x < rank S A P r y) (f : rank S A P r z < rank S A P r y) : False := by
  obtain ⟨B,v,xb,zb,yb⟩ := m.base.late a b
  obtain ⟨C,u,xc,zc,yc⟩ := m.base.late c d
  obtain ⟨D,l,xd,zd,yd⟩ := m.base.late e f
  have miss {t} (ht : t ∈ P) : t ∉ W :=
    fun h => notMem_empty _ (show t ∈ (∅ : Finset (Fin n)) by
      rw [← (mem_filter.mp hw).2]; exact mem_inter.mpr ⟨h,ht⟩)
  exact four m.ok xz (SplitSharp.mem_thin.mp (mem_filter.mp hw).1).1.1 v.side u.side l.side
    xw xb xc xd zw zb zc zd yw yb yc yd
    (miss k.hp) ((v.at_tag k.hp).mpr rfl) (fun h => k.pq ((u.at_tag k.hp).mp h))
      (fun h => k.pr ((l.at_tag k.hp).mp h))
    (miss k.hq) (fun h => k.pq ((v.at_tag k.hq).mp h).symm) ((u.at_tag k.hq).mpr rfl)
      (fun h => k.qr ((l.at_tag k.hq).mp h))
    (miss k.hr) (fun h => k.pr ((v.at_tag k.hr).mp h).symm) (fun h => k.qr ((u.at_tag k.hr).mp h).symm)
      ((l.at_tag k.hr).mpr rfl)


lemma Frame.safeAt (m : Frame S A P) (k : Trio P p q r)
    (hw : W ∈ plain S A P) (s : W ⊆ res A P)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    safe (vote S A P p q r x y) (vote S A P p q r y z) := by
  have hit {p q r} (j : Trio P p q r) :
      clash (ltB S A P p x y) (ltB S A P p y z) (ltB S A P q x y) (ltB S A P q y z)
        (ltB S A P r x y) (ltB S A P r y z) := by
    intro a b c d e f
    exact (m.pure hw s).clash j.hp j.hq j.hr j.pq j.pr j.qr y hy x hx z hz zx.symm
      (m.lt_of j.hp (s hx) (s hy) xy a) (of_decide_eq_true b)
      (m.lt_of j.hq (s hx) (s hy) xy c) (of_decide_eq_true d)
      (of_decide_eq_true e) (m.lt_of j.hr (s hy) (s hz) yz f)
  refine ⟨?_,hit k,hit k.rot,hit k.rot.rot⟩
  intro a b c d e f
  exact m.last k hw hx hy hz zx.symm (of_decide_eq_true a) (m.lt_of k.hp (s hy) (s hz) yz b)
    (of_decide_eq_true c) (m.lt_of k.hq (s hy) (s hz) yz d)
    (of_decide_eq_true e) (m.lt_of k.hr (s hy) (s hz) yz f)

lemma Frame.pattern (m : Frame S A P) (k : Trio P p q r)
    (hw : W ∈ plain S A P) (s : W ⊆ res A P)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    (mixed (vote S A P p q r x y) = true ∨ mixed (vote S A P p q r y z) = true ∨
      mixed (vote S A P p q r z x) = true) ∧
    (win (vote S A P p q r x y) = true →
      allYes (vote S A P p q r z x) = true ∧ allYes (flipVotes (vote S A P p q r y z)) = true) :=
  (finite_vote _ _ _ (m.valid_triple k (s hx) (s hy) (s hz) xy yz zx)).2
    (m.safeAt k hw s hx hy hz xy yz zx) (m.safeAt k hw s hy hz hx yz zx xy)
    (m.safeAt k hw s hz hx hy zx xy yz)

lemma Frame.before (m : Frame S A P) (hp : p ∈ P) (ha : a ∈ A) (hx : x ∈ res A P) :
    rank S A P p a < rank S A P p x := by
  refine m.base.earlier (B := insert p A)
    ⟨m.fan.2.2 p hp,subset_insert _ _,?_⟩ (mem_insert_of_mem ha) ?_
  · rw [insert_inter_of_mem hp,disjoint_iff_inter_eq_empty.mp m.fan.2.1]
    rfl
  intro h
  rcases mem_insert.mp h with e|u
  · exact mem_compl.mp hx (mem_union_right A (e.symm ▸ hp))
  exact mem_compl.mp hx (mem_union_left P u)

lemma Frame.varies (m : Frame S A P) (k : Trio P p q r)
    (hw : W ∈ plain S A P) (wa : a ∈ W) (ha : a ∈ A)
    (xw : x ∈ W) (yw : y ∈ W) (hx : x ∈ res A P) (hy : y ∈ res A P) (xy : x ≠ y) :
    mixed (vote S A P p q r x y) = true := by
  have bad {x y} (xw : x ∈ W) (yw : y ∈ W) (hx : x ∈ res A P) (hy : y ∈ res A P)
      (u : allYes (vote S A P p q r x y) = true) : False := by
    have ne : x ≠ a := fun e => mem_compl.mp hx (mem_union_left P (e.symm ▸ ha))
    simp only [allYes,vote,ltB,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at u
    exact m.last k hw xw yw wa ne u.1 (m.before k.hp ha hy)
      u.2.1 (m.before k.hq ha hy) u.2.2 (m.before k.hr ha hy)
  have neg := bad xw yw hx hy
  have neg' := bad yw xw hy hx
  rw [m.swap k hx hy xy] at neg'
  simp [mixed,Bool.eq_false_iff.mpr neg,Bool.eq_false_iff.mpr neg']

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

structure Charge (S : Finset (Finset (Fin n))) (A P : Finset (Fin n))
    (p q r x y : Fin n) (W : Finset (Fin n)) : Prop where
  hw : W ∈ plain S A P
  xw : x ∈ W
  yw : y ∈ W
  hx : x ∈ res A P
  hy : y ∈ res A P
  xy : x ≠ y
  votes : win (vote S A P p q r x y) = true

lemma spare (hw : W ∈ plain S A P) (s : ¬W ⊆ res A P) :
    ∃ a ∈ W, a ∈ A := by
  obtain ⟨a,aw,h⟩ := not_subset.mp s
  have u : a ∈ A ∪ P := by by_contra l; exact h (mem_compl.mpr l)
  exact ⟨a,aw,(mem_union.mp u).resolve_right (fun v => notMem_empty a
    (show a ∈ (∅ : Finset (Fin n)) by
      rw [← (mem_filter.mp hw).2]; exact mem_inter.mpr ⟨aw,v⟩))⟩

lemma Frame.charge (m : Frame S A P) (k : Trio P p q r) (hw : W ∈ plain S A P) :
    ∃ x y, Charge S A P p q r x y W := by
  have choose {x y} (xw : x ∈ W) (yw : y ∈ W) (hx : x ∈ res A P) (hy : y ∈ res A P)
      (xy : x ≠ y) (v : mixed (vote S A P p q r x y) = true) :
      ∃ i j, Charge S A P p q r i j W := by
    rcases alternatives _ v with w|w
    · exact ⟨x,y,hw,xw,yw,hx,hy,xy,w⟩
    rw [← m.swap k hx hy xy] at w
    exact ⟨y,x,hw,yw,xw,hy,hx,xy.symm,w⟩
  obtain ⟨row,f⟩ := SplitSharp.mem_thin.mp (mem_filter.mp hw).1
  have size := row.2.2.1
  by_cases s : W ⊆ res A P
  · obtain ⟨D,d,c⟩ := exists_subset_card_eq size
    obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp c
    have a : x ∈ W := d (by rw [e]; simp)
    have b : y ∈ W := d (by rw [e]; simp)
    have l : z ∈ W := d (by rw [e]; simp)
    rcases (m.pattern k hw s a b l xy yz xz.symm).1 with v|v|v
    · exact choose a b (s a) (s b) xy v
    · exact choose b l (s b) (s l) yz v
    exact choose l a (s l) (s a) xz.symm v
  obtain ⟨a,aw,ha⟩ := spare hw s
  have little : (W ∩ A).card ≤ 1 := by
    by_contra! u
    exact f ⟨u,fun h => False.elim (h.ne_empty (mem_filter.mp hw).2)⟩
  have eq : W \ A = W ∩ res A P := by
    ext x
    simp only [res,mem_inter,mem_sdiff,mem_compl,mem_union]
    have off : x ∈ W → x ∉ P := fun v l => notMem_empty x
      (show x ∈ (∅ : Finset (Fin n)) by
        rw [← (mem_filter.mp hw).2]; exact mem_inter.mpr ⟨v,l⟩)
    tauto
  have bound := card_sdiff_add_card_inter W A
  rw [eq] at bound
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (W ∩ res A P).card by omega)
  obtain ⟨xw,xr⟩ := mem_inter.mp hx
  obtain ⟨yw,yr⟩ := mem_inter.mp hy
  exact choose xw yw xr yr xy (m.varies k hw aw ha xw yw xr yr xy)

lemma Charge.head (h : Charge S A P p q r x y W) (m : Frame S A P) (k : Trio P p q r)
    (hz : z ∈ res A P) (yz : y ≠ z) (zx : z ≠ x) :
    mixed (vote S A P p q r y z) = false :=
  (finite_vote _ _ _ (m.valid_triple k h.hx h.hy hz h.xy yz zx)).1 h.votes

lemma Charge.diff (h : Charge S A P p q r x y W) (m : Frame S A P) (k : Trio P p q r)
    (zw : z ∈ W) (zx : z ≠ x) (zy : z ≠ y) :
    allYes (vote S A P p q r z x) = true ∧ allYes (vote S A P p q r z y) = true := by
  by_cases za : z ∈ A
  · have good {b} (hb : b ∈ res A P) : allYes (vote S A P p q r z b) = true := by
      simp [allYes,vote,ltB,m.before k.hp za hb,m.before k.hq za hb,m.before k.hr za hb]
    exact ⟨good h.hx,good h.hy⟩
  have zr : z ∈ res A P := by
    apply mem_compl.mpr
    intro u
    have v := (mem_union.mp u).resolve_left za
    exact notMem_empty z (show z ∈ (∅ : Finset (Fin n)) by
      rw [← (mem_filter.mp h.hw).2]; exact mem_inter.mpr ⟨zw,v⟩)
  by_cases s : W ⊆ res A P
  · rw [m.swap k h.hy zr zy.symm]
    exact (m.pattern k h.hw s h.xw h.yw zw h.xy zy.symm zx).2 h.votes
  obtain ⟨a,aw,ha⟩ := spare h.hw s
  have bad := m.varies k h.hw aw ha h.yw zw h.hy zr zy.symm
  rw [h.head m k zr zy.symm zx] at bad
  contradiction

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

lemma yes_iff : allYes (vote S A P p q r x y) = true ↔
    rank S A P p x < rank S A P p y ∧ rank S A P q x < rank S A P q y ∧
      rank S A P r x < rank S A P r y := by simp [vote,ltB,allYes,and_assoc]

lemma Charge.third (h : Charge S A P p q r x y W) (m : Frame S A P) (k : Trio P p q r) :
    ∃ z, W = {x,y,z} ∧
      allYes (vote S A P p q r z x) = true ∧ allYes (vote S A P p q r z y) = true := by
  have lo := (SplitSharp.mem_thin.mp (mem_filter.mp h.hw).1).1.2.2.1
  obtain ⟨z,zw,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset (Fin n)).card < W.card by simp [h.xy]; omega)
  simp only [mem_insert,mem_singleton,not_or] at out
  have e := h.diff m k zw out.1 out.2
  refine ⟨z,?_,e⟩
  apply Subset.antisymm _ (insert_subset_iff.mpr ⟨h.xw,
    insert_subset_iff.mpr ⟨h.yw,singleton_subset_iff.mpr zw⟩⟩)
  intro w hw
  by_contra bad
  simp only [mem_insert,mem_singleton,not_or] at bad
  obtain ⟨a,b,c⟩ := yes_iff.mp (h.diff m k hw bad.1 bad.2.1).1
  obtain ⟨u,v,l⟩ := yes_iff.mp e.1
  exact m.last k h.hw hw h.xw zw bad.2.2 a u b v c l

lemma Frame.separate (m : Frame S A P)
    (a : rank S A P p z < rank S A P p x) (b : rank S A P p z < rank S A P p y)
    (c : rank S A P p w < rank S A P p x) (d : rank S A P p w < rank S A P p y) :
    ∃ B, Cut S A P p B ∧ z ∈ B ∧ w ∈ B ∧ x ∉ B ∧ y ∉ B := by
  obtain ⟨B,u,zb,xb,yb⟩ := m.base.early a b
  obtain ⟨C,v,wc,xc,yc⟩ := m.base.early c d
  rcases m.base.nest u v with l|l
  · exact ⟨C,v,l zb,wc,xc,yc⟩
  exact ⟨B,u,zb,l wc,xb,yb⟩

lemma Charge.unique (h : Charge S A P p q r x y W) (m : Frame S A P)
    (k : Trio P p q r) (g : Charge S A P p q r x y V) : W = V := by
  obtain ⟨z,eq,u,v⟩ := h.third m k
  obtain ⟨w,es,gx,gy⟩ := g.third m k
  obtain ⟨a,b,_⟩ := yes_iff.mp u
  obtain ⟨c,d,_⟩ := yes_iff.mp v
  obtain ⟨i,j,_⟩ := yes_iff.mp gx
  obtain ⟨l,t,_⟩ := yes_iff.mp gy
  obtain ⟨B,s,zb,wb,xb,yb⟩ := m.separate a c i l
  obtain ⟨C,o,zc,wc,xc,yc⟩ := m.separate b d j t
  by_contra ne
  have zw : z ≠ w := fun e => ne (by rw [eq,es,e])
  have nzx : z ≠ x := by intro e; subst z; exact xb zb
  have nzy : z ≠ y := by intro e; subst z; exact yb zb
  have nwx : w ≠ x := by intro e; subst w; exact xb wb
  have nwy : w ≠ y := by intro e; subst w; exact yb wb
  have miss {t U} (ht : t ∈ P) (hu : U ∈ plain S A P) : t ∉ U :=
    fun ht' => notMem_empty t (show t ∈ (∅ : Finset (Fin n)) by
      rw [← (mem_filter.mp hu).2]; exact mem_inter.mpr ⟨ht',ht⟩)
  have out {x : Fin n} {W : Finset (Fin n)} (h : x ∈ W) : x ∉ Wᶜ := fun g => mem_compl.mp g h
  exact four (a := z) (b := w) (c := p) (d := q)
    m.ok h.xy (SplitSharp.mem_thin.mp (mem_filter.mp h.hw).1).1.1
    (SplitSharp.mem_thin.mp (mem_filter.mp g.hw).1).1.1 o.side.flip s.side.flip
    h.xw g.xw (mem_compl.mpr xc) (mem_compl.mpr xb)
    h.yw g.yw (mem_compl.mpr yc) (mem_compl.mpr yb)
    (by rw [eq]; simp) (by rw [es]; simp [nzx,nzy,zw]) (out zc) (out zb)
    (by rw [eq]; simp [nwx,nwy,zw.symm]) (by rw [es]; simp) (out wc) (out wb)
    (miss k.hp h.hw) (miss k.hp g.hw) (mem_compl.mpr (fun a => k.pq ((o.at_tag k.hp).mp a)))
      (out ((s.at_tag k.hp).mpr rfl))
    (miss k.hq h.hw) (miss k.hq g.hw) (out ((o.at_tag k.hq).mpr rfl))
      (mem_compl.mpr (fun a => k.pq ((s.at_tag k.hq).mp a).symm))

lemma Frame.plain_count (m : Frame S A P) : (plain S A P).card + 1 ≤ (res A P).card := by
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := card_eq_three.mp m.fan.1
  have k : Trio P p q r := ⟨by rw [eq]; simp,by rw [eq]; simp,by rw [eq]; simp,pq,pr,qr⟩
  let F := plain S A P
  have pick : ∀ W ∈ F, ∃ x y, Charge S A P p q r x y W := fun _ hw => m.charge k hw
  letI : Nonempty (Fin n) := ⟨p⟩
  choose! f g a using pick
  have uniq {W V} (hw : W ∈ F) (hv : V ∈ F) (e : g W = g V) : W = V := by
    have u := a W hw
    have v := a V hv
    rw [← e] at v
    by_cases ne : f V = f W
    · rw [ne] at v
      exact u.unique m k v
    have i := (winning _ v.votes).2
    rw [← m.swap k v.hx v.hy v.xy,u.head m k v.hx v.xy.symm ne] at i
    contradiction
  rcases F.eq_empty_or_nonempty with ht|⟨W,hw⟩
  · change F.card + 1 ≤ _
    rw [ht,card_empty]
    have := m.hk
    omega
  have u := a W hw
  have le : F.card ≤ ((res A P).erase (f W)).card := by
    refine card_le_card_of_injOn g ?_ (fun _ hv _ hb => uniq hv hb)
    intro V hv
    have v := a V hv
    refine mem_erase.mpr ⟨?_,v.hy⟩
    intro e
    rw [e] at v
    by_cases same : f V = g W
    · rw [same] at v
      have i := v.votes
      rw [m.swap k u.hx u.hy u.xy] at i
      have odd : ∀ a : Votes, win a = true → win (flipVotes a) = false := by decide +kernel
      rw [odd _ u.votes] at i
      contradiction
    have i := (winning _ u.votes).1
    rw [v.head m k u.hy u.xy (Ne.symm same)] at i
    contradiction
  rw [card_erase_of_mem u.hx] at le
  change F.card + 1 ≤ _
  have := m.hk
  omega

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w a b : Fin n}

/-- A fixed tag and marker can support only two residual labels. -/
private lemma Frame.marker_bound (m : Frame S A P) (ht : t ∈ P) (ha : a ∈ A)
    (sub : D ⊆ res A P) (rows : ∀ x ∈ D, Side S ({t,x,a} : Finset (Fin n))) :
    D.card ≤ 2 := by
  by_contra! big
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ D.card from big)
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp tc
  have hx : x ∈ D := ts (by rw [eq]; simp)
  have hy : y ∈ D := ts (by rw [eq]; simp)
  have hz : z ∈ D := ts (by rw [eq]; simp)
  obtain ⟨b,hb,bout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin n)).card < A.card by rw [card_singleton]; have := m.ha; omega)
  have ba : b ≠ a := fun e => bout (mem_singleton.mpr e)
  have ta := ne_of_mem_of_not_mem ht (disjoint_left.mp m.fan.2.1 ha)
  have bt := ne_of_mem_of_not_mem hb (disjoint_left.mp m.fan.2.1.symm ht)
  have na {u} (hu : u ∈ D) : u ∉ A := fun h => mem_compl.mp (sub hu) (mem_union_left P h)
  have nt {u} (hu : u ∈ D) : u ≠ t :=
    ne_of_mem_of_not_mem (sub hu) (fun h => mem_compl.mp h (mem_union_right A ht))
  have off {u v} (hu : u ∈ D) (uv : u ≠ v) : u ∉ ({t,v,a} : Finset (Fin n)) := by
    simp [nt hu,uv,(ne_of_mem_of_not_mem ha (na hu)).symm]
  have spare {u} (hu : u ∈ D) : b ∉ ({t,u,a} : Finset (Fin n)) := by
    simp [bt,ba,ne_of_mem_of_not_mem hb (na hu)]
  have outside {u} (hu : u ∈ D) : u ∉ insert t A := by simp [nt hu,na hu]
  exact four (p := t) (q := a) (a := x) (b := y) (c := z) (d := b)
    m.ok ta (rows x hx) (rows y hy) (rows z hz) (m.fan.2.2 t ht)
    (mem_insert_self _ _) (mem_insert_self _ _) (mem_insert_self _ _) (mem_insert_self _ _)
    (by simp) (by simp) (by simp) (mem_insert_of_mem ha)
    (by simp) (off hx xy) (off hx xz) (outside hx)
    (off hy xy.symm) (by simp) (off hy yz) (outside hy)
    (off hz xz.symm) (off hz yz.symm) (by simp) (outside hz)
    (spare hx) (spare hy) (spare hz) (mem_insert_of_mem hb)

private lemma tag_hit (hw : W ∈ tagged S A P t) (hx : x ∈ W ∩ res A P) :
    SyncFan.Hit S A P x t (W ∩ A) :=
  ⟨W,⟨(SplitSharp.mem_thin.mp (mem_filter.mp hw).1).1.1,(mem_filter.mp hw).2.1,rfl⟩,
    (mem_inter.mp hx).1⟩

private lemma Frame.tag_copy (m : Frame S A P) (ht : t ∈ P) (hw : W ∈ tagged S A P t)
    (wa : W ∩ A = {a}) (hx : x ∈ W ∩ res A P) : Side S ({t,x,a} : Finset (Fin n)) := by
  have h := (mem_inter.mp hx).2
  have xp : x ∉ P := fun k => mem_compl.mp h (mem_union_right A k)
  have xa : x ∉ A := fun k => mem_compl.mp h (mem_union_left P k)
  obtain ⟨b,hb,sb⟩ := m.hit t ht x h
  have hit : SyncFan.Hit S A P x t {b} := by
    refine ⟨_,⟨sb,?_,?_⟩,by simp⟩
    · simp only [insert_inter_of_mem ht,insert_inter_of_notMem xp,
        singleton_inter_of_notMem (disjoint_left.mp m.fan.2.1 hb),insert_empty_eq]
    rw [insert_inter_of_notMem (disjoint_left.mp m.fan.2.1.symm ht),
      insert_inter_of_notMem xa,singleton_inter_of_mem hb]
  have eq := SplitMarkers.hit_unique m.fan m.ok (Subset.refl A) h
    (tag_hit hw hx) hit (by rw [wa,card_singleton,card_singleton])
  have ab := singleton_inj.mp (wa.symm.trans eq)
  rw [ab]
  exact sb

private lemma Frame.tag_capacity (m : Frame S A P) (ht : t ∈ P)
    (hu : U ∈ tagged S A P t) (hv : V ∈ tagged S A P t) (eq : U ∩ A = V ∩ A) :
    (U ∩ res A P ∪ V ∩ res A P).card ≤ 2 := by
  obtain ⟨a,wa⟩ := card_eq_one.mp (m.no_bare ht hu)
  have ha := (mem_inter.mp (show a ∈ U ∩ A by rw [wa]; simp)).2
  apply m.marker_bound ht ha (union_subset inter_subset_right inter_subset_right)
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact m.tag_copy ht hu wa h
  exact m.tag_copy ht hv (eq.symm.trans wa) h

private lemma tag_parts (W A P : Finset (Fin n)) :
    W ∩ A ∪ W ∩ P ∪ W ∩ res A P = W := by
  rw [← inter_union_distrib_left,← inter_union_distrib_left]
  ext z
  simp only [res,mem_inter,mem_union,mem_compl]
  tauto

/-- Rows with the same number of residual labels have disjoint residual parts. -/
private lemma Frame.tag_pack (m : Frame S A P) (ht : t ∈ P)
    (F : Finset (Finset (Fin n))) (d : ℕ) (sub : F ⊆ tagged S A P t)
    (size : ∀ W ∈ F, (W ∩ res A P).card = d) : F.card * d ≤ (res A P).card := by
  let Y (W : Finset (Fin n)) := W ∩ res A P
  have dis : (F : Set (Finset (Fin n))).PairwiseDisjoint Y := by
    intro U hu V hv ne
    refine disjoint_left.mpr ?_
    intro x xu xv
    have h := sub hu
    have k := sub hv
    have eq := SplitMarkers.hit_unique m.fan m.ok (Subset.refl A) (mem_inter.mp xu).2
      (tag_hit h xu) (tag_hit k xv) ((m.no_bare ht h).trans (m.no_bare ht k).symm)
    have cap : (Y U ∪ Y V).card ≤ 2 := m.tag_capacity ht h k eq
    have lo : 0 < (Y U ∩ Y V).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xu,xv⟩⟩
    have num := card_union_add_card_inter (Y U) (Y V)
    have su : (Y U).card = d := size U hu
    have sv : (Y V).card = d := size V hv
    have same : Y U = Y V :=
      (eq_of_subset_of_card_le subset_union_left
        (show (Y U ∪ Y V).card ≤ (Y U).card by omega)).trans
      (eq_of_subset_of_card_le subset_union_right
        (show (Y U ∪ Y V).card ≤ (Y V).card by omega)).symm
    apply ne
    change U ∩ res A P = V ∩ res A P at same
    calc
      U = U ∩ A ∪ U ∩ P ∪ U ∩ res A P := (tag_parts U A P).symm
      _ = V ∩ A ∪ V ∩ P ∪ V ∩ res A P := by
        rw [eq,same,(mem_filter.mp h).2.1,(mem_filter.mp k).2.1]
      _ = V := tag_parts V A P
  have cover : F.biUnion Y ⊆ res A P := by
    intro x hx
    obtain ⟨W,_,hw⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hw).2
  have le := card_le_card cover
  rw [card_biUnion dis,sum_const_nat (show ∀ W ∈ F, (Y W).card = d from size)] at le
  exact le

lemma Frame.tags (m : Frame S A P) (ht : t ∈ P) :
    (tagged S A P t).card ≤ (res A P).card + (res A P).card / 2 := by
  let F := tagged S A P t
  let one (W : Finset (Fin n)) := (W ∩ res A P).card = 1
  have h := m.tag_pack ht (F.filter one) 1 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have k := m.tag_pack ht (F.filter fun W => ¬one W) 2 (filter_subset _ _) (by
    intro W hw
    obtain ⟨w,notone⟩ := mem_filter.mp hw
    change (W ∩ res A P).card ≠ 1 at notone
    have l := m.tag_capacity ht w w rfl
    rw [union_idempotent] at l
    have low := (SplitSharp.mem_thin.mp (mem_filter.mp w).1).1.2.2.1
    have num := card_sdiff_add_card_inter W (A ∪ P)
    rw [sdiff_eq_inter_compl,inter_union_distrib_left] at num
    have upper := card_union_le (W ∩ A) (W ∩ P)
    have ac := m.no_bare ht w
    have pc : (W ∩ P).card = 1 := by rw [(mem_filter.mp w).2.1,card_singleton]
    change (W ∩ (A ∪ P)ᶜ).card ≠ 1 at notone
    change (W ∩ (A ∪ P)ᶜ).card ≤ 2 at l
    change (W ∩ (A ∪ P)ᶜ).card = 2
    omega)
  have parts := card_filter_add_card_filter_not (s := F) one
  change F.card ≤ _
  omega

end SplitDense
namespace SplitDense
open Finset OP2807.Bridge SplitStrict
open scoped Classical
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}

lemma Frame.total (m : Frame S A P) :
    (SplitSharp.thin S A P).card + 1 ≤
      7 * (res A P).card + 3 * ((res A P).card / 2) := by
  let ends (t : Fin n) := (SplitSharp.thin S A P).filter (Cut S A P t)
  let bucket (t : Fin n) := tagged S A P t ∪ ends t
  have dim : (res A P).card + (A.card + 3) = n := by
    have e := card_compl_add_card (A ∪ P)
    rw [card_union_of_disjoint m.fan.2.1,m.fan.1,Fintype.card_fin] at e
    exact e
  -- At a fixed tag the cuts containing A are nested. Their possible
  -- sizes run from |A|+1 through n−3, giving one slot per residual.
  have chain (t) (ht : t ∈ P) : (ends t).card ≤ (res A P).card := by
    calc
      (ends t).card ≤ (Ico (A.card + 1) (A.card + 1 + (res A P).card)).card := by
        apply card_le_card_of_injOn Finset.card
        · intro W hW
          change W ∈ ends t at hW
          obtain ⟨hw,c⟩ := mem_filter.mp hW
          have sub : insert t A ⊆ W := insert_subset_iff.mpr ⟨(c.at_tag ht).mpr rfl,c.sub⟩
          have lo := card_le_card sub
          rw [card_insert_of_notMem (disjoint_left.mp m.fan.2.1.symm ht)] at lo
          have hi := (SplitSharp.mem_thin.mp hw).1.2.2.2
          exact mem_Ico.mpr ⟨lo,by omega⟩
        intro U hU V hV eq
        change U ∈ ends t at hU
        change V ∈ ends t at hV
        rcases m.base.nest (mem_filter.mp hU).2 (mem_filter.mp hV).2 with sub|sub
        · exact eq_of_subset_of_card_le sub eq.ge
        exact (eq_of_subset_of_card_le sub eq.le).symm
      _ = (res A P).card := by rw [Nat.card_Ico]; omega
  have cover : SplitSharp.thin S A P ⊆ plain S A P ∪ P.biUnion bucket := by
    intro W hW
    obtain ⟨row,light⟩ := SplitSharp.mem_thin.mp hW
    by_cases empty : W ∩ P = ∅
    · exact mem_union_left _ (mem_filter.mpr ⟨hW,empty⟩)
    have ne := nonempty_iff_ne_empty.mpr empty
    obtain ⟨t,tag⟩ := card_eq_one.mp (le_antisymm row.2.1 (card_pos.mpr ne))
    have ht : t ∈ P := (mem_inter.mp (show t ∈ W ∩ P by rw [tag]; simp)).2
    refine mem_union_right _ (mem_biUnion.mpr ⟨t,ht,?_⟩)
    by_cases small : (W ∩ A).card ≤ 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hW,tag,small⟩)
    have le : A.card ≤ (W ∩ A).card :=
      le_of_not_gt fun lt => light ⟨by omega,fun _ => lt⟩
    have inc : A ⊆ W := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right le)
    exact mem_union_right _ (mem_filter.mpr ⟨hW,row.1,inc,tag⟩)
  have bound : (P.biUnion bucket).card ≤
      3 * ((res A P).card + (res A P).card / 2 + (res A P).card) := by
    calc
      (P.biUnion bucket).card ≤ ∑ t ∈ P, (bucket t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ P, ((res A P).card + (res A P).card / 2 + (res A P).card) := by
        apply sum_le_sum
        intro t ht
        exact (card_union_le (tagged S A P t) (ends t)).trans
          (add_le_add (m.tags ht) (chain t ht))
      _ = _ := by rw [sum_const,smul_eq_mul,m.fan.1]
  have count := (card_le_card cover).trans (card_union_le _ _)
  have plain_bound := m.plain_count
  omega

end SplitDense

theorem two_weakly_compatible_strict_fan_thin_bound {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card)
    (zero : OP2807.Bridge.Side S ∅)
    (sep : ∀ t ∈ P, ∀ x ∈ (A ∪ P)ᶜ, ∀ y ∈ (A ∪ P)ᶜ, x ≠ y →
      ∃ B, OP2807.Bridge.Side S B ∧ A ⊆ B ∧ B ∩ P = {t} ∧ (x ∈ B ↔ y ∉ B))
    (hit : ∀ t ∈ P, ∀ x ∈ (A ∪ P)ᶜ, ∃ a ∈ A, OP2807.Bridge.Side S ({t,x,a} : Finset (Fin n))) :
    (SplitSharp.thin S A P).card + 1 ≤ 7 * (A ∪ P)ᶜ.card + 3 * ((A ∪ P)ᶜ.card / 2) ∧
    (SplitSharp.thin S A P).card ≤ (A ∪ P)ᶜ.card^2 + 4 * (A ∪ P)ᶜ.card + 2 := by
  have m : SplitDense.Frame S A P := by
    refine ⟨fan,ok,ha,hk,zero,?_,hit⟩
    intro t ht x hx y hy ne
    obtain ⟨B,b,s,e,c⟩ := sep t ht x hx y hy ne
    exact ⟨B,⟨b,s,e⟩,c⟩
  have u := m.total
  unfold SplitDense.res at u
  refine ⟨u,?_⟩
  generalize (A ∪ P)ᶜ.card = k at hk u ⊢
  by_cases big : k ≥ 5
  · have h : 5*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ big
    omega
  have small : k ≤ 4 := by omega
  interval_cases k <;> norm_num at u ⊢ <;> omega
