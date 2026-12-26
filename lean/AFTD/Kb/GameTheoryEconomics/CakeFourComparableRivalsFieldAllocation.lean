import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourBoundedDensityFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourAdjacentRunnerField
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourSeparatedRivalsCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourStockGuestFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_comparable_rivals_field_allocation

Topic: fair_division   Node: 180ca668a6d8

Provenance: helper lemma. OP-4191, IN-2741, session 10. See https://www.cs.toronto.edu/~nisarg/publication.html and state/campaigns/bounded_envy_free_two_intervals/session10e.md.

For any linearly ordered field K, let B and C be increasing bijections on K fixing zero and one. Suppose for some natural number M that on every subinterval of [0,1] the increment of either map is at most M times that of the other. The four agents with cumulative maps B, C and two copies of the identity admit a complete envy-free division of [0,1] into at most two intervals each. In detail, there is an ordered finite subdivision, with every interval assigned to one agent, at most two intervals assigned per agent, and the sum of the increments for each agent over its own intervals at least its sum over any other agent’s intervals.
-/

namespace CakeLift
open CakeDuet CakeSlide CakeBorder Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Board K} {B C : K ≃o K} {i j : Fin 4}
namespace Tilt

open Flags
variable {s : K}

def deficit (p : Board K) (F : K → K) (i j : Fin 4) : K :=
  p.P F+p.G F j - (p.J F+p.G F i)

/-- At a fixed position each of the three price movements can be marked
separately. At the first mark the largest of the three reaches the target. -/
def pulse (p : Board K) (F : K → K) (i j : Fin 4) (s : K) : K :=
  let q := tilt p i s
  max (p.P F-q.P F) (max (p.G F j-q.G F j) (q.G F i-p.G F i))

structure Marked (f : K → K) (z : K) : Prop where
  mono : Monotone f
  mark : ∃ s, 0 ≤ s ∧ f s = z

lemma up (F : K ≃o K) (x : K) {z : K} (hz : 0 < z) :
    Marked (fun s => F (x+s) - F x) z := by
  constructor
  · intro a b h
    exact sub_le_sub (F.monotone (add_le_add le_rfl h)) le_rfl
  let y := F.symm (F x+z)
  have eq : F y = F x + z := F.apply_symm_apply _
  have xy : x ≤ y := (F.le_iff_le).mp (by linarith only [eq,hz])
  refine ⟨y-x,sub_nonneg.mpr xy,?_⟩
  change F (x+(y-x)) - F x = z
  rw [show x+(y-x)=y by ring,eq]
  ring

lemma down (F : K ≃o K) (x : K) {z : K} (hz : 0 < z) :
    Marked (fun s => F x - F (x-s)) z := by
  constructor
  · intro a b h
    exact sub_le_sub le_rfl (F.monotone (sub_le_sub le_rfl h))
  let y := F.symm (F x-z)
  have eq : F y = F x - z := F.apply_symm_apply _
  have xy : y ≤ x := (F.le_iff_le).mp (by linarith only [eq,hz])
  refine ⟨x-y,sub_nonneg.mpr xy,?_⟩
  change F x - F (x-(x-y)) = z
  rw [show x-(x-y)=y by ring,eq]
  ring

lemma Marked.twice {f : K → K} {z : K} (h : Marked f z) :
    Marked (fun s => f (2*s)) z := by
  constructor
  · intro a b e
    exact h.mono (by linarith only [e] : 2*a ≤ 2*b)
  obtain ⟨r,p,q⟩ := h.mark
  refine ⟨r/2,by linarith only [p],?_⟩
  change f (2*(r/2)) = z
  rwa [show 2*(r/2)=r by ring]

lemma Marked.join {f g : K → K} {z : K} (u : Marked f z) (v : Marked g z) :
    Marked (fun s => max (f s) (g s)) z := by
  constructor
  · intro a b e
    exact max_le_max (u.mono e) (v.mono e)
  obtain ⟨x,l,a⟩ := u.mark
  obtain ⟨y,r,b⟩ := v.mark
  rcases le_total x y with h|h
  · have q : g x ≤ f x := (v.mono h).trans_eq (b.trans a.symm)
    exact ⟨x,l,(max_eq_left q).trans a⟩
  have q : f y ≤ g y := (u.mono h).trans_eq (a.trans b.symm)
  exact ⟨y,r,(max_eq_right q).trans b⟩

lemma pulseMark (p : Board K) (F : K ≃o K) (ij : OddPair i j)
    {z : K} (hz : 0 < z) : Marked (pulse p F i j) z := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : pulse p F 1 3 = (fun s =>
        max (F (p.e+2*s) - F p.e) (max (F p.b - F (p.b-s)) (F (p.d+s) - F p.d))) := by
      funext s
      change max (F p.f - F p.e - (F p.f - F (p.e+2*s)))
        (max (F p.b - F p.a - (F (p.b-s) - F p.a))
          (F (p.d+s) - F p.c - (F p.d - F p.c))) = _
      rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    rw [eq]
    exact (up F p.e hz).twice.join ((down F p.b hz).join (up F p.d hz))
  have eq : pulse p F 3 1 = (fun s =>
      max (F (p.e+s) - F p.e) (max (F (p.c+2*s) - F p.c) (F (p.b+s) - F p.b))) := by
    funext s
    change max (F p.f - F p.e - (F p.f - F (p.e+s)))
      (max (F p.d - F p.c - (F p.d - F (p.c+2*s)))
        (F (p.b+s) - F p.a - (F p.b - F p.a))) = _
    rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  rw [eq]
  exact (up F p.e hz).join ((up F p.c hz).twice.join (up F p.b hz))

lemma first (ij : OddPair i j)
    (hi : Both B C fun F => p.J F+p.G F i < p.P F+p.G F j) :
    ∃ s, 0 ≤ s ∧ (Both B C fun F => pulse p F i j s ≤ deficit p F i j) ∧
      (pulse p B i j s = deficit p B i j ∨ pulse p C i j s = deficit p C i j) := by
  have b : Marked (pulse p B i j) (deficit p B i j) :=
    pulseMark p B ij (sub_pos.mpr (hi _ (.inl rfl)))
  have c : Marked (pulse p C i j) (deficit p C i j) :=
    pulseMark p C ij (sub_pos.mpr (hi _ (.inr rfl)))
  obtain ⟨x,l,u⟩ := b.mark
  obtain ⟨y,r,v⟩ := c.mark
  rcases le_total x y with h|h
  · refine ⟨x,l,?_,.inl u⟩
    rintro F (rfl|rfl)
    exacts [u.le,(c.mono h).trans_eq v]
  refine ⟨y,r,?_,.inr v⟩
  rintro F (rfl|rfl)
  exacts [(b.mono h).trans_eq u,v.le]

lemma feasible (g : p.Good) (ij : OddPair i j) (sp : 0 ≤ s)
    (q : pulse p B i j s ≤ deficit p B i j)
    (hj : deficit p B i j ≤ p.G B j) (hp : deficit p B i j ≤ p.P B) :
    Flex (tilt p i s) i j := by
  have h := max_le_iff.mp q
  have ep : (tilt p i s).e ≤ p.f := by
    apply (B.le_iff_le).mp
    have r := h.1.trans hp
    have ef : (tilt p i s).f=p.f := by by_cases t : i=1 <;> simp [tilt,t]
    unfold Board.P at r
    rw [ef] at r
    change B p.f-B p.e-(B p.f-B (tilt p i s).e) ≤ B p.f-B p.e at r
    linarith only [r]
  have nj : 0 ≤ (tilt p i s).G B j := by
    have r := (max_le_iff.mp h.2).1.trans hj
    linarith only [r]
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change p.e+2*s ≤ p.f at ep
    change 0 ≤ B (p.b-s) - B p.a at nj
    have st := (B.le_iff_le).mp (sub_nonneg.mp nj)
    refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,g.whole,g.jlen,g.klen,g.llen,
      ?_,?_,?_,?_,?_,?_⟩
    all_goals simp +decide [tilt,Board.grant,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      linarith only [sp,st,ep,g.whole,g.three,g.two,g.one,g.zero]
  change p.e+s ≤ p.f at ep
  change 0 ≤ B p.d - B (p.c+2*s) at nj
  have st := (B.le_iff_le).mp (sub_nonneg.mp nj)
  refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,g.whole,g.jlen,g.klen,g.llen,
    ?_,?_,?_,?_,?_,?_⟩
  all_goals simp +decide [tilt,Board.grant,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    linarith only [sp,st,ep,g.whole,g.three,g.two,g.one,g.zero]

lemma prices {z : K} (p : Board K) (F : K ≃o K) (ij : OddPair i j) (sp : 0 ≤ s)
    (q : pulse p F i j s ≤ z) :
    let w := tilt p i s
    w.J F = p.J F ∧ w.S F = p.S F ∧ w.P F ≤ p.P F ∧ w.G F j ≤ p.G F j ∧
    p.G F i ≤ w.G F i ∧ w.Amax F ≤ p.Amax F + z := by
  have a := (max_le_iff.mp q).1
  have b := (max_le_iff.mp (max_le_iff.mp q).2).1
  have e0 : F p.e-F p.d ≤ p.Amax F := le_max_left (p.G F 0) (p.G F 2)
  have e2 : F p.c-F p.b ≤ p.Amax F := le_max_right (p.G F 0) (p.G F 2)
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have d := F.monotone (le_add_of_nonneg_right sp : p.d ≤ p.d+s)
    have r := F.monotone (sub_le_self p.b sp)
    have e := F.monotone (show p.e ≤ p.e+2*s by linarith only [sp])
    change F p.f-F p.e-(F p.f-F (p.e+2*s)) ≤ _ at a
    change F p.b-F p.a-(F (p.b-s)-F p.a) ≤ _ at b
    refine ⟨rfl,rfl,sub_le_sub le_rfl e,sub_le_sub r le_rfl,sub_le_sub d le_rfl,?_⟩
    apply max_le
    · change F (p.e+2*s)-F (p.d+s) ≤ _
      linarith only [a,e0,d]
    change F p.c-F (p.b-s) ≤ _
    linarith only [b,e2]
  have r := F.monotone (le_add_of_nonneg_right sp : p.b ≤ p.b+s)
  have c := F.monotone (show p.c ≤ p.c+2*s by linarith only [sp])
  have e := F.monotone (le_add_of_nonneg_right sp : p.e ≤ p.e+s)
  change F p.f-F p.e-(F p.f-F (p.e+s)) ≤ _ at a
  change F p.d-F p.c-(F p.d-F (p.c+2*s)) ≤ _ at b
  refine ⟨rfl,rfl,sub_le_sub le_rfl e,sub_le_sub le_rfl c,sub_le_sub r le_rfl,?_⟩
  apply max_le
  · change F (p.e+s)-F p.d ≤ _
    linarith only [a,e0]
  change F (p.c+2*s)-F (p.b+s) ≤ _
  linarith only [b,e2,r]

structure Shield (p : Board K) (i j : Fin 4) (F : K ≃o K) : Prop where
  js : p.J F ≤ p.S F
  low : p.S F + p.Amax F ≤ p.P F + p.G F j
  cap : p.J F + p.G F i + 2*p.S F ≤ 3*(p.P F + p.G F j)

lemma safe (g : p.Good) (ij : OddPair i j) (sp : 0 ≤ s) (F : K ≃o K)
    (st : p.J F < p.S F ∧ p.S F ≤ p.P F)
    (big : 5*pulse p F i j s < p.G F j - p.Amax F)
    (pos : 0 < deficit p F i j) (q : pulse p F i j s ≤ deficit p F i j) :
    Shield (tilt p i s) i j F := by
  obtain ⟨a,b,nonneg,_,_,e⟩ := prices p F ij sp (le_refl (pulse p F i j s))
  have u := max_le_iff.mp (le_refl (pulse p F i j s))
  obtain ⟨v,w⟩ := max_le_iff.mp u.2
  have z : 0 ≤ p.Amax F := (nz g F 0).trans (le_max_left _ _)
  have d : deficit p F i j = p.P F + p.G F j - (p.J F + p.G F i) := rfl
  constructor
  · exact a.trans_le (st.1.le.trans_eq b.symm)
  · linarith only [u.1,v,st.2,b,e,big,pos,q,nonneg]
  linarith only [a,b,u.1,v,w,st.2,big,pos,z,d,q,nonneg]

lemma reached (ij : OddPair i j) (sp : 0 ≤ s) (F : K ≃o K)
    (q : pulse p F i j s = deficit p F i j) :
    let w := tilt p i s
    w.P F + w.G F j ≤ w.J F + w.G F i := by
  obtain ⟨a,_,b,c,d,_⟩ := prices p F ij sp q.le
  change (tilt p i s).P F + (tilt p i s).G F j ≤ (tilt p i s).J F + (tilt p i s).G F i
  change max (p.P F-(tilt p i s).P F)
    (max (p.G F j-(tilt p i s).G F j) ((tilt p i s).G F i-p.G F i)) =
    p.P F+p.G F j-(p.J F+p.G F i) at q
  rcases max_choice (p.P F-(tilt p i s).P F)
      (max (p.G F j-(tilt p i s).G F j) ((tilt p i s).G F i-p.G F i)) with h|h
  · rw [h] at q
    linarith only [a,b,c,d,q]
  rw [h] at q
  rcases max_choice (p.G F j-(tilt p i s).G F j) ((tilt p i s).G F i-p.G F i) with m|m <;>
    rw [m] at q <;> linarith only [a,b,c,d,q]

lemma point {P R : Fee K} {k l u v w : Cut K}
    (raw : made B C P R k l u v w)
    (size : P id + price id u ≤ price id k + price id v ∧
      R id ≤ price id k + price id v ∧ price id l + price id w = price id k + price id v)
    (low : Both B C fun F => price F k + price F v ≤ P F + price F u ∧
      price F l + price F w ≤ P F + price F u)
    (pick : (R B ≤ P B + price B u ∧ P C + price C u ≤ R C) ∨
      (R C ≤ P C + price C u ∧ P B + price B u ≤ R B)) :
    Solved B C := by
  apply raw
  apply CakeBorder.choose
  · exact size
  have top (F : K ≃o K) (h : F=B ∨ F=C) (a : R F ≤ P F + price F u) :
      high (CakeBorder.card P R k l u v w F) 0 := by
    intro r
    fin_cases r
    exacts [le_rfl,a,(low F h).1,(low F h).2]
  have altTop (F : K ≃o K) (h : F=B ∨ F=C) (a : P F + price F u ≤ R F) :
      high (CakeBorder.card P R k l u v w F) 1 := by
    intro r
    fin_cases r
    exacts [a,le_rfl,(low F h).1.trans a,(low F h).2.trans a]
  rcases pick with h|h
  · exact .inl ⟨top B (.inl rfl) h.1,altTop C (.inr rfl) h.2⟩
  exact .inr ⟨top C (.inr rfl) h.1,altTop B (.inl rfl) h.2⟩

lemma mixed (g : Flex p i j) (ij : OddPair i j)
    (low : Both B C fun F => p.S F+p.Amax F ≤ p.P F+p.G F j)
    (b : p.P B+p.G B j ≤ p.J B+p.G B i)
    (c : p.J C+p.G C i ≤ p.P C+p.G C j) : Solved B C := by
  have cv : cover p.a p.e p.grant := by
    have h : cover p.a p.e ![(p.a,p.b),(p.b,p.c),(p.c,p.d),(p.d,p.e)] := by
      intro σ
      have z := (((tileOne (p.a,p.b) (σ 0) g.ab).join (tileOne (p.b,p.c) (σ 1) g.bc)).join
        (tileOne (p.c,p.d) (σ 2) g.cd)).join (tileOne (p.d,p.e) (σ 3) g.de)
      simpa [CakeDuet.box,Fin.sum_univ_four,add_assoc] using z
    exact switch h 3 2 1 0 (by decide)
  have raw : lineUp p.a p.e (p.grant i) (p.grant j) (p.grant 0) (p.grant 2) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact switch cv 3 1 0 2 (by decide)
    exact switch cv 1 3 0 2 (by decide)
  apply point (asMenu B C g.lay g.ef g.fh raw).1
  · simp only [base,other,id_eq,g.zero,g.two,g.main,g.klen,g.llen]
    exact ⟨by linarith only [g.keep,g.nonneg],by linarith only [g.jlen],trivial⟩
  · intro F mem
    simp only [grantValue]
    exact ⟨(add_le_add (le_max_left _ _) (le_max_left _ _)).trans (low F mem),
      (add_le_add (le_max_right _ _) (le_max_right _ _)).trans (low F mem)⟩
  right
  simp only [other,grantValue]
  exact ⟨c,b⟩

/-- The u grant is reserved for the retained main. Its width may be
smaller than those of the grants v and w on the two copy awards. -/
lemma combine {a b e f z h t : K} {k l u v w : Cut K}
    (ab : a ≤ b) (len : b-a=2*t)
    (keep : f-e+2*t+price id u ≤ 1/4+t)
    (vh : h-z=1/4-t) (lk : price id k=1/4) (ll : price id l=1/4)
    (lv : price id v=t) (lw : price id w=t)
    (raw : ∀ x, a ≤ x → x ≤ b → menu B C (plus b e f x) (minus a z h x) k l u v w)
    (low : Both B C fun F =>
      price F k + price F v ≤ F f-F e + price F u ∧
      price F l + price F w ≤ F f-F e + price F u ∧
      F h-F z ≤ F f-F e + price F u ∧ F f-F e + price F u ≤ F h-F z+(F b-F a)) :
    Solved B C := by
  let m : (K ≃o K) → K := fun F => F a + (F f-F e + (F b-F a) + price F u - (F h-F z))/2
  have inside : B a ≤ m B ∧ m B ≤ B b := by
    obtain ⟨_,_,r,q⟩ := low B (.inl rfl)
    unfold m
    constructor <;> linarith only [r,q,B.monotone ab]
  obtain ⟨x,ax,xb,o⟩ := meet B C a b (m B) (m C) ab (.inl inside.1) (.inl inside.2)
  apply point (raw _ ax xb).1
  · rw [lv,lw,lk,ll]
    simp only [plus,minus,id_eq]
    exact ⟨by linarith only [keep,len,ax],by linarith only [vh,len,xb],trivial⟩
  · intro F mem
    obtain ⟨r,q,_⟩ := low F mem
    simp only [plus]
    constructor <;> linarith only [r,q,F.monotone xb]
  rcases o with ⟨r,q⟩|⟨r,q⟩
  · right
    unfold m at r q
    simp only [plus,minus]
    constructor <;> linarith only [r,q]
  left
  unfold m at r q
  simp only [plus,minus]
  constructor <;> linarith only [r,q]

def tip (p : Board K) (F : K → K) := F (p.f+p.t) - F p.f

lemma fallback (g : Flex p i j) (ij : OddPair i j)
    (safeBoth : Both B C fun F => Shield p i j F)
    (past : Both B C fun F => p.P F+p.G F j+2*tip p F < p.J F+p.G F i) :
    Solved B C := by
  have fg : p.f ≤ p.f+p.t := by linarith only [g.nonneg]
  have gh : p.f+p.t ≤ p.h := by linarith only [g.width,g.jlen]
  have vh : p.h-(p.f+p.t)=1/4-p.t := by linarith only [g.jlen]
  have lw : price id (p.f,p.f+p.t) = p.t := by simp [price]
  have pay (F : K ≃o K) (mem : F=B ∨ F=C) (a b : K) (u v : Cut K)
      (eq : price F u = p.G F j) (ev : price F v ≤ p.Amax F) (h : p.G F i ≤ F b - F a) :
      price F p.k + price F v ≤ F p.f-F p.e + price F u ∧
      price F p.l + price F (p.f,p.f+p.t) ≤ F p.f-F p.e + price F u ∧
      F p.h-F (p.f+p.t) ≤ F p.f-F p.e + price F u ∧
      F p.f-F p.e + price F u ≤ F p.h-F (p.f+p.t)+(F b-F a) := by
    have r := safeBoth F mem
    have q := past F mem
    have z : 0 ≤ tip p F := sub_nonneg.mpr (F.monotone fg)
    have cheaper : p.S F + tip p F ≤ p.P F + p.G F j := by
      linarith only [q,r.cap]
    rw [eq]
    have alone : F p.h-F (p.f+p.t) = p.J F-tip p F := by
      unfold Board.J tip
      ring
    rw [alone]
    change price F p.k + price F v ≤ p.P F + p.G F j ∧
      price F p.l + tip p F ≤ p.P F + p.G F j ∧
      p.J F-tip p F ≤ p.P F + p.G F j ∧ p.P F + p.G F j ≤ p.J F-tip p F+(F b-F a)
    refine ⟨(add_le_add (le_max_left _ _) ev).trans r.low,
      (add_le_add (le_max_right _ _) le_rfl).trans cheaper,?_,?_⟩
    · linarith only [cheaper,z,r.js]
    linarith only [q,h,z]
  have zz : p.e-p.d=p.t := g.zero
  have tt : p.c-p.b=p.t := g.two
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have one : p.d-p.c=p.t := g.main
    have fit : p.f-p.e+2*p.t+price id (p.a,p.b) ≤ 1/4+p.t := by
      change p.f-p.e+2*p.t+(p.b-p.a) ≤ 1/4+p.t
      linarith only [g.whole,one,tt,zz,g.nonneg]
    apply combine (g.cd.trans g.de) (by linarith only [one,zz]) fit vh g.klen g.llen
      (show price id (p.b,p.c) = p.t from tt) lw
      (near B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
    intro F mem
    exact pay F mem p.c p.e (p.a,p.b) (p.b,p.c) rfl
      (le_max_right (p.G F 0) (p.G F 2)) (sub_le_sub (F.monotone g.de) le_rfl)
  have three : p.b-p.a=p.t := g.main
  have fit : p.f-p.e+2*p.t+price id (p.c,p.d) ≤ 1/4+p.t := by
    change p.f-p.e+2*p.t+(p.d-p.c) ≤ 1/4+p.t
    linarith only [g.whole,three,tt,zz,g.nonneg]
  apply combine (g.ab.trans g.bc) (by linarith only [three,tt]) fit vh g.klen g.llen
    (show price id (p.d,p.e) = p.t from zz) lw
    (far B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
  intro F mem
  exact pay F mem p.a p.c (p.c,p.d) (p.d,p.e) rfl
    (le_max_left (p.G F 0) (p.G F 2)) (sub_le_sub (F.monotone g.bc) le_rfl)

lemma finish (g : Flex p i j) (ij : OddPair i j)
    (safeBoth : Both B C fun F => Shield p i j F)
    (b : p.P B+p.G B j ≤ p.J B+p.G B i) : Solved B C := by
  have low : Both B C fun F => p.S F+p.Amax F ≤ p.P F+p.G F j :=
    fun F h => (safeBoth F h).low
  by_cases c : p.J C+p.G C i ≤ p.P C+p.G C j
  · exact mixed g ij low b c
  by_cases u : p.J B+p.G B i ≤ p.P B+p.G B j + 2*tip p B
  · exact flexBorder g ij low b u
  by_cases v : p.J C+p.G C i ≤ p.P C+p.G C j + 2*tip p C
  · exact reverseRivals (flexBorder g ij (swapBoth low) (le_of_not_ge c) v)
  apply fallback g ij safeBoth
  rintro F (rfl|rfl)
  exacts [lt_of_not_ge u,lt_of_not_ge v]

end Tilt
end
end CakeLift

namespace CakeLift.Donate
open CakeDuet CakeSlide CakeBorder EvenMove Contest
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Board K} {B C : K ≃o K} {i j x y : Fin 4} {u : K}

/-- In the first layout both odd grants meet the short award on their
right. Only the odd grants, P, J and the two outside mains are used here. -/
def edges (p : Board K) (u : K) : Board K :=
  {p with b := p.b-u, d := p.d-u, e := p.d-u, t := p.t-u}

def middle (p : Board K) (u : K) : Fee K := fun F => F (p.b+u) - F (p.b-u)

lemma edgePrice (p : Board K) (u : K) (F : K → K) (hi : i=1 ∨ i=3) :
    (edges p u).G F i = price F (bits p 0 u i) := by
  rcases hi with rfl|rfl <;> rfl

lemma ready (g : p.Good) (l : 0 ≤ u) (st : Flags.Start p B C)
    (ij : OddPair i j)
    (back : Both B C fun F => p.J F + price F (bits p 0 u j) ≤ shortVal p F 0 u)
    (hit : ∃ F : K ≃o K, (F=B ∨ F=C) ∧ shortVal p F 0 u ≤ p.S F + price F (bits p 0 u i)) :
    Ready (edges p u) i j (middle p u) B C := by
  constructor
  · intro F f
    refine ⟨(st F f).2.trans ?_,?_,?_⟩
    · exact sub_le_sub_left (F.monotone ((sub_le_self p.d l).trans g.de)) _
    · exact sub_nonneg.mpr (F.monotone (show p.b-u ≤ p.b+u by linarith only [l]))
    rw [edgePrice p u F (Flags.pairLeft (Flags.pairFlip ij))]
    exact back F f
  obtain ⟨F,mem,h⟩ := hit
  rw [← edgePrice p u F (Flags.pairLeft ij)] at h
  rcases mem with e|e <;> subst F
  · exact .inl h
  exact .inr h

/-- The donated suffix fits next to a part of the short award. -/
def Joins (p : Board K) (u : K) (j : Fin 4) (r s : Cut K) : Prop :=
  ∃ v w : Cut K, Inner p v w r (bits p 0 u j) (bits p 0 u 2) ∧
    price id v + price id w ≤ 1/4 + (p.t-u) ∧ price id r ≤ p.t-u ∧ s.1 ≤ s.2 ∧
    ∀ F : K → K, price F v + price F w = shortVal p F 0 u + price F s

lemma joinOne (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t)
    {z : K} (lz : p.c ≤ z) (zr : z ≤ p.d-u) :
    Joins p u 3 (p.c,z) (z,p.d-u) := by
  refine ⟨(p.b-u,p.b+u),(z,p.f),?_,?_,?_,zr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b-u) (σ 2) (by
      change p.a ≤ p.b-u
      linarith only [g.three,r])
    have t1 := t0.join (tileOne (p.b-u,p.b+u) (σ 0) (by
      change p.b-u ≤ p.b+u
      linarith only [l]))
    have t2 := t1.join (tileOne (p.b+u,p.c) (σ 3) (by
      change p.b+u ≤ p.c
      linarith only [g.two,r]))
    have t3 := t2.join (tileOne (p.c,z) (σ 1) lz)
    have t4 := t3.join (tileOne (z,p.f) (σ 0)
      (zr.trans ((sub_le_self p.d l).trans (g.de.trans g.ef))))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    change Tiles p.a p.h ({(σ 0,p.b-u,p.b+u)}+{(σ 0,z,p.f)}+{(σ 1,p.c,z)}+
      {(σ 2,p.a,p.b-u)}+{(σ 2,p.f,p.h)}+{(σ 3,p.b+u,p.c)})
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith only [g.whole,g.three,g.two,lz,r]
  · simp only [price,id_eq]
    linarith only [zr,g.one]
  intro F
  change F (p.b+u)-F (p.b-u) + (F p.f-F z) =
    F p.f-F (p.d-u) + (F (p.b+u)-F (p.b-u)) + (F (p.d-u)-F z)
  ring

lemma joinThree (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t)
    {z : K} (lz : p.a ≤ z) (zr : z ≤ p.b-u) :
    Joins p u 1 (p.a,z) (z,p.b-u) := by
  refine ⟨(z,p.b+u),(p.d-u,p.f),?_,?_,?_,zr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,z) (σ 1) lz
    have t1 := t0.join (tileOne (z,p.b+u) (σ 0) (by
      change z ≤ p.b+u
      linarith only [zr,l]))
    have t2 := t1.join (tileOne (p.b+u,p.c) (σ 3) (by
      change p.b+u ≤ p.c
      linarith only [g.two,r]))
    have t3 := t2.join (tileOne (p.c,p.d-u) (σ 2) (by
      change p.c ≤ p.d-u
      linarith only [g.one,r]))
    have t4 := t3.join (tileOne (p.d-u,p.f) (σ 0) ((sub_le_self p.d l).trans (g.de.trans g.ef)))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    change Tiles p.a p.h ({(σ 0,z,p.b+u)}+{(σ 0,p.d-u,p.f)}+{(σ 1,p.a,z)}+
      {(σ 2,p.c,p.d-u)}+{(σ 2,p.f,p.h)}+{(σ 3,p.b+u,p.c)})
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith only [g.whole,g.three,g.two,g.one,lz,r]
  · simp only [price,id_eq]
    linarith only [zr,g.three]
  intro F
  change F (p.b+u)-F z + (F p.f-F (p.d-u)) =
    F p.f-F (p.d-u) + (F (p.b+u)-F (p.b-u)) + (F (p.b-u)-F z)
  ring

lemma deliver (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) (jo : j=1 ∨ j=3)
    (low : Both B C fun F => p.S F + price F (bits p 0 u 2) ≤ shortVal p F 0 u)
    (back : Both B C fun F => p.J F + price F (bits p 0 u j) ≤ shortVal p F 0 u)
    {v w : Cut K} (pick : Accept (edges p u) (middle p u) B C v w)
    (joins : Joins p u j v w) : Solved B C := by
  obtain ⟨a,b,inside,hsize,hv,hw,cost⟩ := joins
  obtain ⟨bc,cb⟩ := pick
  change p.S B + price B v ≤ shortVal p B 0 u + price B w at bc
  change shortVal p C 0 u + price C w ≤ p.S C + price C v at cb
  have ge (F : K ≃o K) : shortVal p F 0 u ≤ shortVal p F 0 u + price F w :=
    le_add_of_nonneg_right (sub_nonneg.mpr (F.monotone hw))
  have width := (EvenMove.lengths (p:=p) (u:=u) (x:=0) g r (.inl rfl)).2
  have jwidth := width j (by rcases jo with rfl|rfl <;> decide)
  have ywidth := width 2 (by decide)
  apply Contest.finish (Flags.moveWide g false l r) B C a b v (bits p 0 u j) (bits p 0 u 2)
    inside hsize hv jwidth ywidth
  · exact bc.trans_eq (cost B).symm
  · exact ((back B (.inl rfl)).trans (ge B)).trans_eq (cost B).symm
  · exact ((low B (.inl rfl)).trans (ge B)).trans_eq (cost B).symm
  · exact (cost C).trans_le cb
  · exact ((back C (.inr rfl)).trans (ge C)).trans cb
  exact ((low C (.inr rfl)).trans (ge C)).trans cb

lemma eitherOrder (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) (jo : j=1 ∨ j=3)
    (low : Both B C fun F => p.S F + price F (bits p 0 u 2) ≤ shortVal p F 0 u)
    (back : Both B C fun F => p.J F + price F (bits p 0 u j) ≤ shortVal p F 0 u)
    {v w : Cut K}
    (pick : Accept (edges p u) (middle p u) B C v w ∨ Accept (edges p u) (middle p u) C B v w)
    (joins : Joins p u j v w) : Solved B C := by
  rcases pick with h|h
  · exact deliver g l r jo low back h joins
  exact reverseRivals (deliver g l r jo (Flags.swapBoth low) (Flags.swapBoth back) h joins)

lemma atZero (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) (st : Flags.Start p B C)
    (ij : OddPair i j)
    (low : Both B C fun F => p.S F + price F (bits p 0 u 2) ≤ shortVal p F 0 u)
    (back : Both B C fun F => p.J F + price F (bits p 0 u j) ≤ shortVal p F 0 u)
    (hit : ∃ F : K ≃o K, (F=B ∨ F=C) ∧ shortVal p F 0 u ≤ p.S F + price F (bits p 0 u i)) :
    Solved B C := by
  have h := ready g l st ij back hit
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have len : p.c ≤ p.d-u := by linarith only [g.one,r]
    obtain ⟨z,lz,zr,pick⟩ := rightMark h len (fun _ => rfl)
    exact eitherOrder g l r (.inr rfl) low back pick (joinOne g l r lz zr)
  have len : p.a ≤ p.b-u := by linarith only [g.three,r]
  obtain ⟨z,lz,zr,pick⟩ := rightMark h len (fun _ => rfl)
  exact eitherOrder g l r (.inl rfl) low back pick (joinThree g l r lz zr)

/-- In the second layout grant 2 simply widens. -/
def spread (p : Board K) (u : K) : Board K :=
  {p with b := p.b-u, c := p.c+u, e := p.e-u, t := p.t-u}

lemma spreadWide (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) : (spread p u).Wide := by
  refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,?_,?_,?_,?_,g.whole,g.jlen,g.klen,g.llen,?_⟩
  all_goals simp only [spread] <;> linarith only [l,r,g.ef,g.whole,g.three,g.two,g.one,g.zero]

lemma spreadPrice (p : Board K) (u : K) (F : K → K) (i : Fin 4) :
    (spread p u).G F i = price F (bits p 2 u i) := by
  fin_cases i <;> rfl

lemma atTwo (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) (st : Flags.Start p B C)
    (ij : OddPair i j)
    (low : Both B C fun F => p.S F + price F (bits p 2 u 0) ≤ shortVal p F 2 u)
    (back : Both B C fun F => p.J F + price F (bits p 2 u j) ≤ shortVal p F 2 u)
    (hit : ∃ F : K ≃o K, (F=B ∨ F=C) ∧ shortVal p F 2 u ≤ p.S F + price F (bits p 2 u i)) :
    Solved B C := by
  apply wideContest (spreadWide g l r) ij
  · intro F f
    exact ⟨(st F f).1.le,(st F f).2.trans
      (sub_le_sub_left (F.monotone (sub_le_self p.e l)) _)⟩
  · intro F f
    rw [spreadPrice p u F j]
    exact back F f
  · intro F f
    exact low F f
  obtain ⟨F,mem,h⟩ := hit
  rw [← spreadPrice p u F i] at h
  rcases mem with e|e <;> subst F
  · exact .inl h
  exact .inr h

lemma contest (g : p.Good) (l : 0 ≤ u) (r : u ≤ p.t) (st : Flags.Start p B C)
    (ij : OddPair i j) (xy : x=0 ∧ y=2 ∨ x=2 ∧ y=0)
    (low : Both B C fun F => p.S F + price F (bits p x u y) ≤ shortVal p F x u)
    (back : Both B C fun F => p.J F + price F (bits p x u j) ≤ shortVal p F x u)
    (hit : ∃ F : K ≃o K, (F=B ∨ F=C) ∧ shortVal p F x u ≤ p.S F + price F (bits p x u i)) :
    CakeBorder.Solved B C := by
  rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atZero g l r st ij low back hit
  exact atTwo g l r st ij low back hit

end
end CakeLift.Donate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
namespace CakeLift
namespace Mutual
open CakeDuet CakeSlide CakeBorder Finset Flags EvenMove
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Board K} {B C : K ≃o K} {i j x y : Fin 4} {δ u s t : K} {M : ℕ}

def Paired (B C : K ≃o K) (M : ℕ) := ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
    B y-B x ≤ M*(C y-C x) ∧ C y-C x ≤ M*(B y-B x)

lemma Paired.swap (h : Paired B C M) : Paired C B M :=
  fun x y a b c => (h x y a b c).symm

structure Hard (p : Board K) (B C : K ≃o K) (M : ℕ) : Prop where
  good : p.Good
  cmp : Paired B C M
  start : Start p B C
  bad : ¬ CakeBorder.Solved B C

lemma Hard.flip (u : Hard p B C M) : Hard p C B M :=
  ⟨u.good,u.cmp.swap,swapBoth u.start,fun h => u.bad (reverseRivals h)⟩

def FeeAt (p : Board K) (x : Fin 4) (F : K ≃o K) (u : K) :=
  shortVal p F x u - (p.P F + p.G F x)

def shrink (p : Board K) (x r : Fin 4) (F : K ≃o K) (u : K) :=
  p.G F r - price F (bits p x u r)

lemma costs (l : 0 ≤ u) (ex : x=0 ∨ x=2) (F : K ≃o K) :
    0 ≤ FeeAt p x F u ∧ ∀ k, x≠k → 0 ≤ shrink p x k F u ∧ shrink p x k F u ≤ FeeAt p x F u := by
  have a := F.monotone (sub_le_self p.b l)
  rcases ex with rfl|rfl
  · have b := F.monotone (sub_le_self p.d l)
    have c := F.monotone (le_add_of_nonneg_right l : p.b ≤ p.b+u)
    constructor
    · simp [FeeAt,shortVal,start,bits,Board.P,Board.G,price]
      linarith [a,b,c]
    intro k ne
    fin_cases k <;> first
      | exact False.elim (ne rfl)
      | constructor <;> simp +decide [FeeAt,shrink,shortVal,start,bits,Board.P,Board.G,price,Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith only [a,b,c,l]
  have b := F.monotone (sub_le_self p.e l)
  have c := F.monotone (le_add_of_nonneg_right l : p.c ≤ p.c+u)
  constructor
  · simp +decide [FeeAt,shortVal,start,bits,Board.P,Board.G,price,Matrix.cons_val_two]
    linarith [a,b,c]
  intro k ne
  fin_cases k <;> first
    | exact False.elim (ne rfl)
    | constructor <;> simp +decide [FeeAt,shrink,shortVal,start,bits,Board.P,Board.G,price,Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith only [a,b,c,l]

def Tick (f : K → K) (n : ℕ) : Prop := Monotone f ∧ f 0=0 ∧
  ∀ a b d, a ≤ b → 0 < d → ∃ z, a ≤ z ∧ z ≤ b ∧ f z ≤ f a+d ∧
    (z=b ∨ d ≤ (n:K)*(f z-f a))

lemma tickL (F : K ≃o K) (a k : K) (hk : 0 < k) :
    Tick (fun s => F a - F (a-k*s)) 1 := by
  have v : Monotone (fun s => F a-F (a-k*s)) :=
    fun _ _ h => sub_le_sub_left (F.monotone
      (sub_le_sub_left (mul_le_mul_of_nonneg_left h hk.le) _)) _
  refine ⟨v,by simp,?_⟩
  intro x y d xy dp
  by_cases h : F a-F (a-k*y) ≤ F a-F (a-k*x)+d
  · exact ⟨y,xy,le_rfl,h,Or.inl rfl⟩
  let z := (a-F.symm (F (a-k*x)-d))/k
  have w : F (a-k*z) = F (a-k*x)-d := by
    unfold z
    rw [mul_div_cancel₀ _ hk.ne',sub_sub_cancel,F.apply_symm_apply]
  have t : F a-F (a-k*z) = F a-F (a-k*x)+d := by linarith
  refine ⟨z,le_of_not_gt (fun h' => ?_),le_of_not_gt (fun h' => ?_),t.le,.inr ?_⟩
  · have l : F a-F (a-k*z) ≤ F a-F (a-k*x) := v h'.le
    linarith
  · have l : F a-F (a-k*y) ≤ F a-F (a-k*z) := v h'.le
    linarith
  simp only [Nat.cast_one,one_mul]
  linarith

lemma tickR (F : K ≃o K) (a : K) :
    Tick (fun s => F (a+s)-F a) 1 := by
  refine ⟨fun _ _ h => sub_le_sub (F.monotone (add_le_add le_rfl h)) le_rfl,by simp,?_⟩
  intro x y d xy dp
  by_cases h : F (a+y)-F a ≤ F (a+x)-F a+d
  · exact ⟨y,xy,le_rfl,h,Or.inl rfl⟩
  let z := F.symm (F (a+x)+d)-a
  have w : F (a+z)=F (a+x)+d := by simp [z]
  have q : a+x ≤ a+z := F.le_iff_le.mp (by linarith)
  have t : a+z ≤ a+y := F.le_iff_le.mp (by linarith)
  refine ⟨z,by linarith,by linarith,by linarith,.inr ?_⟩
  simp only [Nat.cast_one,one_mul]
  linarith

lemma Tick.add {f h : K → K} {n : ℕ} (v : Tick f n) (w : Tick h n) :
    Tick (fun t => f t+h t) (2*n) := by
  refine ⟨fun a b ab => add_le_add (v.1 ab) (w.1 ab),by simp only [v.2.1,w.2.1,add_zero],?_⟩
  intro a b d ab dp
  obtain ⟨x,l,r,e,t⟩ := v.2.2 a b (d/2) ab (by positivity)
  obtain ⟨y,L,R,E,T⟩ := w.2.2 a b (d/2) ab (by positivity)
  have N : (0:K) ≤ n := Nat.cast_nonneg _
  rcases le_total x y with u|u
  · refine ⟨x,l,r,by linarith only [e,E,w.1 u],?_⟩
    rcases t with t|t
    · exact .inl t
    right
    push_cast
    linarith only [t,mul_le_mul_of_nonneg_left (w.1 l) N]
  refine ⟨y,L,R,by linarith only [e,E,v.1 u],?_⟩
  rcases T with T|T
  · exact .inl T
  right
  push_cast
  linarith only [T,mul_le_mul_of_nonneg_left (v.1 L) N]

lemma stepL (F : K ≃o K) (a : K) : Tick (fun s => F a-F (a-s)) 1 := by
  simpa using tickL F a 1 zero_lt_one

lemma tickZero : Tick (fun _ : K => (0:K)) 1 :=
  ⟨fun _ _ _ => le_rfl,rfl,fun _ b _ h u => ⟨b,h,le_rfl,by linarith,Or.inl rfl⟩⟩

lemma feeTick (p : Board K) (ex : x=0 ∨ x=2) (F : K ≃o K) : Tick (FeeAt p x F) 4 := by
  rcases ex with rfl|rfl
  · convert ((stepL F p.b).add (tickR F p.b)).add ((stepL F p.d).add tickZero) using 1
    funext u
    simp [FeeAt,shortVal,bits,Board.G,Board.P,start,price]
    ring
  convert ((stepL F p.b).add (tickR F p.c)).add ((stepL F p.e).add tickZero) using 1
  funext u
  simp +decide [FeeAt,shortVal,bits,Board.G,Board.P,start,price,Matrix.cons_val_two]
  ring

lemma feeCmp (g : p.Good) (h : Paired B C M) (l : 0 ≤ u) (t : u ≤ p.t) (ex : x=0 ∨ x=2) :
    FeeAt p x B u ≤ M * FeeAt p x C u := by
  have b := g.lo.trans g.ab
  have c := b.trans g.bc
  have e := g.ef.trans (fn g)
  have d := g.de.trans e
  have v := (h (p.b-u) p.b (by linarith only [g.lo,g.three,t]) (sub_le_self _ l)
    (g.bc.trans (g.cd.trans d))).1
  rcases ex with rfl|rfl
  · have w := (h p.b (p.b+u) b (le_add_of_nonneg_right l)
      (by linarith only [g.two,t,g.cd,d])).1
    have z := (h (p.d-u) p.d (by linarith only [g.one,t,c]) (sub_le_self _ l) d).1
    simp [FeeAt,shortVal,bits,Board.G,Board.P,start,price]
    linarith only [v,w,z]
  have w := (h p.c (p.c+u) c (le_add_of_nonneg_right l)
    (by linarith only [g.one,t,d])).1
  have z := (h (p.e-u) p.e (by linarith only [g.zero,t,c,g.cd]) (sub_le_self _ l) e).1
  simp +decide [FeeAt,shortVal,bits,Board.G,Board.P,start,price,Matrix.cons_val_two]
  linarith only [v,w,z]

lemma zeroPrice (g : p.Good) (ex : x=0 ∨ x=2) (k : Fin 4) (ne : x≠k) (F : K ≃o K) :
    price F (bits p x p.t k) = 0 := by
  have b : p.b-p.t=p.a := by linarith only [g.three]
  have c : p.b+p.t=p.c := by linarith only [g.two]
  have d : p.d-p.t=p.c := by linarith only [g.one]
  have e : p.c+p.t=p.d := by linarith only [g.one]
  have f : p.e-p.t=p.d := by linarith only [g.zero]
  rcases ex with rfl|rfl <;> fin_cases k <;>
    first | exact False.elim (ne rfl) | simp +decide [bits,price,b,c,d,e,f]

lemma Hard.cmpLag (z : Hard p B C M) (ex : x=0 ∨ x=2)
    (all : x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j) :
    p.lag B x y i j ≤ 8*(M:K)*max 0 (p.lag C x y i j) := by
  let D := max 0 (p.lag C x y i j)
  have pos : 0 ≤ D := le_max_left _ _
  have xy := all.1
  have xi := all.2.1
  have xj := all.2.2.1
  have ⟨u,l,r,pay,done⟩ : ∃ u, 0 ≤ u ∧ u ≤ p.t ∧ FeeAt p x C u ≤ 4*D ∧
      (u=p.t ∨ D ≤ FeeAt p x C u) := by
    have v := feeTick p ex C
    rcases pos.eq_or_lt with e|e
    · exact ⟨0,le_rfl,bv z.good,by rw [v.2.1]; linarith,Or.inr (by rw [v.2.1]; exact e.ge)⟩
    obtain ⟨w,l,r,h,k⟩ := v.2.2 0 p.t (4*D) (bv z.good) (by positivity)
    rw [v.2.1,zero_add] at h
    refine ⟨w,l,r,h,k.imp_right ?_⟩
    intro q
    rw [v.2.1,sub_zero] at q
    norm_num at q
    linarith
  have no := rejected z.good l r z.bad ex all
  obtain ⟨len,eq⟩ := lengths z.good r ex
  unfold scores at no
  rw [show p.J id=1/4 from z.good.jlen,z.good.klen,z.good.llen,eq y xy,eq i xi,eq j xj] at no
  have aux (m : K) (k : Fin 4) (ne : x≠k) (mp : m ≤ p.P C)
      (v : m + p.G C k ≤ D + (p.P C+p.G C x)) :
      m + price C (bits p x u k) ≤ shortVal p C x u := by
    obtain ⟨w,o⟩ := costs (p:=p) l ex C
    unfold FeeAt at w
    rcases done with e|e
    · rw [e,zeroPrice z.good ex k ne]
      rw [e] at w
      linarith only [mp,w,nz z.good C x]
    have q := (o k ne).1
    unfold shrink at q
    unfold FeeAt at e
    linarith only [v,e,q]
  have w := (z.start C (.inr rfl))
  have h := sub_le_iff_le_add.mp (show p.lag C x y i j ≤ D from le_max_right _ _)
  simp only [max_le_iff] at h
  obtain ⟨v,b,c⟩ := reverseReject no len
    (aux _ y xy (w.1.le.trans w.2) h.1)
    (aux _ i xi ((le_max_left _ _).trans w.2) h.2.1)
    (aux _ j xj ((le_max_right _ _).trans w.2) h.2.2)
  have a := (feeCmp z.good z.cmp l r ex).trans (mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg M))
  have q := (costs (p:=p) l ex B).2
  have d := (q y xy).2
  have e := (q i xi).2
  have f := (q j xj).2
  unfold shrink at d e f
  unfold FeeAt at a d e f
  unfold Board.lag
  apply sub_le_iff_le_add.mpr
  rw [max_le_iff,max_le_iff]
  change _ ≤ 8*M*D+_ ∧ _ ≤ 8*M*D+_ ∧ _ ≤ 8*M*D+_
  exact ⟨by linarith only [a,d,v],by linarith only [a,e,b],by linarith only [a,f,c]⟩

lemma Hard.push (u : Hard p B C M) (pos : 0 ≤ δ) (ex : x=0 ∨ x=2)
    (all : x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j)
    (big : ¬ Sm δ (p.lag B x y i j)) : ¬ Sm δ (p.lag C x y i j) := by
  intro h
  have k := ((zeroSm.mx h pos).mul M).mul 8
  have r := k
  apply big
  apply r.mono
  refine (u.cmpLag ex all).trans ?_
  push_cast
  exact le_of_eq (by ring)

lemma Hard.peak (u : Hard p B C M) (pos : 0 ≤ δ)
    (ex : x=0 ∨ x=2)
    (big : ¬ Sm δ (p.S B + alt p B - (p.P B+p.G B x))) :
    ¬ Sm δ (p.S C + max (alt p C) (p.Amax C) - (p.P C+p.G C x)) := by
  obtain ⟨i,j,ij,eq⟩ := pick p B
  obtain ⟨y,ey,all⟩ := others ij x ex
  have kk : price C p.k ≤ p.S C := le_max_left _ _
  have ll : price C p.l ≤ p.S C := le_max_right _ _
  have js := (u.start C (.inr rfl)).1
  have yi : p.G C y ≤ max (alt p C) (p.Amax C) :=
    (evenle C ey).trans (le_max_right _ _)
  have ii : p.G C i ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft ij)).trans (le_max_left _ _)
  have jj : p.G C j ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft (pairFlip ij))).trans (le_max_left _ _)
  intro h
  rw [eq] at big
  rcases max_choice (price B p.k) (price B p.l) with k|l
  · refine u.push pos ex all (fun s => big (s.mono ?_)) (h.mono ?_)
    · unfold Board.lag Board.S
      rw [k]
      exact sub_le_sub (le_max_of_le_right (le_max_left _ _)) le_rfl
    · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk ii) (add_le_add ll jj))) le_rfl
  have all' : x≠y ∧ x≠j ∧ x≠i ∧ y≠j ∧ y≠i ∧ j≠i :=
    ⟨all.1,all.2.2.1,all.2.1,all.2.2.2.2.1,all.2.2.2.1,all.2.2.2.2.2.symm⟩
  refine u.push pos ex all' (fun s => big (s.mono ?_)) (h.mono ?_)
  · unfold Board.lag Board.S
    rw [l]
    exact sub_le_sub (le_max_of_le_right (le_max_right _ _)) le_rfl
  · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk jj) (add_le_add ll ii))) le_rfl

lemma Hard.excessBack (u : Hard p B C M) (pos : 0 ≤ δ)
    (small : Sm δ (excess p C)) : Sm δ (excess p B) := by
  by_contra b
  obtain ⟨x,ex,e⟩ : ∃ x : Fin 4, (x=0 ∨ x=2) ∧ p.Amax C = p.G C x := by
    rcases max_choice (p.G C 0) (p.G C 2) with r|r
    exacts [⟨0,.inl rfl,r⟩,⟨2,.inr rfl,r⟩]
  apply u.peak pos ex (fun h => b (h.mono (sub_le_sub le_rfl (add_le_add le_rfl (evenle B ex)))))
  rw [←e]
  rcases max_choice (alt p C) (p.Amax C) with r|r
  · rw [r]; exact small
  rw [r]
  exact zeroSm.mono (sub_nonpos.mpr (add_le_add (u.start C (.inr rfl)).2 le_rfl))

lemma Hard.fullBack (u : Hard p B C M) (pos : 0 ≤ δ)
    (high : p.Amax C ≤ alt p C) (small : Sm δ (full p C)) : Sm δ (full p B) := by
  by_contra b
  apply u.peak pos (x:=0) (.inl rfl) b
  rw [max_eq_left high]
  exact small

lemma Hard.seam (u : Hard p B C M) (ij : OddPair i j) :
    p.J B + p.G B i < p.P B + max (p.G B j) (p.Amax B) := by
  obtain ⟨k,ne,r⟩ := initialBorder u.good (weak u.start) u.bad B (.inl rfl) i
  have h : k=j ∨ k=0 ∨ k=2 := by unfold OddPair at ij; omega
  apply lt_of_lt_of_le r
  apply add_le_add le_rfl
  rcases h with rfl|h
  · exact le_max_left _ _
  exact (evenle B h).trans (le_max_right _ _)

lemma Hard.peakBound (u : Hard p B C M) (ex : x=0 ∨ x=2) {L : K} (lp : 0 ≤ L)
    (h : p.S C + max (alt p C) (p.Amax C) - (p.P C+p.G C x) ≤ L) :
    p.S B + alt p B - (p.P B+p.G B x) ≤ 8*(M:K)*L := by
  obtain ⟨i,j,ij,eq⟩ := pick p B
  obtain ⟨y,ey,all⟩ := others ij x ex
  have kk : price C p.k ≤ p.S C := le_max_left _ _
  have ll : price C p.l ≤ p.S C := le_max_right _ _
  have js := (u.start C (.inr rfl)).1
  have yi : p.G C y ≤ max (alt p C) (p.Amax C) :=
    (evenle C ey).trans (le_max_right _ _)
  have ii : p.G C i ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft ij)).trans (le_max_left _ _)
  have jj : p.G C j ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft (pairFlip ij))).trans (le_max_left _ _)
  rw [eq]
  rcases max_choice (price B p.k) (price B p.l) with k|l
  · refine le_trans ?_ ((u.cmpLag ex all).trans (mul_le_mul_of_nonneg_left (max_le lp (le_trans ?_ h)) (by positivity)))
    · unfold Board.lag Board.S
      rw [k]
      exact sub_le_sub (le_max_of_le_right (le_max_left _ _)) le_rfl
    · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk ii) (add_le_add ll jj))) le_rfl
  have all' : x≠y ∧ x≠j ∧ x≠i ∧ y≠j ∧ y≠i ∧ j≠i :=
    ⟨all.1,all.2.2.1,all.2.1,all.2.2.2.2.1,all.2.2.2.1,all.2.2.2.2.2.symm⟩
  refine le_trans ?_ ((u.cmpLag ex all').trans (mul_le_mul_of_nonneg_left (max_le lp (le_trans ?_ h)) (by positivity)))
  · unfold Board.lag Board.S
    rw [l]
    exact sub_le_sub (le_max_of_le_right (le_max_right _ _)) le_rfl
  · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk jj) (add_le_add ll ii))) le_rfl

lemma Hard.separate {M : ℕ} (u : Hard p B C M) (eq : p.P B = p.S B)
    (ij : OddPair i j) (bi : p.G B j < p.G B i)
    (cj : p.G C 0 < p.G C j) (ci : p.G C i < p.G C j) : False := by
  have g := u.good
  have sp := (u.start C (.inr rfl)).2
  have cheap : p.J C + p.G C 2 ≤ p.P C + p.G C j := by
    obtain ⟨y,ne,h⟩ := initialBorder g (weak u.start) u.bad C (.inr rfl) 2
    have cases : y = j ∨ y = i ∨ y = 0 := by unfold OddPair at ij; omega
    apply h.le.trans
    apply add_le_add le_rfl
    rcases cases with rfl|rfl|rfl
    · exact le_rfl
    · exact ci.le
    exact cj.le
  have play (v w : Fin 4) (raw : lineUp p.a p.e (p.grant 2) (p.grant j) (p.grant v) (p.grant w))
      (cv : p.G C v ≤ p.G C j) (cw : p.G C w ≤ p.G C j) :
      price B p.k + p.G B v < p.P B + p.G B j ∧
      price B p.l + p.G B w < p.P B + p.G B j := by
    have no := fun z => u.flip.bad ((asMenu C B g.lay g.ef g.fh raw).1 z)
    have sa : p.P id + p.t ≤ 1/4 + p.t := by
      change p.f-p.e + p.t ≤ 1/4 + p.t
      linarith only [g.whole,g.ab,g.bc,g.cd,g.de]
    change ¬ win
      ![p.P id + price id (p.grant j),p.J id + price id (p.grant 2),
        price id p.k + price id (p.grant v),price id p.l + price id (p.grant w)]
      ![p.P C + price C (p.grant j),p.J C + price C (p.grant 2),
        price C p.k + price C (p.grant v),price C p.l + price C (p.grant w)]
      ![p.P B + price B (p.grant j),p.J B + price B (p.grant 2),
        price B p.k + price B (p.grant v),price B p.l + price B (p.grant w)] at no
    have jl : p.J id = 1/4 := g.jlen
    simp only [grantLength g,jl,g.klen,g.llen] at no
    have c₁ : p.J C + price C (p.grant 2) ≤ p.P C + price C (p.grant j) := by
      simpa only [grantValue] using cheap
    have c₂ : price C p.k + price C (p.grant v) ≤ p.P C + price C (p.grant j) := by
      simp only [grantValue]
      exact add_le_add ((le_max_left _ _).trans sp) cv
    have c₃ : price C p.l + price C (p.grant w) ≤ p.P C + price C (p.grant j) := by
      simp only [grantValue]
      exact add_le_add ((le_max_right _ _).trans sp) cw
    simpa only [grantValue] using (CakeSlide.reject no sa c₁ c₂ c₃).2
  have raw : lineUp p.a p.e (p.grant 2) (p.grant j) (p.grant i) (p.grant 0) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact switch (grantOrder g) 3 2 1 0 (by decide)
    exact switch (grantOrder g) 1 2 3 0 (by decide)
  have h₁ := (play i 0 raw ci.le cj.le).1
  have h₂ := (play 0 i (switch raw 0 1 3 2 (by decide)) cj.le ci.le).2
  rcases max_choice (price B p.k) (price B p.l) with z|z
  · exact (not_lt_of_ge (add_le_add (eq.trans z).le bi.le)) h₁
  exact (not_lt_of_ge (add_le_add (eq.trans z).le bi.le)) h₂

lemma Hard.forced {M : ℕ} (u : Hard p B C M)
    (high : ∀ m : Fin 4, m ≠ i → p.P B + p.G B m < p.S B + p.G B i)
    (ij : (i=0 ∧ j≠0) ∨ (i=2 ∧ (j=1 ∨ j=3))) :
    p.Other B i j < p.G B j ∨ p.Other C i j < p.G C j := by
  by_contra! no
  apply u.bad
  refine generalContest u.good ij (dom u.start) ?_ (.inl ?_)
  · intro F mem
    apply add_le_add (weak u.start F mem).2
    rcases mem with rfl|rfl
    · exact no.1
    exact no.2
  have mx (x y : Fin 4) (xi : x ≠ i) (yi : y ≠ i) :
      p.P B + max (p.G B x) (p.G B y) ≤ p.S B + p.G B i := by
    rcases max_choice (p.G B x) (p.G B y) with z|z
    · rw [z]; exact (high _ xi).le
    rw [z]; exact (high _ yi).le
  rcases ij with ⟨rfl,_⟩|⟨rfl,_⟩
  · unfold Board.Other
    rw [if_pos rfl]
    split_ifs <;> apply mx <;> decide
  unfold Board.Other
  rw [if_neg (by decide : (2:Fin 4) ≠ 0)]
  split_ifs <;> apply mx <;> decide

lemma kickoffFirst {M : ℕ} (u : Hard p B C M) (eq : p.P B = p.S B) :
    ∃ i : Fin 4, (i=1 ∨ i=3) ∧ Both B C (fun F =>
      ∀ j : Fin 4, j ≠ i → p.P F + p.G F j < p.S F + p.G F i) := by
  obtain ⟨i,first⟩ := firstChoice u.good (dom u.start) eq u.bad
  have h := first B (.inl rfl)
  have odd : i = 1 ∨ i = 3 := by
    by_contra no
    have even : i = 0 ∨ i = 2 := by omega
    rcases even with rfl|rfl
    · have h₁ := u.forced h (j:=1) (.inl ⟨rfl,by decide⟩)
      have h₂ := u.forced h (j:=2) (.inl ⟨rfl,by decide⟩)
      have h₃ := u.forced h (j:=3) (.inl ⟨rfl,by decide⟩)
      simp +decide [Board.Other,max_lt_iff] at h₁ h₂ h₃
      rcases h₁ with a|a <;> rcases h₂ with b|b <;> rcases h₃ with c|c <;>
        linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
    have h₁ := u.forced h (j:=1) (.inr ⟨rfl,.inl rfl⟩)
    have h₃ := u.forced h (j:=3) (.inr ⟨rfl,.inr rfl⟩)
    simp +decide [Board.Other,max_lt_iff] at h₁ h₃
    rcases h₁ with a|a <;> rcases h₃ with b|b
    · exact lt_asymm a.2 b.2
    · exact u.separate eq (.inl ⟨rfl,rfl⟩ : OddPair 1 3) a.2 b.1 b.2
    · exact u.separate eq (.inr ⟨rfl,rfl⟩ : OddPair 3 1) b.2 a.1 a.2
    exact lt_asymm a.2 b.2
  exact ⟨i,odd,first⟩

lemma kickoff {M : ℕ} (u : Hard p B C M) (eq : p.P B = p.S B) :
    p.Amax B ≤ alt p B ∧ p.Amax C ≤ alt p C ∧ 0 ≤ excess p B := by
  obtain ⟨i,odd,first⟩ := kickoffFirst u eq
  have hi (F : K ≃o K) (mem : F=B ∨ F=C) : p.Amax F ≤ alt p F := by
    have a := first F mem 0 (by omega)
    have b := first F mem 2 (by omega)
    have c := (u.start F mem).2
    exact (max_le (show p.G F 0 ≤ p.G F i by linarith only [a,c])
      (show p.G F 2 ≤ p.G F i by linarith only [b,c])).trans (oddle F odd)
  have b := hi B (.inl rfl)
  exact ⟨b,hi C (.inr rfl),sub_nonneg.mpr (add_le_add eq.le b)⟩

lemma kickoffStrong {M : ℕ} (u : Hard p B C M) (eq : p.P B = p.S B) :
    ∃ i j, OddPair i j ∧ Both B C (fun F =>
      p.P F+p.G F j ≤ p.S F+p.G F i ∧ alt p F = p.G F i) := by
  obtain ⟨i,odd,first⟩ := kickoffFirst u eq
  obtain ⟨j,ij⟩ : ∃ j, OddPair i j := by
    rcases odd with rfl|rfl
    · exact ⟨3,.inl ⟨rfl,rfl⟩⟩
    exact ⟨1,.inr ⟨rfl,rfl⟩⟩
  refine ⟨i,j,ij,?_⟩
  intro F mem
  have h := first F mem j (by unfold OddPair at ij; omega)
  have m : p.G F j ≤ p.G F i := by linarith only [h,(u.start F mem).2]
  refine ⟨h.le,?_⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact max_eq_left m
  exact max_eq_right m

lemma bothHigh (u : Hard p B C M) (pos : 0 ≤ δ) (ij : OddPair i j)
    (big : ¬ Sm δ (p.J B+p.G B i-(p.P B+p.Amax B))) :
    Both B C fun F => ¬ Sm δ (p.G F j-p.Amax F) := by
  intro F mem low
  rcases mem with eF|eF <;> subst F
  · have a := u.seam ij
    apply big
    apply (low.mx zeroSm pos).mono
    have l := le_max_left (p.G B j-p.Amax B) 0
    have r := le_max_right (p.G B j-p.Amax B) 0
    rcases max_choice (p.G B j) (p.Amax B) with e|e <;> rw [e] at a <;>
      linarith only [a,l,r]
  obtain ⟨x,ex,e⟩ : ∃ x : Fin 4, (x=0 ∨ x=2) ∧ p.Amax C = p.G C x := by
    rcases max_choice (p.G C 0) (p.G C 2) with r|r
    exacts [⟨0,.inl rfl,r⟩,⟨2,.inr rfl,r⟩]
  obtain ⟨y,ey,xy,xi,xj,yi,yj,ine⟩ := others ij x ex
  have sp := (u.start C (.inr rfl)).2
  have l := u.flip.seam ij
  have r := evenle (p:=p) C ey
  have k : price C p.k ≤ p.S C := le_max_left _ _
  have v : price C p.l ≤ p.S C := le_max_right _ _
  have m := low.mx zeroSm pos
  have sm : Sm δ (p.lag C x i j y) := by
    apply m.mono
    unfold Board.lag
    rw [←e]
    have a := le_max_left (p.G C j-p.Amax C) 0
    have b := le_max_right (p.G C j-p.Amax C) 0
    apply sub_le_iff_le_add.mpr
    refine max_le ?_ (max_le ?_ ?_)
    · rcases max_choice (p.G C j) (p.Amax C) with z|z <;> rw [z] at l <;> linarith only [l,a,b]
    · linarith only [a,k,sp]
    linarith only [b,v,r,sp]
  refine u.push pos ex ⟨xi,xj,xy,ine,yi.symm,yj.symm⟩ (fun t => big (t.mono ?_)) sm
  exact sub_le_sub (le_max_left _ _) (add_le_add le_rfl (evenle B ex))

open CakeLift.Tilt in
lemma pulseCmp (g : p.Good) (ij : OddPair i j) (sp : 0 ≤ s)
    (ok : Flex (tilt p i s) i j) (h : Paired B C M) :
    pulse p C i j s ≤ M * pulse p B i j s := by
  have nn : (0:K) ≤ M := Nat.cast_nonneg _
  have a := g.lo.trans g.ab
  have b := a.trans g.bc
  have c := b.trans g.cd
  have d := c.trans g.de
  have e := g.ef.trans (fn g)
  have m := g.bc.trans (g.cd.trans (g.de.trans e))
  have l := ok.lo.trans ok.ab
  have r := ok.ef.trans (ok.fh.trans ok.hi)
  have v := ok.de.trans r
  have w := ok.bc.trans (ok.cd.trans v)
  have z := ok.cd.trans v
  have pair (x y X Y : K) (t : x ≤ M*X) (u : y ≤ M*Y) :
      max x y ≤ M * max X Y :=
    max_le (t.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) nn))
      (u.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) nn))
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ep : p.e+2*s ≤ 1 := r
    have lp : 0 ≤ p.b-s := l
    have vp : p.d+s ≤ 1 := v
    have t := (h p.e _ d (by linarith only [sp]) ep).2
    have u := (h _ p.b lp (sub_le_self _ sp) m).2
    have k := (h _ _ c (le_add_of_nonneg_right sp) vp).2
    simp +decide [pulse,tilt,Board.P,Board.G,Matrix.cons_val_three,
      sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
    simpa using pair _ _ _ _ t (pair _ _ _ _ u k)
  have ep : p.e+s ≤ 1 := r
  have wp : p.b+s ≤ 1 := w
  have zp : p.c+2*s ≤ 1 := z
  have t := (h _ _ d (le_add_of_nonneg_right sp) ep).2
  have u := (h p.c _ b (by linarith only [sp]) zp).2
  have k := (h _ _ a (le_add_of_nonneg_right sp) wp).2
  simp +decide [pulse,tilt,Board.P,Board.G,Matrix.cons_val_three,
    sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  simpa using pair _ _ _ _ t (pair _ _ _ _ u k)

open CakeLift.Tilt in
lemma smallExcess (u : Hard p B C M) (pos : 0 < δ)
    (bound : Sm δ (p.S B-p.J B)) (ij : OddPair i j)
    (first : p.P B+p.G B j ≤ p.S B+p.G B i)
    (best : alt p B = p.G B i) : Sm δ (excess p B) := by
  by_contra huge
  have big : ¬ Sm δ (p.J B+p.G B i-(p.P B+p.Amax B)) := by
    intro h
    apply huge
    unfold excess
    rw [best]
    exact (bound.add h).mono (by linarith)
  have high := bothHigh u pos.le ij big
  have g := u.good
  have hi : Both B C fun F => p.J F+p.G F i < p.P F+p.G F j := by
    intro F mem
    have a := sub_pos.mp (outruns (high F mem) zeroSm)
    have r : p.J F+p.G F i < p.P F+max (p.G F j) (p.Amax F) := by
      rcases mem with rfl|rfl
      exacts [u.seam ij,u.flip.seam ij]
    rwa [max_eq_left a.le] at r
  obtain ⟨s,sp,lim,hit⟩ := Tilt.first ij hi
  have zp (F : K ≃o K) (mem : F=B ∨ F=C) : 0 < Tilt.deficit p F i j :=
    sub_pos.mpr (hi F mem)
  have ds : Sm δ (Tilt.deficit p B i j) :=
    bound.mono (by unfold Tilt.deficit; linarith only [first])
  have hb : Tilt.deficit p B i j ≤ p.G B j := by
    have z : 0 ≤ p.Amax B := (nz g B 0).trans (le_max_left _ _)
    linarith only [outruns (high B (.inl rfl)) ds,z]
  have hp : Tilt.deficit p B i j ≤ p.P B := by
    have z : 0 ≤ p.J B := sub_nonneg.mpr (B.monotone g.fh)
    unfold Tilt.deficit
    linarith only [first,(u.start B (.inl rfl)).2,z]
  have ok := feasible g ij sp (lim B (.inl rfl)) hb hp
  have paid : Sm δ (pulse p B i j s) := ds.mono (lim B (.inl rfl))
  have safeAll : Both B C fun F => Shield (tilt p i s) i j F := by
    intro F mem
    have pay : Sm δ (pulse p F i j s) := by
      rcases mem with rfl|rfl
      exacts [paid,(paid.mul M).mono (pulseCmp g ij sp ok u.cmp)]
    apply safe g ij sp F (u.start F mem) _ (zp F mem) (lim F mem)
    simpa using outruns (high F mem) (pay.mul 5)
  apply u.bad
  rcases hit with b|c
  · exact Tilt.finish ok ij safeAll (reached ij sp B b)
  exact reverseRivals (Tilt.finish ok ij (swapBoth safeAll) (reached ij sp C c))

namespace Balance
open Contest (Accept Shape Inner finish pairPrice giftNonneg shape130 shape132 shape310 shape312)
def Ready (p : Board K) (i j : Fin 4) (m : Fee K) (B C : K ≃o K) :=
  (Both B C fun F => p.S F ≤ p.P F ∧ 0 ≤ m F ∧ (p.J F+p.G F j ≤ p.P F+m F ∨ 2*(p.J F+p.G F j) ≤ p.P F+m F+p.S F+p.G F i)) ∧
  (p.P B+m B ≤ p.S B+p.G B i ∨ p.P C+m C ≤ p.S C+p.G C i)

lemma leftMark {m : Fee K} (h : Ready p i j m B C) {a b : K}
    (ab : a ≤ b) (eq : ∀ F : K → K, p.G F i = F b-F a) :
    ∃ x, a ≤ x ∧ x ≤ b ∧
      (Accept p m B C (x,b) (a,x) ∨ Accept p m C B (x,b) (a,x)) := by
  let target (F : K → K) := F a + (p.S F + p.G F i - (p.P F+m F))/2
  have y : B a ≤ target B ∨ C a ≤ target C := by
    unfold target
    rcases h.2 with h|h
    · left; linarith
    right; linarith
  have z : target B ≤ B b := by
    obtain ⟨u,v,_⟩ := h.1 B (.inl rfl)
    unfold target
    linarith [B.monotone ab,eq B]
  obtain ⟨x,l,r,hx⟩ := meet B C a b (target B) (target C) ab y (.inl z)
  refine ⟨x,l,r,?_⟩
  rcases hx with h|h
  · left; simp only [Accept,price]; unfold target at h
    constructor <;> linarith [eq B,eq C]
  right; simp only [Accept,price]; unfold target at h
  constructor <;> linarith [eq B,eq C]

lemma rightMark {m : Fee K} (h : Ready p i j m B C) {a b : K}
    (ab : a ≤ b) (eq : ∀ F : K → K, p.G F i = F b-F a) :
    ∃ x, a ≤ x ∧ x ≤ b ∧
      (Accept p m B C (a,x) (x,b) ∨ Accept p m C B (a,x) (x,b)) := by
  let target (F : K → K) := F b - (p.S F + p.G F i - (p.P F+m F))/2
  have y : target B ≤ B b ∨ target C ≤ C b := by
    unfold target
    rcases h.2 with h|h
    · left; linarith
    right; linarith
  have z : B a ≤ target B := by
    obtain ⟨u,v,_⟩ := h.1 B (.inl rfl)
    unfold target
    linarith [B.monotone ab,eq B]
  obtain ⟨x,l,r,hx⟩ := meet B C a b (target B) (target C) ab (.inl z) y
  refine ⟨x,l,r,?_⟩
  rcases hx with h|h
  · right; simp only [Accept,price]; unfold target at h
    constructor <;> linarith [eq B,eq C]
  left; simp only [Accept,price]; unfold target at h
  constructor <;> linarith [eq B,eq C]

lemma grant (g : p.Wide) {m : Fee K} (h : Ready p i j m B C)
    {r s : Cut K} (pick : Accept p m B C r s)
    (sum : ∀ F : K → K, price F r + price F s = p.G F i)
    (v w u z : Cut K) (inside : Inner p v w r u z)
    (vw : price id v + price id w ≤ 1/4 + p.t)
    (rr : price id r ≤ p.t) (uu : price id u = p.t) (zz : price id z = p.t)
    (ss : s.1 ≤ s.2) (eq : ∀ F : K → K, price F u = p.G F j)
    (vb : price B v + price B w = p.P B + m B + price B s)
    (vc : price C v + price C w ≤ p.P C + m C + price C s)
    (zb : p.S B + price B z ≤ p.P B + m B)
    (zc : p.S C + price C z ≤ p.P C + m C) : Solved B C := by
  obtain ⟨_,_,b⟩ := h.1 B (.inl rfl)
  obtain ⟨_,_,c⟩ := h.1 C (.inr rfl)
  have b0 : 0 ≤ price B s := sub_nonneg.mpr (B.monotone ss)
  have c0 : 0 ≤ price C s := sub_nonneg.mpr (C.monotone ss)
  obtain ⟨y,t⟩ := pick
  apply finish g B C v w r u z inside vw rr uu zz
  · exact y.trans_eq vb.symm
  · rw [eq]; rcases b with k|k <;> linarith [sum B]
  · linarith
  · exact vc.trans t
  · rw [eq]; rcases c with k|k <;> linarith [sum C]
  linarith

lemma swapReady {m : Fee K} (h : Ready p i j m B C) : Ready p i j m C B :=
  ⟨fun F e => h.1 F e.symm,h.2.symm⟩

lemma useShape (g : p.Wide) {m : Fee K} (h : Ready p i j m B C)
    {r s : Cut K} {x y : Fin 4} (pick : Accept p m B C r s)
    (sum : ∀ F : K → K, price F r + price F s = p.G F i)
    (raw : Shape p r s j x y)
    (vb : p.G B x = m B) (vc : p.G C x ≤ m C)
    (zb : p.S B + p.G B y ≤ p.P B + m B)
    (zc : p.S C + p.G C y ≤ p.P C + m C) : Solved B C := by
  obtain ⟨v,w,u,z,inside,vw,rr,uu,zz,ss,cost⟩ := raw
  apply grant g h pick sum v w u z inside vw rr uu zz ss (fun F => (cost F).2.1)
  · rw [(cost B).1,vb]
  · rw [(cost C).1]; exact add_le_add (add_le_add le_rfl vc) le_rfl
  · rw [(cost B).2.2]; exact zb
  rw [(cost C).2.2]; exact zc

lemma bothChoices (g : p.Wide) {x y : Fin 4}
    (h : Ready p i j (pairPrice p x y) B C)
    {r s : Cut K} (pick : Accept p (pairPrice p x y) B C r s)
    (sum : ∀ F : K → K, price F r + price F s = p.G F i)
    (one : Shape p r s j x y) (two : Shape p r s j y x) : Solved B C := by
  have b := (h.1 B (.inl rfl)).1
  have c := (h.1 C (.inr rfl)).1
  rcases max_choice (p.G B x) (p.G B y) with e|e
  · exact useShape g h pick sum one e.symm (le_max_left _ _)
      (add_le_add b (le_max_right _ _)) (add_le_add c (le_max_right _ _))
  exact useShape g h pick sum two e.symm (le_max_right _ _)
    (add_le_add b (le_max_left _ _)) (add_le_add c (le_max_left _ _))

lemma decidePair (g : p.Wide) {x y : Fin 4}
    (h : Ready p i j (pairPrice p x y) B C) {r s : Cut K}
    (pick : Accept p (pairPrice p x y) B C r s ∨ Accept p (pairPrice p x y) C B r s)
    (sum : ∀ F : K → K, price F r + price F s = p.G F i)
    (one : Shape p r s j x y) (two : Shape p r s j y x) : Solved B C := by
  rcases pick with v|v
  · exact bothChoices g h v sum one two
  exact reverseRivals (bothChoices g (swapReady h) v sum one two)

lemma contest (g : p.Good) (ij : OddPair i j)
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (low : Both B C fun F => p.J F + p.G F j ≤ p.P F + p.Amax F ∨ 2*(p.J F+p.G F j) ≤ p.P F+p.Amax F+p.S F+p.G F i)
    (hit : p.P B+p.Amax B ≤ p.S B+p.G B i ∨ p.P C+p.Amax C ≤ p.S C+p.G C i) :
    Solved B C := by
  have q : Ready p i j (pairPrice p 0 2) B C :=
    ⟨fun F h => ⟨(dom F h).2,(giftNonneg g F 0).trans (le_max_left _ _),low F h⟩,hit⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,l,r,t⟩ := leftMark q g.cd (fun _ => rfl)
    exact decidePair g.wide q t (by intro F; simp +decide [price,Board.G]) (shape130 g l r) (shape132 g.wide l r)
  obtain ⟨x,l,r,t⟩ := rightMark q g.ab (fun _ => rfl)
  exact decidePair g.wide q t (by intro F; simp +decide [price,Board.G]) (shape310 g l r) (shape312 g.wide l r)

end Balance

def CanStep (f : K → K) (bound δ s t : K) (Q : K → Prop) :=
  f s ≤ bound ∧ ∀ v, s ≤ v → v ≤ t → f v ≤ f s+δ/2 → Q v

def meter (f : K → K) (a δ s : K) := min (f s) (a+δ)

lemma meterStep {f : K → K} {bound : K} {Q : K → Prop}
    (pos : 0 < δ) (v : Tick f 4) (stop : ¬ Q t) (st : s ≤ t)
    (ok : CanStep f bound δ s t Q) :
    ∃ r, s ≤ r ∧ r ≤ t ∧ Q r ∧ meter f bound δ s + δ/8 ≤ meter f bound δ r := by
  obtain ⟨r,l,h,m,b⟩ := v.2.2 s t (δ/2) st (by positivity)
  have q := ok.2 r l h m
  rcases b with rfl|b
  · exact (stop q).elim
  refine ⟨r,l,h,q,?_⟩
  norm_num at b
  unfold meter
  apply le_min
  · linarith only [min_le_left (f s) (bound+δ),b]
  linarith only [min_le_left (f s) (bound+δ),ok.1,pos]

lemma march {f g : K → K} {a b : K} {Q : K → Prop}
    (pos : 0 < δ) (v : Tick f 4) (w : Tick g 4) (az : 0 ≤ a) (bz : 0 ≤ b)
    (ap : Sm δ a) (bp : Sm δ b)
    (tz : 0 ≤ t) (beginAt : Q 0) (stop : ¬ Q t)
    (each : ∀ s, 0 ≤ s → s ≤ t → Q s → CanStep f a δ s t Q ∨ CanStep g b δ s t Q) :
    False := by
  have grow (n : ℕ) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ Q s ∧
      (n:K)*δ/8 ≤ meter f a δ s + meter g b δ s := by
    induction n with
    | zero =>
      refine ⟨0,le_rfl,tz,beginAt,?_⟩
      simp only [meter,v.2.1,w.2.1,Nat.cast_zero,zero_mul,zero_div,
        min_eq_left (add_nonneg az pos.le),min_eq_left (add_nonneg bz pos.le),add_zero,le_refl]
    | succ n ih =>
      obtain ⟨s,l,h,q,k⟩ := ih
      rcases each s l h q with u|u
      · obtain ⟨r,sr,rt,d,e⟩ := meterStep pos v stop h u
        have j : meter g b δ s ≤ meter g b δ r := min_le_min (w.1 sr) le_rfl
        refine ⟨r,l.trans sr,rt,d,?_⟩
        push_cast
        linarith only [k,e,j]
      obtain ⟨r,sr,rt,d,e⟩ := meterStep pos w stop h u
      have j : meter f a δ s ≤ meter f a δ r := min_le_min (v.1 sr) le_rfl
      refine ⟨r,l.trans sr,rt,d,?_⟩
      push_cast
      linarith only [k,e,j]
  obtain ⟨n,h⟩ := (ap.add selfSm).add (bp.add selfSm)
  obtain ⟨s,_,_,_,q⟩ := grow (8*n+1)
  push_cast at q
  unfold meter at q
  linarith only [q,h,pos,min_le_right (f s) (a+δ),min_le_right (g s) (b+δ)]

lemma costDiff (ex : x=0 ∨ x=2) (odd : i=1 ∨ i=3)
    (F : K ≃o K) (h : s ≤ u) :
    price F (bits p x s i) - price F (bits p x u i) ≤ FeeAt p x F u - FeeAt p x F s := by
  have a := F.monotone (sub_le_sub_left h p.b)
  have b := F.monotone (sub_le_sub_left h p.d)
  have c := F.monotone (sub_le_sub_left h p.e)
  have d := F.monotone (add_le_add le_rfl h : p.b+s ≤ p.b+u)
  have e := F.monotone (add_le_add le_rfl h : p.c+s ≤ p.c+u)
  rcases ex with rfl|rfl <;> rcases odd with rfl|rfl <;>
    simp +decide [FeeAt,shortVal,start,bits,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    linarith only [a,b,c,d,e]

def Race (p : Board K) (B C : K ≃o K) (x : Fin 4) (s : K) :=
  ∃ i j, OddPair i j ∧ ∃ F : K ≃o K, (F=B ∨ F=C) ∧
    shortVal p F x s ≤ p.S F + price F (bits p x s i)

lemma aligned (z : Hard p B C M) (eq : p.P B = p.S B)
    (pos : 0 < δ) (bnd : Both B C fun F => δ ≤ p.S F-p.J F)
    (bs : Both B C fun F => Sm δ (excess p F))
    (xy : x=0 ∧ y=2 ∨ x=2 ∧ y=0)
    (best : Both B C fun F => p.Amax F = p.G F x) : False := by
  have ex : x=0 ∨ x=2 := by omega
  have ey : y=0 ∨ y=2 := by omega
  have ne : x≠y := by omega
  have block (s : K) (l : 0 ≤ s) (r : s ≤ p.t) (q : Race p B C x s) :
      ∃ F : K ≃o K, (F=B ∨ F=C) ∧ ∃ j, (j=1 ∨ j=3) ∧
        shortVal p F x s < p.J F + price F (bits p x s j) := by
    obtain ⟨i,j,ij,hit⟩ := q
    by_contra no
    apply z.bad
    refine Donate.contest z.good l r z.start ij xy ?_ ?_ hit
    · intro F f
      obtain ⟨a,b⟩ := costs (p:=p) l ex F
      have c := (b y ne).1
      have d := (evenle (p:=p) F ey).trans_eq (best F f)
      unfold FeeAt at a
      unfold shrink at c
      linarith only [a,c,d,(z.start F f).2]
    intro F f
    exact le_of_not_gt fun k => no ⟨F,f,j,pairLeft (pairFlip ij),k⟩
  apply march (Q:=Race p B C x) pos (feeTick p ex B) (feeTick p ex C)
    (le_max_left 0 (excess p B)) (le_max_left 0 (excess p C))
    (zeroSm.mx (bs B (.inl rfl)) pos.le) (zeroSm.mx (bs C (.inr rfl)) pos.le) (bv z.good)
  · obtain ⟨i,j,ij,fav⟩ := kickoffStrong z eq
    have a := (kickoff z eq).2.2
    unfold excess at a
    rw [best B (.inl rfl),(fav B (.inl rfl)).2] at a
    refine ⟨i,j,ij,B,.inl rfl,?_⟩
    have h := (feeTick p ex B).2.1
    unfold FeeAt at h
    have w : price B (bits p x 0 i) = p.G B i := by
      rcases ex with rfl|rfl <;> rcases pairLeft ij with rfl|rfl <;>
        simp +decide [bits,Board.G,price,Matrix.cons_val_three]
    rw [w]
    linarith only [a,h]
  · intro q
    obtain ⟨F,mem,j,odd,h⟩ := block _ (bv z.good) le_rfl q
    rw [zeroPrice z.good ex j (by rcases ex with rfl|rfl <;> rcases odd with rfl|rfl <;> decide)] at h
    have a := (costs (p:=p) (bv z.good) ex F).1
    unfold FeeAt at a
    linarith only [a,h,nz z.good F x,(z.start F mem).1,(z.start F mem).2]
  intro s l r q
  obtain ⟨F,mem,j,odd,h⟩ := block s l r q
  have step : CanStep (FeeAt p x F) (max 0 (excess p F)) δ s p.t (Race p B C x) := by
    constructor
    · apply le_max_of_le_right
      have a := ((costs (p:=p) l ex F).2 j (by rcases ex with rfl|rfl <;> rcases odd with rfl|rfl <;> decide)).1
      unfold shrink at a
      unfold FeeAt excess
      rw [best F mem]
      linarith only [h,a,oddle (p:=p) F odd,(z.start F mem).1]
    intro v sv _ cost
    obtain ⟨k,jk⟩ : ∃ k, OddPair j k := by
      rcases odd with rfl|rfl
      exacts [⟨3,.inl ⟨rfl,rfl⟩⟩,⟨1,.inr ⟨rfl,rfl⟩⟩]
    refine ⟨j,k,jk,F,mem,?_⟩
    have a := costDiff (p:=p) ex odd F sv
    unfold FeeAt at cost a
    linarith only [h,a,cost,bnd F mem]
  rcases mem with rfl|rfl
  exacts [.inl step,.inr step]

def Turn (p : Board K) (B C : K ≃o K) := Hit p B C 1 ∨ Hit p B C 3

lemma Hard.beginTurn (z : Hard p B C M) (eq : p.P B=p.S B) : Turn p B C := by
  obtain ⟨i,j,ij,h⟩ := kickoffStrong z eq
  have v := (kickoff z eq).2.2
  unfold excess at v
  rw [(h B (.inl rfl)).2] at v
  rcases pairLeft ij with rfl|rfl
  exacts [.inl (.inl (sub_nonneg.mp v)),.inr (.inl (sub_nonneg.mp v))]

lemma Hard.blockAvg (z : Hard p B C M) (w : Turn p B C) :
    ∃ F : K ≃o K, (F=B ∨ F=C) ∧ p.P F+p.Amax F < p.J F+p.G F 3 ∧
      p.P F+p.Amax F+p.S F+p.G F 1 < 2*(p.J F+p.G F 3) := by
  have h : Hit p B C 1 := by
    rcases w with t|t
    · exact t
    obtain ⟨F,f,r⟩ := counter (j:=1) (.inr ⟨rfl,rfl⟩) z.good.wide z.start z.bad (.inl z.good) t
    have a := r.le.trans (add_le_add (z.start F f).1.le le_rfl)
    rcases f with rfl|rfl
    exacts [.inl a,.inr a]
  by_contra n
  apply z.bad
  apply Balance.contest z.good (.inl ⟨rfl,rfl⟩ : OddPair 1 3) (dom z.start) _ h
  intro F f
  by_cases a : p.J F+p.G F 3 ≤ p.P F+p.Amax F
  · exact .inl a
  exact .inr (le_of_not_gt fun b => n ⟨F,f,lt_of_not_ge a,b⟩)

lemma Hard.one (z : Hard p B C M) (eq : p.P B=p.S B) : p.G B 0 ≤ p.G B 1 := by
  obtain ⟨F,f,u,_⟩ := z.blockAvg (z.beginTurn eq)
  have v : ¬Sm 0 (p.J F+p.G F 3-(p.P F+p.Amax F)) := by
    rintro ⟨n,hn⟩
    rw [mul_zero] at hn
    exact (not_le_of_gt (sub_pos.mpr u)) hn
  have t : ¬Sm 0 (p.G B 1-p.Amax B) := by
    rcases f with e|e <;> subst F
    · exact bothHigh z le_rfl (.inr ⟨rfl,rfl⟩) v B (.inl rfl)
    exact bothHigh z.flip le_rfl (.inr ⟨rfl,rfl⟩) v B (.inr rfl)
  exact (le_max_left _ _).trans (sub_pos.mp (outruns t zeroSm)).le

def track (p : Board K) (F : K ≃o K) (s : K) : K :=
  (F p.b - F (p.b-s) + (F p.c - F (p.c-2*s))) +
    (F p.d - F (p.d-3*s) + (F p.e - F (p.e-4*s)))

lemma trackTick (p : Board K) (F : K ≃o K) : Tick (track p F) 4 :=
  ((stepL F p.b).add (tickL F p.c 2 (by norm_num))).add
    ((tickL F p.d 3 (by norm_num)).add (tickL F p.e 4 (by norm_num)))

def lead (p : Board K) (F : K ≃o K) (i x : Fin 4) :=
  p.S F + p.G F i - (p.P F + p.G F x)

lemma drift (p : Board K) (F : K ≃o K) (s : K) :
    let q := move p false s
    let b := F p.b-F (p.b-s)
    let c := F p.c-F (p.c-2*s)
    let d := F p.d-F (p.d-3*s)
    let e := F p.e-F (p.e-4*s)
    lead q F 3 0 = lead p F 3 0 - b - d ∧
    lead q F 3 2 = lead p F 3 2 - 2*b - e + c ∧
    lead q F 1 0 = lead p F 1 0 + c - 2*d := by
  simp +decide [lead,Board.S,Board.G,Board.P,move,shift,Matrix.cons_val_two,Matrix.cons_val_three,
    show p.c-3*s+s=p.c-2*s by ring,show p.e-3*s-s=p.e-4*s by ring]
  constructor
  · ring
  constructor <;> ring

lemma advance (p : Board K) (F : K ≃o K) (sv : s ≤ u)
    (cost : track p F u ≤ track p F s + δ/2) :
    lead (move p false s) F 3 0 ≤ lead (move p false u) F 3 0 + δ ∧
    lead (move p false s) F 3 2 ≤ lead (move p false u) F 3 2 + δ := by
  obtain ⟨a,b,_⟩ := drift p F s
  obtain ⟨c,d,_⟩ := drift p F u
  have e := (stepL F p.b).1 sv
  have f := (tickL F p.c 2 (by norm_num)).1 sv
  have g := (tickL F p.d 3 (by norm_num)).1 sv
  have h := (tickL F p.e 4 (by norm_num)).1 sv
  unfold track at cost
  constructor <;> linarith only [a,b,c,d,cost,e,f,g,h]

def Top (p : Board K) (F : K ≃o K) (x : Fin 4) :=
  p.S F + alt p F - (p.P F+p.G F x)

lemma Hard.topBack (z : Hard p B C M) (pos : 0 < δ) (ex : x=0 ∨ x=2)
    (high : p.Amax C ≤ alt p C) (small : Sm δ (Top p C x)) :
    Sm δ (Top p B x) := by
  by_contra b
  apply z.peak pos.le ex b
  rw [max_eq_left high]
  exact small

lemma Hard.member (z : Hard p B C M) {F : K ≃o K} (h : F=B ∨ F=C) :
    Paired B F (M+1) := by
  intro a b l ab r
  have v := sub_nonneg.mpr (B.monotone ab)
  push_cast
  rcases h with e|e <;> subst F
  · have e := mul_nonneg (Nat.cast_nonneg (α:=K) M) v
    constructor <;> linarith only [e]
  have w := sub_nonneg.mpr (C.monotone ab)
  obtain ⟨u,t⟩ := z.cmp a b l ab r
  constructor <;> linarith only [u,t,v,w]

def budget (M : ℕ) (T : K) := 2*T + 2*((M:K)+1) * (16*((M:K)+1)*T + 2*((M:K)+1)*T)

lemma budgetSm {T : K} (h : Sm δ T) (M : ℕ) : Sm δ (budget M T) := by
  unfold budget
  have s := h.mul (M+1)
  have q := (h.mul 2).add ((((s.mul 16).add (s.mul 2)).mul (M+1)).mul 2)
  apply q.mono
  push_cast
  exact le_of_eq (by ring)

lemma Hard.feeBound (z : Hard p B C M) (eq : p.P B=p.S B)
    (l : 0 ≤ s) (st : s ≤ p.t) {T : K} (tz : 0 ≤ T)
    (ub : Both B C fun F => Top p F 0 ≤ T ∧ Top p F 2 ≤ T)
    {F : K ≃o K} (f : F=B ∨ F=C)
    (a : (move p false s).P F+(move p false s).Amax F <
      (move p false s).J F+(move p false s).G F 3)
    (av : (move p false s).P F+(move p false s).Amax F+
      (move p false s).S F+(move p false s).G F 1 <
      2*((move p false s).J F+(move p false s).G F 3)) :
    track p F s ≤ budget M T := by
  let q := move p false s
  have h : Hard q B C M := ⟨moveGood z.good l st,z.cmp,moveStart z.start false l,z.bad⟩
  have u := (h.start F f).1
  have w := (h.start F f).2
  have v₀ : q.G F 0 ≤ q.Amax F := le_max_left _ _
  have v₂ : q.G F 2 ≤ q.Amax F := le_max_right _ _
  have x : 0 < lead q F 3 0 := by unfold lead; linarith only [v₀,u,a]
  have y : 0 < lead q F 3 2 := by unfold lead; linarith only [v₂,u,a]
  have m : lead q F 1 0 ≤ 2*lead q F 3 0 := by unfold lead; linarith only [av,v₀,u]
  have b := sub_nonneg.mpr (F.monotone (sub_le_self p.b l))
  have d := sub_nonneg.mpr (F.monotone (sub_le_self p.d (show 0 ≤ 3*s by positivity)))
  obtain ⟨o,r,_⟩ := drift p F s
  have k : p.G F 3 ≤ alt p F := le_max_right _ _
  have o₀ : lead p F 3 0 ≤ T := (sub_le_sub (add_le_add le_rfl k) le_rfl).trans (ub F f).1
  have o₂ : lead p F 3 2 ≤ T := (sub_le_sub (add_le_add le_rfl k) le_rfl).trans (ub F f).2
  have bd : F p.b-F (p.b-s)+(F p.d-F (p.d-3*s)) ≤ T := by linarith only [o,x,o₀]
  have ec : F p.e-F (p.e-4*s) ≤ T+(F p.c-F (p.c-2*s)) := by linarith only [r,y,o₂,b]
  have pr : lead q F 3 0 ≤ T := by linarith only [o,o₀,b,d]
  have up : q.S F+max (alt q F) (q.Amax F) - (q.P F+q.G F 0) ≤ 2*T := by
    have t : q.Amax F ≤ q.G F 3 := by linarith only [a,u,w]
    rw [max_eq_left (t.trans (show q.G F 3 ≤ alt q F from le_max_right _ _))]
    unfold lead at m pr
    unfold alt
    rcases max_choice (q.G F 1) (q.G F 3) with v|v <;> rw [v] <;>
      linarith only [m,pr,tz]
  have marker : lead q B 1 0 ≤ 16*((M:K)+1)*T := by
    have v : lead q B 1 0 ≤ Top q B 0 :=
      sub_le_sub (add_le_add le_rfl (le_max_left _ _)) le_rfl
    apply v.trans
    rcases f with e|e <;> subst F
    · have i : Top q B 0 ≤ 2*T :=
        (sub_le_sub (add_le_add le_rfl (le_max_left _ _)) le_rfl).trans up
      linarith only [i,tz,mul_nonneg (Nat.cast_nonneg (α:=K) M) tz]
    have i := h.peakBound (.inl rfl : (0:Fin 4)=0 ∨ (0:Fin 4)=2) (by positivity : 0 ≤ 2*T) up
    unfold Top
    linarith only [i,tz]
  have c₁ := z.good.de.trans (z.good.ef.trans (fn z.good))
  have c₀ : 0 ≤ p.c-2*s := by linarith only [z.good.lo,z.good.three,z.good.two,st]
  have d₀ : 0 ≤ p.d-3*s := by linarith only [z.good.lo,z.good.three,z.good.two,z.good.one,st]
  have comp := z.member f
  have da := (comp _ _ d₀ (sub_le_self _ (by positivity)) c₁).1
  have ca := (comp _ _ c₀ (sub_le_self _ (by positivity)) (z.good.cd.trans c₁)).2
  push_cast at ca da
  have nn : 0 ≤ (M:K)+1 := by positivity
  have D : B p.d-B (p.d-3*s) ≤ ((M:K)+1)*T :=
    da.trans (mul_le_mul_of_nonneg_left (by linarith only [bd,b]) nn)
  have Z : 0 ≤ lead p B 1 0 := by
    unfold lead
    rw [eq]
    exact sub_nonneg.mpr (add_le_add le_rfl (z.one eq))
  have C₁ : B p.c-B (p.c-2*s) ≤ 16*((M:K)+1)*T + 2*((M:K)+1)*T := by
    linarith only [marker,(drift p B s).2.2,Z,D]
  have C₂ := ca.trans (mul_le_mul_of_nonneg_left C₁ nn)
  unfold track budget
  linarith only [bd,ec,C₂]

lemma splitWalk (z : Hard p B C M) (eq : p.P B=p.S B)
    (pos : 0 < δ) (bnd : Both B C fun F => δ ≤ p.S F-p.J F)
    (sm : Both B C fun F => Sm δ (Top p F 0) ∧ Sm δ (Top p F 2)) : False := by
  let T := max 0 (max (max (Top p B 0) (Top p B 2)) (max (Top p C 0) (Top p C 2)))
  have tz : 0 ≤ T := le_max_left _ _
  have ub : Both B C fun F => Top p F 0 ≤ T ∧ Top p F 2 ≤ T := by
    intro F f
    rw [←max_le_iff]
    apply le_max_of_le_right
    rcases f with rfl|rfl
    exacts [le_max_left _ _,le_max_right _ _]
  have ts : Sm δ T := by
    obtain ⟨a,b⟩ := sm B (.inl rfl)
    obtain ⟨c,d⟩ := sm C (.inr rfl)
    exact zeroSm.mx ((a.mx b pos.le).mx (c.mx d pos.le) pos.le) pos.le
  have cap := budgetSm ts M
  have az : 0 ≤ budget M T := by unfold budget; positivity
  apply march (Q:=fun s => Turn (move p false s) B C) pos (trackTick p B) (trackTick p C)
    az az cap cap (bv z.good)
  · rw [zeroMove]
    exact z.beginTurn eq
  · intro atEnd
    have g : Hard (move p false p.t) B C M :=
      ⟨moveGood z.good (bv z.good) le_rfl,z.cmp,moveStart z.start false (bv z.good),z.bad⟩
    obtain ⟨F,f,h,_⟩ := g.blockAvg atEnd
    have v := g.start F f
    have w : 0 ≤ (move p false p.t).Amax F := (nz g.good F 0).trans (le_max_left _ _)
    have j : (move p false p.t).G F 3 = 0 := by
      change F (p.b-p.t)-F p.a=0
      rw [show p.b-p.t=p.a by linarith only [z.good.three],sub_self]
    linarith only [v.1,v.2,h,w,j]
  intro s l r q
  have g : Hard (move p false s) B C M :=
    ⟨moveGood z.good l r,z.cmp,moveStart z.start false l,z.bad⟩
  obtain ⟨F,f,h,av⟩ := g.blockAvg q
  have step : CanStep (track p F) (budget M T) δ s p.t
      (fun s => Turn (move p false s) B C) := by
    refine ⟨z.feeBound eq l r tz ub f h av,?_⟩
    intro v sv _ cost
    obtain ⟨a,b⟩ := advance p F sv cost
    have d : δ ≤ (move p false s).S F-(move p false s).J F := bnd F f
    have c : (move p false s).G F 0 ≤ (move p false s).Amax F := le_max_left _ _
    have e : (move p false s).G F 2 ≤ (move p false s).Amax F := le_max_right _ _
    have u : (move p false v).P F+(move p false v).Amax F ≤
        (move p false v).S F+(move p false v).G F 3 := by
      unfold lead at a b
      unfold Board.Amax
      rw [add_max,max_le_iff]
      constructor <;> linarith only [a,b,c,d,e,h]
    right
    rcases f with rfl|rfl
    exacts [.inl u,.inr u]
  rcases f with rfl|rfl
  exacts [.inl step,.inr step]

lemma impossible {M : ℕ} (u : Hard p B C M) (eq : p.P B = p.S B) : False := by
  obtain ⟨b,c,h⟩ := kickoff u eq
  obtain ⟨i,j,ij,fav⟩ := kickoffStrong u eq
  let δ := min (p.S B-p.J B) (p.S C-p.J C)
  have pos : 0 < δ := lt_min (sub_pos.mpr (u.start B (.inl rfl)).1)
    (sub_pos.mpr (u.start C (.inr rfl)).1)
  have bnd : Both B C fun F => δ ≤ p.S F-p.J F := by
    rintro F (rfl|rfl)
    exacts [min_le_left _ _,min_le_right _ _]
  have s : Sm δ (excess p B) := by
    rcases min_choice (p.S B-p.J B) (p.S C-p.J C) with r|r
    · have a := fav B (.inl rfl)
      exact smallExcess u pos (selfSm.mono r.ge) ij a.1 a.2
    have a := fav C (.inr rfl)
    exact u.excessBack pos.le (smallExcess u.flip pos (selfSm.mono r.ge) ij a.1 a.2)
  have t := u.flip.excessBack pos.le s
  have bs : Both B C fun F => Sm δ (excess p F) := by
    rintro F (rfl|rfl)
    exacts [s,t]
  have both (x : Fin 4) (ex : x=0 ∨ x=2) :
      Both B C (fun F => Sm δ (Top p F x)) := by
    have q : p.Amax B = p.G B x ∨ p.Amax C = p.G C x := by
      by_contra! n
      rcases ex with rfl|rfl
      · apply aligned u eq pos bnd bs (.inr ⟨rfl,rfl⟩ : (2:Fin 4)=0 ∧ (0:Fin 4)=2 ∨ (2:Fin 4)=2 ∧ (0:Fin 4)=0)
        intro F f
        rcases f with rfl|rfl
        exacts [(max_choice _ _).resolve_left n.1,(max_choice _ _).resolve_left n.2]
      apply aligned u eq pos bnd bs (.inl ⟨rfl,rfl⟩ : (0:Fin 4)=0 ∧ (2:Fin 4)=2 ∨ (0:Fin 4)=2 ∧ (2:Fin 4)=0)
      intro F f
      rcases f with rfl|rfl
      exacts [(max_choice _ _).resolve_right n.1,(max_choice _ _).resolve_right n.2]
    intro F f
    rcases q with k|k
    · have r : Sm δ (Top p B x) := by unfold Top; rw [←k]; exact s
      rcases f with rfl|rfl
      exacts [r,u.flip.topBack pos ex b r]
    have r : Sm δ (Top p C x) := by unfold Top; rw [←k]; exact t
    rcases f with rfl|rfl
    exacts [u.topBack pos ex c r,r]
  exact splitWalk u eq pos bnd (fun F f => ⟨both 0 (.inl rfl) F f,both 2 (.inr rfl) F f⟩)

namespace Apply
open CakeLift.Application (commonTop)
open CakeThin CakeApart
variable {M : ℕ}

/-- With no shared runner-up condition, keep the longer suffix proposed
by the two rivals and choose the numbering so the first rival marked it. -/
lemma preparePair (slopes : Paired B C M)
    (a f h : K) (k l : Cut K)
    (o : layout a h k.1 k.2 l.1 l.2) (lo : 0 ≤ a) (hi : h ≤ 1)
    (af : a ≤ f) (fh : f ≤ h)
    (hf : f-a=1/4) (fv : h-f=1/4) (lk : price id k=1/4) (ll : price id l=1/4)
    (bb : topMain B f h k l ≤ B f-B a) (cc : topMain C f h k l ≤ C f-C a) :
    CakeBorder.Solved B C := by
  by_cases runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l
  · exact CakeBorder.prepare B C (k:=k) (l:=l) o af fh hf fv lk ll bb cc runner
  push Not at runner
  have take (F : K ≃o K) (ht : topMain F f h k l ≤ F f-F a) :
      ∃ x, a ≤ x ∧ x ≤ f ∧ F f-F x=topMain F f h k l := by
    let y := F.symm (F f-topMain F f h k l)
    have z : F y = F f-topMain F f h k l := F.apply_symm_apply _
    have pos : F h-F f ≤ topMain F f h k l := le_max_left _ _
    refine ⟨y,(F.le_iff_le).mp ?_,(F.le_iff_le).mp ?_,?_⟩ <;> linarith only [z,pos,ht,F.monotone fh]
  have sep (F : K ≃o K) (n : F h-F f ≠ topMain F f h k l) :
      F h-F f < max (price F k) (price F l) := by
    by_contra! w
    exact n (max_eq_left w).symm
  have tb := sep B runner.1
  have tc := sep C runner.2
  obtain ⟨x,ax,xf,xt⟩ := take B bb
  obtain ⟨y,ay,yf,yt⟩ := take C cc
  have solve (U V : K ≃o K) (sl : Paired U V M)
      (su : U h-U f < max (price U k) (price U l))
      (sv : V h-V f < max (price V k) (price V l))
      (z : K) (az : a ≤ z) (zf : z ≤ f) (i : U f-U z=topMain U f h k l)
      (j : topMain V f h k l ≤ V f-V z) : CakeBorder.Solved U V := by
    let t := (z-a)/4
    let b : Board K := ⟨a,a+t,a+2*t,a+3*t,z,f,h,k,l,t⟩
    have gd : b.Good := by
      refine ⟨o,lo,?_,?_,?_,?_,zf,fh,hi,?_,?_,?_,?_,hf,fv,lk,ll⟩ <;>
        dsimp only [b,t] <;> linarith only [az]
    have eq : b.P U = b.S U := i.trans (max_eq_right su.le)
    have st : Flags.Start b U V := by
      rintro F (rfl|rfl)
      · exact ⟨su,eq.ge⟩
      exact ⟨sv,(le_max_right _ _).trans j⟩
    by_contra bad
    exact Mutual.impossible (M:=M) ⟨gd,sl,st,bad⟩ eq
  rcases le_total x y with xy|yx
  · exact solve B C slopes tb tc x ax xf xt (by linarith only [yt,C.monotone xy])
  exact reverseRivals (solve C B (slopes.swap) tc tb y ay yf yt
    (by linarith only [xt,B.monotone yx]))

lemma rightPair (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (CakeApart.value E) H) (succ : H.val+1=J.val)
    (slopes : Paired (E 0) (E 1) M) :
    CakeBack.Solved (fun i => ⇑(E i)) := by
  have eq : (fun i => ⇑(E i)) = (![⇑(E 0),⇑(E 1),id,id] : Fin 4 → K → K) := by
    funext i y
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun f : K ≃o K => f y) (dup 0)
    exact congrArg (fun f : K ≃o K => f y) (dup 1)
  rw [eq]
  let x := CakeThin.marks (K:=K) 4
  have inc (z : ℕ) := (mesh (K:=K) (N:=4) (by decide)).2.2 z
  have width (z : ℕ) : x (z+1)-x z=1/4 := by simp [x,CakeThin.marks]; ring
  have main (U V : Fin 4) (u : U≠H) (v : V≠H) (j : J≠H)
      (ok : CakeBorder.layout (x H.val) (x (J.val+1)) (x U.val) (x (U.val+1))
        (x V.val) (x (V.val+1))) :
      CakeBorder.Solved (E 0) (E 1) := by
    have b (i : Fin 4) (hi : rival (n:=2) i) :
        max (CakeApart.value E i J) (max (CakeApart.value E i U) (CakeApart.value E i V)) ≤ CakeApart.value E i H :=
      max_le (top i hi J j).le (max_le (top i hi U u).le (top i hi V v).le)
    have b₀ := b 0 (.inl rfl)
    have b₁ := b 1 (.inr rfl)
    unfold CakeApart.value CakeThin.scores at b₀ b₁
    rw [succ] at b₀ b₁
    have lo : 0 ≤ x H.val := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hi : x (J.val+1) ≤ 1 := (div_le_one (by positivity : (0:K) < ((4:ℕ):K))).mpr
      (by exact_mod_cast (show J.val+1 ≤ 4 by omega))
    exact preparePair slopes (x H.val) (x J.val) (x (J.val+1))
      (x U.val,x (U.val+1)) (x V.val,x (V.val+1)) ok lo hi
      (by rw [←succ]; exact inc _) (inc _)
      (by rw [←succ]; exact width _) (width _) (width _) (width _) b₀ b₁
  have z : x 0 = 0 := (mesh (K:=K) (N:=4) (by decide)).1
  have y : x 4 = 1 := (mesh (K:=K) (N:=4) (by decide)).2.1
  have idx : H=0 ∧ J=1 ∨ H=1 ∧ J=2 ∨ H=2 ∧ J=3 := by omega
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact main 2 3 (by decide) (by decide) (by decide)
      ⟨inc 2,inc 3,.inl ⟨z,rfl,rfl,y⟩⟩
  · exact main 0 3 (by decide) (by decide) (by decide)
      ⟨inc 0,inc 3,.inr (.inl ⟨z,rfl,rfl,y⟩)⟩
  exact main 0 1 (by decide) (by decide) (by decide)
    ⟨inc 0,inc 1,.inr (.inr (.inl ⟨z,rfl,rfl,y⟩))⟩

lemma applyPair (E : Fin 4 → K ≃o K) (dup : copy E)
    (slopes : Paired (E 0) (E 1) M) :
    CakeBack.Solved (fun i => ⇑(E i)) := by
  by_contra bad
  obtain ⟨H,top⟩ := commonTop E dup bad
  by_cases hasNext : H.val+1<4
  · exact bad (rightPair E dup H ⟨_,hasNext⟩ top rfl slopes)
  have last : H=3 := by exact (by decide : ∀ x : Fin 4, ¬(x.val+1<4) → x=3) H hasNext
  subst H
  let D := fun i => reflected (E i)
  have dup' : copy D := by
    intro j
    ext x
    simp [D,dup j,reflected]
  have val (i z : Fin 4) : CakeApart.value D i z = CakeApart.value E i z.rev := by
    change (1-E i (1-CakeThin.marks 4 (z.val+1))) - (1-E i (1-CakeThin.marks 4 z.val)) =
      E i (CakeThin.marks 4 (z.rev.val+1))-E i (CakeThin.marks 4 z.rev.val)
    have a : 1-CakeThin.marks (K:=K) 4 (z.val+1)=CakeThin.marks 4 z.rev.val := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    have b : 1-CakeThin.marks (K:=K) 4 z.val=CakeThin.marks 4 (z.rev.val+1) := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    rw [a,b]; ring
  apply bad
  apply turn E
  refine rightPair (M:=M) D dup' 0 1 ?_ rfl ?_
  · intro i hi j ne
    rw [val,val]
    have r : ∀ j : Fin 4, j ≠ 0 → j.rev ≠ 3 := by decide
    exact top i hi j.rev (r j ne)
  intro x y a b c
  have h := slopes (1-y) (1-x) (by linarith only [c]) (by linarith only [b]) (by linarith only [a])
  have d (F : K ≃o K) : reflected F y - reflected F x = F (1-x) - F (1-y) := by
    change (1-F (1-y))-(1-F (1-x)) = _
    ring
  unfold D
  rwa [d,d]
end Apply
end
end Mutual
end CakeLift

theorem cake_four_comparable_rivals_field_allocation
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C : K ≃o K) (M : ℕ)
    (fix : ∀ E : K ≃o K, E = B ∨ E = C → E 0 = 0 ∧ E 1 = 1)
    (ratio : ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
      B y-B x ≤ M*(C y-C x) ∧ C y-C x ≤ M*(B y-B x)) :
    let F : Fin 4 → K → K := ![⇑B,⇑C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then F i (x (r.val+1)) - F i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then F i (x (r.val+1)) - F i (x r.val) else 0 := by
  intro F
  let E : Fin 4 → K ≃o K := ![B,C,OrderIso.refl K,OrderIso.refl K]
  have copies : CakeApart.copy E := by intro i; fin_cases i <;> rfl
  have h := CakeLift.Mutual.Apply.applyPair E copies ratio
  have e : (fun i => ⇑(E i)) = F := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h
