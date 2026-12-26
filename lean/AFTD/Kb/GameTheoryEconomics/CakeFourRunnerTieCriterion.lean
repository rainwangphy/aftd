import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakeFourSeparatedRivalsCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourComparableRivalsFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourBoundedDensityFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourAdjacentRunnerField
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeFourStockGuestFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_runner_tie_criterion

Topic: fair_division   Node: 36f61d125b4e

Provenance: original. Related work: OP-4191, IN-2741, session 10. See https://www.cs.toronto.edu/~nisarg/publication.html and state/campaigns/bounded_envy_free_two_intervals/session10f.md. The starting reduction is cake_four_separated_rivals_criterion.

The existence of a uniformly bounded deterministic cake query protocol for complete envy-free division with at most two intervals per agent on all profiles of four agents with the last two identical is equivalent to the following restricted ordered-field test. For every countable linearly ordered field K consider four increasing bijections E from K onto itself fixing zero and one, with the last two equal to the identity. Give each interval the increment of the corresponding map. Suppose the first two rows strictly prefer the same quarter H among the four quarters of equal length, and in each row every quarter adjacent to H is strictly worse than some quarter other than H. For each quarter J adjacent to H assume that in at least one of the first two rows, which may depend on J, the values of the remaining two quarters U and W have the following property. Every natural multiple of their absolute difference is strictly smaller than both the lead of H over the better of U and W and the lead of the better of U and W over J. Then the unit interval has a finite subdivision with each interval assigned to one of the four agents and at most two assigned per agent, such that every agent values its own award at least as much as any other award.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CakeLift
namespace Runner
open CakeDuet CakeSlide CakeBorder Finset Flags EvenMove Mutual
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {p : Board K} {B C : K ≃o K} {i j x y : Fin 4} {δ u s t : K}

structure Miss (p : Board K) (B C : K ≃o K) : Prop where
  good : p.Good
  start : Start p B C
  bad : ¬ CakeBorder.Solved B C

lemma Miss.flip (u : Miss p B C) : Miss p C B :=
  ⟨u.good,swapBoth u.start,fun h => u.bad (reverseRivals h)⟩

def Priority (p : Board K) (B C : K ≃o K) (i : Fin 4) :=
  Both B C (fun F => ∀ j : Fin 4, j ≠ i → p.P F+p.G F j < p.S F+p.G F i)
lemma Miss.separate (u : Miss p B C) (eq : p.P B = p.S B)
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

lemma Miss.forced (u : Miss p B C)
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

lemma priority (u : Miss p B C) (eq : p.P B = p.S B) :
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

lemma Miss.seam (u : Miss p B C) (ij : OddPair i j) :
    p.J B + p.G B i < p.P B + max (p.G B j) (p.Amax B) := by
  obtain ⟨k,ne,r⟩ := initialBorder u.good (weak u.start) u.bad B (.inl rfl) i
  have h : k=j ∨ k=0 ∨ k=2 := by unfold OddPair at ij; omega
  apply lt_of_lt_of_le r
  apply add_le_add le_rfl
  rcases h with rfl|h
  · exact le_max_left _ _
  exact (evenle B h).trans (le_max_right _ _)

def Protected (p : Board K) (B C : K ≃o K) :=
  (p.S B = price B p.k → p.J C < price C p.k) ∧
  (p.S B = price B p.l → p.J C < price C p.l)

lemma Miss.protect (u : Miss p B C) (pr : Priority p B C i) : Protected p B C := by
  have g := u.good
  let R := (univ : Finset (Fin 4)).erase i
  have neR : R.Nonempty := by
    obtain ⟨k,h⟩ := exists_ne i
    exact ⟨k,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  obtain ⟨r,mem,mx⟩ := R.exists_max_image (p.G C) neR
  have ri := (mem_erase.mp mem).1
  have v := pr B (.inl rfl) r ri
  have best (k : Fin 4) (h : k≠i) : p.G C k ≤ p.G C r := mx k (mem_erase.mpr ⟨h,mem_univ _⟩)
  obtain ⟨k,ki,hi⟩ := initialBorder g (weak u.start) u.bad C (.inr rfl) i
  have h := hi.trans_le (add_le_add le_rfl (best k ki))
  obtain ⟨σ,sr,si⟩ := CakeRivals.pairPerm (show (0:Fin 4)≠1 by decide) ri
  have raw : lineUp p.a p.e (p.grant i) (p.grant r) (p.grant (σ 2)) (p.grant (σ 3)) := by
    have perm : Function.Bijective (![σ 0,σ 1,σ 2,σ 3] : A → A) := by
      have eq : (![σ 0,σ 1,σ 2,σ 3] : A → A) = σ := by funext x; fin_cases x <;> rfl
      rw [eq]
      exact σ.bijective
    have hh := switch (grantOrder g) (σ 0) (σ 1) (σ 2) (σ 3) perm
    rw [sr,si] at hh
    exact hh
  have a := best (σ 2) (by rw [←si]; exact σ.injective.ne (by decide))
  have b := best (σ 3) (by rw [←si]; exact σ.injective.ne (by decide))
  have low (k : Fin 4) (l : Cut K) (w : p.G C k ≤ p.G C r) (e : price C l ≤ p.S C) :
      price C l+p.G C k ≤ p.P C+p.G C r :=
    add_le_add (e.trans (u.start C (.inr rfl)).2) w
  have run (j₀ j₁ j₂ : Fin 4)
      (e : lineUp p.a p.e (p.grant j₀) (p.grant r) (p.grant j₁) (p.grant j₂))
      (l₀ : p.J C+p.G C j₀ ≤ p.P C+p.G C r)
      (l₁ : price C p.k+p.G C j₁ ≤ p.P C+p.G C r)
      (l₂ : price C p.l+p.G C j₂ ≤ p.P C+p.G C r) :
      price B p.k+p.G B j₁ < p.P B+p.G B r ∧ price B p.l+p.G B j₂ < p.P B+p.G B r := by
    have no := fun z => u.flip.bad ((asMenu C B g.lay g.ef g.fh e).1 z)
    have sa : p.P id+p.t ≤ 1/4+p.t := by
      change p.f-p.e+p.t ≤ 1/4+p.t
      linarith only [g.whole,g.ab,g.bc,g.cd,g.de]
    change ¬ win
      ![p.P id+price id (p.grant r),p.J id+price id (p.grant j₀),
        price id p.k+price id (p.grant j₁),price id p.l+price id (p.grant j₂)]
      ![p.P C+price C (p.grant r),p.J C+price C (p.grant j₀),
        price C p.k+price C (p.grant j₁),price C p.l+price C (p.grant j₂)]
      ![p.P B+price B (p.grant r),p.J B+price B (p.grant j₀),
        price B p.k+price B (p.grant j₁),price B p.l+price B (p.grant j₂)] at no
    simp only [grantLength g,show p.J id=1/4 from g.jlen,g.klen,g.llen] at no
    have e₀ : p.J C+price C (p.grant j₀) ≤ p.P C+price C (p.grant r) := by
      simpa only [grantValue] using l₀
    have e₁ : price C p.k+price C (p.grant j₁) ≤ p.P C+price C (p.grant r) := by
      simpa only [grantValue] using l₁
    have e₂ : price C p.l+price C (p.grant j₂) ≤ p.P C+price C (p.grant r) := by
      simpa only [grantValue] using l₂
    simpa only [grantValue] using (CakeSlide.reject no sa e₀ e₁ e₂).2
  have aa : p.J C+p.G C (σ 2) ≤ p.P C+p.G C r :=
    add_le_add ((weak u.start C (.inr rfl)).2) a
  constructor
  · intro w
    by_contra! o
    have z := run (σ 2) i (σ 3) (switch raw 0 2 1 3 (by decide)) aa
      ((add_le_add o le_rfl).trans h.le) (low _ _ b (le_max_right _ _))
    linarith only [z.1,w,v]
  intro w
  by_contra! o
  have z := run (σ 2) (σ 3) i (switch raw 0 2 3 1 (by decide)) aa
    (low _ _ b (le_max_left _ _)) ((add_le_add o le_rfl).trans h.le)
  linarith only [z.2,w,v]

open CakeLift.Tilt in
lemma Miss.limit (u : Miss p B C) (ij : OddPair i j) (pr : Priority p B C i) :
    excess p B ≤ 6*(p.S B-p.J B) ∨ excess p C ≤ 6*(p.S C-p.J C) := by
  by_contra! both
  have g := u.good
  have hi : Both B C fun F => p.J F+p.G F i < p.P F+p.G F j ∧
      5*Tilt.deficit p F i j < p.G F j-p.Amax F ∧ Tilt.deficit p F i j ≤ p.P F := by
    intro F mem
    have edge : p.J F+p.G F i < p.P F+max (p.G F j) (p.Amax F) := by
      rcases mem with rfl|rfl
      exacts [u.seam ij,u.flip.seam ij]
    have h : 6*(p.S F-p.J F) < excess p F := by
      rcases mem with rfl|rfl
      exacts [both.1,both.2]
    have w := pr F mem j (by unfold OddPair at ij; omega)
    obtain ⟨a,b⟩ := u.start F mem
    have top : p.G F j ≤ p.G F i := by linarith only [w,b]
    have e : alt p F = p.G F i := by
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      exacts [max_eq_left top,max_eq_right top]
    unfold Flags.excess at h
    rw [e] at h
    have jz : 0 ≤ p.J F := sub_nonneg.mpr (F.monotone g.fh)
    rcases max_choice (p.G F j) (p.Amax F) with r|r <;> rw [r] at edge
    · unfold Tilt.deficit
      exact ⟨edge,by linarith only [edge,h,w],by linarith only [w,b,jz]⟩
    linarith only [edge,h,a]
  obtain ⟨s,sp,lim,hit⟩ := Tilt.first (p:=p) (B:=B) (C:=C) ij (fun F f => (hi F f).1)
  have pos (F : K ≃o K) (mem : F=B ∨ F=C) : 0 < Tilt.deficit p F i j :=
    sub_pos.mpr (hi F mem).1
  have hb : Tilt.deficit p B i j ≤ p.G B j := by
    have z : 0 ≤ p.Amax B := (nz g B 0).trans (le_max_left _ _)
    linarith only [z,(hi B (.inl rfl)).2.1,pos B (.inl rfl)]
  have ok := feasible g ij sp (lim B (.inl rfl)) hb (hi B (.inl rfl)).2.2
  have q : Both B C fun F => Shield (tilt p i s) i j F := by
    intro F f
    apply safe g ij sp F (u.start F f) _ (pos F f) (lim F f)
    linarith only [(hi F f).2.1,lim F f]
  apply u.bad
  rcases hit with a|a
  · exact Tilt.finish ok ij q (reached ij sp B a)
  exact reverseRivals (Tilt.finish ok ij (swapBoth q) (reached ij sp C a))

def addOn (p : Board K) (x : Fin 4) (s : K) (F : K ≃o K) (r : Fin 4) :=
  price F (bits p x s r)

lemma Miss.inferLow (z : Miss p B C) (l : 0 ≤ s) (st : s ≤ p.t) (ex : x=0 ∨ x=2)
    (r v w : Fin 4) (ne : x≠r ∧ x≠v ∧ x≠w ∧ r≠v ∧ r≠w ∧ v≠w)
    (d : p.J B + addOn p x s B r ≤ shortVal p B x s)
    (k : price B p.k + addOn p x s B v ≤ shortVal p B x s)
    (m : price B p.l + addOn p x s B w ≤ shortVal p B x s) :
    p.J C + addOn p x s C r < shortVal p C x s ∧
    price C p.k + addOn p x s C v < shortVal p C x s ∧
    price C p.l + addOn p x s C w < shortVal p C x s := by
  have no := rejected z.good l st z.bad ex ne
  obtain ⟨len,eq⟩ := lengths z.good st ex
  unfold EvenMove.scores at no
  rw [show p.J id=1/4 from z.good.jlen,z.good.klen,z.good.llen,eq r ne.1,eq v ne.2.1,eq w ne.2.2.1] at no
  exact CakeSlide.reject no len d k m

def Remain (p : Board K) (x : Fin 4) (B : K ≃o K) (s : K) :=
  ∃ i j, OddPair i j ∧ shortVal p B x s < p.S B+addOn p x s B i

def floorVal (p : Board K) (F : K → K) :=
  min (price F p.k) (price F p.l)

lemma Miss.strong (z : Miss p B C) (l : 0 ≤ s) (st : s ≤ p.t)
    (xy : x=0 ∧ y=2 ∨ x=2 ∧ y=0) (best : p.Amax B = p.G B x)
    (order : Protected p B C) (q : Remain p x B s) :
    ∃ r v, OddPair r v ∧ shortVal p B x s <
      max (p.J B) (floorVal p B) + addOn p x s B r := by
  obtain ⟨i,j,ij,h⟩ := q
  by_contra n
  have ex : x=0 ∨ x=2 := by omega
  have ey : y=0 ∨ y=2 := by omega
  have ne : x ≠ y := by omega
  have aux {r v : Fin 4} (rv : OddPair r v) :
      p.J B + addOn p x s B r ≤ shortVal p B x s ∧
      floorVal p B + addOn p x s B r ≤ shortVal p B x s := by
    have low := le_of_not_gt (fun k => n ⟨r,v,rv,k⟩)
    exact ⟨(add_le_add (le_max_left _ _) le_rfl).trans low, (add_le_add (le_max_right _ _) le_rfl).trans low⟩
  obtain ⟨ai,bi⟩ := aux ij
  obtain ⟨aj,bj⟩ := aux (pairFlip ij)
  have low : p.S B + addOn p x s B y ≤ shortVal p B x s := by
    obtain ⟨v,w⟩ := costs (p:=p) l ex B
    have a := (w y ne).1
    have d := (evenle (p:=p) B ey).trans_eq best
    unfold FeeAt at v
    unfold Mutual.shrink at a
    unfold addOn
    linarith only [v,a,d,(z.start B (.inl rfl)).2]
  have solve (f : p.J C + addOn p x s C j ≤ shortVal p C x s)
      (c : p.S C + addOn p x s C y ≤ shortVal p C x s) : False := by
    apply z.bad
    apply Donate.contest z.good l st z.start ij xy
    · rintro F (rfl|rfl)
      exacts [low,c]
    · rintro F (rfl|rfl)
      exacts [aj,f]
    exact ⟨B,.inl rfl,h.le⟩
  unfold OddPair at ij
  unfold Board.S at h low
  unfold floorVal at bi bj
  rcases le_total (price B p.l) (price B p.k) with k|k
  · have ord := order.1 (max_eq_left k)
    rw [max_eq_left k] at h low
    rw [min_eq_right k] at bi bj
    obtain ⟨f,c,_⟩ := z.inferLow l st ex j y i (by omega) aj low bi
    rcases le_total (price C p.l) (price C p.k) with t|t
    · exact solve f.le (by unfold Board.S; rw [max_eq_left t]; exact c.le)
    obtain ⟨_,_,d⟩ := z.inferLow l st ex i y j (by omega) ai low bj
    have a := z.flip.inferLow l st ex y i j (by omega)
      ((add_le_add ord.le le_rfl).trans c.le) ((add_le_add t le_rfl).trans
        (z.inferLow l st ex j y i (by omega) aj low bi).2.2.le) d.le
    exact lt_asymm h a.2.1
  have ord := order.2 (max_eq_right k)
  rw [max_eq_right k] at h low
  rw [min_eq_left k] at bi bj
  obtain ⟨f,_,c⟩ := z.inferLow l st ex j i y (by omega) aj bi low
  rcases le_total (price C p.k) (price C p.l) with t|t
  · exact solve f.le (by unfold Board.S; rw [max_eq_right t]; exact c.le)
  obtain ⟨_,d,_⟩ := z.inferLow l st ex i j y (by omega) ai bj low
  have a := z.flip.inferLow l st ex y j i (by omega)
    ((add_le_add ord.le le_rfl).trans c.le) d.le ((add_le_add t le_rfl).trans
      (z.inferLow l st ex j i y (by omega) aj bi low).2.1.le)
  exact lt_asymm h a.2.2

lemma Miss.consume (z : Miss p B C) (pos : 0 < δ)
    (d : δ ≤ p.S B - p.J B) (e : δ ≤ p.S B - floorVal p B)
    (pr : Priority p B C i) (ij : OddPair i j)
    (small : Sm δ (excess p B)) : False := by
  obtain ⟨x,y,xy,best⟩ : ∃ x y : Fin 4, (x=0 ∧ y=2 ∨ x=2 ∧ y=0) ∧ p.Amax B = p.G B x := by
    rcases max_choice (p.G B 0) (p.G B 2) with a|a
    exacts [⟨0,2,.inl ⟨rfl,rfl⟩,a⟩,⟨2,0,.inr ⟨rfl,rfl⟩,a⟩]
  have ex : x=0 ∨ x=2 := by omega
  have tick := feeTick p ex B
  have bound := zeroSm.mx small pos.le
  have lo := le_max_left (0:K) (excess p B)
  have ord := z.protect pr
  have sep : max (p.J B) (floorVal p B)+δ ≤ p.S B := by
    rcases max_choice (p.J B) (floorVal p B) with a|a <;>
      rw [a] <;> linarith only [d,e]
  apply march (Q:=Remain p x B) pos tick tick lo lo bound bound (bv z.good)
  · refine ⟨i,j,ij,?_⟩
    have a := tick.2.1
    unfold FeeAt at a
    have w : addOn p x 0 B i = p.G B i := by
      rcases ex with rfl|rfl <;> rcases pairLeft ij with rfl|rfl <;>
        simp +decide [addOn,bits,Board.G,price,Matrix.cons_val_three]
    have xi : x≠i := by unfold OddPair at ij; omega
    rw [w]
    linarith only [a,pr B (.inl rfl) x xi]
  · intro q
    obtain ⟨v,w,r,h⟩ := z.strong (bv z.good) le_rfl xy best ord q
    have ne : x≠v := by unfold OddPair at r; omega
    unfold addOn at h
    rw [zeroPrice z.good ex v ne] at h
    have m := (costs (p:=p) (bv z.good) ex B).1
    unfold FeeAt at m
    linarith only [m,h,nz z.good B x,sep,pos,(z.start B (.inl rfl)).2]
  intro s l r q
  obtain ⟨v,w,f,h⟩ := z.strong l r xy best ord q
  have odd := pairLeft f
  have ne : x≠v := by unfold OddPair at f; omega
  unfold addOn at h
  left
  constructor
  · apply le_max_of_le_right
    have a := ((costs (p:=p) l ex B).2 v ne).1
    unfold Mutual.shrink at a
    unfold FeeAt Flags.excess
    rw [best]
    linarith only [a,h,oddle (p:=p) B odd,sep,pos]
  intro t st _ c
  have a := costDiff (p:=p) ex odd B st
  unfold FeeAt at a c
  refine ⟨v,w,f,?_⟩
  unfold addOn
  linarith only [a,c,h,sep]

def close (H J U V : K) :=
  ∀ n : ℕ, (n:K)*(max U V-min U V) < H-max U V ∧
    (n:K)*(max U V-min U V) < max U V-J

lemma Miss.near (z : Miss p B C) (pr : Priority p B C i) (ij : OddPair i j)
    (small : excess p B ≤ 6*(p.S B-p.J B)) :
    close (B p.f-B p.a) (p.J B) (price B p.k) (price B p.l) := by
  have raw (r : Fin 4) : p.G B r ≤ B p.e-B p.a := by
    have g := z.good
    have a := B.monotone g.ab
    have b := B.monotone g.bc
    have c := B.monotone g.cd
    have d := B.monotone g.de
    fin_cases r <;> simp +decide [Board.G,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      linarith only [a,b,c,d,g.ab,g.bc,g.cd,g.de]
  have hm : excess p B ≤ B p.f-B p.a-p.S B := by
    have a : alt p B ≤ B p.e-B p.a := max_le (raw 1) (raw 3)
    have v : 0 ≤ p.Amax B := (nz z.good B 0).trans (le_max_left _ _)
    have t := (z.start B (.inl rfl)).2
    unfold Board.P at t
    unfold Flags.excess Board.P
    linarith only [a,v,t]
  have positive : 0 < excess p B := by
    have v := pr B (.inl rfl) 0 (by unfold OddPair at ij; omega)
    have w := pr B (.inl rfl) 2 (by unfold OddPair at ij; omega)
    have a := oddle (p:=p) B (pairLeft ij)
    unfold Flags.excess Board.Amax
    rcases max_choice (p.G B 0) (p.G B 2) with h|h <;> rw [h] <;>
      linarith only [v,w,a]
  let D := p.S B-floorVal p B
  have dn : 0 ≤ D := sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have huge : ¬ Sm D (excess p B) := by
    intro w
    have dp : 0 < D := by
      obtain ⟨n,h⟩ := w
      exact lt_of_le_of_ne dn (fun e => by rw [←e,mul_zero] at h; exact (not_le.mpr positive) h)
    let δ := min (p.S B-p.J B) D
    have pos : 0 < δ := lt_min (sub_pos.mpr (z.start B (.inl rfl)).1) dp
    apply z.consume pos (min_le_left _ _) (min_le_right _ _) pr ij
    unfold δ
    rcases min_choice (p.S B-p.J B) D with a|a <;> rw [a]
    · exact ⟨6,by simpa using small⟩
    exact w
  intro n
  change (n:K)*D < B p.f-B p.a-p.S B ∧ (n:K)*D < p.S B-p.J B
  have a : (n:K)*D < excess p B := lt_of_not_ge fun e => huge ⟨n,e⟩
  have b : ((6*n:ℕ):K)*D < excess p B := lt_of_not_ge fun e => huge ⟨6*n,e⟩
  push_cast at b
  exact ⟨a.trans_le hm,by linarith only [b,small]⟩

lemma Miss.rare (z : Miss p B C) (eq : p.P B=p.S B) :
    close (B p.f-B p.a) (p.J B) (price B p.k) (price B p.l) ∨
    close (C p.f-C p.a) (p.J C) (price C p.k) (price C p.l) := by
  obtain ⟨i,odd,pr⟩ := priority z eq
  obtain ⟨j,ij⟩ : ∃ j, OddPair i j := by
    rcases odd with rfl|rfl
    exacts [⟨3,.inl ⟨rfl,rfl⟩⟩,⟨1,.inr ⟨rfl,rfl⟩⟩]
  rcases z.limit ij pr with k|k
  · exact .inl (z.near pr ij k)
  exact .inr (z.flip.near (swapBoth pr) ij k)

open CakeThin CakeApart
/-- With no shared runner-up condition, keep the longer suffix proposed
by the two rivals and choose the numbering so the first rival marked it. -/
lemma preparePair
    (a f h : K) (k l : Cut K)
    (o : layout a h k.1 k.2 l.1 l.2) (lo : 0 ≤ a) (hi : h ≤ 1)
    (af : a ≤ f) (fh : f ≤ h)
    (hf : f-a=1/4) (fv : h-f=1/4) (lk : price id k=1/4) (ll : price id l=1/4)
    (bb : topMain B f h k l ≤ B f-B a) (cc : topMain C f h k l ≤ C f-C a) :
    ¬ CakeBorder.Solved B C →
    close (B f-B a) (B h-B f) (price B k) (price B l) ∨
    close (C f-C a) (C h-C f) (price C k) (price C l) := by
  intro bad
  by_cases runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l
  · exact (bad (CakeBorder.prepare B C (k:=k) (l:=l) o af fh hf fv lk ll bb cc runner)).elim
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
  have solve (U V : K ≃o K)
      (su : U h-U f < max (price U k) (price U l))
      (sv : V h-V f < max (price V k) (price V l))
      (z : K) (az : a ≤ z) (zf : z ≤ f) (i : U f-U z=topMain U f h k l)
      (j : topMain V f h k l ≤ V f-V z) (n : ¬ CakeBorder.Solved U V) :
      close (U f-U a) (U h-U f) (price U k) (price U l) ∨
      close (V f-V a) (V h-V f) (price V k) (price V l) := by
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
    exact Miss.rare (p:=b) (B:=U) (C:=V) ⟨gd,st,n⟩ eq
  rcases le_total x y with xy|yx
  · exact solve B C tb tc x ax xf xt (by linarith only [yt,C.monotone xy]) bad
  exact (solve C B tc tb y ay yf yt (by linarith only [xt,B.monotone yx])
    (fun z => bad (reverseRivals z))).symm

def Rare (E : Fin 4 → K ≃o K) (H J : Fin 4) :=
  ∃ i U V : Fin 4, (i=0 ∨ i=1) ∧ U ≠ H ∧ U ≠ J ∧ V ≠ H ∧ V ≠ J ∧ U ≠ V ∧
    close (CakeApart.value E i H) (CakeApart.value E i J)
      (CakeApart.value E i U) (CakeApart.value E i V)

lemma rightPair (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (CakeApart.value E) H) (succ : H.val+1=J.val)
    (no : ¬ CakeBack.Solved (fun i => ⇑(E i))) : Rare E H J := by
  have eq : (fun i => ⇑(E i)) = (![⇑(E 0),⇑(E 1),id,id] : Fin 4 → K → K) := by
    funext i y
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun f : K ≃o K => f y) (dup 0)
    exact congrArg (fun f : K ≃o K => f y) (dup 1)
  rw [eq] at no
  let x := CakeThin.marks (K:=K) 4
  have inc (z : ℕ) := (mesh (K:=K) (N:=4) (by decide)).2.2 z
  have width (z : ℕ) : x (z+1)-x z=1/4 := by simp [x,CakeThin.marks]; ring
  have main (U V : Fin 4) (u : U≠H) (v : V≠H) (j : J≠H)
      (dis : U≠J ∧ V≠J ∧ U≠V)
      (ok : CakeBorder.layout (x H.val) (x (J.val+1)) (x U.val) (x (U.val+1))
        (x V.val) (x (V.val+1))) :
      Rare E H J := by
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
    have z := preparePair (x H.val) (x J.val) (x (J.val+1))
      (x U.val,x (U.val+1)) (x V.val,x (V.val+1)) ok lo hi
      (by rw [←succ]; exact inc _) (inc _)
      (by rw [←succ]; exact width _) (width _) (width _) (width _) b₀ b₁ no
    rcases z with a|a
    · refine ⟨0,U,V,.inl rfl,u,dis.1,v,dis.2.1,dis.2.2,?_⟩
      unfold CakeApart.value CakeThin.scores
      rw [succ]
      exact a
    refine ⟨1,U,V,.inr rfl,u,dis.1,v,dis.2.1,dis.2.2,?_⟩
    unfold CakeApart.value CakeThin.scores
    rw [succ]
    exact a
  have z : x 0 = 0 := (mesh (K:=K) (N:=4) (by decide)).1
  have y : x 4 = 1 := (mesh (K:=K) (N:=4) (by decide)).2.1
  have idx : H=0 ∧ J=1 ∨ H=1 ∧ J=2 ∨ H=2 ∧ J=3 := by omega
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact main 2 3 (by decide) (by decide) (by decide) (by decide)
      ⟨inc 2,inc 3,.inl ⟨z,rfl,rfl,y⟩⟩
  · exact main 0 3 (by decide) (by decide) (by decide) (by decide)
      ⟨inc 0,inc 3,.inr (.inl ⟨z,rfl,rfl,y⟩)⟩
  exact main 0 1 (by decide) (by decide) (by decide) (by decide)
    ⟨inc 0,inc 1,.inr (.inr (.inl ⟨z,rfl,rfl,y⟩))⟩

lemma leftPair (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (value E) H) (succ : J.val+1=H.val) (no : ¬ CakeBack.Solved (fun i => ⇑(E i))) :
    Rare E H J := by
  let D := fun i => reflected (E i)
  have dup' : copy D := by
    intro j
    ext x
    simp [D,dup j,reflected]
  have val (i z : Fin 4) : value D i z = value E i z.rev := by
    change (1-E i (1-marks 4 (z.val+1))) - (1-E i (1-marks 4 z.val)) =
      E i (marks 4 (z.rev.val+1))-E i (marks 4 z.rev.val)
    have a : 1-marks (K:=K) 4 (z.val+1)=marks 4 z.rev.val := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    have b : 1-marks (K:=K) 4 z.val=marks 4 (z.rev.val+1) := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    rw [a,b]; ring
  have rev (z : Fin 4) (p : z ≠ H.rev) : z.rev ≠ H := by
    rintro rfl
    simp at p
  have h : Lead (n:=2) (CakeApart.value D) H.rev := by
    intro i hi z p
    rw [val,val,Fin.rev_rev]
    exact top i hi _ (rev z p)
  have r : H.rev.val+1=J.rev.val := by
    change 4-(H.val+1)+1=4-(J.val+1)
    omega
  obtain ⟨i,U,V,hi,a,b,c,d,e,q⟩ := rightPair D dup' H.rev J.rev h r (fun t => no (turn E t))
  refine ⟨i,U.rev,V.rev,hi,rev U a,?_,rev V c,?_,?_,?_⟩
  · intro t
    exact b (by rw [←t,Fin.rev_rev])
  · intro t
    exact d (by rw [←t,Fin.rev_rev])
  · intro t
    exact e (by simpa using congrArg Fin.rev t)
  rwa [val,val,val,val,Fin.rev_rev,Fin.rev_rev] at q

def Test :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), copy E → (∀ i, E i 0=0 ∧ E i 1=1) →
    (∃ H, Lead (n:=2) (CakeApart.value E) H ∧
      (∀ i, rival (n:=2) i → ∀ j : Fin 4, H.val+1=j.val ∨ j.val+1=H.val →
        ∃ r, r≠H ∧ CakeApart.value E i j < CakeApart.value E i r) ∧
      ∀ J : Fin 4, H.val+1=J.val ∨ J.val+1=H.val → Rare E H J) →
      CakeBack.Solved (fun i => ⇑(E i))

lemma classify : CakeApart.TestApart ↔ Test := by
  constructor
  · rintro h L _ _ _ _ E d f ⟨H,u,w,_⟩
    exact h L E d f ⟨H,u,w⟩
  rintro h L _ _ _ _ E d f ⟨H,u,w⟩
  by_contra n
  apply n
  refine h L E d f ⟨H,u,w,?_⟩
  rintro J (a|a)
  · exact rightPair E d H J u a n
  exact leftPair E d H J u a n

end
end Runner
end CakeLift

theorem cake_four_runner_tie_criterion :
    (∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        μ 2 = μ 3 → rw_cake_envy_free_intervals 2 μ p) ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]
    (E : Fin 4 → K ≃o K), (∀ j : Fin 2, E j.succ.succ = OrderIso.refl K) →
    (∀ i, E i 0=0 ∧ E i 1=1) →
    (
      let V (i j : Fin 4) := E i (((j.val+1:ℕ):K)/((4 : ℕ):K)) - E i ((j.val:K)/((4 : ℕ):K))
      ∃ H, (∀ i, i=0 ∨ i=1 → ∀ j, j≠H → V i j < V i H) ∧
        (∀ i, i=0 ∨ i=1 → ∀ j : Fin 4, H.val+1=j.val ∨ j.val+1=H.val →
          ∃ r, r≠H ∧ V i j < V i r) ∧
        ∀ J : Fin 4, H.val+1=J.val ∨ J.val+1=H.val →
          ∃ i U W : Fin 4, (i=0 ∨ i=1) ∧ U≠H ∧ U≠J ∧ W≠H ∧ W≠J ∧ U≠W ∧
          ∀ n : ℕ, (n:K)*(max (V i U) (V i W)-min (V i U) (V i W)) < V i H-max (V i U) (V i W) ∧
            (n:K)*(max (V i U) (V i W)-min (V i U) (V i W)) < max (V i U) (V i W)-V i J) →
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then E i (x (r.val+1)) - E i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then E i (x (r.val+1)) - E i (x r.val) else 0 := by
  exact cake_four_separated_rivals_criterion.trans CakeLift.Runner.classify
