import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_complaint_path

Topic: fair_division   Node: 722e556cd256

Provenance: original. Related work: IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

For every finite set of m items and every three real additive valuations of the items, with arbitrary signs, write V(A,i,j) for i's value of j's bundle in an assignment A and U(A,i) for V(A,i,i). A failure from i to j means strict envy even allowing deletion of at most one item in total from the two bundles. For every prescribed agent i, there exist two agents j,k with i,j,k pairwise distinct, and two complete assignments A and B, each Pareto efficient. There is a complete assignment D all three of whose bundles have value at most U(A,i) to i. Every EF1 failure at A is from i to j. Every EF1 failure at B is from k to i. Either A equals B, or all the following hold. U(B,i) strictly exceeds U(A,i), while V(B,i,j) and V(B,i,k) are each at most U(A,i). There exists a complete assignment D all three of whose bundles have value at most U(B,j) to j. Also V(A,j,k) is strictly less than U(B,j), and V(A,j,i) plus U(A,j) is at most twice U(B,j).
-/

namespace MannaLink
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B : Assignment m}
set_option maxHeartbeats 1600000

def quota (v : Profile m) (i : Fin 3) (A : Assignment m) :=
  ∃ D, ∀ l, value v D i l ≤ own v i A

def eligible (v : Profile m) (i j k : Fin 3) (A : Assignment m) :=
  efficient v A ∧ live v i j k (own v i A) A ∧ quota v i A ∧
    ∀ u w, fails v A u w → u=i

theorem swap (a : eligible v i j k A) : eligible v i k j A :=
  ⟨a.1,⟨le_rfl,a.2.1.2.2,a.2.1.2.1⟩,a.2.2⟩

theorem existsHigh (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ D, eligible v i j k D ∧ ∀ C, eligible v i j k C → own v i C ≤ own v i D := by
  obtain ⟨t,h,D,d⟩ := minimum v i
  obtain ⟨⟨C,c⟩,s⟩ := mixed_manna_minimax_frontier m v hs i j k ij jk ki t h
  have u := c.1.1
  refine chooseMax (eligible v i j k) (own v i) ⟨C,c.2.1,⟨le_rfl,?_,?_⟩,⟨D,?_⟩,s _ c⟩
  · exact fun E e f => c.1.2.1 E (u.trans e) f
  · exact fun E e f => c.1.2.2 E (u.trans e) f
  · exact fun l => (d l).trans u

theorem unique (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : eligible v i j k A) (f : fails v A i j) :
    ∀ u w, fails v A u w → u=i ∧ w=j := by
  obtain ⟨D,d⟩ := a.2.2.1
  intro u w g
  have hu := a.2.2.2 u w g
  subst u
  refine ⟨rfl,?_⟩
  rcases MannaGuards.cover i j k w ij jk ki with hw|hw|hw <;> subst w
  · exact (lt_irrefl _ g.1).elim
  · rfl
  exfalso
  have di := d i
  have dj := d j
  have dk := d k
  unfold own at di dj dk
  linarith only [MannaGuarantee.total v i j k ij jk ki D,
    MannaGuarantee.total v i j k ij jk ki A,di,dj,dk,f.1,g.1]

theorem oldTarget (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : qual v i j k A) (e : endpoint v i j k A B) (f : fails v B k i) :
    quota v j B ∧ value v A j k < own v j B ∧
      value v A j i + own v j A ≤ 2 * own v j B := by
  have bound (D : Assignment m) (di : own v i A < own v i D) (dk : own v k D=own v k A) :
      own v j D ≤ own v j B :=
    (e.2.2 D ⟨di,fun H h l => (a.2 H h l).trans_eq dk.symm⟩).1
  have small : value v A j k < own v j B := by
    by_contra! bad
    obtain ⟨C,g,hc,hj⟩ := MannaCrest.flip v A i j k ij jk ki a.1
    obtain ⟨D,di,dk,dj⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm C B g f
    have dr : region v i j k A D := ⟨hc.symm.trans_lt di,
      fun H h l => (e.1.2 H h l).trans dk⟩
    exact dk.not_ge ((e.2.2 D dr).2 ((le_min (bad.trans_eq hj.symm) le_rfl).trans dj))
  obtain ⟨W,wi,wj,wk,sum⟩ := MannaThird.parts v i j k ij jk ki A a.1
  have x : value v W j j ≤ own v j B := bound W wi wk
  let C := Equiv.swap i j ∘ W
  have ci : allocation_bundle C i = allocation_bundle W j := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) W j
  have cj : allocation_bundle C j = allocation_bundle W i := by
    simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) W i
  have ck : allocation_bundle C k = allocation_bundle W k := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) W k
  have y : value v W j i ≤ own v j B := by
    have m := bound C (by simpa only [own,value,ci] using wj)
      (by simpa only [own,value,ck] using wk)
    simpa only [own,value,cj] using m
  have z : value v W j k = value v A j k := by
    linarith only [MannaGuarantee.total v j k i jk ki ij A,
      MannaGuarantee.total v j k i jk ki ij W,sum]
  refine ⟨⟨W,?_⟩,small,?_⟩
  · intro l
    rcases MannaGuards.cover i j k l ij jk ki with h|h|h <;> subst l
    · exact y
    · exact x
    · exact z.trans_le small.le
  · unfold own at *
    linarith only [x,y,sum]

theorem forced (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : eligible v i j k A) (top : ∀ C, eligible v i j k C → own v i C ≤ own v i A)
    (f : fails v A i j) (e : endpoint v i j k A B) :
    fails v B k i ∧ (∀ x y, fails v B x y → x=k ∧ y=i) ∧
      value v B i j ≤ own v i A ∧ value v B i k ≤ own v i A := by
  have p : qual v i j k A := ⟨f,fun C g h => a.2.1.2.2 C h.le g⟩
  have nji : ¬ fails v B j i := fun g =>
    (lt_irrefl _) (above hs ij jk ki p e B g le_rfl)
  have njk : ¬ fails v B j k := fun g =>
    (lt_irrefl _) (jHigh hs ij jk ki e B g e.1.1)
  have nkj : ¬ fails v B k j := fun g => (lt_irrefl _) (e.1.2 B g e.1.1)
  have q : ∀ x y, fails v B x y → x=i ∨ (x=k ∧ y=i) := by
    intro x y g
    have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ g.1
    rcases MannaGuards.cover i j k x ij jk ki with h|h|h <;> subst x
    · exact Or.inl rfl
    · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
      · exact (nji g).elim
      · exact (xy rfl).elim
      · exact (njk g).elim
    · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
      · exact Or.inr ⟨rfl,rfl⟩
      · exact (nkj g).elim
      · exact (xy rfl).elim
  have bad : fails v B k i := by
    by_contra ng
    apply e.1.1.not_ge (top B ?_)
    obtain ⟨D,d⟩ := a.2.2.1
    refine ⟨e.2.1,⟨le_rfl,?_,?_⟩,⟨D,fun l => (d l).trans e.1.1.le⟩,?_⟩
    · exact fun C h g => jHigh hs ij jk ki e C g (e.1.1.trans_le h)
    · exact fun C h g => e.1.2 C g (e.1.1.trans_le h)
    · intro x y g
      rcases q _ _ g with h|⟨rfl,rfl⟩
      · exact h
      · exact (ng g).elim
  have bj : value v B i j ≤ own v i A := by
    by_contra! lt
    obtain ⟨C,g,hc,hi⟩ := MannaCrest.flip v B k i j ki ij jk bad
    exact (e.1.2 C g (lt.trans_eq hi.symm)).not_ge hc.ge
  have bk : value v B i k ≤ own v i A := by
    by_contra! gt
    let C := Equiv.swap i k ∘ B
    have ci : allocation_bundle C i = allocation_bundle B k := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i k) B k
    have ck : allocation_bundle C k = allocation_bundle B i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i k) B i
    have cj : allocation_bundle C j = allocation_bundle B j := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ij.symm jk] using bundle_relabel (Equiv.swap i k) B j
    have ic : own v i A < own v i C := by simpa only [own,value,ci] using gt
    have kc : own v k B < own v k C := by simpa only [own,value,ck] using bad.1
    have jc : own v j B ≤ own v j C := by simp only [own,value,cj,le_refl]
    exact kc.not_ge ((e.2.2 C ⟨ic,fun D g l => (e.1.2 D g l).trans kc⟩).2 jc)
  refine ⟨bad,?_,bj,bk⟩
  intro x y g
  rcases q x y g with h|h
  · subst x
    have gy : own v i B < value v B i y := g.1
    rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
    · exact (lt_irrefl _ g.1).elim
    · exact (gy.not_ge (bj.trans e.1.1.le)).elim
    · exact (gy.not_ge (bk.trans e.1.1.le)).elim
  exact h

end MannaLink

namespace MannaLink
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B : Assignment m}
set_option maxHeartbeats 1800000

def pair (v : Profile m) (i j k : Fin 3) (A B : Assignment m) : Prop :=
  efficient v A ∧ efficient v B ∧ quota v i A ∧
    (∀ x y, fails v A x y → x=i ∧ y=j) ∧
    (∀ x y, fails v B x y → x=k ∧ y=i) ∧
    (A=B ∨ (own v i A < own v i B ∧ value v B i j ≤ own v i A ∧
      value v B i k ≤ own v i A ∧ quota v j B ∧ value v A j k < own v j B ∧
      value v A j i + own v j A ≤ 2 * own v j B))

theorem build (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : eligible v i j k A) (top : ∀ C, eligible v i j k C → own v i C ≤ own v i A)
    (f : fails v A i j) : ∃ B, pair v i j k A B := by
  have q : qual v i j k A := ⟨f,fun C g h => a.2.1.2.2 C h.le g⟩
  obtain ⟨B,e⟩ := existsEnd jk ki q
  obtain ⟨g,b,bj,bk⟩ := forced hs ij jk ki a top f e
  exact ⟨B,a.1,e.2.1,a.2.2.1,unique ij jk ki a f,b,
    Or.inr ⟨e.1.1,bj,bk,oldTarget hs ij jk ki q e g⟩⟩

theorem path (v : Profile m) (hs : MannaCycle.same v) (i : Fin 3) :
    ∃ (j k : Fin 3) (A B : Assignment m), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ pair v i j k A B := by
  obtain ⟨j,k,ij,jk,ki⟩ := (show ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i by decide) i
  obtain ⟨A,a,top⟩ := existsHigh hs ij jk ki
  by_cases f : fails v A i j
  · obtain ⟨B,h⟩ := build hs ij jk ki a top f
    exact ⟨j,k,A,B,ij,jk,ki,h⟩
  by_cases g : fails v A i k
  · obtain ⟨B,h⟩ := build hs ki.symm jk.symm ij.symm (swap a) (fun C e => top C (swap e)) g
    exact ⟨k,j,A,B,ki.symm,jk.symm,ij.symm,h⟩
  have good (x y : Fin 3) (h : fails v A x y) : False := by
    have hx := a.2.2.2 _ _ h
    subst x
    rcases MannaGuards.cover i j k y ij jk ki with u|u|u <;> subst y
    · exact (lt_irrefl _ h.1)
    · exact f h
    · exact g h
  exact ⟨j,k,A,A,ij,jk,ki,a.1,a.1,a.2.2.1,fun x y h => (good x y h).elim,
    fun x y h => (good x y h).elim,Or.inl rfl⟩

lemma reduceEff (h : efficient (MannaUnify.clip v) A) : efficient v A := by
  have e := MannaUnify.clip_eq v A h
  rintro ⟨D,w,i,l⟩
  exact h ⟨D,fun k => (e k).trans_le ((w k).trans (MannaUnify.clip_le v D k)),i,
    (e i).trans_lt (l.trans_le (MannaUnify.clip_le v D i))⟩

lemma lower (v : Profile m) (A : Assignment m) (i j : Fin 3) :
    value v A i j ≤ value (MannaUnify.clip v) A i j :=
  sum_le_sum fun x _ => MannaUnify.clip_point_le v i x

lemma quotaOfClip (e : efficient (MannaUnify.clip v) A) (q : quota (MannaUnify.clip v) i A) :
    quota v i A := by
  obtain ⟨D,d⟩ := q
  exact ⟨D,fun l => (lower v D i l).trans ((d l).trans_eq (MannaUnify.clip_eq v A e i))⟩

theorem undo (h : pair (MannaUnify.clip v) i j k A B) : pair v i j k A B := by
  obtain ⟨a,b,d,f,g,e⟩ := h
  refine ⟨reduceEff a,reduceEff b,quotaOfClip a d,
    fun x y r => f x y (MannaUnify.clip_fail v A a x y r),
    fun x y r => g x y (MannaUnify.clip_fail v B b x y r),?_⟩
  rcases e with e|⟨up,bj,bk,quotaJ,ak,sum⟩
  · exact Or.inl e
  have ea (x : Fin 3) : own (MannaUnify.clip v) x A = own v x A :=
    MannaUnify.clip_eq v A a x
  have eb (x : Fin 3) : own (MannaUnify.clip v) x B = own v x B :=
    MannaUnify.clip_eq v B b x
  rw [ea,eb] at up
  rw [ea,eb] at sum
  exact Or.inr ⟨up,(lower v B i j).trans (bj.trans_eq (ea i)),
    (lower v B i k).trans (bk.trans_eq (ea i)),quotaOfClip b quotaJ,
    (lower v A j k).trans_lt (ak.trans_eq (eb j)),
    (add_le_add_left (lower v A j i) _).trans sum⟩
end MannaLink

theorem mixed_manna_complaint_path (m : ℕ) (v : Fin 3 → Fin m → ℝ) (i : Fin 3) :
    ∃ (j k : Fin 3) (A B : Fin m → Fin 3), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      MixedManna.efficient v A ∧ MixedManna.efficient v B ∧
      (∃ D, ∀ l, MixedManna.value v D i l ≤ MixedManna.value v A i i) ∧
      (∀ x y, MannaSplit.fails v A x y → x=i ∧ y=j) ∧
      (∀ x y, MannaSplit.fails v B x y → x=k ∧ y=i) ∧
      (A=B ∨
        (MixedManna.value v A i i < MixedManna.value v B i i ∧
         MixedManna.value v B i j ≤ MixedManna.value v A i i ∧
         MixedManna.value v B i k ≤ MixedManna.value v A i i ∧
         (∃ D, ∀ l, MixedManna.value v D j l ≤ MixedManna.value v B j j) ∧
         MixedManna.value v A j k < MixedManna.value v B j j ∧
         MixedManna.value v A j i + MixedManna.value v A j j ≤ 2 * MixedManna.value v B j j)) := by
  obtain ⟨j,k,A,B,ij,jk,ki,h⟩ :=
    MannaLink.path (MannaUnify.clip v) (MannaUnify.clip_sign v) i
  exact ⟨j,k,A,B,ij,jk,ki,MannaLink.undo h⟩
