import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaClosedJumpObstruction
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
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
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_quota_peak_obstruction

Topic: fair_division   Node: 1f566358b419

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. An internal obstruction in the route to ef1_po_mixed_manna_three_agents via mixed_manna_two_quota_failures. Uses the count argument of mixed_manna_closed_jump_obstruction.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. There are three weak common sign additive rows on fifteen items with equal minimax shares −112. In cyclic order i,j,k each terminal i toward j record imposes bounds strictly below −112 on k. Among i toward j failures with k reaching minimax the highest i value is −74, attained at a ready stage with K=−76 and every strict endpoint failing k toward i. Among failures j toward k with j reaching minimax the highest outsider I is −4. Yet any assignment giving I strictly above −74 and giving k at least its minimax share has J at most −4. Hence demanding two strict improvements, one over the source peak of i and one over the outsider peak of j, while retaining quota for k can block all rotations.
-/

namespace MannaCrestCap
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 14000000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 15
abbrev Alloc := G → I
def g : I → I → ℤ := ![![0,211,214],![214,0,211],![211,214,0]]
def small (x : G) : ℤ := if 3 ≤ x.val ∧ x.val < 14 then 1 else 0
def u (i : I) (x : G) : ℤ :=
  (if x = 0 then g i 0 else 0) + (if x = 1 then g i 1 else 0) +
  (if x = 2 then g i 2 else 0) - (if x = 14 then 429 else 0) - 36 * small x
noncomputable def v (i : I) (x : G) : ℝ := u i x
def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def n (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, small t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)

def calcPay (a b c d : I) (r : I → ℤ) (i j : I) :=
  (if a = j then g i 0 else 0) + (if b = j then g i 1 else 0) +
  (if c = j then g i 2 else 0) - (if d = j then 429 else 0) - 36 * r j

def necessary (a b c d : I) (r : I → ℤ) (q : I → I → ℤ) (i j : I) :=
  q i i < q i j ∧
  (d = i → q i i + 429 < q i j) ∧
  (0 < r i → q i i + 36 < q i j) ∧
  (a = j → q i i + g i 0 < q i j) ∧
  (b = j → q i i + g i 1 < q i j) ∧
  (c = j → q i i + g i 2 < q i j)

def test (i j k a b c d : I) (r : I → ℤ) (q : I → I → ℤ) :=
  (-112 ≤ q i i →
    (-36 ≤ q j j → ¬ necessary a b c d r q j k) ∧
    (-76 ≤ q k k → ¬ necessary a b c d r q k j)) ∧
  (-74 ≤ q i i → -36 ≤ q j j → -76 ≤ q k k →
    q i i ≤ -74 ∧ q j j ≤ -36 ∧ q k k ≤ -76) ∧
  (-74 < q i i → -113 < q k k → ¬ necessary a b c d r q k j ∧
    (-4 ≤ q j j → q k k + 36 < q k i ∧ d ≠ k ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i)) ∧
  (-112 ≤ q i 0 ∨ -112 ≤ q i 1 ∨ -112 ≤ q i 2) ∧
  (-74 < q i i → -112 ≤ q k k → q j j ≤ -4) ∧
  (necessary a b c d r q j k → (-112 ≤ q i i → q j j ≤ -74) ∧ (-112 ≤ q j j → q i i ≤ -4)) ∧
  (necessary a b c d r q k j → -112 ≤ q k k → q i i ≤ -76) ∧
  (necessary a b c d r q k i → -77 < q k k → -74 < q j j → False)

def checks (i j k : I) :=
  ∀ (x y : Fin 12), x.val + y.val ≤ 11 → ∀ a b c d : I,
    let r : I → ℤ := ![(x.val : ℤ), (y.val : ℤ), 11 - x.val - y.val]
    test i j k a b c d r (calcPay a b c d r)

theorem zero : checks 0 1 2 := by
  unfold checks test necessary
  decide +kernel
theorem one : checks 1 2 0 := by
  unfold checks test necessary
  decide +kernel
theorem two : checks 2 0 1 := by
  unfold checks test necessary
  decide +kernel

theorem counts (B : Alloc) : n B 0 + n B 1 + n B 2 = 11 := by
  have t : ∑ x, small x = 11 := by decide +kernel
  rw [← Fin.sum_univ_three (fun i => n B i),← t]
  simp only [n,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem pay_eq (B : Alloc) :
    pay B = calcPay (B 0) (B 1) (B 2) (B 14) (n B) := by
  funext i j
  simp [pay,calcPay,u,n,sum_add_distrib,sum_sub_distrib,mul_sum,allocation_bundle]

theorem check (i j k : I) (h : checks i j k) (B : Alloc) :
    test i j k (B 0) (B 1) (B 2) (B 14) (n B) (pay B) := by
  have hn (l : I) : 0 ≤ n B l := by
    exact sum_nonneg (fun _ _ => by unfold small; split <;> decide)
  have hx := hn 0
  have hy := hn 1
  have hz := hn 2
  have ht := counts B
  let x : Fin 12 := ⟨(n B 0).toNat, by omega⟩
  let y : Fin 12 := ⟨(n B 1).toNat, by omega⟩
  have c : x.val + y.val ≤ 11 := by dsimp [x,y]; omega
  have p : (![(x.val : ℤ), (y.val : ℤ), 11 - x.val - y.val] : I → ℤ) = n B := by
    funext t
    fin_cases t <;> simp [x,y] <;> omega
  have z := h x y c (B 0) (B 1) (B 2) (B 14)
  dsimp only at z
  rw [p,← pay_eq B] at z
  exact z

theorem cv (B : Alloc) (i j : I) : value v B i j = (pay B i j : ℝ) := by
  simp [value,v,pay]

theorem badOf (B : Alloc) (i j : I) (h : bad B i j) : fails v B i j := by
  refine ⟨by rw [cv,cv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,cv,cv]
  unfold v
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z

theorem ok (B : Alloc) (i j : I) (h : fails v B i j) : bad B i j := by
  refine ⟨?_,?_⟩
  · have e := h.1
    rw [cv,cv] at e
    exact_mod_cast e
  intro t
  by_cases e : t ∈ allocation_bundle B i ∪ allocation_bundle B j
  · have z := h.2 t e
    rw [erase_value,erase_value,cv,cv] at z
    unfold v at z
    split_ifs at z ⊢ <;> exact_mod_cast z
  simp [allocation_bundle] at e
  have z := h.1
  rw [cv,cv] at z
  simp only [if_neg e.1,if_neg e.2,sub_zero]
  exact_mod_cast z

theorem need (B : Alloc) (i j : I) (h : fails v B i j) :
    necessary (B 0) (B 1) (B 2) (B 14) (n B) (pay B) i j := by
  obtain ⟨s,f⟩ := ok B i j h
  have ij : i ≠ j := by rintro rfl; omega
  have self (x : G) (hx : B x = i) : pay B i i - u i x < pay B i j := by
    simpa [hx,ij] using f x
  have other (x : G) (hx : B x = j) : pay B i i + u i x < pay B i j := by
    have r := f x
    simp [hx,ij.symm] at r
    omega
  have data : ∀ l, u l 14 = -429 ∧ u l 0 = g l 0 ∧ u l 1 = g l 1 ∧ u l 2 = g l 2 := by
    decide +kernel
  obtain ⟨d,a,b,c⟩ := data i
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro e
    simpa [d] using self 14 e
  · intro hp
    have ex : ∃ x, B x = i ∧ small x = 1 := by
      by_contra! nf
      have t : n B i = 0 := by
        refine sum_eq_zero (fun x hx => ?_)
        have z := nf x (by simpa [allocation_bundle] using hx)
        unfold small at z ⊢
        split at z <;> simp_all
      omega
    obtain ⟨x,hx,z⟩ := ex
    have q : u i x = -36 := (show ∀ l x, small x = 1 → u l x = -36 by decide +kernel) i x z
    simpa [q] using self x hx
  · intro e
    simpa [a] using other 0 e
  · intro e
    simpa [b] using other 1 e
  · intro e
    simpa [c] using other 2 e

theorem enoughGap (B : Alloc) (k i : I) (ki : k ≠ i)
    (p : pay B k k + 36 < pay B k i ∧ B 14 ≠ k ∧ B 0 ≠ i ∧ B 1 ≠ i ∧ B 2 ≠ i) :
    fails v B k i := by
  obtain ⟨g,d,a,b,c⟩ := p
  apply badOf
  refine ⟨by omega,?_⟩
  intro x
  have smallCost : x ≠ 14 → -36 ≤ u k x :=
    (show ∀ l x, x ≠ 14 → -36 ≤ u l x by decide +kernel) k x
  have neg : x ≠ 0 → x ≠ 1 → x ≠ 2 → u k x ≤ 0 :=
    (show ∀ l x, x ≠ 0 → x ≠ 1 → x ≠ 2 → u l x ≤ 0 by decide +kernel) k x
  by_cases h : B x = k
  · have z := smallCost (by rintro rfl; contradiction)
    rw [if_pos h,if_neg (h ▸ ki : B x ≠ i)]
    omega
  rw [if_neg h]
  split
  · have z := neg (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)
    omega
  omega

theorem sign : MannaCycle.same v := by
  let σ : G → Bool := fun x => decide (x.val < 3)
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩

theorem avg (i j k : I) (h : checks i j k) (B : Alloc) (p : quota v i B) : -112 ≤ pay B i i := by
  obtain ⟨D,g⟩ := p
  have r (l : I) : pay D i l ≤ pay B i i := by simpa [own,cv] using g l
  rcases (check i j k h D).2.2.2.1 with e|e|e
  · exact e.trans (r 0)
  · exact e.trans (r 1)
  · exact e.trans (r 2)

theorem record (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W : Alloc)
    (hx : pay X i i = -74 ∧ pay X j j = -36 ∧ pay X k k = -76)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -74)
    (he : pay E i i = -72 ∧ pay E j j = -4 ∧ pay E k k = -110)
    (hw : bad W k j ∧ pay W i i = -4 ∧ pay W k k = -113) :
    ready v i j k X ∧ fails v X i j ∧ ∀ B, endpoint v i j k X B → fails v B k i := by
  obtain ⟨xi,xj,xk⟩ := hx
  obtain ⟨ei,ej,ek⟩ := he
  obtain ⟨fw,wi,wk⟩ := hw
  have p := check i j k h
  have bound (B : Alloc) (bh : -112 ≤ pay B i i) :
      (fails v B j k → own v j B < own v j X) ∧
      (fails v B k j → own v k B < own v k X) := by
    obtain ⟨a,b⟩ := (p B).1 bh
    constructor
    · intro f
      have t : pay B j j < -36 := lt_of_not_ge (fun y => a y (need _ _ _ f))
      simp only [own,cv,Int.cast_lt]
      omega
    intro f
    have t : pay B k k < -76 := lt_of_not_ge (fun y => b y (need _ _ _ f))
    simp only [own,cv,Int.cast_lt]
    omega
  have eff : efficient v X := by
    rintro ⟨B,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (p B).2.1 (xi.ge.trans (m i)) (xj.ge.trans (m j)) (xk.ge.trans (m k))
    rcases MannaGuards.cover i j k l ij jk ki with e|e|e <;> subst l <;> omega
  have liveB (B : Alloc) (g : own v i X ≤ own v i B) : -112 ≤ pay B i i := by
    simp only [own,cv,Int.cast_le] at g
    omega
  have start : eligible v i j k X := by
    refine ⟨eff,⟨le_rfl,fun B b => (bound B (liveB B b)).1,
      fun B b => (bound B (liveB B b)).2⟩,⟨R,?_⟩,fun a b f => fx.2 a b (ok _ _ _ f)⟩
    intro l
    simp only [own,cv,Int.cast_le]
    exact (hr l).trans xi.ge
  refine ⟨⟨start,?_,?_⟩,badOf _ _ _ fx.1,?_⟩
  · intro D F a Y f t
    have r := (oldTarget sign ij.symm ki.symm jk.symm a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 Y f t).trans ((bound F (avg i j k h F r)).2 a.2.2)
  · intro D F a Y f t
    have r := (oldTarget sign ki ij jk a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 Y f t).trans ((bound F (avg i j k h F r)).1 a.2.2)
  intro B b
  have reg : region v i j k X E := by
    simp only [region,own,cv,Int.cast_lt]
    refine ⟨by omega,?_⟩
    intro Y f t
    apply lt_of_not_ge
    intro g
    exact ((p Y).2.2.1 (by omega) (by omega)).1 (need _ _ _ f)
  have ib := b.1.1
  have kb := b.1.2 W (badOf _ _ _ fw) (by simp only [own,cv,Int.cast_lt]; omega)
  have jb := (b.2.2 E reg).1
  simp only [own,cv,Int.cast_lt,Int.cast_le] at ib kb jb
  exact enoughGap _ _ _ ki (((p B).2.2.1 (by omega) (by omega)).2 (by omega))



def sample (r : I → G → ℝ) (i j k : I) (X Q : Alloc) :=
  ready r i j k X ∧ fails r X i j ∧ (∀ B, endpoint r i j k X B → fails r B k i) ∧
  own r i X = -74 ∧ own r k X = -76 ∧
  fails r Q j k ∧ own r i Q = -4 ∧ own r j Q = -110 ∧
  covers r i (-112) ∧ (∃ D, ∀ l, value r D i l ≤ -112) ∧
  (∀ B, fails r B j k →
    (-112 ≤ own r i B → own r j B ≤ -74) ∧ (-112 ≤ own r j B → own r i B ≤ -4)) ∧
  (∀ D E, terminal r i j k D E →
    ∀ W, fails r W k j → own r i D < own r i W → own r k W < -112) ∧
  (∀ P, -74 < own r i P → -112 ≤ own r k P → own r j P ≤ -4)

theorem build (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W Q Y Z : Alloc)
    (hx : pay X i i = -74 ∧ pay X j j = -36 ∧ pay X k k = -76)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -112)
    (he : pay E i i = -72 ∧ pay E j j = -4 ∧ pay E k k = -110)
    (hw : bad W k j ∧ pay W i i = -4 ∧ pay W k k = -113)
    (hq : bad Q j k ∧ pay Q i i = -4 ∧ pay Q j j = -110)
    (hy : bad Y j k ∧ pay Y i i = -76 ∧ pay Y j j = -74)
    (hz : bad Z k j ∧ pay Z i i = -76 ∧ pay Z k k = -77) :
    sample v i j k X Q := by
  obtain ⟨a,f,b⟩ := record i j k ij jk ki h X R E W hx fx (fun l => (hr l).trans (by decide)) he hw
  have p := check i j k h
  refine ⟨a,f,b,?_,?_,badOf _ _ _ hq.1,?_,?_,?_,⟨R,?_⟩,?_,?_,?_⟩
  · simp only [own,cv,hx.1]; norm_num
  · simp only [own,cv,hx.2.2]; norm_num
  · simp only [own,cv,hq.2.1]; norm_num
  · simp only [own,cv,hq.2.2]; norm_num
  · intro D
    rcases (p D).2.2.2.1 with x|x|x
    · exact ⟨0,by rw [cv]; exact_mod_cast x⟩
    · exact ⟨1,by rw [cv]; exact_mod_cast x⟩
    · exact ⟨2,by rw [cv]; exact_mod_cast x⟩
  · intro l
    rw [cv]
    exact_mod_cast hr l
  · intro B fail
    simp only [own,cv]
    exact_mod_cast (p B).2.2.2.2.2.1 (need _ _ _ fail)
  · intro D F r P fp l
    by_contra! up
    rw [own,cv] at up
    have d := (p P).2.2.2.2.2.2.1 (need _ _ _ fp) (by exact_mod_cast up)
    have iy : own v i D < own v i Y := by
      simp only [own,cv,Int.cast_lt] at l ⊢
      exact l.trans_le (d.trans_eq hy.2.1.symm)
    have iz : own v i D < own v i Z := by
      simp only [own,cv,Int.cast_lt] at l ⊢
      exact l.trans_le (d.trans_eq hz.2.1.symm)
    have u := jHigh sign ij jk ki r.2.1 Y (badOf _ _ _ hy.1) iy
    have w := r.2.1.1.2 Z (badOf _ _ _ hz.1) iz
    simp only [own,cv,Int.cast_lt,hy.2.2,hz.2.2] at u w
    exact (p F).2.2.2.2.2.2.2 (need _ _ _ r.2.2) w u
  · intro P
    simp only [own,cv]
    exact_mod_cast (p P).2.2.2.2.1
def X0 : Alloc := ![2,2,0,0,0,0,0,0,0,0,0,1,2,2,2]
def R0 : Alloc := ![2,2,2,0,0,0,0,1,1,1,1,2,2,2,2]
def E0 : Alloc := ![1,2,1,0,0,2,2,2,2,2,2,2,2,2,1]
def W0 : Alloc := ![2,0,0,1,1,2,2,2,2,2,2,2,2,2,0]
def Q0 : Alloc := ![1,0,0,1,1,1,1,1,1,1,1,1,2,2,0]
def Z0 : Alloc := ![2,0,0,0,0,1,2,2,2,2,2,2,2,2,0]
def X1 : Alloc := ![1,0,0,1,1,1,1,1,1,1,1,2,0,0,0]
def R1 : Alloc := ![0,0,0,1,1,1,1,2,2,2,2,0,0,0,0]
def E1 : Alloc := ![2,2,0,1,1,0,0,0,0,0,0,0,0,0,2]
def W1 : Alloc := ![1,0,1,2,2,0,0,0,0,0,0,0,0,0,1]
def Q1 : Alloc := ![1,2,1,2,2,2,2,2,2,2,2,2,0,0,1]
def Z1 : Alloc := ![1,0,1,1,1,2,0,0,0,0,0,0,0,0,1]
def X2 : Alloc := ![1,2,1,2,2,2,2,2,2,2,2,0,1,1,1]
def R2 : Alloc := ![1,1,1,2,2,2,2,0,0,0,0,1,1,1,1]
def E2 : Alloc := ![1,0,0,2,2,1,1,1,1,1,1,1,1,1,0]
def W2 : Alloc := ![2,2,1,0,0,1,1,1,1,1,1,1,1,1,2]
def Q2 : Alloc := ![2,2,0,0,0,0,0,0,0,0,0,0,1,1,2]
def Z2 : Alloc := ![2,2,1,2,2,0,1,1,1,1,1,1,1,1,2]

end MannaCrestCap
open MannaCrestCap

theorem mixed_manna_quota_peak_obstruction :
    ∃ (r : Fin 3 → Fin 15 → ℝ) (A B C D E F : Fin 15 → Fin 3),
      MannaCycle.same r ∧ sample r 0 1 2 A B ∧ sample r 1 2 0 C D ∧ sample r 2 0 1 E F := by
  refine ⟨v,X0,Q0,X1,Q1,X2,Q2,sign,?_,?_,?_⟩
  · apply build 0 1 2 (by decide) (by decide) (by decide) zero
      X0 R0 E0 W0 Q0 X1 Z0
    all_goals try unfold bad
    all_goals decide +kernel
  · apply build 1 2 0 (by decide) (by decide) (by decide) one
      X1 R1 E1 W1 Q1 X2 Z1
    all_goals try unfold bad
    all_goals decide +kernel
  · apply build 2 0 1 (by decide) (by decide) (by decide) two
      X2 R2 E2 W2 Q2 X0 Z2
    all_goals try unfold bad
    all_goals decide +kernel
