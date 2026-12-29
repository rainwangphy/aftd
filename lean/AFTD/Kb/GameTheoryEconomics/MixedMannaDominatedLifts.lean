import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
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
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_dominated_lifts

Topic: fair_division   Node: 27930c0648c0

Provenance: helper lemma. IN-3398, OP-13, arXiv:1807.10684. Local counterexample to using a direct transfer after both tests fail on the way to mixed_manna_stage_triangle. Adapts the grouped enumeration for mixed_manna_joint_stage_obstruction with one distinguished chore.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. On ten items with common weak signs there is a ready stage X for agent 0 with utility minus 48 failing toward 1, such that every strict endpoint has 2 failing toward 0. MannaLift.blocked includes two more properties. At every B with agents 0 and 1 strictly above minus 48 and minus 47 respectively, either a 2 toward 0 failure weakly matches both the 1 and 2 utilities at B, or a 2 toward 1 failure gives 0 strictly above minus 48 and weakly matches the 2 utility at B. The latter alternative also holds for every 1 toward 0 failure with agent 1 at least minus 47. From X one can change the owner of a single item to strictly raise agent 0 without hurting agent 2. But every such change is Pareto dominated by the same allocation P, with strict improvement for 1.
-/

namespace MannaLift
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 11500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
def g : I → I → ℤ := ![![3,129,132],![132,3,129],![129,132,3]]
def charge : I → ℤ := ![45,44,45]
def small (x : G) : ℤ := if 3 ≤ x.val ∧ x.val < 8 then 1 else 0
def u (i : I) (x : G) : ℤ :=
  (if x = 0 then g i 0 else 0) + (if x = 1 then g i 1 else 0) +
  (if x = 2 then g i 2 else 0) - (if x = 9 then 264 else 0) - 45 * small x - (if x = 8 then charge i else 0)
noncomputable def v (i : I) (x : G) : ℝ := u i x
def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def n (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, small t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)

def calcPay (a b c d e : I) (r : I → ℤ) (i j : I) :=
  (if a = j then g i 0 else 0) + (if b = j then g i 1 else 0) +
  (if c = j then g i 2 else 0) - (if d = j then 264 else 0) - 45 * r j - (if e = j then charge i else 0)

def necessary (a b c d e : I) (r : I → ℤ) (q : I → I → ℤ) (i j : I) :=
  q i i < q i j ∧
  (e = i → q i i + charge i < q i j) ∧
  (d = i → q i i + 264 < q i j) ∧
  (0 < r i → q i i + 45 < q i j) ∧
  (a = j → q i i + g i 0 < q i j) ∧
  (b = j → q i i + g i 1 < q i j) ∧
  (c = j → q i i + g i 2 < q i j)

def test (i j k a b c d e : I) (r : I → ℤ) (q : I → I → ℤ) :=
  (-90 ≤ q i i →
    (0 ≤ q j j → ¬ necessary a b c d e r q j k) ∧
    (-93 ≤ q k k → ¬ necessary a b c d e r q k j)) ∧
  (-48 ≤ q i i → 0 ≤ q j j → -93 ≤ q k k →
    q i i ≤ -48 ∧ q j j ≤ 0 ∧ q k k ≤ -93) ∧
  (-48 < q i i → -96 < q k k → ¬ necessary a b c d e r q k j ∧
    (-3 ≤ q j j → q k k + 45 < q k i ∧ d ≠ k ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i)) ∧
  (-48 < q i i → -47 < q j j → -96 < q k k → q j j ≤ -3 ∧ q k k ≤ -93) ∧
  (-47 ≤ q j j → -96 < q k k → ¬ necessary a b c d e r q j i)

def checks (i j k : I) :=
  ∀ (x y : Fin 6), x.val + y.val ≤ 5 → ∀ a b c d e : I,
    let r : I → ℤ := ![(x.val : ℤ), (y.val : ℤ), 5 - x.val - y.val]
    test i j k a b c d e r (calcPay a b c d e r)

theorem zero : checks 0 1 2 := by
  unfold checks test necessary
  decide +kernel
theorem counts (B : Alloc) : n B 0 + n B 1 + n B 2 = 5 := by
  have t : ∑ x, small x = 5 := by decide +kernel
  rw [← Fin.sum_univ_three (fun i => n B i),← t]
  simp only [n,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem pay_eq (B : Alloc) :
    pay B = calcPay (B 0) (B 1) (B 2) (B 9) (B 8) (n B) := by
  funext i j
  simp [pay,calcPay,u,n,sum_add_distrib,sum_sub_distrib,mul_sum,allocation_bundle]

theorem check (i j k : I) (h : checks i j k) (B : Alloc) :
    test i j k (B 0) (B 1) (B 2) (B 9) (B 8) (n B) (pay B) := by
  have hn (l : I) : 0 ≤ n B l := by
    exact sum_nonneg (fun _ _ => by unfold small; split <;> decide)
  have hx := hn 0
  have hy := hn 1
  have hz := hn 2
  have ht := counts B
  let x : Fin 6 := ⟨(n B 0).toNat, by omega⟩
  let y : Fin 6 := ⟨(n B 1).toNat, by omega⟩
  have c : x.val + y.val ≤ 5 := by dsimp [x,y]; omega
  have p : (![(x.val : ℤ), (y.val : ℤ), 5 - x.val - y.val] : I → ℤ) = n B := by
    funext t
    fin_cases t <;> simp [x,y] <;> omega
  have z := h x y c (B 0) (B 1) (B 2) (B 9) (B 8)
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
    necessary (B 0) (B 1) (B 2) (B 9) (B 8) (n B) (pay B) i j := by
  obtain ⟨s,f⟩ := ok B i j h
  have ij : i ≠ j := by rintro rfl; omega
  have self (x : G) (hx : B x = i) : pay B i i - u i x < pay B i j := by
    simpa [hx,ij] using f x
  have other (x : G) (hx : B x = j) : pay B i i + u i x < pay B i j := by
    have r := f x
    simp [hx,ij.symm] at r
    omega
  have data : ∀ l, u l 8 = -charge l ∧ u l 9 = -264 ∧ u l 0 = g l 0 ∧ u l 1 = g l 1 ∧ u l 2 = g l 2 := by
    decide +kernel
  obtain ⟨dt,d,a,b,c⟩ := data i
  refine ⟨s,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have z := self 8 e
    rw [dt] at z
    omega
  · intro e
    simpa [d] using self 9 e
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
    have q : u i x = -45 := (show ∀ l x, small x = 1 → u l x = -45 by decide +kernel) i x z
    simpa [q] using self x hx
  · intro e
    simpa [a] using other 0 e
  · intro e
    simpa [b] using other 1 e
  · intro e
    simpa [c] using other 2 e

theorem enoughGap (B : Alloc) (k i : I) (ki : k ≠ i)
    (p : pay B k k + 45 < pay B k i ∧ B 9 ≠ k ∧ B 0 ≠ i ∧ B 1 ≠ i ∧ B 2 ≠ i) :
    fails v B k i := by
  obtain ⟨g,d,a,b,c⟩ := p
  apply badOf
  refine ⟨by omega,?_⟩
  intro x
  have smallCost : x ≠ 9 → -45 ≤ u k x :=
    (show ∀ l x, x ≠ 9 → -45 ≤ u l x by decide +kernel) k x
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

theorem avg (B : Alloc) (i : I) (p : quota v i B) : -90 ≤ pay B i i := by
  obtain ⟨D,h⟩ := p
  have r (l : I) : pay D i l ≤ pay B i i := by simpa [own,cv] using h l
  have t : -270 ≤ ∑ x, u i x := (show ∀ i, -270 ≤ ∑ x, u i x by decide +kernel) i
  have z : -270 ≤ pay D i 0 + pay D i 1 + pay D i 2 := by
    rw [← Fin.sum_univ_three (fun j => pay D i j)]
    simp only [pay,allocation_bundle,sum_filter]
    rw [sum_comm]
    simpa using t
  have h0 := r 0
  have h1 := r 1
  have h2 := r 2
  omega

theorem record (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W : Alloc)
    (hx : pay X i i = -48 ∧ pay X j j = 0 ∧ pay X k k = -93)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -48)
    (he : pay E i i = -45 ∧ pay E j j = -3 ∧ pay E k k = -93)
    (hw : bad W k j ∧ pay W i i = -3 ∧ pay W k k = -96) :
    ready v i j k X ∧ fails v X i j ∧ ∀ B, endpoint v i j k X B → fails v B k i := by
  obtain ⟨xi,xj,xk⟩ := hx
  obtain ⟨ei,ej,ek⟩ := he
  obtain ⟨fw,wi,wk⟩ := hw
  have p := check i j k h
  have bound (B : Alloc) (bh : -90 ≤ pay B i i) :
      (fails v B j k → own v j B < own v j X) ∧
      (fails v B k j → own v k B < own v k X) := by
    obtain ⟨a,b⟩ := (p B).1 bh
    constructor
    · intro f
      have t : pay B j j < 0 := lt_of_not_ge (fun y => a y (need _ _ _ f))
      simp only [own,cv,Int.cast_lt]
      omega
    intro f
    have t : pay B k k < -93 := lt_of_not_ge (fun y => b y (need _ _ _ f))
    simp only [own,cv,Int.cast_lt]
    omega
  have eff : efficient v X := by
    rintro ⟨B,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (p B).2.1 (xi.ge.trans (m i)) (xj.ge.trans (m j)) (xk.ge.trans (m k))
    rcases MannaGuards.cover i j k l ij jk ki with e|e|e <;> subst l <;> omega
  have liveB (B : Alloc) (g : own v i X ≤ own v i B) : -90 ≤ pay B i i := by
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
    exact (a.2.1.1.2 Y f t).trans ((bound F (avg F i r)).2 a.2.2)
  · intro D F a Y f t
    have r := (oldTarget sign ki ij jk a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 Y f t).trans ((bound F (avg F i r)).1 a.2.2)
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


def A (i k : I) : Alloc :=
  ![if k = 0 then i else k, if k = 1 then i else k, if k = 2 then i else k,
    i,i,i,i,k,k,k]
def D : Alloc := ![2,2,2,0,0,1,1,2,2,2]
def E (i j k : I) : Alloc :=
  ![if j = 0 then k else j, if j = 1 then k else j, if j = 2 then k else j,
    i,k,k,k,k,k,j]
def W (i j k : I) : Alloc :=
  ![if i = 0 then k else i, if i = 1 then k else i, if i = 2 then k else i,
    j,k,k,k,k,k,i]

def blocked (r : I → G → ℝ) (i j k : I) (X : Alloc) : Prop :=
  own r i X = -48 ∧ ready r i j k X ∧ fails r X i j ∧
  (∀ B, endpoint r i j k X B → fails r B k i) ∧
  (∀ B, -48 < own r i B → -47 < own r j B →
    (∃ V, fails r V k i ∧ own r j B ≤ own r j V ∧ own r k B ≤ own r k V) ∨
    (∃ V, fails r V k j ∧ -48 < own r i V ∧ own r k B ≤ own r k V)) ∧
  ∀ B, fails r B j i → -47 ≤ own r j B →
    ∃ V, fails r V k j ∧ -48 < own r i V ∧ own r k B ≤ own r k V

theorem build (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W : Alloc)
    (hx : pay X i i = -48 ∧ pay X j j = 0 ∧ pay X k k = -93)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -48)
    (he : pay E i i = -45 ∧ pay E j j = -3 ∧ pay E k k = -93)
    (hw : bad W k j ∧ pay W i i = -3 ∧ pay W k k = -96)
    (fe : bad E k i) : blocked v i j k X := by
  obtain ⟨a,f,b⟩ := record i j k ij jk ki h X R E W hx fx hr he hw
  have low (B : Alloc) (l : pay B k k ≤ -96) :
      ∃ V, fails v V k j ∧ -48 < own v i V ∧ own v k B ≤ own v k V := by
    refine ⟨W,badOf _ _ _ hw.1,?_,?_⟩
    · simp only [own,cv,hw.2.1]
      norm_num
    · simp only [own,cv,Int.cast_le,hw.2.2]
      omega
  refine ⟨by simp only [own,cv,hx.1]; norm_num,a,f,b,?_,?_⟩
  · intro B x y
    rcases le_or_gt (pay B k k) (-96) with z|z
    · exact Or.inr (low B z)
    simp only [own,cv] at x y
    have g := (check i j k h B).2.2.2.1 (by exact_mod_cast x) (by exact_mod_cast y) z
    left
    refine ⟨E,badOf _ _ _ fe,?_,?_⟩
    · simpa only [own,cv,Int.cast_le,he.2.1] using g.1
    · simpa only [own,cv,Int.cast_le,he.2.2] using g.2
  · intro B x y
    apply low
    by_contra! z
    simp only [own,cv] at y
    exact (check i j k h B).2.2.2.2 (by exact_mod_cast y) z (need _ _ _ x)


def win : Alloc := ![2,2,0,0,0,0,2,2,1,2]
theorem base : blocked v 0 1 2 (A 0 2) := by
  apply build 0 1 2 (by decide) (by decide) (by decide) zero
    (A 0 2) D (E 0 1 2) (W 0 1 2)
  all_goals try unfold bad
  all_goals decide +kernel

theorem lift : ∀ (t : G) (l : I),
    let X := Function.update (A 0 2) t l
    w (A 0 2) 0 < w X 0 → w (A 0 2) 2 ≤ w X 2 →
    (∀ i, w X i ≤ w win i) ∧ w X 1 < w win 1 := by
  decide +kernel

end MannaLift
open MannaLift MannaBoundary MannaTrack MixedManna

theorem mixed_manna_dominated_lifts :
    ∃ (r : Fin 3 → Fin 10 → ℝ) (X P : Fin 10 → Fin 3),
      MannaCycle.same r ∧ blocked r 0 1 2 X ∧
      (∃ (t : Fin 10) (l : Fin 3), own r 0 X < own r 0 (Function.update X t l) ∧
        own r 2 X ≤ own r 2 (Function.update X t l)) ∧
      ∀ (t : Fin 10) (l : Fin 3), own r 0 X < own r 0 (Function.update X t l) →
        own r 2 X ≤ own r 2 (Function.update X t l) →
        (∀ i, own r i (Function.update X t l) ≤ own r i P) ∧
        own r 1 (Function.update X t l) < own r 1 P := by
  refine ⟨v,A 0 2,win,sign,base,⟨3,1,?_⟩,?_⟩
  · simp only [own,cv,Int.cast_lt,Int.cast_le]
    decide +kernel
  · intro t l
    simp only [own,cv,Int.cast_lt,Int.cast_le]
    exact lift t l
