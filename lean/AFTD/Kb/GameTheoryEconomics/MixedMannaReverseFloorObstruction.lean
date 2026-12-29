import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_reverse_floor_obstruction

Topic: fair_division   Node: e8eb10cb80b1

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal obstruction in the route to ef1_po_mixed_manna_three_agents. Uses the count method of mixed_manna_joint_stage_obstruction and the definitions of mixed_manna_no_reverse_stages.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. There is a weak common sign profile on twelve items without an allocation giving all three agents nonnegative utility. For every cyclic choice i,j,k it has a ready i-stage at −74 failing toward j, all of whose strict endpoints fail from k toward i. Some failure j toward i at J = −81 has K strictly above every K at a k toward j failure with I > −74. For each D with I > −74 and J > −81, either some k toward j failure at I > −74 reaches its K or a k toward i failure reaches both its J and its K. Here I,J,K are own utilities. No maximality is asserted.
-/

namespace MannaThin
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 24500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 12
abbrev Alloc := G → I
def g : I → I → ℤ := ![![0,284,291],![291,0,284],![284,291,0]]
def charge : I → ℤ := ![74,74,74]
def small (x : G) : ℤ := if 3 ≤ x.val ∧ x.val < 10 then 1 else 0
def u (i : I) (x : G) : ℤ :=
  (if x = 0 then g i 0 else 0) + (if x = 1 then g i 1 else 0) +
  (if x = 2 then g i 2 else 0) - (if x = 11 then 577 else 0) - 73 * small x - (if x = 10 then charge i else 0)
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
  (if c = j then g i 2 else 0) - (if d = j then 577 else 0) - 73 * r j - (if e = j then charge i else 0)

def necessary (a b c d e : I) (r : I → ℤ) (q : I → I → ℤ) (i j : I) :=
  q i i < q i j ∧
  (e = i → q i i + charge i < q i j) ∧
  (d = i → q i i + 577 < q i j) ∧
  (0 < r i → q i i + 73 < q i j) ∧
  (a = j → q i i + g i 0 < q i j) ∧
  (b = j → q i i + g i 1 < q i j) ∧
  (c = j → q i i + g i 2 < q i j)

def test (i j k a b c d e : I) (r : I → ℤ) (q : I → I → ℤ) :=
  (-74 ≤ q i i →
    (0 ≤ q j j → ¬ necessary a b c d e r q j k) ∧
    (-222 ≤ q k k → ¬ necessary a b c d e r q k j)) ∧
  (-74 ≤ q i i → 0 ≤ q j j → -222 ≤ q k k →
    q i i ≤ -74 ∧ q j j ≤ 0 ∧ q k k ≤ -222) ∧
  (-74 < q i i → -227 < q k k → ¬ necessary a b c d e r q k j ∧
    (-2 ≤ q j j → q k k + 74 < q k i ∧ d ≠ k ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i)) ∧
  (-74 < q i i → -81 < q j j → -227 < q k k →
    ((q j j ≤ -2 ∧ q k k ≤ -220) ∨ (q j j ≤ -75 ∧ q k k ≤ -148) ∨
       (q j j ≤ -76 ∧ q k k ≤ -147))) ∧
  (-195 ≤ q i i → (0 ≤ q j j → ¬ necessary a b c d e r q j k) ∧
    (-147 < q k k → ¬ necessary a b c d e r q k j)) ∧
  (-76 ≤ q j j → necessary a b c d e r q j i → q j j ≤ 0 ∧ q k k ≤ -365)

def checks (i j k : I) :=
  ∀ (x y : Fin 8), x.val + y.val ≤ 7 → ∀ a b c d e : I,
    let r : I → ℤ := ![(x.val : ℤ), (y.val : ℤ), 7 - x.val - y.val]
    test i j k a b c d e r (calcPay a b c d e r)

theorem zero : checks 0 1 2 := by
  unfold checks test necessary
  decide +kernel
theorem one : checks 1 2 0 := by
  unfold checks test necessary
  decide +kernel
theorem two : checks 2 0 1 := by
  unfold checks test necessary
  decide +kernel
theorem counts (B : Alloc) : n B 0 + n B 1 + n B 2 = 7 := by
  have t : ∑ x, small x = 7 := by decide +kernel
  rw [← Fin.sum_univ_three (fun i => n B i),← t]
  simp only [n,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem pay_eq (B : Alloc) :
    pay B = calcPay (B 0) (B 1) (B 2) (B 11) (B 10) (n B) := by
  funext i j
  simp [pay,calcPay,u,n,sum_add_distrib,sum_sub_distrib,mul_sum,allocation_bundle]

theorem check (i j k : I) (h : checks i j k) (B : Alloc) :
    test i j k (B 0) (B 1) (B 2) (B 11) (B 10) (n B) (pay B) := by
  have hn (l : I) : 0 ≤ n B l := by
    exact sum_nonneg (fun _ _ => by unfold small; split <;> decide)
  have hx := hn 0
  have hy := hn 1
  have hz := hn 2
  have ht := counts B
  let x : Fin 8 := ⟨(n B 0).toNat, by omega⟩
  let y : Fin 8 := ⟨(n B 1).toNat, by omega⟩
  have c : x.val + y.val ≤ 7 := by dsimp [x,y]; omega
  have p : (![(x.val : ℤ), (y.val : ℤ), 7 - x.val - y.val] : I → ℤ) = n B := by
    funext t
    fin_cases t <;> simp [x,y] <;> omega
  have z := h x y c (B 0) (B 1) (B 2) (B 11) (B 10)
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
    necessary (B 0) (B 1) (B 2) (B 11) (B 10) (n B) (pay B) i j := by
  obtain ⟨s,f⟩ := ok B i j h
  have ij : i ≠ j := by rintro rfl; omega
  have self (x : G) (hx : B x = i) : pay B i i - u i x < pay B i j := by
    simpa [hx,ij] using f x
  have other (x : G) (hx : B x = j) : pay B i i + u i x < pay B i j := by
    have r := f x
    simp [hx,ij.symm] at r
    omega
  have data : ∀ l, u l 10 = -charge l ∧ u l 11 = -577 ∧ u l 0 = g l 0 ∧ u l 1 = g l 1 ∧ u l 2 = g l 2 := by
    decide +kernel
  obtain ⟨dt,d,a,b,c⟩ := data i
  refine ⟨s,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have z := self 10 e
    rw [dt] at z
    omega
  · intro e
    simpa [d] using self 11 e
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
    have q : u i x = -73 := (show ∀ l x, small x = 1 → u l x = -73 by decide +kernel) i x z
    simpa [q] using self x hx
  · intro e
    simpa [a] using other 0 e
  · intro e
    simpa [b] using other 1 e
  · intro e
    simpa [c] using other 2 e

theorem enoughGap (B : Alloc) (k i : I) (ki : k ≠ i)
    (p : pay B k k + 74 < pay B k i ∧ B 11 ≠ k ∧ B 0 ≠ i ∧ B 1 ≠ i ∧ B 2 ≠ i) :
    fails v B k i := by
  obtain ⟨g,d,a,b,c⟩ := p
  apply badOf
  refine ⟨by omega,?_⟩
  intro x
  have smallCost : x ≠ 11 → -74 ≤ u k x :=
    (show ∀ l x, x ≠ 11 → -74 ≤ u l x by decide +kernel) k x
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

theorem avg (B : Alloc) (i : I) (p : quota v i B) : -195 ≤ pay B i i := by
  obtain ⟨D,h⟩ := p
  have r (l : I) : pay D i l ≤ pay B i i := by simpa [own,cv] using h l
  have t : -587 ≤ ∑ x, u i x := (show ∀ i, -587 ≤ ∑ x, u i x by decide +kernel) i
  have z : -587 ≤ pay D i 0 + pay D i 1 + pay D i 2 := by
    rw [← Fin.sum_univ_three (fun j => pay D i j)]
    simp only [pay,allocation_bundle,sum_filter]
    rw [sum_comm]
    simpa using t
  have h0 := r 0
  have h1 := r 1
  have h2 := r 2
  omega

theorem record (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W T U : Alloc)
    (hx : pay X i i = -74 ∧ pay X j j = 0 ∧ pay X k k = -222)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -74)
    (he : pay E i i = -73 ∧ pay E j j = -2 ∧ pay E k k = -221)
    (hw : bad W k j ∧ pay W i i = -2 ∧ pay W k k = -227)
    (ht : bad T k i ∧ pay T j j = -76 ∧ pay T k k = -147)
    (hu : bad U k i ∧ pay U j j = 64 ∧ pay U k k = -365) :
    ready v i j k X ∧ fails v X i j ∧ ∀ B, endpoint v i j k X B → fails v B k i := by
  obtain ⟨xi,xj,xk⟩ := hx
  obtain ⟨ei,ej,ek⟩ := he
  obtain ⟨fw,wi,wk⟩ := hw
  obtain ⟨tbad,tj,tk⟩ := ht
  obtain ⟨ubad,uj,uk0⟩ := hu
  have p := check i j k h
  have bound (B : Alloc) (bh : -74 ≤ pay B i i) :
      (fails v B j k → own v j B < own v j X) ∧
      (fails v B k j → own v k B < own v k X) := by
    obtain ⟨a,b⟩ := (p B).1 bh
    constructor
    · intro f
      have t : pay B j j < 0 := lt_of_not_ge (fun y => a y (need _ _ _ f))
      simp only [own,cv,Int.cast_lt]
      omega
    intro f
    have t : pay B k k < -222 := lt_of_not_ge (fun y => b y (need _ _ _ f))
    simp only [own,cv,Int.cast_lt]
    omega
  have eff : efficient v X := by
    rintro ⟨B,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (p B).2.1 (xi.ge.trans (m i)) (xj.ge.trans (m j)) (xk.ge.trans (m k))
    rcases MannaGuards.cover i j k l ij jk ki with e|e|e <;> subst l <;> omega
  have liveB (B : Alloc) (g : own v i X ≤ own v i B) : -74 ≤ pay B i i := by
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
    have cut := (p F).2.2.2.2.1 (avg F i r)
    have q : pay D j j < -76 := by
      by_contra! t0
      obtain ⟨dj,dk⟩ := (p D).2.2.2.2.2 t0 (need _ _ _ a.1.1)
      have uk := a.1.2 U (badOf _ _ _ ubad) (by simp only [own,cv,Int.cast_lt]; omega)
      simp only [own,cv,Int.cast_lt] at uk
      omega
    have fk := a.2.1.1.2 T (badOf _ _ _ tbad) (by simp only [own,cv,Int.cast_lt]; omega)
    simp only [own,cv,Int.cast_lt] at fk
    exact (cut.2 (by omega) (need _ _ _ a.2.2)).elim
  · intro D F a Y f t
    have r := (oldTarget sign ki ij jk a.1 a.2.1 a.2.2).1
    have z := (p F).2.2.2.2.1 (avg F i r)
    have l : pay F j j < 0 := lt_of_not_ge (fun g => z.1 g (need _ _ _ a.2.2))
    apply (a.2.1.1.2 Y f t).trans
    simp only [own,cv,Int.cast_lt]
    omega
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


def blocks (r : I → G → ℝ) (i j k : I) (X : Alloc) :=
  own r i X = -74 ∧ ready r i j k X ∧ fails r X i j ∧
  (∀ B, endpoint r i j k X B → fails r B k i) ∧
  (∃ B, fails r B j i ∧ own r j B = -81 ∧
    ∀ W, fails r W k j → -74 < own r i W → own r k W < own r k B) ∧
  ∀ B, -74 < own r i B → -81 < own r j B →
    (∃ S, fails r S k i ∧ own r j B ≤ own r j S ∧ own r k B ≤ own r k S) ∨
    ∃ S, fails r S k j ∧ -74 < own r i S ∧ own r k B ≤ own r k S

theorem build (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : checks i j k) (X R E W T U L N P : Alloc)
    (hx : pay X i i = -74 ∧ pay X j j = 0 ∧ pay X k k = -222)
    (fx : bad X i j ∧ ∀ a b, bad X a b → a = i)
    (hr : ∀ l, pay R i l ≤ -74)
    (he : pay E i i = -73 ∧ pay E j j = -2 ∧ pay E k k = -221)
    (hw : bad W k j ∧ pay W i i = -2 ∧ pay W k k = -227)
    (ht : bad T k i ∧ pay T j j = -76 ∧ pay T k k = -147)
    (hu : bad U k i ∧ pay U j j = 64 ∧ pay U k k = -365)
    (hl : bad L k i ∧ pay L j j = -2 ∧ pay L k k = -220)
    (hn : bad N k i ∧ pay N j j = -75 ∧ pay N k k = -148)
    (hp : bad P j i ∧ pay P j j = -81 ∧ pay P k k = -222) :
    blocks v i j k X := by
  obtain ⟨a,f,b⟩ := record i j k ij jk ki h X R E W T U hx fx hr he hw ht hu
  have p := check i j k h
  refine ⟨by simp only [own,cv,hx.1]; norm_num,a,f,b,⟨P,badOf _ _ _ hp.1,?_,?_⟩,?_⟩
  · simp only [own,cv,hp.2.1]
    norm_num
  · intro Y fy t
    simp only [own,cv] at t
    simp only [own,cv,Int.cast_lt,hp.2.2]
    have y : -74 < pay Y i i := by exact_mod_cast t
    by_contra! n
    exact (p Y).1 y.le |>.2 n (need _ _ _ fy)
  intro B l q
  simp only [own,cv] at l q
  have x : -74 < pay B i i := by exact_mod_cast l
  have y : -81 < pay B j j := by exact_mod_cast q
  by_cases z : pay B k k ≤ -227
  · right
    refine ⟨W,badOf _ _ _ hw.1,?_,?_⟩
    · simp only [own,cv,hw.2.1]
      norm_num
    · simpa only [own,cv,Int.cast_le,hw.2.2] using z
  left
  rcases (p B).2.2.2.1 x y (by omega) with r|r|r
  · exact ⟨L,badOf _ _ _ hl.1,by simpa only [own,cv,Int.cast_le,hl.2.1] using r.1,
      by simpa only [own,cv,Int.cast_le,hl.2.2] using r.2⟩
  · exact ⟨N,badOf _ _ _ hn.1,by simpa only [own,cv,Int.cast_le,hn.2.1] using r.1,
      by simpa only [own,cv,Int.cast_le,hn.2.2] using r.2⟩
  · exact ⟨T,badOf _ _ _ ht.1,by simpa only [own,cv,Int.cast_le,ht.2.1] using r.1,
      by simpa only [own,cv,Int.cast_le,ht.2.2] using r.2⟩

def X0 : Alloc := ![2,2,0,0,0,0,0,0,2,2,2,2]
def R0 : Alloc := ![2,2,2,0,0,0,1,1,1,2,2,2]
def E0 : Alloc := ![1,2,1,0,2,2,2,2,2,2,2,1]
def W0 : Alloc := ![2,0,0,2,2,2,2,2,2,2,1,0]
def T0 : Alloc := ![1,2,1,0,2,2,2,2,2,2,1,1]
def U0 : Alloc := ![0,0,1,1,1,2,2,2,2,2,1,0]
def L0 : Alloc := ![1,2,1,2,2,2,2,2,2,2,0,1]
def N0 : Alloc := ![1,2,1,0,1,2,2,2,2,2,2,1]
def P0 : Alloc := ![2,2,1,1,1,1,1,1,2,2,2,2]
def X1 : Alloc := ![1,0,0,1,1,1,1,1,0,0,0,0]
def R1 : Alloc := ![0,0,0,1,1,1,2,2,2,0,0,0]
def E1 : Alloc := ![2,2,0,1,0,0,0,0,0,0,0,2]
def W1 : Alloc := ![1,0,1,0,0,0,0,0,0,0,2,1]
def T1 : Alloc := ![2,2,0,1,0,0,0,0,0,0,2,2]
def U1 : Alloc := ![2,1,1,2,2,0,0,0,0,0,2,1]
def L1 : Alloc := ![2,2,0,0,0,0,0,0,0,0,1,2]
def N1 : Alloc := ![2,2,0,1,2,0,0,0,0,0,0,2]
def P1 : Alloc := ![2,0,0,2,2,2,2,2,0,0,0,0]
def X2 : Alloc := ![1,2,1,2,2,2,2,2,1,1,1,1]
def R2 : Alloc := ![1,1,1,2,2,2,0,0,0,1,1,1]
def E2 : Alloc := ![1,0,0,2,1,1,1,1,1,1,1,0]
def W2 : Alloc := ![2,2,1,1,1,1,1,1,1,1,0,2]
def T2 : Alloc := ![1,0,0,2,1,1,1,1,1,1,0,0]
def U2 : Alloc := ![2,0,2,0,0,1,1,1,1,1,0,2]
def L2 : Alloc := ![1,0,0,1,1,1,1,1,1,1,2,0]
def N2 : Alloc := ![1,0,0,2,0,1,1,1,1,1,1,0]
def P2 : Alloc := ![1,0,1,0,0,0,0,0,1,1,1,1]

end MannaThin
open MannaThin MannaBoundary

theorem mixed_manna_reverse_floor_obstruction :
    ∃ (r : Fin 3 → Fin 12 → ℝ) (X Y Z : Fin 12 → Fin 3),
      MannaCycle.same r ∧ (¬ ∃ B, ∀ i, 0 ≤ own r i B) ∧
      blocks r 0 1 2 X ∧ blocks r 1 2 0 Y ∧ blocks r 2 0 1 Z := by
  refine ⟨v,X0,X1,X2,sign,?_,?_,?_,?_⟩
  · rintro ⟨B,b⟩
    have l (i : I) : 0 ≤ pay B i i := by simpa [own,cv] using b i
    have m := l 0
    have n := l 1
    have o := l 2
    have p := (check 0 1 2 zero B).2.2.2.1 (by omega) (by omega) (by omega)
    omega
  · apply build 0 1 2 (by decide) (by decide) (by decide) zero
      X0 R0 E0 W0 T0 U0 L0 N0 P0
    all_goals try unfold bad
    all_goals decide +kernel
  · apply build 1 2 0 (by decide) (by decide) (by decide) one
      X1 R1 E1 W1 T1 U1 L1 N1 P1
    all_goals try unfold bad
    all_goals decide +kernel
  · apply build 2 0 1 (by decide) (by decide) (by decide) two
      X2 R2 E2 W2 T2 U2 L2 N2 P2
    all_goals try unfold bad
    all_goals decide +kernel
