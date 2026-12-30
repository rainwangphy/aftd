import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPairedExchangeObstruction
import AFTD.Kb.GameTheoryEconomics.MixedMannaRaiseFloor
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoJointRise
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.MixedMannaOutsiderExposure
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mixed_manna_terminal_exchange_obstruction

Topic: fair_division   Node: 55f3eaef9ebe

Provenance: helper lemma. IN-3546, OP-13, arXiv:1807.10684, Theorem 2. Structural step toward mixed_manna_stage_triangle. See state/campaigns/manna3546/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. There is a common weak sign profile on ten items admitting no allocation with all three own utilities nonnegative, with ready stages X for agent 0 and Y for agent 1. These very stages start terminal records from 0 toward 1 and 1 toward 2 respectively. For each stage A in its roles i,j,k there are failures from j toward i at C and from k toward i at D with j strictly better off at D than at C and k strictly better off at C than at D. No allocation simultaneously beats i at A, j at C and k at D. Such a pair blocks every higher proposed floor in the sufficient test of mixed_manna_raise_floor.
-/

namespace MannaDualBox
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
def g : I → Fin 5 → ℤ := ![![11,17,19,-43,4],![5,0,3,-10,2],![9,11,7,-22,4]]
def costR : I → ℤ := ![8,2,4]
def costS : I → ℤ := ![9,2,4]
def markR (x : G) : ℤ := if 5 ≤ x.val ∧ x.val < 8 then 1 else 0
def markS (x : G) : ℤ := if 8 ≤ x.val then 1 else 0
def u (i : I) (x : G) : ℤ :=
  (if x = 0 then g i 0 else 0) + (if x = 1 then g i 1 else 0) +
  (if x = 2 then g i 2 else 0) + (if x = 3 then g i 3 else 0) +
  (if x = 4 then g i 4 else 0) - costR i * markR x - costS i * markS x
noncomputable def v (i : I) (x : G) : ℝ := u i x
def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def nR (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, markR t
def nS (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, markS t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)

def calcPay (a b c d e : I) (r s : I → ℤ) (i j : I) :=
  (if a = j then g i 0 else 0) + (if b = j then g i 1 else 0) +
  (if c = j then g i 2 else 0) + (if d = j then g i 3 else 0) +
  (if e = j then g i 4 else 0) - costR i * r j - costS i * s j

def necessary (a b c d e : I) (r s : I → ℤ) (q : I → I → ℤ) (i j : I) :=
  q i i < q i j ∧
  (d = i → q i i - g i 3 < q i j) ∧
  (0 < r i → q i i + costR i < q i j) ∧
  (0 < s i → q i i + costS i < q i j) ∧
  (a = j → q i i + g i 0 < q i j) ∧
  (b = j → q i i + g i 1 < q i j) ∧
  (c = j → q i i + g i 2 < q i j) ∧
  (e = j → q i i + g i 4 < q i j)


def tests (q : I → I → ℤ) (f : I → I → Prop) :=
  (¬ (-5 < q 0 0 ∧ -3 < q 1 1 ∧ -5 < q 2 2)) ∧
  (¬ (-14 < q 0 0 ∧ -1 < q 1 1 ∧ -5 < q 2 2)) ∧
  (-5 ≤ q 0 0 → 2 ≤ q 1 1 → -10 ≤ q 2 2 →
    q 0 0 ≤ -5 ∧ q 1 1 ≤ 2 ∧ q 2 2 ≤ -10) ∧
  (-23 ≤ q 0 0 → -1 ≤ q 1 1 → 4 ≤ q 2 2 →
    q 0 0 ≤ -23 ∧ q 1 1 ≤ -1 ∧ q 2 2 ≤ 4) ∧
  (-5 < q 0 0 → -11 < q 2 2 → q 1 1 ≤ 0 ∧
    (0 ≤ q 1 1 → q 2 2 ≤ -9 ∧ (-9 ≤ q 2 2 → q 0 0 ≤ 0))) ∧
  (-1 < q 1 1 → -24 < q 0 0 → q 2 2 ≤ 2 ∧
    (2 ≤ q 2 2 → q 0 0 ≤ -23 ∧ (-23 ≤ q 0 0 → q 1 1 ≤ 0))) ∧
  (-5 ≤ q 0 0 → -10 ≤ q 2 2 → ¬ f 2 1) ∧
  (-12 ≤ q 0 0 → 2 ≤ q 1 1 → ¬ f 1 2) ∧
  (-3 ≤ q 1 1 → 4 ≤ q 2 2 → ¬ f 2 0) ∧
  (-1 ≤ q 1 1 → -23 ≤ q 0 0 → ¬ f 0 2) ∧
  (-12 ≤ q 0 0 → f 2 1 → q 2 2 ≤ -7) ∧
  (-10 ≤ q 2 2 → f 2 0 → q 1 1 ≤ 0) ∧
  (-3 ≤ q 1 1 → f 0 2 → q 0 0 ≤ -14 ∧ (-2 ≤ q 1 1 → q 0 0 ≤ -16)) ∧
  (-23 ≤ q 0 0 → f 0 1 → q 2 2 ≤ 2) ∧
  (-2 < q 2 2 → f 0 1 → q 0 0 ≤ -18)

def checks (d : I) :=
  ∀ (x y : Fin 4), x.val + y.val ≤ 3 →
    ∀ (z t : Fin 3), z.val + t.val ≤ 2 → ∀ a b c e : I,
      let r : I → ℤ := ![(x.val : ℤ), (y.val : ℤ), 3 - x.val - y.val]
      let s : I → ℤ := ![(z.val : ℤ), (t.val : ℤ), 2 - z.val - t.val]
      let q := calcPay a b c d e r s
      tests q (necessary a b c d e r s q)

theorem checked0 : checks 0 := by
  unfold checks tests necessary
  decide +kernel

theorem checked1 : checks 1 := by
  unfold checks tests necessary
  decide +kernel

theorem checked2 : checks 2 := by
  unfold checks tests necessary
  decide +kernel


theorem checked (d : I) : checks d := by
  fin_cases d
  · exact checked0
  · exact checked1
  · exact checked2

theorem countsR (B : Alloc) : nR B 0 + nR B 1 + nR B 2 = 3 := by
  have t : ∑ x, markR x = 3 := by decide +kernel
  rw [← Fin.sum_univ_three (fun i => nR B i),← t]
  simp only [nR,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem countsS (B : Alloc) : nS B 0 + nS B 1 + nS B 2 = 2 := by
  have t : ∑ x, markS x = 2 := by decide +kernel
  rw [← Fin.sum_univ_three (fun i => nS B i),← t]
  simp only [nS,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem pay_eq (B : Alloc) :
    pay B = calcPay (B 0) (B 1) (B 2) (B 3) (B 4) (nR B) (nS B) := by
  funext i j
  simp [pay,calcPay,u,nR,nS,sum_add_distrib,sum_sub_distrib,mul_sum,allocation_bundle]

theorem check (B : Alloc) :
    tests (pay B) (necessary (B 0) (B 1) (B 2) (B 3) (B 4) (nR B) (nS B) (pay B)) := by
  have hr (l : I) : 0 ≤ nR B l := by
    exact sum_nonneg (fun _ _ => by unfold markR; split <;> decide)
  have hs (l : I) : 0 ≤ nS B l := by
    exact sum_nonneg (fun _ _ => by unfold markS; split <;> decide)
  have hx := hr 0
  have hy := hr 1
  have hu := hr 2
  have ht := countsR B
  let x : Fin 4 := ⟨(nR B 0).toNat, by omega⟩
  let y : Fin 4 := ⟨(nR B 1).toNat, by omega⟩
  have c : x.val + y.val ≤ 3 := by dsimp [x,y]; omega
  have p : (![(x.val : ℤ), (y.val : ℤ), 3 - x.val - y.val] : I → ℤ) = nR B := by
    funext i
    fin_cases i <;> simp [x,y] <;> omega
  have hz := hs 0
  have hw := hs 1
  have hv := hs 2
  have htot := countsS B
  let z : Fin 3 := ⟨(nS B 0).toNat, by omega⟩
  let t : Fin 3 := ⟨(nS B 1).toNat, by omega⟩
  have d : z.val + t.val ≤ 2 := by dsimp [z,t]; omega
  have q : (![(z.val : ℤ), (t.val : ℤ), 2 - z.val - t.val] : I → ℤ) = nS B := by
    funext i
    fin_cases i <;> simp [z,t] <;> omega
  have result := checked (B 3) x y c z t d (B 0) (B 1) (B 2) (B 4)
  dsimp only at result
  rw [p,q,← pay_eq B] at result
  exact result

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
    necessary (B 0) (B 1) (B 2) (B 3) (B 4) (nR B) (nS B) (pay B) i j := by
  obtain ⟨s,f⟩ := ok B i j h
  have ij : i ≠ j := by rintro rfl; omega
  have self (x : G) (hx : B x = i) : pay B i i - u i x < pay B i j := by
    simpa [hx,ij] using f x
  have other (x : G) (hx : B x = j) : pay B i i + u i x < pay B i j := by
    have r := f x
    simp [hx,ij.symm] at r
    omega
  have data : ∀ l, u l 0 = g l 0 ∧ u l 1 = g l 1 ∧ u l 2 = g l 2 ∧
      u l 3 = g l 3 ∧ u l 4 = g l 4 := by
    decide +kernel
  obtain ⟨a,b,c,d,t4⟩ := data i
  refine ⟨s,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    simpa [d] using self 3 e
  · intro hp
    have ex : ∃ x, B x = i ∧ markR x = 1 := by
      by_contra! nf
      have t : nR B i = 0 := by
        refine sum_eq_zero (fun x hx => ?_)
        have z := nf x (by simpa [allocation_bundle] using hx)
        unfold markR at z ⊢
        split at z <;> simp_all
      omega
    obtain ⟨x,hx,z⟩ := ex
    have q : u i x = -costR i :=
      (show ∀ l x, markR x = 1 → u l x = -costR l by decide +kernel) i x z
    simpa [q] using self x hx
  · intro hp
    have ex : ∃ x, B x = i ∧ markS x = 1 := by
      by_contra! nf
      have t : nS B i = 0 := by
        refine sum_eq_zero (fun x hx => ?_)
        have z := nf x (by simpa [allocation_bundle] using hx)
        unfold markS at z ⊢
        split at z <;> simp_all
      omega
    obtain ⟨x,hx,z⟩ := ex
    have q : u i x = -costS i :=
      (show ∀ l x, markS x = 1 → u l x = -costS l by decide +kernel) i x z
    simpa [q] using self x hx
  · intro e
    simpa [a] using other 0 e
  · intro e
    simpa [b] using other 1 e


  · intro e
    simpa [c] using other 2 e
  · intro e
    simpa [t4] using other 4 e

lemma facts (B : Alloc) : tests (pay B) (fails v B) := by
  obtain ⟨a,b,c,d,e,f,h,l,r,t,w,x,y,z,u⟩ := check B
  exact ⟨a,b,c,d,e,f,
    fun p q g => h p q (need B 2 1 g),
    fun p q g => l p q (need B 1 2 g),
    fun p q g => r p q (need B 2 0 g),
    fun p q g => t p q (need B 0 2 g),
    fun p g => w p (need B 2 1 g),
    fun p g => x p (need B 2 0 g),
    fun p g => y p (need B 0 2 g),
    fun p g => z p (need B 0 1 g),
    fun p g => u p (need B 0 1 g)⟩

def A : Alloc := ![2,2,0,2,1,0,0,0,2,2]
def B : Alloc := ![1,0,0,0,2,0,0,1,1,1]
def L : Alloc := ![1,2,0,2,2,0,0,0,1,1]
def M : Alloc := ![2,2,0,2,2,0,0,0,0,1]
def U : Alloc := ![2,2,0,2,2,0,0,0,0,2]
def E : Alloc := ![1,2,1,1,1,2,2,2,2,2]
def F : Alloc := ![2,2,0,2,2,0,0,0,0,0]
def CA : Alloc := ![2,0,0,0,0,2,2,2,2,2]
def CB : Alloc := ![1,2,2,2,2,0,0,0,1,1]
def WA : Alloc := ![1,2,2,2,2,1,1,2,1,1]
def VA : Alloc := ![1,2,1,1,2,2,2,2,2,2]
def WB : Alloc := ![0,2,0,0,2,2,2,2,2,2]
def VB : Alloc := ![2,2,0,2,2,0,0,0,0,2]

lemma sharedSign : MannaCycle.same v := by
  let σ : G → Bool := fun x => decide (x.val < 3 ∨ x.val = 4)
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩



lemma avg (C : Alloc) (i : I) (p : quota v i C) (b t : ℤ)
    (tot : ∑ x, u i x = t) (l : 3*b - 3 < t) : b ≤ pay C i i := by
  obtain ⟨D,h⟩ := p
  have r (j : I) : pay D i j ≤ pay C i i := by simpa [own,cv] using h j
  have z : pay D i 0 + pay D i 1 + pay D i 2 = t := by
    rw [← Fin.sum_univ_three (fun j => pay D i j),← tot]
    simp only [pay,allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have h0 := r 0
  have h1 := r 1
  have h2 := r 2
  omega

lemma stageA : ready v 0 1 2 A ∧ fails v A 0 1 := by
  have hx : pay A 0 0 = -5 ∧ pay A 1 1 = 2 ∧ pay A 2 2 = -10 := by decide +kernel
  obtain ⟨xi,xj,xk⟩ := hx
  have fx : bad A 0 1 ∧ ∀ a b, bad A a b → a = 0 := by
    unfold bad
    decide +kernel
  have eff : efficient v A := by
    rintro ⟨C,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (facts C).2.2.1 (xi.ge.trans (m 0)) (xj.ge.trans (m 1))
      (xk.ge.trans (m 2))
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with h|h|h <;> subst l <;> omega
  have bound (C : Alloc) (ci : -12 ≤ pay C 0 0) (f : fails v C 1 2) :
      own v 1 C < own v 1 A := by
    have g : pay C 1 1 < 2 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have bound' (C : Alloc) (ci : -5 ≤ pay C 0 0) (f : fails v C 2 1) :
      own v 2 C < own v 2 A := by
    have g : pay C 2 2 < -10 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have start : eligible v 0 1 2 A := by
    refine ⟨eff,⟨le_rfl,?_,?_⟩,⟨(![0,0,0,0,0,0,0,0,1,2] : Alloc),?_⟩,
      fun a b f => fx.2 a b (ok _ _ _ f)⟩
    · intro C ci
      simp only [own,cv,Int.cast_le] at ci
      exact bound C (by omega)
    · intro C ci
      simp only [own,cv,Int.cast_le] at ci
      exact bound' C (by omega)
    · simp only [own,cv,Int.cast_le]
      decide +kernel
  refine ⟨⟨start,?_,?_⟩,badOf _ _ _ fx.1⟩
  · intro X D a W f t
    have r := (oldTarget (i:=1) (j:=0) (k:=2) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    have lo := avg D 0 r (-12) (-34) (by decide +kernel) (by decide)
    have ek := (facts D).2.2.2.2.2.2.2.2.2.2.1 lo a.2.2
    have wk := a.2.1.1.2 W f t
    have hy : pay L 0 0 = -5 ∧ pay L 1 1 = 1 ∧ pay L 2 2 = -7 := by decide +kernel
    by_contra! high
    simp only [own,cv,Int.cast_le] at high
    have wj := (facts W).2.2.2.2.2.2.2.2.2.2.2.1 (xk.ge.trans high) f
    have reg : region v 1 0 2 X L := by
      constructor
      · simp only [own,cv,Int.cast_lt] at t ⊢
        omega
      intro H g d
      apply (a.2.1.1.2 H g d).trans_le
      simp only [own,cv,Int.cast_le]
      omega
    have ei := (a.2.1.2.2 L reg).1
    simp only [own,cv,Int.cast_le] at ei
    simp only [own,cv,Int.cast_lt] at wk
    exact (facts D).2.2.2.2.2.2.1 (by omega) (by omega) a.2.2
  · intro X D a W f t
    have r := (oldTarget (i:=2) (j:=0) (k:=1) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 W f t).trans (bound D (avg D 0 r (-12) (-34) (by decide +kernel) (by decide)) a.2.2)

lemma stageB : ready v 1 2 0 B ∧ fails v B 1 2 := by
  have hx : pay B 0 0 = -23 ∧ pay B 1 1 = -1 ∧ pay B 2 2 = 4 := by decide +kernel
  obtain ⟨xi,xj,xk⟩ := hx
  have fx : bad B 1 2 ∧ ∀ a b, bad B a b → a = 1 := by
    unfold bad
    decide +kernel
  have eff : efficient v B := by
    rintro ⟨C,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (facts C).2.2.2.1 (xi.ge.trans (m 0)) (xj.ge.trans (m 1))
      (xk.ge.trans (m 2))
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with h|h|h <;> subst l <;> omega
  have bound (C : Alloc) (ci : -3 ≤ pay C 1 1) (f : fails v C 2 0) :
      own v 2 C < own v 2 B := by
    have g : pay C 2 2 < 4 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have bound' (C : Alloc) (ci : -1 ≤ pay C 1 1) (f : fails v C 0 2) :
      own v 0 C < own v 0 B := by
    have g : pay C 0 0 < -23 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have start : eligible v 1 2 0 B := by
    refine ⟨eff,⟨le_rfl,?_,?_⟩,⟨(![0,0,1,0,0,1,1,1,2,2] : Alloc),?_⟩,
      fun a b f => fx.2 a b (ok _ _ _ f)⟩
    · intro C ci
      simp only [own,cv,Int.cast_le] at ci
      exact bound C (by omega)
    · intro C ci
      simp only [own,cv,Int.cast_le] at ci
      exact bound' C (by omega)
    · simp only [own,cv,Int.cast_le]
      decide +kernel
  refine ⟨⟨start,?_,?_⟩,badOf _ _ _ fx.1⟩
  · intro X D a W f t
    have r := (oldTarget (i:=2) (j:=1) (k:=0) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    have lo := avg D 1 r (-3) (-10) (by decide +kernel) (by decide)
    have ek := (facts D).2.2.2.2.2.2.2.2.2.2.2.2.1 lo a.2.2
    have wk := a.2.1.1.2 W f t
    by_contra! high
    simp only [own,cv,Int.cast_le] at high
    have wj := (facts W).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (xi.ge.trans high) f
    have lx : -2 ≤ pay X 2 2 := by
      by_contra! sm
      have hy : pay U 0 0 = -14 ∧ pay U 2 2 = -2 ∧ bad U 0 1 := by
        unfold bad
        decide +kernel
      have lt : own v 2 X < own v 2 U := by simp only [own,cv,Int.cast_lt]; omega
      have u0 := a.2.1.1.2 U (badOf _ _ _ hy.2.2) lt
      simp only [own,cv,Int.cast_lt] at u0
      omega
    have hy : pay M 0 0 = -14 ∧ pay M 1 1 = -2 ∧ pay M 2 2 = 2 := by decide +kernel
    have reg : region v 2 1 0 X M := by
      constructor
      · simp only [own,cv,Int.cast_lt] at t ⊢
        omega
      intro H g d
      simp only [own,cv,Int.cast_lt] at d ⊢
      have low := (facts H).2.2.2.2.2.2.2.2.2.2.2.2.2.2 (lx.trans_lt d) g
      omega
    obtain ⟨ei,best⟩ := a.2.1.2.2 M reg
    simp only [own,cv,Int.cast_le] at ei best
    simp only [own,cv,Int.cast_lt] at wk
    have lt := ek.2 (by omega)
    have high' : -1 ≤ pay D 1 1 := by omega
    exact (facts D).2.2.2.2.2.2.2.2.2.1 high' (by omega) a.2.2
  · intro X D a W f t
    have r := (oldTarget (i:=0) (j:=1) (k:=2) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 W f t).trans (bound D (avg D 1 r (-3) (-10) (by decide +kernel) (by decide)) a.2.2)


lemma terminalA : terminal v 0 1 2 A E := by
  have data : bad CA 2 1 ∧ bad E 2 0 ∧
      pay A 0 0 = -5 ∧ pay CA 0 0 = -3 ∧ pay CA 2 2 = -11 ∧
      pay E 0 0 = 0 ∧ pay E 1 1 = 0 ∧ pay E 2 2 = -9 := by
    unfold bad
    decide +kernel
  obtain ⟨cut,f,hx,ci,ck,a,b,c⟩ := data
  have q : qual v 0 1 2 A :=
    ⟨stageA.2,fun D g h => stageA.1.1.2.1.2.2 D h.le g⟩
  refine ⟨q,⟨⟨?_,?_⟩,?_,?_⟩,badOf _ _ _ f⟩
  · simp only [own,cv,Int.cast_lt]
    omega
  · intro D g h
    simp only [own,cv,Int.cast_lt] at h ⊢
    have l : pay D 2 2 ≤ -11 := by
      by_contra! l
      exact (facts D).2.2.2.2.2.2.1 (by omega) (by omega) g
    omega
  · rintro ⟨C,m,l,p⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m p
    have lo := m 0
    have mid := m 1
    have hi := m 2
    obtain ⟨top,h⟩ := (facts C).2.2.2.2.1 (by omega) (by omega)
    obtain ⟨other,last⟩ := h (by omega)
    have final := last (by omega)
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with e|e|e <;> subst l <;> omega
  · intro C h
    have x := h.1
    have t : own v 0 A < own v 0 CA := by simp only [own,cv,Int.cast_lt]; omega
    have y := h.2 CA (badOf _ _ _ cut) t
    simp only [own,cv,Int.cast_lt,Int.cast_le] at x y ⊢
    obtain ⟨top,rest⟩ := (facts C).2.2.2.2.1 (by omega) (by omega)
    exact ⟨by omega,fun h => (rest (by omega)).1.trans (by omega)⟩


lemma terminalB : terminal v 1 2 0 B F := by
  have data : bad CB 0 2 ∧ bad F 0 1 ∧
      pay B 1 1 = -1 ∧ pay CB 1 1 = 1 ∧ pay CB 0 0 = -24 ∧
      pay F 0 0 = -23 ∧ pay F 1 1 = 0 ∧ pay F 2 2 = 2 := by
    unfold bad
    decide +kernel
  obtain ⟨cut,f,hx,ci,ck,a,b,c⟩ := data
  have q : qual v 1 2 0 B :=
    ⟨stageB.2,fun D g h => stageB.1.1.2.1.2.2 D h.le g⟩
  refine ⟨q,⟨⟨?_,?_⟩,?_,?_⟩,badOf _ _ _ f⟩
  · simp only [own,cv,Int.cast_lt]
    omega
  · intro D g h
    simp only [own,cv,Int.cast_lt] at h ⊢
    have l : pay D 0 0 ≤ -24 := by
      by_contra! l
      exact (facts D).2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) g
    omega
  · rintro ⟨C,m,l,p⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m p
    have lo := m 0
    have mid := m 1
    have hi := m 2
    obtain ⟨top,h⟩ := (facts C).2.2.2.2.2.1 (by omega) (by omega)
    obtain ⟨other,last⟩ := h (by omega)
    have final := last (by omega)
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with e|e|e <;> subst l <;> omega
  · intro C h
    have x := h.1
    have t : own v 1 B < own v 1 CB := by simp only [own,cv,Int.cast_lt]; omega
    have y := h.2 CB (badOf _ _ _ cut) t
    simp only [own,cv,Int.cast_lt,Int.cast_le] at x y ⊢
    obtain ⟨top,rest⟩ := (facts C).2.2.2.2.2.1 (by omega) (by omega)
    exact ⟨by omega,fun h => (rest (by omega)).1.trans (by omega)⟩

def box (r : I → G → ℝ) (i j k : I) (X : Alloc) :=
  ∃ C D : Alloc, fails r C j i ∧ fails r D k i ∧
    own r j C < own r j D ∧ own r k D < own r k C ∧
    ¬ ∃ U : Alloc, own r i X < own r i U ∧ own r j C < own r j U ∧ own r k D < own r k U


lemma boxA : box v 0 1 2 A := by
  have h : bad WA 1 0 ∧ bad VA 2 0 ∧ pay A 0 0 = -5 ∧
      pay WA 1 1 = -3 ∧ pay WA 2 2 = -4 ∧ pay VA 1 1 = -2 ∧ pay VA 2 2 = -5 := by
    unfold bad
    decide +kernel
  obtain ⟨p,q,x,y,z,w,t⟩ := h
  refine ⟨WA,VA,badOf _ _ _ p,badOf _ _ _ q,?_,?_,?_⟩
  · simp only [own,cv,y,w,Int.cast_lt]; decide
  · simp only [own,cv,t,z,Int.cast_lt]; decide
  · rintro ⟨D,a,b,c⟩
    simp only [own,cv,x,y,t,Int.cast_lt] at a b c
    exact (facts D).1 ⟨a,b,c⟩

lemma boxB : box v 1 2 0 B := by
  have h : bad WB 2 1 ∧ bad VB 0 1 ∧ pay B 1 1 = -1 ∧
      pay WB 2 2 = -5 ∧ pay WB 0 0 = -13 ∧ pay VB 2 2 = -2 ∧ pay VB 0 0 = -14 := by
    unfold bad
    decide +kernel
  obtain ⟨p,q,x,y,z,w,t⟩ := h
  refine ⟨WB,VB,badOf _ _ _ p,badOf _ _ _ q,?_,?_,?_⟩
  · simp only [own,cv,y,w,Int.cast_lt]; decide
  · simp only [own,cv,t,z,Int.cast_lt]; decide
  · rintro ⟨D,a,b,c⟩
    simp only [own,cv,x,y,t,Int.cast_lt] at a b c
    exact (facts D).2.1 ⟨c,a,b⟩

lemma negative : ¬ ∃ D : Alloc, ∀ i, 0 ≤ own v i D := by
  rintro ⟨D,h⟩
  have h' (i) : 0 ≤ pay D i i := by simpa [own,cv] using h i
  exact (facts D).1 ⟨lt_of_lt_of_le (by decide) (h' 0),lt_of_lt_of_le (by decide) (h' 1),
    lt_of_lt_of_le (by decide) (h' 2)⟩

end MannaDualBox
open MannaDualBox MannaTrack MannaSplit MannaBoundary

theorem mixed_manna_terminal_exchange_obstruction :
    ∃ (r : Fin 3 → Fin 10 → ℝ) (X Y D H : Fin 10 → Fin 3),
      MannaCycle.same r ∧ (¬ ∃ U : Fin 10 → Fin 3, ∀ i, 0 ≤ own r i U) ∧
      ready r 0 1 2 X ∧ terminal r 0 1 2 X D ∧ box r 0 1 2 X ∧
      ready r 1 2 0 Y ∧ terminal r 1 2 0 Y H ∧ box r 1 2 0 Y := by
  exact ⟨v,A,B,E,F,sharedSign,negative,stageA.1,terminalA,boxA,stageB.1,terminalB,boxB⟩
