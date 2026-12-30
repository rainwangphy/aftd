import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs

/-!
# mixed_manna_paired_exchange_obstruction

Topic: fair_division   Node: b77008823b54

Provenance: helper lemma. IN-3505, OP-13, arXiv:1807.10684. Obstruction to using just the two exchanges at two consecutive ready failures in the maximal triangle route. Reuses the grouped count certificate from mixed_manna_joint_stage_obstruction. See state/campaigns/manna3505/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. There exists such a profile with m=9 for which no complete assignment gives all three agents nonnegative utility and the following property holds for both triples (i,j,k)=(0,1,2) and (1,2,0). There is a ready stage X for i failing toward j. There exist complete assignments C,D with a failure j toward i at C, a failure k toward i at D, strictly higher j utility at D than C, and strictly higher k utility at C than D. No complete assignment simultaneously gives i strictly more than its utility at X, j strictly more than its utility at C, and k strictly more than its utility at D. The three assignments X,C,D may depend on the triple.
-/

namespace MannaBoxNine
open Finset MixedManna MannaSplit MannaBoundary MannaGuarantee MannaSweep MannaLink MannaTrack
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3000

abbrev I := Fin 3
abbrev G := Fin 9
abbrev Alloc := G → I
def g : I → I → ℤ := ![![1,4,-11],![7,2,-13],![7,7,-13]]
def costR : I → ℤ := ![8,3,3]
def costS : I → ℤ := ![2,13,4]
def markR (x : G) : ℤ := if 3 ≤ x.val ∧ x.val < 7 then 1 else 0
def markS (x : G) : ℤ := if 7 ≤ x.val then 1 else 0
def u (i : I) (x : G) : ℤ :=
  (if x = 0 then g i 0 else 0) + (if x = 1 then g i 1 else 0) +
  (if x = 2 then g i 2 else 0) - costR i * markR x - costS i * markS x
noncomputable def v (i : I) (x : G) : ℝ := u i x
def pay (B : Alloc) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def nR (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, markR t
def nS (B : Alloc) (i : I) := ∑ t ∈ allocation_bundle B i, markS t
def w (B : Alloc) (i : I) := pay B i i
def bad (B : Alloc) (i j : I) :=
  pay B i i < pay B i j ∧ ∀ t : G,
    pay B i i - (if B t = i then u i t else 0) <
    pay B i j - (if B t = j then u i t else 0)

def calcPay (a b c : I) (r s : I → ℤ) (i j : I) :=
  (if a = j then g i 0 else 0) + (if b = j then g i 1 else 0) +
  (if c = j then g i 2 else 0) - costR i * r j - costS i * s j

def necessary (a b c : I) (r s : I → ℤ) (q : I → I → ℤ) (i j : I) :=
  q i i < q i j ∧
  (c = i → q i i - g i 2 < q i j) ∧
  (0 < r i → q i i + costR i < q i j) ∧
  (0 < s i → q i i + costS i < q i j) ∧
  (a = j → q i i + g i 0 < q i j) ∧
  (b = j → q i i + g i 1 < q i j)

def tests (q : I → I → ℤ) (f : I → I → Prop) :=
  (¬ (0 ≤ q 0 0 ∧ 0 ≤ q 1 1 ∧ 0 ≤ q 2 2)) ∧
  (¬ (-4 < q 0 0 ∧ -9 < q 1 1 ∧ -9 < q 2 2)) ∧
  (¬ (-4 < q 0 0 ∧ -5 < q 1 1 ∧ -12 < q 2 2)) ∧
  (-4 ≤ q 0 0 → 0 ≤ q 1 1 → -11 ≤ q 2 2 →
    q 0 0 ≤ -4 ∧ q 1 1 ≤ 0 ∧ q 2 2 ≤ -11) ∧
  (-11 ≤ q 0 0 → -5 ≤ q 1 1 → 0 ≤ q 2 2 →
    q 0 0 ≤ -11 ∧ q 1 1 ≤ -5 ∧ q 2 2 ≤ 0) ∧
  (-4 ≤ q 0 0 → -11 ≤ q 2 2 → ¬ f 2 1) ∧
  (-14 ≤ q 0 0 → 0 ≤ q 1 1 → ¬ f 1 2) ∧
  (-14 ≤ q 1 1 → 0 ≤ q 2 2 → ¬ f 2 0) ∧
  (-14 ≤ q 1 1 → f 0 2 → q 0 0 ≤ -11) ∧
  (-5 ≤ q 1 1 → -11 ≤ q 0 0 → ¬ f 0 2) ∧
  (-14 ≤ q 0 0 → f 2 1 → q 2 2 ≤ -5) ∧
  (-11 ≤ q 2 2 → f 2 0 → q 1 1 ≤ -6)

def checks :=
  ∀ (x y : Fin 5), x.val + y.val ≤ 4 →
    ∀ (z t : Fin 3), z.val + t.val ≤ 2 → ∀ a b c : I,
      let r : I → ℤ := ![(x.val : ℤ), (y.val : ℤ), 4 - x.val - y.val]
      let s : I → ℤ := ![(z.val : ℤ), (t.val : ℤ), 2 - z.val - t.val]
      let q := calcPay a b c r s
      tests q (necessary a b c r s q)

theorem checked : checks := by
  unfold checks tests necessary
  decide +kernel

theorem countsR (B : Alloc) : nR B 0 + nR B 1 + nR B 2 = 4 := by
  have t : ∑ x, markR x = 4 := by decide +kernel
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
    pay B = calcPay (B 0) (B 1) (B 2) (nR B) (nS B) := by
  funext i j
  simp [pay,calcPay,u,nR,nS,sum_add_distrib,sum_sub_distrib,mul_sum,allocation_bundle]

theorem check (B : Alloc) :
    tests (pay B) (necessary (B 0) (B 1) (B 2) (nR B) (nS B) (pay B)) := by
  have hr (l : I) : 0 ≤ nR B l := by
    exact sum_nonneg (fun _ _ => by unfold markR; split <;> decide)
  have hs (l : I) : 0 ≤ nS B l := by
    exact sum_nonneg (fun _ _ => by unfold markS; split <;> decide)
  have hx := hr 0
  have hy := hr 1
  have hu := hr 2
  have ht := countsR B
  let x : Fin 5 := ⟨(nR B 0).toNat, by omega⟩
  let y : Fin 5 := ⟨(nR B 1).toNat, by omega⟩
  have c : x.val + y.val ≤ 4 := by dsimp [x,y]; omega
  have p : (![(x.val : ℤ), (y.val : ℤ), 4 - x.val - y.val] : I → ℤ) = nR B := by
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
  have result := checked x y c z t d (B 0) (B 1) (B 2)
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
    necessary (B 0) (B 1) (B 2) (nR B) (nS B) (pay B) i j := by
  obtain ⟨s,f⟩ := ok B i j h
  have ij : i ≠ j := by rintro rfl; omega
  have self (x : G) (hx : B x = i) : pay B i i - u i x < pay B i j := by
    simpa [hx,ij] using f x
  have other (x : G) (hx : B x = j) : pay B i i + u i x < pay B i j := by
    have r := f x
    simp [hx,ij.symm] at r
    omega
  have data : ∀ l, u l 0 = g l 0 ∧ u l 1 = g l 1 ∧ u l 2 = g l 2 := by
    decide +kernel
  obtain ⟨a,b,c⟩ := data i
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro e
    simpa [c] using self 2 e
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

lemma facts (B : Alloc) : tests (pay B) (fails v B) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,p₁₀,p₁₁,p₁₂⟩ := check B
  exact ⟨p₁,p₂,p₃,p₄,p₅,
    fun a b f => p₆ a b (need B 2 1 f),
    fun a b f => p₇ a b (need B 1 2 f),
    fun a b f => p₈ a b (need B 2 0 f),
    fun a f => p₉ a (need B 0 2 f),
    fun a b f => p₁₀ a b (need B 0 2 f),
    fun a f => p₁₁ a (need B 2 1 f),
    fun a f => p₁₂ a (need B 2 0 f)⟩


def A : Alloc := ![2,2,2,2,2,2,2,0,0]
def B : Alloc := ![1,0,0,1,1,1,1,0,0]
def Y : Alloc := ![2,2,2,1,1,2,2,0,0]

lemma sharedSign : MannaCycle.same v := by
  let σ : G → Bool := fun x => decide (x.val < 2)
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩


lemma avg (C : Alloc) (i : I) (hi : i = 0 ∨ i = 1) (p : quota v i C) :
    -14 ≤ pay C i i := by
  obtain ⟨D,h⟩ := p
  have r (l : I) : pay D i l ≤ pay C i i := by simpa [own,cv] using h l
  have t : ∑ x, u i x = -42 := by
    rcases hi with rfl | rfl <;> decide +kernel
  have z : pay D i 0 + pay D i 1 + pay D i 2 = -42 := by
    rw [← Fin.sum_univ_three (fun j => pay D i j),← t]
    simp only [pay,allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have h0 := r 0
  have h1 := r 1
  have h2 := r 2
  omega

lemma stageA : ready v 0 1 2 A ∧ fails v A 0 1 := by
  have hx : pay A 0 0 = -4 ∧ pay A 1 1 = 0 ∧ pay A 2 2 = -11 := by decide +kernel
  obtain ⟨xi,xj,xk⟩ := hx
  have fx : bad A 0 1 ∧ ∀ a b, bad A a b → a = 0 := by
    unfold bad
    decide +kernel
  have eff : efficient v A := by
    rintro ⟨C,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (facts C).2.2.2.1 (xi.ge.trans (m 0)) (xj.ge.trans (m 1))
      (xk.ge.trans (m 2))
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with h|h|h <;> subst l <;> omega
  have bound (C : Alloc) (ci : -14 ≤ pay C 0 0) (f : fails v C 1 2) :
      own v 1 C < own v 1 A := by
    have g : pay C 1 1 < 0 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have bound' (C : Alloc) (ci : -4 ≤ pay C 0 0) (f : fails v C 2 1) :
      own v 2 C < own v 2 A := by
    have g : pay C 2 2 < -11 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.1 ci h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have start : eligible v 0 1 2 A := by
    refine ⟨eff,⟨le_rfl,?_,?_⟩,⟨(![0,0,1,0,0,2,2,0,1] : Alloc),?_⟩,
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
  · intro X E a W f t
    have r := (oldTarget (i:=1) (j:=0) (k:=2) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    have lo := avg E 0 (Or.inl rfl) r
    have ek := (facts E).2.2.2.2.2.2.2.2.2.2.1 lo a.2.2
    have wk := a.2.1.1.2 W f t
    have hy : pay Y 0 0 = -4 ∧ pay Y 1 1 = -6 ∧ pay Y 2 2 = -5 := by decide +kernel
    by_contra! high
    simp only [own,cv,Int.cast_le] at high
    have wj := (facts W).2.2.2.2.2.2.2.2.2.2.2 (xk.ge.trans high) f
    have reg : region v 1 0 2 X Y := by
      constructor
      · simp only [own,cv,Int.cast_lt] at t ⊢
        omega
      intro D g d
      apply (a.2.1.1.2 D g d).trans_le
      simp only [own,cv,Int.cast_le]
      omega
    have ei := (a.2.1.2.2 Y reg).1
    simp only [own,cv,Int.cast_le] at ei
    simp only [own,cv,Int.cast_lt] at wk
    exact (facts E).2.2.2.2.2.1 (by omega) (by omega) a.2.2
  · intro X E a W f t
    have r := (oldTarget (i:=2) (j:=0) (k:=1) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 W f t).trans (bound E (avg E 0 (Or.inl rfl) r) a.2.2)

lemma stageB : ready v 1 2 0 B ∧ fails v B 1 2 := by
  have hx : pay B 0 0 = -11 ∧ pay B 1 1 = -5 ∧ pay B 2 2 = 0 := by decide +kernel
  obtain ⟨xi,xj,xk⟩ := hx
  have fx : bad B 1 2 ∧ ∀ a b, bad B a b → a = 1 := by
    unfold bad
    decide +kernel
  have eff : efficient v B := by
    rintro ⟨C,m,l,t⟩
    simp only [cv,Int.cast_le,Int.cast_lt] at m t
    obtain ⟨a,b,c⟩ := (facts C).2.2.2.2.1 (xi.ge.trans (m 0)) (xj.ge.trans (m 1))
      (xk.ge.trans (m 2))
    rcases MannaGuards.cover 0 1 2 l (by decide) (by decide) (by decide) with h|h|h <;> subst l <;> omega
  have bound (C : Alloc) (cj : -14 ≤ pay C 1 1) (f : fails v C 2 0) :
      own v 2 C < own v 2 B := by
    have g : pay C 2 2 < 0 :=
      lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.2.1 cj h f)
    simp only [own,cv,Int.cast_lt]
    omega
  have start : eligible v 1 2 0 B := by
    refine ⟨eff,⟨le_rfl,?_,?_⟩,⟨(![0,0,0,0,0,0,0,1,2] : Alloc),?_⟩,
      fun a b f => fx.2 a b (ok _ _ _ f)⟩
    · intro C cj
      simp only [own,cv,Int.cast_le] at cj
      exact bound C (by omega)
    · intro C cj f
      simp only [own,cv,Int.cast_le] at cj
      have g : pay C 0 0 < -11 :=
        lt_of_not_ge (fun h => (facts C).2.2.2.2.2.2.2.2.2.1 (xj.ge.trans cj) h f)
      simp only [own,cv,Int.cast_lt]
      omega
    · simp only [own,cv,Int.cast_le]
      decide +kernel
  refine ⟨⟨start,?_,?_⟩,badOf _ _ _ fx.1⟩
  · intro X E a W f t
    have r := (oldTarget (i:=2) (j:=1) (k:=0) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    have ei := (facts E).2.2.2.2.2.2.2.2.1 (avg E 1 (Or.inr rfl) r) a.2.2
    apply (a.2.1.1.2 W f t).trans_le
    simp only [own,cv,Int.cast_le]
    omega
  · intro X E a W f t
    have r := (oldTarget (i:=0) (j:=1) (k:=2) sharedSign (by decide) (by decide)
      (by decide) a.1 a.2.1 a.2.2).1
    exact (a.2.1.1.2 W f t).trans (bound E (avg E 1 (Or.inr rfl) r) a.2.2)


def box (r : I → G → ℝ) (i j k : I) (X : Alloc) :=
  ∃ C D : Alloc, fails r C j i ∧ fails r D k i ∧
    own r j C < own r j D ∧ own r k D < own r k C ∧
    ¬ ∃ U : Alloc, own r i X < own r i U ∧ own r j C < own r j U ∧ own r k D < own r k U

def WA : Alloc := ![2,2,2,0,1,1,1,2,2]
def VA : Alloc := ![1,2,1,2,2,2,2,0,2]
def WB : Alloc := ![1,1,1,2,2,2,2,0,1]

lemma boxA : box v 0 1 2 A := by
  have h : bad WA 1 0 ∧ bad VA 2 0 ∧ pay A 0 0 = -4 ∧
      pay WA 1 1 = -9 ∧ pay WA 2 2 = -7 ∧ pay VA 1 1 = -6 ∧ pay VA 2 2 = -9 := by
    unfold bad
    decide +kernel
  obtain ⟨p,q,x,y,z,w,t⟩ := h
  refine ⟨WA,VA,badOf _ _ _ p,badOf _ _ _ q,?_,?_,?_⟩
  · simp only [own,cv,y,w,Int.cast_lt]<;> decide
  · simp only [own,cv,t,z,Int.cast_lt]<;> decide
  · rintro ⟨U,a,b,c⟩
    simp only [own,cv,x,y,t,Int.cast_lt] at a b c
    exact (facts U).2.1 ⟨a,b,c⟩

lemma boxB : box v 1 2 0 B := by
  have h : bad WB 2 1 ∧ pay B 1 1 = -5 ∧ pay WB 2 2 = -12 ∧
      pay WB 0 0 = -2 ∧ pay A 2 2 = -11 ∧ pay A 0 0 = -4 := by
    unfold bad
    decide +kernel
  obtain ⟨p,x,y,z,w,t⟩ := h
  refine ⟨WB,A,badOf _ _ _ p,stageA.2,?_,?_,?_⟩
  · simp only [own,cv,y,w,Int.cast_lt]<;> decide
  · simp only [own,cv,t,z,Int.cast_lt]<;> decide
  · rintro ⟨U,a,b,c⟩
    simp only [own,cv,x,y,t,Int.cast_lt] at a b c
    exact (facts U).2.2.1 ⟨c,a,b⟩

lemma negative : ¬ ∃ U : Alloc, ∀ i, 0 ≤ own v i U := by
  rintro ⟨U,h⟩
  have h' (i) : 0 ≤ pay U i i := by simpa [own,cv] using h i
  exact (facts U).1 ⟨h' 0,h' 1,h' 2⟩

end MannaBoxNine
open MannaBoxNine MannaTrack MannaSplit MannaBoundary

theorem mixed_manna_paired_exchange_obstruction :
    ∃ (r : Fin 3 → Fin 9 → ℝ) (X Y : Fin 9 → Fin 3),
      MannaCycle.same r ∧ (¬ ∃ U : Fin 9 → Fin 3, ∀ i, 0 ≤ own r i U) ∧
      ready r 0 1 2 X ∧ fails r X 0 1 ∧ box r 0 1 2 X ∧
      ready r 1 2 0 Y ∧ fails r Y 1 2 ∧ box r 1 2 0 Y := by
  exact ⟨v,A,B,sharedSign,negative,stageA.1,stageA.2,boxA,stageB.1,stageB.2,boxB⟩
