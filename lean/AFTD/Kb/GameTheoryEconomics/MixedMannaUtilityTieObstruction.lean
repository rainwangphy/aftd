import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNegativeCycleObstruction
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
# mixed_manna_utility_tie_obstruction

Topic: fair_division   Node: 73e9ebab6aa7

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal step in the analysis of tied levels for mixed_manna_stage_triangle. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. There are three additive weak common sign rows on ten items with ready failures in cyclic order. For every rotation i,j,k the corresponding i-stage has utilities (−8,−7,−8) in this order and fails toward j. Any failure j toward k with both i and j at least −8 gives them exactly −8. The three designated assignments are the only ones giving everyone at least −8. The stages need not be maximal.
-/

namespace MannaOffset
open Finset MixedManna MannaSplit MannaBoundary MannaCycle MannaLink MannaTrack
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
abbrev I := Fin 3
abbrev G := Fin 10
abbrev Alloc := G → I
abbrev a := MannaNegative.a
abbrev b := MannaNegative.b
abbrev c := MannaNegative.c

def cost : I → G → ℤ :=
  ![![3,4,4,50,50,50,7,10,10,0],
    ![7,10,10,3,4,4,50,50,50,0],
    ![50,50,50,7,10,10,3,4,4,0]]
def u (i : I) (x : G) := (if x = 9 then 30 else 0) - cost i x
def bill (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, cost i x
def z (A : Alloc) (i j : I) : ℤ := ∑ x ∈ allocation_bundle A j, u i x
noncomputable def v (i : I) (x : G) : ℝ := u i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i i < z A i j ∧ ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
    (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
     ∑ y ∈ (allocation_bundle A j).erase x, u i y

theorem castZ (A : Alloc) (i j : I) : value v A i j = (z A i j : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]
theorem account (A : Alloc) (i j : I) : z A i j =
    (if A 9 = j then 30 else 0) - bill A i j := by
  simp [z,u,sum_sub_distrib,bill,allocation_bundle]
theorem nonneg : ∀ i x, 0 ≤ cost i x := by decide +kernel
theorem paid (A : Alloc) (i : I) (x : G) : cost i x ≤ bill A i (A x) :=
  single_le_sum (f := cost i) (fun y _ => nonneg i y) (by simp [allocation_bundle])
theorem sign : same v := by
  let σ : G → Bool := fun x => decide (x = 9)
  have h : ∀ i x, if σ x then 0 ≤ u i x else u i x ≤ 0 := by
    unfold σ
    decide +kernel
  exact ⟨σ,fun i x => by simpa [v] using h i x⟩

theorem old (A : Alloc) (i : I) (h : -8 ≤ z A i i) :
    -8 ≤ MannaNegative.z A i i := by
  rw [MannaNegative.account]
  rw [account] at h
  let d : I → G := ![6,0,3]
  have diff : ∀ l x, MannaNegative.cost l x = cost l x + (if x = d l then 1 else 0) := by
    unfold d
    decide +kernel
  have id : MannaNegative.bill A i i = bill A i i +
      (if d i ∈ allocation_bundle A i then 1 else 0) := by
    simp only [MannaNegative.bill,diff,sum_add_distrib,bill,sum_ite_eq']
  rw [id]
  by_cases g : A 9 = i
  · rw [if_pos g] at h ⊢
    split <;> omega
  rw [if_neg g] at h ⊢
  split
  · next s =>
    have dc : cost i (d i) = 7 := (show ∀ l, cost l (d l) = 7 by unfold d; decide +kernel) i
    have live : ∀ x ∈ allocation_bundle A i, x = d i := by
      intro x hx
      by_contra ne
      have ng : x ≠ 9 := by rintro rfl; exact g (mem_filter.mp hx).2
      have big := (show ∀ l y, y ≠ 9 → 3 ≤ cost l y by decide +kernel) i x ng
      have sub : ({x,d i} : Finset G) ⊆ allocation_bundle A i := by
        intro q hq
        rcases mem_insert.mp hq with rfl|hd
        · exact hx
        rw [mem_singleton.mp hd]
        exact s
      have small : ∑ t ∈ ({x,d i} : Finset G), cost i t ≤ bill A i i :=
        sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => nonneg i t)
      rw [sum_insert (by simpa using ne),sum_singleton] at small
      omega
    have eq : allocation_bundle A i = {d i} := by
      ext x
      exact ⟨fun hx => mem_singleton.mpr (live x hx),fun hx => (mem_singleton.mp hx).symm ▸ s⟩
    simp [bill,eq,dc]
  · omega

theorem only (A : Alloc) (h : ∀ i, -8 ≤ z A i i) : A = a ∨ A = b ∨ A = c := by
  have g := MannaNegative.exact_box A (fun i => old A i (h i))
  have u : ∀ i, MannaNegative.want i = a ∨ MannaNegative.want i = b ∨ MannaNegative.want i = c := by
    decide +kernel
  exact g.symm ▸ u (A 9)

theorem outside (A : Alloc) (s t k : I) (st : s ≠ t) (tk : t ≠ k) (ks : k ≠ s)
    (h : -8 ≤ z A s s) (f : bad A s t) (x : G) (big : 10 ≤ cost s x) : A x = k := by
  have p := paid A s x
  have n9 : x ≠ 9 := by
    intro e
    rw [e,show cost s 9 = 0 from (show ∀ i, cost i 9 = 0 by decide +kernel) s] at big
    omega
  have target : bill A s t < 8 := by
    by_cases e : A 9 = t
    · have mt : (9 : G) ∈ allocation_bundle A t := by simp [allocation_bundle,e]
      have ms : (9 : G) ∉ allocation_bundle A s := by simp [allocation_bundle,e,st.symm]
      have l := f.2 9 (mem_union_right _ mt)
      rw [erase_eq_of_notMem ms,sum_erase_eq_sub mt] at l
      change z A s s < z A s t - u s 9 at l
      rw [account A s t,e,if_pos rfl,show u s 9 = 30 from (show ∀ i, u i 9 = 30 by decide +kernel) s] at l
      omega
    have l := f.1
    rw [account A s t,if_neg e] at l
    omega
  rcases MannaGuards.cover s t k (A x) st tk ks with e|e|e
  · rw [e] at p
    by_cases g : A 9 = s
    · have ms : x ∈ allocation_bundle A s := by simp [allocation_bundle,e]
      have mt : x ∉ allocation_bundle A t := by simp [allocation_bundle,e,st]
      have l := f.2 x (mem_union_left _ ms)
      rw [sum_erase_eq_sub ms,erase_eq_of_notMem mt] at l
      change z A s s - u s x < z A s t at l
      rw [account A s t,if_neg (by rw [g]; exact st),u,if_neg n9] at l
      have n : 0 ≤ bill A s t := sum_nonneg fun y _ => nonneg s y
      omega
    rw [account,if_neg g] at h
    omega
  · rw [e] at p
    omega
  · exact e

def light (i : I) : Fin 4 → G :=
  ![![0,1,2,6],![3,4,5,0],![6,7,8,3]] i

def mask (s k g d e f h : I) : Alloc := fun x =>
  if x = 9 then g else if x = light s 0 then d else if x = light s 1 then e
    else if x = light s 2 then f else if x = light s 3 then h else k

theorem reduce (A : Alloc) (s t k : I) (st : s ≠ t) (tk : t ≠ k) (ks : k ≠ s)
    (h : -8 ≤ z A s s) (f : bad A s t) :
    A = mask s k (A 9) (A (light s 0)) (A (light s 1)) (A (light s 2)) (A (light s 3)) := by
  funext x
  have chk : ∀ i x, x ≠ 9 → x ≠ light i 0 → x ≠ light i 1 → x ≠ light i 2 →
      x ≠ light i 3 → 10 ≤ cost i x := by decide +kernel
  unfold mask
  split_ifs with l a b c d
  · rw [l]
  · rw [a]
  · rw [b]
  · rw [c]
  · rw [d]
  · exact outside A s t k st tk ks h f x (chk s x l a b c d)

def front (i j k : I) : Prop :=
  ∀ g d e f h : I,
    let X := mask j i g d e f h
    let Y := mask k i g d e f h
    (-52 ≤ z X i i → -8 ≤ z X j j → bad X j k →
       z X j j ≤ -7 ∧ (-8 ≤ z X i i → z X j j ≤ -8 ∧ z X i i ≤ -8)) ∧
    (-52 ≤ z Y i i → -8 ≤ z Y k k → ¬bad Y k j)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 8500000 in
theorem tests : front 0 1 2 ∧ front 1 2 0 ∧ front 2 0 1 := by
  refine ⟨?_,?_,?_⟩ <;> unfold front bad <;> decide +kernel

theorem limits (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (p : front i j k)
    (A : Alloc) (lo : -52 ≤ z A i i) :
    (fails v A j k → z A j j ≤ -7 ∧ (-8 ≤ z A i i → z A j j ≤ -8 ∧ z A i i ≤ -8 ∨ z A j j < -8)) ∧
    (fails v A k j → z A k k < -8) := by
  constructor
  · intro h
    by_cases u : -8 ≤ z A j j
    · have e := (vf A j k).mpr h
      have r := (p (A 9) (A (light j 0)) (A (light j 1)) (A (light j 2)) (A (light j 3))).1
      rw [← reduce A j k i jk ki ij u e] at r
      have m := r lo u e
      exact ⟨m.1,fun a => Or.inl (m.2 a)⟩
    exact ⟨by omega,fun _ => Or.inr (by omega)⟩
  · intro h
    by_contra! u
    have e := (vf A k j).mpr h
    have r := (p (A 9) (A (light k 0)) (A (light k 1)) (A (light k 2)) (A (light k 3))).2
    rw [← reduce A k j i jk.symm ij.symm ki.symm u e] at r
    exact r lo u e

theorem avg (B : Alloc) (i : I) (p : quota v i B) : -52 ≤ z B i i := by
  obtain ⟨D,h⟩ := p
  have r (l : I) : z D i l ≤ z B i i := by simpa [own,castZ] using h l
  have t : ∑ x, u i x = -158 := (show ∀ i, ∑ x, u i x = -158 by decide +kernel) i
  have p : z D i 0 + z D i 1 + z D i 2 = -158 := by
    rw [← Fin.sum_univ_three (fun j => z D i j),← t]
    simp only [z,allocation_bundle,sum_filter]
    rw [sum_comm]
    simp
  have m := r 0
  have n := r 1
  have o := r 2
  omega

theorem narrow (B : Alloc) (b : ∀ i, -8 ≤ own v i B) :
    B = a ∨ B = MannaOffset.b ∨ B = c := by
  apply only
  intro i
  have s := b i
  rw [own,castZ] at s
  exact_mod_cast s

theorem opt (A : Alloc) (w : A = a ∨ A = b ∨ A = c) : efficient v A := by
  have ck : ∀ X ∈ ({a,b,c} : Finset Alloc),
      (∀ i, -8 ≤ z X i i) ∧ (∑ i, z X i i) = -23 := by
    intro X hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with h|h|h <;> subst X <;> decide +kernel
  have l := ck A (by simpa using w)
  rintro ⟨B,p,r,h⟩
  simp only [castZ,Int.cast_lt,Int.cast_le] at p h
  have low := only B (fun i => (l.1 i).trans (p i))
  have eq := (ck B (by simpa using low)).2
  have lt := sum_lt_sum (s := univ) (f := fun i => z A i i) (g := fun i => z B i i)
    (fun i _ => p i) ⟨r,mem_univ _,h⟩
  rw [eq,l.2] at lt
  exact lt_irrefl _ lt

def corner (r : I → G → ℝ) (i j k : I) (X : Alloc) :=
  ready r i j k X ∧ fails r X i j ∧ own r i X = -8 ∧ own r j X = -7 ∧ own r k X = -8 ∧
  ∀ W, fails r W j k → -8 ≤ own r i W → -8 ≤ own r j W →
    own r i W = -8 ∧ own r j W = -8

theorem stage (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (p : front i j k)
    (X R : Alloc) (e : efficient v X) (f : bad X i j ∧ ∀ s t, bad X s t → s = i)
    (hx : z X i i = -8 ∧ z X j j = -7 ∧ z X k k = -8)
    (r : ∀ l, z R i l ≤ -8) : corner v i j k X := by
  obtain ⟨u,w,y⟩ := hx
  have hi (B) (t : own v i X ≤ own v i B) : -8 ≤ z B i i := by
    simp only [own,castZ,Int.cast_le] at t
    omega
  have lim := limits i j k ij jk ki p
  have l : eligible v i j k X := by
    refine ⟨e,⟨le_rfl,?_,?_⟩,⟨R,?_⟩,fun a d h => f.2 a d ((vf _ _ _).mpr h)⟩
    · intro W t g
      have t0 := hi W t
      have s := ((lim W (by omega)).1 g).2 t0
      simp only [own,castZ,Int.cast_lt]
      omega
    · intro W t g
      have t0 := hi W t
      have s := (lim W (by omega)).2 g
      simp only [own,castZ,Int.cast_lt]
      omega
    intro t
    simp only [own,castZ,Int.cast_le]
    exact (r t).trans u.ge
  refine ⟨⟨l,?_,?_⟩,(vf _ _ _).mp f.1,?_,?_,?_,?_⟩
  · intro D F t W g h
    have n := (oldTarget sign ij.symm ki.symm jk.symm t.1 t.2.1 t.2.2).1
    have s := (lim F (avg F i n)).2 t.2.2
    apply (t.2.1.1.2 W g h).trans_le
    simp only [own,castZ,Int.cast_le]
    omega
  · intro D F t W g h
    have n := (oldTarget sign ki ij jk t.1 t.2.1 t.2.2).1
    have s := ((lim F (avg F i n)).1 t.2.2).1
    apply (t.2.1.1.2 W g h).trans_le
    simp only [own,castZ,Int.cast_le]
    omega
  · simp [own,castZ,u]
  · simp [own,castZ,w]
  · simp [own,castZ,y]
  intro W g x d
  simp only [own,castZ] at x d ⊢
  have x0 : -8 ≤ z W i i := by exact_mod_cast x
  have d0 : -8 ≤ z W j j := by exact_mod_cast d
  have w := ((lim W (by omega)).1 g).2 x0
  have s : z W i i = -8 ∧ z W j j = -8 := by omega
  exact_mod_cast s

end MannaOffset

open MannaOffset MannaBoundary

theorem mixed_manna_utility_tie_obstruction :
    ∃ (r : Fin 3 → Fin 10 → ℝ) (A B C : Fin 10 → Fin 3),
      MannaCycle.same r ∧ corner r 0 1 2 A ∧ corner r 1 2 0 B ∧ corner r 2 0 1 C ∧
      (∀ P, (∀ i, -8 ≤ own r i P) → P = A ∨ P = B ∨ P = C) := by
  refine ⟨v,a,b,c,sign,?_,?_,?_,narrow⟩
  · apply stage 0 1 2 (by decide) (by decide) (by decide) tests.1 a
      ![0,0,0,1,1,1,2,2,2,1] (opt a (by simp))
    all_goals try unfold bad
    all_goals decide +kernel
  · apply stage 1 2 0 (by decide) (by decide) (by decide) tests.2.1 b
      ![0,0,0,1,1,1,2,2,2,2] (opt b (by simp))
    all_goals try unfold bad
    all_goals decide +kernel
  · apply stage 2 0 1 (by decide) (by decide) (by decide) tests.2.2 c
      ![0,0,0,1,1,1,2,2,2,0] (opt c (by simp))
    all_goals try unfold bad
    all_goals decide +kernel
