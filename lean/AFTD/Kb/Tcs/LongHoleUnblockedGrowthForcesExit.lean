import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
import AFTD.Kb.Tcs.LongHoleFullRegionUncoveredExit
import AFTD.Kb.Tcs.LongHoleGateMissForcesCommonContacts
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
import AFTD.Kb.Tcs.LongHoleUnblockedEndpointGuardsShift
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.LongHoleUnblockedReplacementPersists

/-!
# long_hole_unblocked_growth_forces_exit

Topic: graphs   Node: 6e2e712ebf81

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let p be an induced path on c sites indexed from zero, with c at least three, in a finite graph without holes longer than c+3, outside vertices with exactly one neighbor on an induced (c+3)-cycle or stopped full lines. Take R off the closed neighborhood of p within a minimum full losing region S. Suppose A is a nonempty subset of R closed under taking a neighbor of one member missing another and sites 1 through c−1. Every u in A closes the path a,p(0),...,p(c−1) with a fixed b into an induced (c+3)-cycle, with u next to a. Some x in R loses on that path with one vacancy after a. For every u in A the roster u,p(1),...,p(c−1) loses at some y in A. Then some u in A misses an exit from R that avoids sites 1 through c−1.
-/

namespace LongHoleStock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
  {c : ℕ} {p : ℕ → V} {S R A H K : Set V} {a b d x y u v z : V}
set_option maxHeartbeats 2200000

def shortcut (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (z : V) : Prop :=
  G.Adj z (p 0) ∧ G.Adj z (p c) ∧ tail G p c z

omit [Fintype V] in
theorem increase (pc : 3≤c)
    (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H (front a p) u b)
    (stb : Stable G p c A) (au : u∈A) (ay : y∈A) (yb : G.Adj y b)
    (allx : ∀ k∈A, G.Adj k a)
    (l : bad G (front u (fun i => p (i+1))) y c c) :
    ∃ v, G.Adj y v ∧ ¬near G v u ∧ G.Adj v (p 1) ∧
      ∀ i, 2 ≤ i → i ≤ c-1 → ¬near G v (p i) := by
  let t := front b (LongHoleRoom.back (front a p) c)
  let q := front u t
  have hq := (h.reverse.shift pc).shift pc
  have site (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : q (c-i+1) = p i := by
    rw [show c-i+1 = (c-i-1)+1+1 by omega]
    change front a p (c-(c-i-1)) = p i
    rw [show c-(c-i-1)=i+1 by omega]; rfl
  have endq : q c = p 1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ c by omega)] using site 1 (by omega) (by omega)
  have endt : t c=p 0 := by
    have step (i : ℕ) : t (i+1)=front a p (c-i) := rfl
    have w := step (c-1)
    rw [show c-1+1=c by omega,show c-(c-1)=1 by omega] at w
    exact w
  let idx (i : Fin c) : Fin c := ⟨if i.val=0 then 0 else c-i.val,by split <;> omega⟩
  have inj : Function.Injective idx := by
    intro i k e
    have w := congrArg Fin.val e
    dsimp only [idx] at w
    apply Fin.ext
    split_ifs at w <;> omega
  let σ := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp inj)
  have initial : bad G q y c 1 := by
    have eq : (fun i => LongHoleRoom.roster c 1 q (σ i)) =
        LongHoleRoom.roster c c (front u (fun i => p (i+1))) := by
      funext i
      change q (pos 1 (idx i).val) = front u (fun j => p (j+1)) (pos c i.val)
      simp only [pos, if_pos i.isLt]
      by_cases z : i.val=0
      · simp [idx,z,q,front]
      have fi : (idx i).val = c-i.val := if_neg z
      rw [fi,if_neg (by omega),site i.val (by omega) (by omega)]
      rw [show i.val=i.val-1+1 by omega]; rfl
    intro win
    have w := Op606Triangle.reindex σ win
    rw [eq] at w
    exact l w
  obtain ⟨v,e,k,off⟩ := align hq.path.walk (le_refl c) initial
  have miss (i : ℕ) (hi : i<c) : ¬near G v (q i) := off i hi.le hi.ne
  have vu : ¬near G v u := miss 0 (by omega)
  have vb : ¬near G v b := miss 1 (by omega)
  have yv : G.Adj y v := (e.resolve_left (fun eq => vb (.inr (eq.symm ▸ yb)))).symm
  have tail (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
    rw [← site i (by omega) hi]
    exact miss (c-i+1) (by omega)
  have v1 : G.Adj v (p 1) := by
    by_contra no
    have rest (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ c-1) : ¬near G v (p i) := by
      by_cases z : i=1
      · subst i
        exact fun w => no (w.resolve_left (fun eq =>
          stb.clear ay 1 (by omega) (.inr (eq ▸ yv))))
      exact tail i (by omega) hi
    have av : G.Adj v a := allx v (stb.step ay au (.inr yv.symm) (fun e => vu (.inr e)) rest)
    exact vu (.inr (LongHolePlain.pull pc np h
      (fun i hi => stb.clear (stb.step ay au (.inr yv.symm) (fun e => vu (.inr e)) rest)
        i (by omega)) av vb))
  exact ⟨v,yv,vu,v1,tail⟩

end LongHoleStock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleStock
set_option maxHeartbeats 1900000

theorem long_hole_unblocked_growth_forces_exit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {p : ℕ → V}
    {S R A : Set V} {a b x : V} {j : ℕ}
    (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (np : ¬LongHolePan.HasPan G (c+3))
    (bs : LongHoleFork.base G c S) (rs : R ⊆ S) (ar : A ⊆ R)
    (path : LongHolePair.Path G p (c-1)) (ga : LongHoleRoom.gate G p (c-1) a)
    (clear : R ⊆ LongHoleRoom.safe G p (c-1))
    (stb : LongHoleStock.Stable G p c A) (ne : A.Nonempty)
    (cycle : ∀ u∈A, LongHoleCircuit.Rim G c (LongHoleRigid.sites (LongHolePair.front a p) u b c)
      (LongHolePair.front a p) u b)
    (hx : x∈R) (pj : 0<j) (l : LongHoleRoom.bad G (LongHolePair.front a p) x c j)
    (reply : ∀ u∈A, ∃ y∈A, LongHoleRoom.bad G (LongHolePair.front u (fun i => p (i+1))) y c c) :
    ∃ u∈A, ∃ z∈LongHoleStock.exits G p c R, ¬G.Adj z u := by
  by_contra! sees
  have sealed : ∀ u∈A, ∀ ⦃s t⦄, s∈R → G.Adj s t → ¬G.Adj t u → LongHoleStock.tail G p c t → t∈R := by
    intro u hu s t hs st tu rest
    by_contra out
    exact tu (sees u hu t ⟨out,rest,s,hs,st⟩)
  classical
  let M (u : V) := {v | (∃ w∈LongHoleStock.exits G p c R, v∈LongHolePlain.options G c p w) ∧
    G.Adj u v}
  let D := Finset.univ.filter (· ∈ A)
  have nd : D.Nonempty := by
    obtain ⟨k,hk⟩ := ne
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨u,mem,top⟩ := Finset.exists_max_image D (fun k => (M k).ncard) nd
  have au : u∈A := (Finset.mem_filter.mp mem).2
  obtain ⟨y,ay,ly⟩ := reply u au
  have aa : ∀ k∈A, G.Adj a k := fun k hk => (cycle k hk).first.1.symm
  have sub : M u ⊆ M y := by
    rintro n ⟨⟨r,hr,opt⟩,e⟩
    exact ⟨⟨r,hr,opt⟩,long_hole_unblocked_stock_persists pc hh un np bs rs ar path stb au ay
      (sealed u au) (fun k ak => sees k ak r hr) hr.2.1 ly opt e⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (top y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))
  have gain (v) (yv : G.Adj y v) (vu : ¬near G v u) (r) (hr : r ∈ LongHoleStock.exits G p c R)
      (opt : v∈LongHolePlain.options G c p r) : False := by
    have nm : v∈M y := ⟨⟨r,hr,opt⟩,yv⟩
    rw [← eq] at nm
    exact vu (.inr nm.2.symm)
  obtain ⟨n,yn,nu,n1,rest⟩ := LongHoleStock.increase pc np (cycle u au) stb au ay
    (cycle y ay).link (fun k hk => (aa k hk).symm) ly
  have an : G.Adj a n := by
    by_contra no
    have miss : ¬near G a n := fun e => no (e.resolve_left
      (fun eq => ga.2 1 (by omega) (by omega) (.inr (eq.symm ▸ n1))))
    exact gain n yn nu a ⟨fun ha => clear ha 0 (by omega) (.inr ga.1),
      (fun i lo hi => ga.2 i lo (by omega)),u,ar au,(aa u au).symm⟩ ⟨n1,miss,rest⟩
  obtain ⟨t,ht,tn⟩ := long_hole_full_region_uncovered_exit pc bs rs path ga pj hx l
    (ar ay) yn an n1 rest
  exact gain n yn nu t ht ⟨n1,tn,rest⟩
