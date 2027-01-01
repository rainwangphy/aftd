import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleFullRegionOffOpenPath
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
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
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions

/-!
# long_hole_cop_bound_of_induced_path_cover

Topic: graphs   Node: 74b8a9b47620

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 restricted to cutoffs at least seven. Theorem 0.1 gives c+1, and Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 gives c for a missing hole length. Uses the localization in long_hole_cop_loss_forces_high_degree_in_same_component.

Fix c at least three and a finite connected simple graph G with no induced cycle longer than c+3. Let p(0), ..., p(m) be an induced path in the displayed order. Assume every vertex of degree at least c+2 that lies on an induced (c+3)-cycle or is outside one and adjacent to exactly the two ends of an edge among its sites lies on or has a neighbor on the path. Then c cops win provided at least one of the following three conditions holds. (1) For every i with i+c at most m and every two vertices u,v making p(i),...,p(i+c),v,u an induced (c+3)-cycle in that cyclic order, v equals or is adjacent to p(j) for some j strictly less than i. (2) For each i with i+c at most m, the distance in G from p(i) to p(i+c) is at least four. (3) No vertex outside any induced (c+3)-cycle has exactly one neighbor on that cycle, m is strictly larger than c, and for every i with i+c+1 at most m, the distance in G from p(i) to p(i+c+1) is at least four.
-/

namespace LongHoleWindow
open LongHoleTrace LongHoleRoom LongHoleLocal LongHolePair LongHoleSweep
  LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {H : Set V} {c m : ℕ} {a b z : V}
set_option maxHeartbeats 1700000

theorem shortcut (pc : 3 ≤ c) (np : ¬LongHolePan.HasPan G (c+3))
    (h : Rim G c H p a b) (adj : G.Adj z (p 0))
    (off : ∀ i, 1 ≤ i → i ≤ c → ¬near G z (p i)) :
    G.dist z (p c) ≤ 3 := by
  obtain ⟨v,hv,ne,e⟩ := LongHolePlain.second pc np h (p 0)
    ((h.sites _).mpr (.inr (.inr ⟨0,by omega,rfl⟩))) adj
  have len : G.dist z b ≤ 2 := by
    rcases (h.sites v).mp hv with rfl|rfl|⟨i,hi,rfl⟩
    · have f := (HolePacking.mild (G:=G) (.inr e) z).1
      have t := (HolePacking.mild (G:=G) (.inr h.link) z).1
      rw [SimpleGraph.dist_self] at f
      omega
    · have f := (HolePacking.mild (G:=G) (.inr e) z).1
      rw [SimpleGraph.dist_self] at f
      omega
    exact (off i (Nat.pos_of_ne_zero (fun d => ne (congrArg p d))) hi (.inr e)).elim
  have t := (HolePacking.mild (G:=G) (.inr h.last) z).1
  omega

theorem noReturn (pc : 3 ≤ c) (path : Path G p m)
    (condition : (∀ i, i+c ≤ m → 3 < G.dist (p i) (p (i+c))) ∨
      (¬LongHolePan.HasPan G (c+3) ∧ c < m ∧
        ∀ i, i+c+1 ≤ m → 3 < G.dist (p i) (p (i+c+1)))) :
    ∀ i, i+c ≤ m → clearArc G p c i := by
  rintro i bound ⟨u,v,h,_⟩
  rcases condition with far|⟨np,cm,far⟩
  · have one := (HolePacking.mild (G:=G) (.inr h.first.1.symm) (p i)).1
    have two := (HolePacking.mild (G:=G) (.inr h.link) (p i)).1
    have three := (HolePacking.mild (G:=G) (.inr h.last) (p i)).1
    simp only [strip,Nat.add_zero,SimpleGraph.dist_self] at one three
    exact (far i bound).not_ge (by omega)
  by_cases pos : 0 < i
  · have adj : G.Adj (p (i-1)) (strip p i 0) := by
      simpa only [strip,Nat.add_zero,Nat.sub_add_cancel pos] using path.edge (i-1) (by omega)
    have off (k) (lo : 1 ≤ k) (hi : k ≤ c) :
        ¬near G (p (i-1)) (strip p i k) := path.far _ (i+k) (by omega) (by omega)
    have len := shortcut pc np h adj off
    have d := far (i-1) (by omega)
    rw [show i-1+c+1=i+c by omega] at d
    exact d.not_ge len
  have adj : G.Adj (p (i+c+1)) (LongHoleRoom.back (strip p i) c 0) := by
    simpa only [LongHoleRoom.back,Nat.sub_zero,strip] using (path.edge (i+c) (by omega)).symm
  have off (k) (lo : 1 ≤ k) (hi : k ≤ c) :
      ¬near G (p (i+c+1)) (LongHoleRoom.back (strip p i) c k) :=
    fun e => path.far (i+(c-k)) (i+c+1) (by omega) (by omega) (flip e)
  have len := shortcut pc np h.reverse adj off
  simp only [LongHoleRoom.back,Nat.sub_self,strip,Nat.add_zero] at len
  rw [SimpleGraph.dist_comm] at len
  exact (far i (by omega)).not_ge len

end LongHoleWindow

open LongHoleTrace LongHoleRoom LongHoleLocal LongHolePair LongHoleSweep
  LongHoleFork LongHoleCircuit LongHoleRigid LongHoleWindow
set_option maxHeartbeats 1600000

theorem long_hole_cop_bound_of_induced_path_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (p : ℕ → V) (m : ℕ) (path : LongHolePair.Path G p m)
    (cv : ∀ v, c+2 ≤ G.degree v →
      (∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, v = f ⟨1,by omega⟩ ∨
        (∀ i, v ≠ f i ∧ (G.Adj v (f i) ↔ i.val=0 ∨ i.val=1))) →
      ∃ i ≤ m, LongHoleTrace.near G v (p i))
    (test : (∀ i, i+c ≤ m → LongHoleWindow.clearArc G p c i) ∨
      (∀ i, i+c ≤ m → 3 < G.dist (p i) (p (i+c))) ∨
      (¬LongHolePan.HasPan G (c+3) ∧ c < m ∧
        ∀ i, i+c+1 ≤ m → 3 < G.dist (p i) (p (i+c+1)))) :
    HasCopWinStrategy G c := by
  by_contra loss
  obtain ⟨S,sub,_,_,_,q,r,room,hr,l⟩ :=
    long_hole_full_region_off_open_path G hc c pc hh loss p m path
      (test.elim id (LongHoleWindow.noReturn pc path))
  obtain ⟨v,hv,deg,f,active⟩ := LongHoleLocal.extract hc pc hh
    (show mark G c (c-1) S from ⟨_,_,room,hr,.inl ⟨by omega,l⟩⟩)
  obtain ⟨i,hi,e⟩ := cv v deg ⟨f,active.imp And.left And.left⟩
  exact sub hv _ hi e
