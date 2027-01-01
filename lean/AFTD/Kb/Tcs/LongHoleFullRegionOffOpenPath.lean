import AFTD.Prelude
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
# long_hole_full_region_off_open_path

Topic: graphs   Node: 36484e4c6592

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Suppose c is at least three and a finite connected graph with no induced cycle longer than c+3 defeats c cops. Take any oriented induced path of m edges. For every segment of c consecutive edges assume there is no closure into an induced (c+3)-cycle by two more vertices with the extra vertex next to the last site clear of the whole path strictly before the segment. Then a connected minimum full losing region is disjoint from the closed neighborhood of the entire path. The minimum compares full losing regions contained in it and allows shorter paths with repeated guards.
-/

namespace LongHoleWindow
open LongHoleTrace LongHoleRoom LongHoleLocal LongHolePair LongHoleSweep
  LongHoleFork LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} [Fintype V] {p : ℕ → V} {S : Set V}
  {c m a : ℕ} {r y : V}
set_option maxHeartbeats 2100000

def clearArc (G : SimpleGraph V) (p : ℕ → V) (c i : ℕ) : Prop :=
  ¬∃ u v, Rim G c (sites (strip p i) u v c) (strip p i) u v ∧
    ∀ j < i, ¬near G v (p j)

theorem retained (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (path : Path G p c)
    (arc : ∀ u v, v∈S → Rim G c (sites p u v c) p u v → False)
    (room : Room G p S (c-1)) (conn : (G.induce S).Connected)
    (hr : r∈S) (reach : near G r (p c)) :
    HolePacking.sealed G (safe G (strip p 1) (c-1)) S := by
  classical
  intro t ht u su tu
  by_contra out
  have rest (i : ℕ) (lo : 1≤ i) (hi : i≤ c) : ¬near G u (p i) := by
    have h := su (i-1) (by omega)
    rwa [strip,show 1+(i-1)=i by omega] at h
  have edge : G.Adj u (p 0) := by
    by_contra ne
    apply out
    apply room.closed t ht u _ tu
    intro i hi e
    by_cases zero : i=0
    · subst i
      exact ne (e.resolve_left (fun eq => room.outside ht 0 hi (.inr (eq ▸ tu))))
    exact rest i (by omega) (by omega) e
  have gu : gate G p c u := ⟨edge,rest⟩
  have ne (v : V) (hv : v∈S) : v≠p c := by
    intro eq
    apply room.outside hv (c-1) le_rfl
    rw [eq]
    exact .inr (by simpa only [Nat.sub_add_cancel (show 1≤ c by omega)] using
      (path.edge (c-1) (by omega)).symm)
  have impossible (v : V) (hv : v∈S) (vc : G.Adj v (p c)) (uv : G.Adj u v) : False :=
    arc u v hv ⟨path,gu,vc,fun i hi => room.outside hv i (by omega),uv,fun _ => Iff.rfl⟩
  have clear (v : V) (hv : v∈S) (miss : ¬G.Adj v (p c)) : v∈safe G p c := by
    intro i hi hit
    rcases hi.lt_or_eq with li|rfl
    · exact room.outside hv _ (by omega) hit
    exact miss (hit.resolve_left (ne _ hv))
  have st := clear t ht (fun tc => impossible t ht tc tu.symm)
  obtain ⟨U,ut,sub,closed,cu⟩ := HolePacking.region st G
  have sealed : HolePacking.sealed G S U := by
    intro x hx v hv xv
    apply closed x hx v _ xv
    apply clear v hv
    intro vc
    exact impossible v hv vc (LongHoleRoom.cross pc hh path gu ut tu.symm sub cu hx xv vc
      (fun i hi => room.outside hv i (by omega)))
  have mem := LongHoleSquare.sealSubset sealed Set.Subset.rfl conn ht ut hr
  exact sub mem c le_rfl reach

variable [DecidableRel G.Adj]

theorem walk {a : ℕ} {S : Set V} {r : V} (pc : 3≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (path : Path G p m) (arcs : ∀ i : ℕ, i+c≤ m → clearArc G p c i)
    (am : a+c≤ m+1) (loss : lose G c p a r)
    (room : Room G (strip p a) S (c-1)) (conn : (G.induce S).Connected) (hr : r∈S)
    (before : ∀ v∈S, ∀ i< a, ¬near G v (p i)) :
    ∃ T ⊆ S, full G c (c-1) T ∧ T ⊆ safe G p m := by
  by_cases clear : S ⊆ safe G p m
  · refine ⟨S,Set.Subset.rfl,⟨by omega,_,r,room,hr,?_⟩,clear⟩
    have eq : hold c (c-1) (strip p a) = fun i : Fin c => p (a+i.val) := by
      funext i
      rw [hold,min_eq_left (by omega : i.val≤ c-1)]
      rfl
    rwa [quiet,eq]
  obtain ⟨v,hv,miss⟩ := Set.not_subset.mp clear
  have hit : ∃ k≤ m, near G v (p k) := by
    by_contra! no
    exact miss no
  obtain ⟨k,km,t⟩ := hit
  rcases attach room.closed hv path (by omega) am k km t (room.outside hv) with
    ⟨pa,x,hx,e⟩ | ⟨bound,x,hx,e⟩
  · exact (before x hx _ (by omega) e).elim
  have cl := retained pc hh (partPath path bound) (fun u v hs h =>
    arcs a bound ⟨u,v,h,before v hs⟩) room conn hx e
  have eq : strip (strip p a) 1=strip p (a+1) := by
    funext i
    simp only [strip,Nat.add_assoc]
  rw [eq] at cl
  obtain ⟨y,ry,ly⟩ := slide path loss
  obtain ⟨U,yu,su,cu,con⟩ := HolePacking.region (free ly (by omega)) G
  have ys := ry.elim (fun eq => show y∈S from eq ▸ hr)
    (fun e => cl r hr y (su yu) e)
  have sub := LongHoleSquare.sealSubset cl su con yu ys
  have old (v : V) (hv : v∈U) (i : ℕ) (hi : i< a+1) : ¬near G v (p i) := by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
    · exact before v (sub hv) _ lt
    simpa only [strip,Nat.add_zero] using room.outside (sub hv) 0 (by omega)
  obtain ⟨D,du,e,d⟩ := LongHoleWindow.walk pc hh path arcs (by omega) ly
    ⟨partPath path (by omega),su,cu⟩ con yu old
  exact ⟨D,du.trans sub,e,d⟩
termination_by m+1-a
decreasing_by omega

end LongHoleWindow

open LongHoleTrace LongHoleRoom LongHoleLocal LongHolePair LongHoleSweep
  LongHoleFork LongHoleCircuit LongHoleRigid LongHoleWindow
set_option maxHeartbeats 1600000

theorem long_hole_full_region_off_open_path {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (p : ℕ → V) (m : ℕ) (path : Path G p m)
    (arcs : ∀ i : ℕ, i+c≤ m → LongHoleWindow.clearArc G p c i) :
    ∃ S, S ⊆ LongHoleRoom.safe G p m ∧ LongHoleFork.base G c S ∧
      (G.induce S).Connected ∧ LongHoleFork.full G c (c-1) S := by
  have choose (C : Fin c → V) : ∃ r, ¬CopsCanWinFrom G c C r := by
    by_contra! no
    exact hl ⟨C,no⟩
  have ex : ∃ D n, D ⊆ safe G p m ∧ full G c n D := by
    by_cases short : m< c
    · obtain ⟨r,l⟩ := choose (hold c m p)
      have fr : r∈safe G p m := by
        intro i hi hit
        apply l
        apply Op606Rotation.covered_win
        refine ⟨⟨i,by omega⟩,flip ?_⟩
        change near G r (p (min i m))
        rwa [min_eq_left hi]
      exact ⟨_,m,Set.Subset.rfl,short,p,r,⟨path,Set.Subset.rfl,fun _ _ _ hv _ => hv⟩,fr,l⟩
    obtain ⟨r,l⟩ := choose (fun i => p (0+i.val))
    have lr : lose G c p 0 r := l
    obtain ⟨S,rs,ss,cl,conn⟩ := HolePacking.region (free lr (by omega)) G
    obtain ⟨T,_,f,clear⟩ := LongHoleWindow.walk pc hh path arcs (by omega) lr
      ⟨partPath path (by omega),ss,cl⟩ conn rs (fun _ _ _ i => by omega)
    exact ⟨T,c-1,clear,f⟩
  obtain ⟨D,n,sub,f⟩ := ex
  obtain ⟨S,q,r,_,_,sd,bs,cs,rm,rs,l,_⟩ := LongHoleFork.shrink hc f
  refine ⟨S,sd.trans sub,bs,cs,by omega,q,r,rm,rs,?_⟩
  have eq : hold c (c-1) q = LongHoleRoom.roster c c q := by
    funext i
    simp only [hold,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤ c-1)]
  rwa [quiet,eq]
