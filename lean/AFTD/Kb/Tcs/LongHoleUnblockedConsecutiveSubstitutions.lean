import AFTD.Prelude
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

/-!
# long_hole_unblocked_consecutive_substitutions

Topic: graphs   Node: 7ababfea799e

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. In a finite connected graph with no hole longer than c+3, suppose there is no blocked full path and every charged vertex has at least two neighbors on each hole of length c+3. Choose an edge ab of any such hole and write p for the remaining path oriented from a to b. Choose any losing robber y against the first c vertices of p and any losing robber x against its last c vertices. Then replacing a and b simultaneously by x and y yields another hole with the same path p. Each charged vertex missing p is adjacent to both replacements.
-/

namespace LongHoleRigid
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c : ℕ} {a b x y u v z r : V}
    {U W S D H : Set V}
set_option maxHeartbeats 1500000
variable [Fintype V] [DecidableRel G.Adj]

def twice (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (H : Set V) :=
  ∀ x, charged G c x → ∃ u∈H, ∃ v∈H, u ≠ v ∧ G.Adj x u ∧ G.Adj x v

theorem both (h : Rim G c H p a b) (t : twice G c H) (hx : charged G c x)
    (s : x∈safe G p c) : G.Adj a x ∧ G.Adj b x := by
  have limit (w) (hw : w∈H) (e : G.Adj x w) : w=a ∨ w=b := by
    rcases (h.sites w).mp hw with e|e|⟨i,hi,rfl⟩
    · exact .inl e
    · exact .inr e
    exact (s i hi (.inr e)).elim
  obtain ⟨v,hv,u,hu,ne,xv,xu⟩ := t x hx
  rcases limit v hv xv with rfl|rfl <;> rcases limit u hu xu with e|e
  · exact (ne e.symm).elim
  · exact ⟨xv.symm,e ▸ xu.symm⟩
  · exact ⟨e ▸ xu.symm,xv.symm⟩
  · exact (ne e.symm).elim

theorem mustSee (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : twice G c H)
    (l : bad G p r c c) : G.Adj r (p c) := by
  have fr : r∈safe G p (c-1) := by
    intro i hi hit
    apply l
    refine Op606Rotation.covered_win ⟨⟨i,by omega⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos (by omega : i<c)] using hit
  by_contra no
  have sr : r∈safe G p c := by
    intro i hi hit
    rcases lt_or_eq_of_le hi with lt|eq
    · exact fr i (by omega) hit
    subst i
    apply no
    apply hit.resolve_left
    intro e
    apply fr (c-1) le_rfl
    rw [e]
    exact .inr (by simpa [Nat.sub_add_cancel (by omega : 1≤c)] using
      (h.path.edge (c-1) (by omega)).symm)
  obtain ⟨T,hr,sub,cl,conn⟩ := HolePacking.region sr G
  have room : Room G p T c := ⟨h.path,sub,cl⟩
  obtain ⟨u,hu,k⟩ := charge hc pc hh un
    (show mark G c c T from ⟨_,r,room,hr,.inr ⟨rfl,c,le_rfl,l⟩⟩)
  have hold := confine pc hh h room conn hu (both h t k (sub hu)).1
  have short : Path G p (c-1) := ⟨h.path.walk,
    fun i hi => h.path.edge _ (by omega),fun i k ik hk => h.path.far i k ik (by omega)⟩
  obtain ⟨y,j,e,sy,jc,w⟩ := fromFull pc un short
    (show gate G p (c-1) a from ⟨h.first.1,fun i lo hi => h.first.2 i lo (by omega)⟩) fr l
  have yt : y∈T := e.elim (fun eq => eq.symm ▸ hr) (fun d => hold _ hr _ sy d.symm)
  let D := T ∩ safe G (front a p) c
  have rm : Room G (front a p) D c := ⟨(h.shift pc).path,Set.inter_subset_right,
    fun _ hx _ hz xz => ⟨hold _ hx.1 _ hz xz,hz⟩⟩
  obtain ⟨v,hv,w⟩ := charge hc pc hh un
    (show mark G c c D from ⟨_,y,rm,⟨yt,sy⟩,.inr ⟨rfl,j,jc,w⟩⟩)
  exact hv.2 0 (by omega) (.inr (both h t w (sub hv.1)).1.symm)

theorem exactEnds (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : twice G c H)
    (l : bad G p r c c) : G.Adj r a ∧ G.Adj r (p c) := by
  refine ⟨?_,mustSee hc pc hh un h t l⟩
  have k := LongHoleSquare.turn l
  let q := LongHoleRoom.back (front a p) c
  have eq : LongHoleRoom.roster c c q = LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
    funext i
    simp only [q,LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
    rw [show c-i.val=c-1-i.val+1 by omega]
    rfl
  unfold bad at k
  rw [← eq] at k
  have u := mustSee hc pc hh un (h.shift pc).reverse t k
  change G.Adj r (front a p (c-c)) at u
  rw [Nat.sub_self] at u
  exact u

def dense (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :=
  ∀ ⦃H p a b⦄, Rim G c H p a b → twice G c H

def sites (p : ℕ → V) (a b : V) (c : ℕ) : Set V :=
  {z | z=a ∨ z=b ∨ ∃ i≤c, z=p i}

theorem fill (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : twice G c H)
    (l : bad G p r c c) : Rim G c (sites p a r c) p a r := by
  obtain ⟨e,d⟩ := exactEnds hc pc hh un h t l
  refine ⟨h.path,h.first,d,?_,e.symm,fun _ => Iff.rfl⟩
  intro i hi hit
  apply l
  refine Op606Rotation.covered_win ⟨⟨i,hi⟩,flip ?_⟩
  simpa only [LongHoleRoom.roster,pos,if_pos hi] using hit

theorem together (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : dense G c)
    (l : bad G p y c c) (w : bad G (LongHoleRoom.back p c) x c c) :
    Rim G c (sites p x y c) p x y := by
  have k := fill hc pc hh un h (t h) l
  have d := fill hc pc hh un k.reverse (t k.reverse) w
  have g : gate G p c x := by
    refine ⟨by simpa only [LongHoleRoom.back,Nat.sub_self] using d.last,?_⟩
    intro i lo hi
    have a := d.miss (c-i) (by omega)
    rwa [LongHoleRoom.back,show c-(c-i)=i by omega] at a
  exact ⟨k.path,g,k.last,k.miss,d.link.symm,fun _ => Iff.rfl⟩

theorem interior (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b) (t : twice G c H)
    (s : r∈safe G p c) {j : ℕ} (jc : j≤c) (l : bad G p r c j) : 0<j ∧ j<c := by
  constructor
  · by_contra! eq
    have k := reverseBad l jc
    rw [show c-j=c by omega] at k
    have d := mustSee hc pc hh un h.reverse t k
    rw [LongHoleRoom.back,Nat.sub_self] at d
    exact s 0 (by omega) (.inr d)
  · by_contra! eq
    rw [show j=c by omega] at l
    exact s c le_rfl (.inr (mustSee hc pc hh un h t l))

end LongHoleRigid

theorem long_hole_unblocked_consecutive_substitutions {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (c : ℕ) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬LongHoleFork.stopped G c) (t : LongHoleRigid.dense G c)
    {H : Set V} {p : ℕ → V} {a b x y : V} (h : LongHoleCircuit.Rim G c H p a b)
    (l : LongHoleRoom.bad G p y c c) (w : LongHoleRoom.bad G (LongHoleRoom.back p c) x c c) :
    LongHoleCircuit.Rim G c (LongHoleRigid.sites p x y c) p x y ∧
    ∀ z, LongHoleBeyond.charged G c z → z∈LongHoleRoom.safe G p c → G.Adj x z ∧ G.Adj y z := by
  have d := LongHoleRigid.together hc pc hh un h t l w
  exact ⟨d,fun _ hz sz => LongHoleRigid.both d (t d) hz sz⟩
