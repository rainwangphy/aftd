import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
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
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# long_hole_unblocked_realizes_all_vacancies

Topic: graphs   Node: a15066361d85

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three. In a finite connected graph with no hole longer than c+3 and no blocked full path, place c cops on any distinct sites of a hole of length c+3. Suppose a robber defeats them there. Either another such hole keeps all occupied sites and at least one of the other three sites in place and has a charged vertex with at most one neighbor on it, or there is such a hole keeping all occupied sites in place on which the same robber is equal or adjacent to exactly the three unoccupied sites. The hole in either conclusion may be the original one.
-/

namespace LongHoleTriple
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit LongHoleRigid
variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {r z : V}
set_option maxHeartbeats 1300000

theorem spacing (w : Fin c ↪o Fin (c+3)) (i j : Fin c) (h : i≤j) :
    (w i).val + j.val ≤ (w j).val + i.val := by
  obtain ⟨a,ha⟩ := i
  obtain ⟨b,hb⟩ := j
  change a≤b at h
  change (w ⟨a,ha⟩).val + b ≤ (w ⟨b,hb⟩).val + a
  revert hb
  induction b, h using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n _ ih =>
    intro hn
    have hl : n<c := by omega
    have e : (w ⟨n,hl⟩).val < (w ⟨n+1,hn⟩).val :=
      w.strictMono (show (⟨n,hl⟩ : Fin c)<⟨n+1,hn⟩ from Nat.lt_succ_self n)
    have k := ih hl
    omega

theorem order (pc : 3≤c) (s : Fin c → Fin (c+3)) (hs : Function.Injective s)
    (omit0 : ∀ i, s i ≠ 0) :
    ∃ σ : Fin c ≃ Fin c, ∀ i, (σ i).val+1 ≤ (s i).val ∧ (s i).val ≤ (σ i).val+3 := by
  let A := Finset.univ.image s
  have hA : A.card=c := by
    rw [show A=Finset.univ.image s from rfl, Finset.card_image_of_injective _ hs,
      Finset.card_univ,Fintype.card_fin]
  let f (i : Fin c) : A := ⟨s i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let perm (i : Fin c) : Fin c := (A.orderIsoOfFin hA).symm (f i)
  have inj : Function.Injective perm := by
    intro i j e
    apply hs
    exact congrArg (fun u : A => u.val) ((A.orderIsoOfFin hA).symm.injective e)
  let w := A.orderEmbOfFin hA
  refine ⟨Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i
  change (perm i).val+1 ≤ (s i).val ∧ (s i).val ≤ (perm i).val+3
  have e : w (perm i)=s i :=
    congrArg (fun u : A => u.val) ((A.orderIsoOfFin hA).apply_symm_apply (f i))
  let l : Fin c := ⟨0,by omega⟩
  let m : Fin c := ⟨c-1,by omega⟩
  have low : (w l).val≠0 := by
    have hl : w l∈Finset.univ.image s := A.orderEmbOfFin_mem hA l
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp hl
    intro h
    apply omit0 a
    rw [eq]
    exact Fin.ext h
  have d := spacing w l (perm i) (show 0≤(perm i).val by omega)
  have u := spacing w (perm i) m (show (perm i).val≤c-1 by omega)
  rw [e] at d u
  have ll : l.val=0 := rfl
  have mm : m.val=c-1 := rfl
  omega

theorem lineUp (pc : 3≤c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (s : Fin c → Fin (c+3)) (hs : Function.Injective s)
    (omit0 : ∀ i, s i ≠ 0) (l : ¬CopsCanWinFrom G c (fun i => f (s i)) r) :
    ∃ z, near G r z ∧ bad G (arc f) z c c := by
  obtain ⟨σ,hσ⟩ := order pc s hs omit0
  let D := LongHoleRoom.roster c c (arc f)
  have mv (i : Fin c) : near G (f (s i)) (D (σ i)) := by
    change near G (f (s i)) (arc f (pos c (σ i).val))
    rw [show pos c (σ i).val=(σ i).val from if_pos (σ i).isLt,arcEval f (σ i).isLt.le]
    obtain ⟨a,b⟩ := hσ i
    by_cases eq : (s i).val=(σ i).val+2
    · exact .inl (congrArg f (Fin.ext eq))
    right
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    simp only [ne_eq,Fin.ext_iff]
    omega
  obtain ⟨z,hz,k⟩ : ∃ z, near G r z ∧ ¬CopsCanWinFrom G c (fun i => D (σ i)) z := by
    by_contra! no
    exact l (.step _ _ _ (fun i => (mv i).imp_left Eq.symm)
      (fun z h => no z (h.imp_left Eq.symm)))
  exact ⟨z,hz,fun win => k (Op606Triangle.reindex σ win)⟩

theorem replaceZero (pc : 3≤c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (k : Rim G c (sites (arc f) (f 1) z c) (arc f) (f 1) z) :
    ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G, g 0=z ∧ ∀ i, i≠0 → g i=f i := by
  have h := frame pc f
  have step (i : Fin (c+3)) (hi : i≠0) : z≠f i ∧ (G.Adj z (f i) ↔ G.Adj (f 0) (f i)) := by
    rcases (h.sites (f i)).mp ⟨i,rfl⟩ with eq|eq|⟨a,ac,eq⟩
    · rw [eq]; exact ⟨k.link.symm.ne,iff_of_true k.link.symm h.link.symm⟩
    · exact (hi (f.injective eq)).elim
    rw [eq]
    rcases lt_or_eq_of_le ac with lt|e
    · exact ⟨fun d => k.miss a lt (.inl d),iff_of_false (fun d => k.miss a lt (.inr d))
        (fun d => h.miss a lt (.inr d))⟩
    rw [e]
    exact ⟨k.last.ne,iff_of_true k.last h.last⟩
  let u := Function.update f 0 z
  have uz : u 0=z := Function.update_self _ _ _
  have same (i) (hi : i≠0) : u i=f i := Function.update_of_ne hi _ _
  have inj : Function.Injective u := by
    intro i j e
    by_cases a : i=0
    · subst i
      by_contra d
      rw [uz,same _ (Ne.symm d)] at e
      exact (step j (Ne.symm d)).1 e
    by_cases b : j=0
    · subst j
      rw [uz,same _ a] at e
      exact ((step i a).1 e.symm).elim
    rw [same _ a,same _ b] at e
    exact f.injective e
  have rel (i j) : G.Adj (u i) (u j) ↔ G.Adj (f i) (f j) := by
    by_cases a : i=0
    · subst i
      by_cases b : j=0
      · subst j; simp
      rw [uz,same _ b]
      exact (step j b).2
    by_cases b : j=0
    · subst j
      rw [uz,same _ a]
      exact ⟨fun e => ((step i a).2.mp e.symm).symm,fun e => ((step i a).2.mpr e.symm).symm⟩
    rw [same _ a,same _ b]
  let g : SimpleGraph.cycleGraph (c+3) ↪g G := {
    toFun := u
    inj' := inj
    map_rel_iff' := by
      intro i j
      exact (rel i j).trans f.map_rel_iff }
  exact ⟨g,uz,same⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem one (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (t : twice G c (Set.range f)) (s : Fin c → Fin (c+3)) (hs : Function.Injective s)
    (l : ¬CopsCanWinFrom G c (fun i => f (s i)) r)
    (k : Fin (c+3)) (off : k∉Set.range s) :
    ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
      near G r (g k) ∧ ∀ i, i≠k → g i=f i := by
  let F := Op606Rotation.turn f k
  let q := fun i => s i - k
  have hq : Function.Injective q := by
    intro i j e
    apply hs
    have d := congrArg (fun t => t+k) e
    simpa only [q,sub_add_cancel] using d
  have oq (i) : q i ≠ 0 := fun e => off ⟨i,sub_eq_zero.mp e⟩
  have loss : ¬CopsCanWinFrom G c (fun i => F (q i)) r := by
    change ¬CopsCanWinFrom G c (fun i => f (s i-k+k)) r
    simpa only [sub_add_cancel] using l
  obtain ⟨z,n,kz⟩ := lineUp pc F q hq oq loss
  have h := frame pc F
  have ran : Set.range F=Set.range f := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+k,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i-k,by change f (i-k+k)=f i; rw [sub_add_cancel]⟩
  have t' : twice G c (Set.range F) := by rwa [ran]
  obtain ⟨u,hz,hu⟩ := replaceZero pc F (fill hc pc hh un h t' kz)
  refine ⟨Op606Rotation.turn u (-k),?_,?_⟩
  · change near G r (u (k+ -k))
    rwa [add_neg_cancel,hz]
  intro i hi
  change u (i+ -k) = f i
  rw [← sub_eq_add_neg,hu _ (sub_ne_zero.mpr hi)]
  change f (i-k+k) = f i
  rw [sub_add_cancel]

theorem saturate (hc : G.Connected) (pc : 3≤c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (s : Fin c → Fin (c+3)) (hs : Function.Injective s)
    (l : ¬CopsCanWinFrom G c (fun i => f (s i)) r)
    (t : ∀ (g : SimpleGraph.cycleGraph (c+3) ↪g G), (∀ j, g (s j)=f (s j)) →
      (∃ i, i∉Set.range s ∧ g i=f i) → twice G c (Set.range g))
    (T : Finset (Fin (c+3))) :
    ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
      (∀ j, g (s j)=f (s j)) ∧ (∀ i, i∉T → g i=f i) ∧
      ∀ i∈T, i∉Set.range s → near G r (g i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨f,fun _ => rfl,fun _ _ => rfl,fun i hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert k T hk ih =>
    obtain ⟨g,eq,stay,u⟩ := ih
    by_cases off : k∈Set.range s
    · refine ⟨g,eq,fun i hi => stay _ (fun m => hi (Finset.mem_insert_of_mem m)),?_⟩
      intro i hi d
      rcases Finset.mem_insert.mp hi with h|h
      · exact (d (h.symm ▸ off)).elim
      exact u i h d
    have e : (fun i => g (s i))=(fun i => f (s i)) := funext eq
    have l' : ¬CopsCanWinFrom G c (fun i => g (s i)) r := by rwa [e]
    obtain ⟨g',n,fixed⟩ := one hc pc hh un g (t g eq ⟨k,off,stay k hk⟩) s hs l' k off
    refine ⟨g',fun j => (fixed _ (fun d => off ⟨j,d⟩)).trans (eq j),?_,?_⟩
    · intro i hi
      have ex := not_or.mp (mt Finset.mem_insert.mpr hi)
      exact (fixed i ex.1).trans (stay i ex.2)
    intro i hi d
    rcases Finset.mem_insert.mp hi with h|h
    · exact h.symm ▸ n
    rw [fixed _ (fun a => hk (a ▸ h))]
    exact u i h d

end LongHoleTriple

theorem long_hole_unblocked_realizes_all_vacancies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (un : ¬LongHoleFork.stopped G c)
    (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (s : Fin c → Fin (c+3)) (hs : Function.Injective s) (r : V)
    (l : ¬CopsCanWinFrom G c (fun i => f (s i)) r) :
    (∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
      (∀ j, g (s j)=f (s j)) ∧ (∃ i, i∉Set.range s ∧ g i=f i) ∧
      ∃ x, LongHoleBeyond.charged G c x ∧ ∀ i j, G.Adj x (g i) → G.Adj x (g j) → i=j) ∨
    ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
      (∀ j, g (s j)=f (s j)) ∧
      ∀ i, LongHoleTrace.near G r (g i) ↔ i∉Set.range s := by
  by_cases t : ∀ (g : SimpleGraph.cycleGraph (c+3) ↪g G), (∀ j, g (s j)=f (s j)) →
      (∃ i, i∉Set.range s ∧ g i=f i) → LongHoleRigid.twice G c (Set.range g)
  · right
    obtain ⟨g,e,_,k⟩ := LongHoleTriple.saturate hc pc hh un f s hs l t Finset.univ
    refine ⟨g,e,fun i => ⟨?_,k i (Finset.mem_univ i)⟩⟩
    rintro hit ⟨j,rfl⟩
    rw [e] at hit
    exact l (Op606Rotation.covered_win ⟨j,LongHoleTrace.flip hit⟩)
  left
  push Not at t
  obtain ⟨g,e,⟨j,hj,hg⟩,notwo⟩ := t
  unfold LongHoleRigid.twice at notwo
  push Not at notwo
  obtain ⟨x,hx,w⟩ := notwo
  refine ⟨g,e,⟨j,hj,hg⟩,x,hx,?_⟩
  intro i k xi xk
  by_contra ne
  exact w (g i) ⟨i,rfl⟩ (g k) ⟨k,rfl⟩
    (fun z => ne (g.injective z)) xi xk
