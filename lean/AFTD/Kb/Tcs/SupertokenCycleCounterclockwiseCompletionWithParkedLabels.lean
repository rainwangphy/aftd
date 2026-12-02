import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.G

/-!
# supertoken_cycle_counterclockwise_completion_with_parked_labels

Topic: graphs   Node: ad2c24b77b60

Provenance: helper lemma. Reflection of a routing lemma used for Conjecture 4.5 of arXiv:2611.06275.

A counterclockwise set of labels with ordered remaining progress can finish along its prescribed routes at the sum of their remaining lengths while the other labels stay parked, provided there is a vacancy and the parked labels never fill a site.
-/

open SimpleGraph Finset Fin.CommRing
namespace In1404Reflection
variable {n k s : ℕ} [NeZero n]
abbrev C := {f : Fin k → Fin n // ∀ v, (univ.filter fun i => f i=v).card ≤ s}
def flip (x : C (n:=n) (k:=k) (s:=s)) : C (n:=n) (k:=k) (s:=s) :=
  ⟨fun i => -x.val i,fun v => by
    have eq : (univ.filter fun i => -x.val i=v)=(univ.filter fun i => x.val i= -v) := by
      ext i; simp [neg_eq_iff_eq_neg]
    rw [eq]; exact x.property (-v)⟩
def flipHom (hn : 2 ≤ n) : supertoken_graph (cycleGraph n) k s →g supertoken_graph (cycleGraph n) k s where
  toFun := flip
  map_rel' := by
    rintro x y ⟨i,adj,rest⟩
    refine ⟨i,?_,?_⟩
    · apply (SupertokenBarriers.step_cases hn _ _).mpr
      rcases (SupertokenBarriers.step_cases hn _ _).mp adj with h|h
      · right; change -y.val i= -x.val i-1; rw [h]; abel
      · left; change -y.val i= -x.val i+1; rw [h]; abel
    · intro j hj; change -x.val j= -y.val j; rw [rest j hj]
theorem flip_flip (x : C (n:=n) (k:=k) (s:=s)) : flip (flip x)=x := by
  apply Subtype.ext; funext i; simp [flip]
end In1404Reflection

open In1404Reflection

theorem supertoken_cycle_counterclockwise_completion_with_parked_labels (n k s m : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hm : m < n)
    (x y : {f : Fin k → Fin n // ∀ v, (Finset.univ.filter (fun i => f i=v)).card ≤ s})
    (A : Finset (Fin k)) (r : Fin k → ℕ) (bound : ∀ i ∈ A, r i ≤ m)
    (ord : ∀ i ∈ A, ∀ j ∈ A, x.val i ≠ x.val j → r j ≤ r i+(x.val i-x.val j).val)
    (target : ∀ i ∈ A, y.val i=x.val i-((m-r i : ℕ):Fin n))
    (still : ∀ i ∉ A, x.val i=y.val i)
    (parked : ∀ v, (Finset.univ.filter (fun i => i ∉ A ∧ x.val i=v)).card < s)
    (hole : ∃ v, (Finset.univ.filter (fun i => x.val i=v)).card < s) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph n) k s).Walk x y,
      p.length=∑ i ∈ A, (m-r i) := by
  classical
  obtain ⟨v,hv⟩ := hole
  obtain ⟨p,hp⟩ := supertoken_cycle_clockwise_completion_with_parked_labels n k s m hn hm (In1404Reflection.flip x) (In1404Reflection.flip y) A r bound (by
    intro i ia j ja ne
    have neq : x.val i ≠ x.val j := by
      intro eq; apply ne
      change -x.val i= -x.val j
      rw [eq]
    have dif : ((In1404Reflection.flip x).val j-(In1404Reflection.flip x).val i)=x.val i-x.val j := by
      change -x.val j-(-x.val i)=x.val i-x.val j
      abel
    rw [dif]
    exact ord i ia j ja neq) (by
    intro i ia
    have old := target i ia
    change -y.val i= -x.val i+((m-r i:ℕ):Fin n)
    rw [old]; abel) (by
    intro i ia
    change -x.val i= -y.val i
    rw [still i ia]) (by
    intro v
    have eq : (univ.filter fun i => i∉A ∧ (In1404Reflection.flip x).val i=v)=
        (univ.filter fun i => i∉A ∧ x.val i= -v) := by ext i; simp [In1404Reflection.flip,neg_eq_iff_eq_neg]
    rw [eq]; exact parked (-v)) (by
    refine ⟨-v,?_⟩
    have eq : (univ.filter fun i => (In1404Reflection.flip x).val i= -v)=(univ.filter fun i => x.val i=v) := by
      ext i; simp [In1404Reflection.flip,neg_eq_iff_eq_neg]
    rw [eq]; exact hv)
  have xx : (flipHom (k:=k) (s:=s) hn) (In1404Reflection.flip x)=x := flip_flip x
  have yy : (flipHom (k:=k) (s:=s) hn) (In1404Reflection.flip y)=y := flip_flip y
  refine ⟨(p.map (flipHom (k:=k) (s:=s) hn)).copy xx yy,?_⟩
  rw [Walk.length_copy,Walk.length_map,hp]
