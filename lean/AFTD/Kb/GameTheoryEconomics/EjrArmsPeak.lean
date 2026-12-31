import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrArmsFrame
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrBatchSample
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_arms_peak

Topic: social_choice   Node: bcb7d08a1180

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. The two auxiliary demands pay their fees at baseline. Both main demands are active and together yield a strict gain over singleton surplus.

Take t≥11, n=3t², a=3, and a four-demand system. There are two disjoint fresh cores X,Y of size t² each. H,K extend X,Y respectively by five fresh voters each with four shared, and by t−5 private seeds each. The other demands extend X and Y by the same t further seeds Z. Each demand has mass exactly (t+1)n/t and at most t²+5 fresh voters. Among active families with seed degree at most one and fresh degree at most two, the unique one maximizing the fresh union mass minus n times the number of demands is {H,K}. Its surplus is 18.
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

def Frame.dem (p : Frame n t) : Finset (Finset (Fin n)) := {p.H,p.K,p.x ∪ p.z,p.y ∪ p.z}

lemma Frame.auxClaim (p : Frame n t) {u : Finset (Fin n)}
    (us : u ⊆ p.S) (uc : u.card = t*t) (ud : Disjoint u p.D) :
    u ∪ p.z ⊆ p.S ∧ (u ∪ p.z).card = t*t+t ∧ ((u ∪ p.z) \ p.D).card = t*t := by
  have uz : Disjoint u p.z :=
    disjoint_left.mpr fun _ hu hz => disjoint_left.mp ud hu (p.zd hz)
  have remove : (u ∪ p.z) \ p.D = u := by
    ext i
    constructor
    · intro hi
      obtain ⟨m,d⟩ := mem_sdiff.mp hi
      exact (mem_union.mp m).resolve_right fun hz => d (p.zd hz)
    intro hi
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hi),disjoint_left.mp ud hi⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hu|hz
    · exact us hu
    exact p.ds (p.zd hz)
  · rw [card_union_of_disjoint uz,uc,p.zc]
  · rw [remove,uc]

lemma Frame.pairCard (p : Frame n t) : ({p.H,p.K} : Finset (Finset (Fin n))).card = 2 := by
  have ne : p.H ≠ p.K := by
    intro e
    have f := p.fresh
    rw [← e,union_idempotent,p.hf] at f
    linarith only [f,Nat.zero_le (t*t)]
  have no : p.H ∉ ({p.K} : Finset (Finset (Fin n))) :=
    fun h => ne (mem_singleton.mp h)
  rw [card_insert_of_notMem no,card_singleton]

lemma Frame.pairEligible (p : Frame n t) (ht : 11≤t) (eq : n=3*(t*t))
    (h : ∀ G ∈ p.dem, (t+1)*n = G.card*(t*3)) :
    eligible p.D p.dem {p.H,p.K} 3 t := by
  have act (G : Finset (Fin n)) (m : G ∈ p.dem) (f : (G \ p.D).card = t*t+5) :
      active p.D 3 t G := by
    have big : n < (G \ p.D).card*3 := by omega
    have u := card_sdiff_add_card_inter G p.D
    rw [inter_comm] at u
    unfold active
    linarith only [big,h G m,congrArg (· * 3) u,
      congrArg (fun k : ℕ => k*G.card*3) (Nat.sub_add_cancel (show 1≤t by omega))]
  refine ⟨?_,?_,?_⟩
  · intro G hg
    have m : G ∈ p.dem := by
      simp only [Frame.dem,mem_insert,mem_singleton]
      simp only [mem_insert,mem_singleton] at hg
      exact hg.imp_right fun e => Or.inl e
    refine ⟨m,act G m ?_⟩
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact p.hf
    exact p.kf
  · intro i d G g x J j y
    simp only [mem_insert,mem_singleton] at g j
    rcases g with rfl|rfl <;> rcases j with rfl|rfl
    · rfl
    · exact (disjoint_left.mp p.th (mem_inter.mpr ⟨x,d⟩) y).elim
    · exact (disjoint_left.mp p.th (mem_inter.mpr ⟨y,d⟩) x).elim
    · rfl
  · intro i _
    exact (card_le_card (filter_subset _ _)).trans p.pairCard.le

end EJRArms

open Finset EJRArms EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000

theorem ejr_arms_peak {n t : ℕ} (ht : 11≤t) (eq : n=3*(t*t)) (p : Frame n t) :
    (∀ G ∈ p.dem, G ⊆ p.S ∧ (t+1)*n = G.card*(t*3) ∧ (G \ p.D).card≤t*t+5) ∧
      peak p.D p.dem {p.H,p.K} 3 t 18 ∧
      (∀ A X, peak p.D p.dem A 3 t X → A={p.H,p.K}) := by
  have ax := p.auxClaim (u:=p.x) (fun _ h => p.hs (p.xh h)) p.xc p.xd
  have ay := p.auxClaim (u:=p.y) (fun _ h => p.ks (p.yk h)) p.yc p.yd
  have tight (c : ℕ) (hc : c = t*t+t) : (t+1)*n = c*(t*3) := by
    rw [hc]
    linarith only [congrArg (fun k : ℕ => (t+1)*k) eq]
  have demand : ∀ G ∈ p.dem, G ⊆ p.S ∧ (t+1)*n = G.card*(t*3) ∧
      (G \ p.D).card≤t*t+5 := by
    intro G m
    simp only [Frame.dem,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨p.hs,tight _ p.hc,p.hf.le⟩
    · exact ⟨p.ks,tight _ p.kc,p.kf.le⟩
    · exact ⟨ax.1,tight _ ax.2.1,ax.2.2.le.trans (Nat.le_add_right _ _)⟩
    · exact ⟨ay.1,tight _ ay.2.1,ay.2.2.le.trans (Nat.le_add_right _ _)⟩
  have h : ∀ G ∈ p.dem, G ⊆ p.S ∧ (t+1)*n ≤ G.card*(t*3) :=
    fun G m => ⟨(demand G m).1,(demand G m).2.1.le⟩
  have ht' : 4≤t := by omega
  have el := p.pairEligible ht eq (fun G m => (demand G m).2.1)
  have val : ({p.H,p.K} : Finset (Finset (Fin n))).card*n+18 =
      (fv p.D {p.H,p.K}).card*3 := by
    have one : EJRBatch.zone {p.K} = p.K := by simp [EJRBatch.zone]
    rw [p.pairCard,EJRBatch.zone_eq,EJRBatch.extend,one,p.fresh]
    linarith only [eq]
  have attained : surplus p.D {p.H,p.K} 3 = ovr p.D {p.H,p.K} 3 + 18 := by
    have e := elsx ht' h el
    omega
  have below (Q : Finset (Finset (Fin n))) (e : eligible p.D p.dem Q 3 t)
      (ne : Q ≠ {p.H,p.K}) : surplus p.D Q 3 ≤ 15 := by
    have sub : Q ⊆ {p.H,p.K} := by
      intro G g
      obtain ⟨m,u⟩ := e.1 G g
      have big := EJRBatch.large ht' (h G m).2 u
      simp only [Frame.dem,mem_insert,mem_singleton] at m
      simp only [mem_insert,mem_singleton]
      rcases m with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [ax.2.2] at big
        omega
      · rw [ay.2.2] at big
        omega
    have small : Q.card ≤ 1 := by
      by_contra! many
      exact ne (Finset.eq_of_subset_of_card_le sub (by rw [p.pairCard]; omega))
    unfold surplus
    calc
      _ ≤ ∑ _G ∈ Q, (15 : ℕ) := by
        refine sum_le_sum fun G g => ?_
        have bound := (demand G (e.1 G g).1).2.2
        omega
      _ = Q.card * 15 := by simp
      _ ≤ 15 := by omega
  refine ⟨demand,⟨el,val,?_⟩,?_⟩
  · intro Q e
    by_cases isPair : Q = {p.H,p.K}
    · subst Q
      exact attained.le
    have low := below Q e isPair
    omega
  intro A X top
  by_contra ne
  have low := below A top.1 ne
  have high := top.2.2 _ el
  have e := elsx ht' h top.1
  have score := top.2.1
  omega
