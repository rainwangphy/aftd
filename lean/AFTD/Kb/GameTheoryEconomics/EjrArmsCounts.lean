import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrArmsPeak
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrArmsFrame
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_arms_counts

Topic: social_choice   Node: fa8a5bd64c47

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Induct along the purchase list and separate the four possible demands. Each hits exactly one entire core.

Take t≥11, n=3t², a=3, and a four-demand system. There are two disjoint fresh cores X,Y of size t² each. H,K extend X,Y respectively by five fresh voters each with four shared, and by t−5 private seeds each. The other demands extend X and Y by the same t further seeds Z. For every purchase list in this family there are uniform hit counts on X and Y adding to the list length. Every voter on Z has two plus the number of purchases outside {H,K} hits.
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

variable {S D C Z : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {c r : Fin n → ℕ} {L : ℕ}

def marked (A : Finset (Finset (Fin n))) (M : Blocks n) :=
  (M.filter fun G => decide (G ∈ A)).length

lemma Frame.xy (p : Frame n t) : Disjoint p.x p.y :=
  disjoint_left.mpr fun _ m u => disjoint_left.mp p.xk m (p.yk u)

lemma Frame.exterior (p : Frame n t) (ht : 11≤t)
    (C : Finset (Fin n)) : C ∪ p.z ∉ ({p.H,p.K} : Finset (Finset (Fin n))) := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < p.z.card by rw [p.zc];omega)
  have h : i ∈ C ∪ p.z := mem_union.mpr (Or.inr m)
  intro e
  simp only [mem_insert,mem_singleton] at e
  rcases e with e|e
  · exact disjoint_left.mp p.zh m (e ▸ h)
  exact disjoint_left.mp p.zk m (e ▸ h)

lemma marked_cons (A : Finset (Finset (Fin n))) (G : Finset (Fin n)) (M : Blocks n) :
    marked A (G::M) = marked A M + if G ∈ A then 1 else 0 := by
  by_cases m : G ∈ A <;> simp [marked,m]

end EJRArms
open EJRArms Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000

theorem ejr_arms_counts {n t : ℕ} (ht : 11≤t) (p : Frame n t)
    {M : Blocks n} (ins : inside p.dem M) :
    ∃ v w l : ℕ, v+w=M.length ∧ l+marked {p.H,p.K} M=M.length ∧
      (∀ i ∈ p.x, initial p.D M i = v) ∧
      (∀ i ∈ p.y, initial p.D M i = w) ∧
      (∀ i ∈ p.z, initial p.D M i = 2+l) := by
  induction M with
  | nil =>
    refine ⟨0,0,0,rfl,rfl,?_,?_,?_⟩
    · intro i m
      simp [initial,bonus,disjoint_left.mp p.xd m,EJRThree.nil]
    · intro i m
      simp [initial,bonus,disjoint_left.mp p.yd m,EJRThree.nil]
    intro i m
    simp [initial,bonus,p.zd m,EJRThree.nil]
  | cons G M ih =>
    obtain ⟨v,w,l,len,num,x,y,z⟩ := ih (fun H m => ins H (List.mem_cons_of_mem _ m))
    have step (i : Fin n) : initial p.D (G::M) i =
        initial p.D M i + if i ∈ G then 1 else 0 := by simp [initial,more,add_assoc]
    have g := ins G (by simp)
    simp only [Frame.dem,mem_insert,mem_singleton] at g
    rw [marked_cons,List.length_cons]
    rcases g with rfl|rfl|rfl|rfl
    · refine ⟨v+1,w,l,by omega,by rw [if_pos (by simp)];omega,?_,?_,?_⟩
      · intro i m; simp [step,x i m,p.xh m]
      · intro i m; simp [step,y i m,disjoint_left.mp p.yh m]
      intro i m; simp [step,z i m,disjoint_left.mp p.zh m]
    · refine ⟨v,w+1,l,by omega,by rw [if_pos (by simp)];omega,?_,?_,?_⟩
      · intro i m; simp [step,x i m,disjoint_left.mp p.xk m]
      · intro i m; simp [step,y i m,p.yk m]
      intro i m; simp [step,z i m,disjoint_left.mp p.zk m]
    · refine ⟨v+1,w,l+1,by omega,by rw [if_neg (p.exterior ht p.x)];omega,?_,?_,?_⟩
      · intro i m; simp [step,x i m,m]
      · intro i m
        have e : i ∉ p.z := fun j => disjoint_left.mp p.yd m (p.zd j)
        simp [step,y i m,disjoint_right.mp p.xy m,e]
      intro i m; simp [step,z i m,m,add_assoc]
    refine ⟨v,w+1,l+1,by omega,by rw [if_neg (p.exterior ht p.y)];omega,?_,?_,?_⟩
    · intro i m
      have e : i ∉ p.z := fun j => disjoint_left.mp p.xd m (p.zd j)
      simp [step,x i m,disjoint_left.mp p.xy m,e]
    · intro i m; simp [step,y i m,m]
    intro i m; simp [step,z i m,m,add_assoc]
