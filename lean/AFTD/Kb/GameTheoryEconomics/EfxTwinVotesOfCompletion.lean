import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinEveryGoodExchange
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinEnlargement
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_votes_of_completion

Topic: fair_division   Node: c1a0b438af1c

Provenance: helper lemma. OP-7, IN-3918. Rework the two directions of arXiv:2612.45371, Proposition D.3 using the stopping pair and assuming only the positive-row instance of Theorem 9(i), without passing through generic auxiliary goods.

A witness on a set of goods is a partial EFX allocation to all three helpers meeting specified utility floors, where one helper weakly prefers her own seat to a second seat and could meet her own floor and cover all deletions of the third seat with that second seat. Completion means that whenever such a witness exists, there is a complete EFX allocation of the specified goods to the helpers meeting the floors, allowing redistribution. This is assumed for all positive helper rows and all nonnegative floors on any subset of the goods. At this number of goods assume completion. Then the following holds for positive helper rows with distinct subset sums outside nonempty A,B,T. If one pair can be seated on the remaining two slots strictly above all three reserves, and the missing helper in every seating prefers some occupied deletion to every reserve, the three votes of efx_twin_three_votes hold. Two helpers covering both high-set deletions at T imply all three can be seated leaving A,B free, or T can grow with A,B still free. Two helpers covering T in full and B on deletion at A imply all three can be seated leaving T,B free, or A can grow with T,B still free. In these latter conclusions T must be covered in full. Likewise with A,B exchanged.
-/

set_option maxHeartbeats 1000000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B S P Q X Y : Bag m} {a b c : I}

def Complete (u : Rows m) (F : I → ℝ) (D : Bag m) :=
  ∃ (a b c : I) (P Q Z : Bag m), Apart a b c ∧
    Disjoint P Q ∧ Disjoint P Z ∧ Disjoint Q Z ∧ P ∪ Q ∪ Z = D ∧
    Take u F a P Q ∧ Pass (u a) P Z ∧ Take u F b Q P ∧ Pass (u b) Q Z ∧
    Take u F c Z P ∧ Pass (u c) Z Q

def Completion (m : ℕ) :=
  ∀ (u : Rows m) (F : I → ℝ) (D : Bag m), (∀ i, Pos (u i)) →
    (∀ i, 0 ≤ F i) → Witness u F D → Complete u F D

lemma Region.put (e : Region R A B T) (pq : Disjoint P Q)
    (px : Disjoint P X) (qx : Disjoint Q X) (tot : P ∪ Q ∪ X = R ∪ T) : Pack P Q X A B := by
  simp only [Region,Pack,disjoint_left,mem_union,notMem_empty,Finset.ext_iff,mem_univ] at e pq px qx tot ⊢
  grind

lemma completeOrd (hu : ∀ i, Pos (u i)) (reg : Region R A B T)
    (h : Complete u (costs u A B) (R ∪ T)) : Ordinary u A B := by
  obtain ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,x,y,r,s,t,v⟩ := h
  have p := (payCosts (hu a) ((sm (hu a)).monotone (empty_subset P))).1 x.1
  have q := (payCosts (hu b) ((sm (hu b)).monotone (empty_subset Q))).1 r.1
  have z := (payCosts (hu c) ((sm (hu c)).monotone (empty_subset Z))).1 t.1
  exact ⟨a,b,c,P,Q,Z,d,⟨d.1,reg.put pq pz qz tot,⟨x.2,y,p⟩,r.2,s,q⟩,z.1,z.2,t.2,v⟩

lemma payOrd (hu : ∀ i, Pos (u i)) (comp : Completion m) (reg : Region R A B T)
    (h : Witness u (costs u A B) (R ∪ T)) : Ordinary u A B := by
  have nn (i) : 0 ≤ costs u A B i := by
    have z : 0 = EfxTwin.V (u i) ∅ := by simp [EfxTwin.V,additive_valuation]
    exact z.trans_le (lePrice.trans (le_max_left _ _))
  exact completeOrd hu reg (comp _ _ _ hu nn h)

lemma payFee (pf : Pos (u a)) (h : fees u B T a ≤ EfxTwin.V (u a) P) :
    EfxTwin.V (u a) T ≤ EfxTwin.V (u a) P ∧ Pass (u a) P B ∧ Pass (u a) P T := by
  have l := lePrice.trans h
  exact ⟨l,fun _ hz => (erasePrice hz).trans h,pass_le pf l⟩

lemma payFull (hu : ∀ i, Pos (u i)) (comp : Completion m) (reg : Region R A B T)
    (h : Witness u (fees u B T) (R ∪ A)) : Fill u B T := by
  have nn (i) : 0 ≤ fees u B T i := by
    have z : 0 = EfxTwin.V (u i) ∅ := by simp [EfxTwin.V,additive_valuation]
    exact z.trans_le (((sm (hu i)).monotone (empty_subset T)).trans lePrice)
  obtain ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,x,y,r,s,t,v⟩ := comp _ _ _ hu nn h
  obtain ⟨pa,pb⟩ := payFee (hu a) x.1
  obtain ⟨qa,qb⟩ := payFee (hu b) r.1
  obtain ⟨za,zb⟩ := payFee (hu c) t.1
  exact ⟨a,b,c,P,Q,Z,d,⟨⟨d.1,reg.rot.put pq pz qz tot,⟨x.2,y,pb⟩,r.2,s,qb⟩,pa,qa⟩,
    za,zb.1,zb.2,t.2,v⟩

lemma ordinaryVote (hu : ∀ i, Pos (u i)) (comp : Completion m) (reg : Region R A B T)
    (bl : Block u A B T) (free : Free u A B T) (act : Both (fun i => Seat (u i) T A B)) :
    Ordinary u A B ∨ ∃ U, T ⊂ U ∧ Free u A B U := by
  by_cases e : Extend u (costs u A B) R T
  · obtain ⟨a,b,P,Q,g,ne,hg,cut,x,y,atp,btq⟩ := e
    have f := (payCosts (hu a) ((sm (hu a)).monotone (empty_subset P))).mp x.1
    have k := (payCosts (hu b) ((sm (hu b)).monotone (empty_subset Q))).mp y.1
    exact .inr ⟨_,ssubset_insert (disjoint_left.mp reg.last hg),a,b,P,Q,ne,(reg.more hg).cut cut,
      ⟨x.2,f.1,f.2,atp⟩,y.2,k.1,k.2,btq⟩
  exact .inl (payOrd hu comp reg (ordinaryWitness hu reg bl free (omitOf hu e) act))

lemma reverse (hu : ∀ i, Pos (u i)) (comp : Completion m) (reg : Region R A B T)
    (bl : Block u A B T) (free : Free u A B T) : ReverseVote u A B T := by
  intro act
  by_cases e : Extend u (fees u B T) R A
  · obtain ⟨a,b,P,Q,g,ne,hg,cut,x,y,atp,btq⟩ := e
    obtain ⟨pa,pb⟩ := payFee (hu a) x.1
    obtain ⟨qa,qb⟩ := payFee (hu b) y.1
    have pack := packRot (packRot ((reg.rot.more hg).cut cut))
    exact .inr ⟨_,ssubset_insert (disjoint_left.mp reg.rot.last hg),a,b,P,Q,
      ⟨ne,pack,⟨x.2,atp,pb⟩,y.2,btq,qb⟩,pa,qa⟩
  left
  apply payFull hu comp reg
  obtain ⟨a,b,ab,x,y⟩ := act
  obtain ⟨c,ac,bc⟩ := EfxThird.three _ _ ab
  have d : Apart a b c := ⟨ab,ac,bc⟩
  have st := stSupport reg (prescribe hu bl free a b ab)
  have hi (i) : EfxTwin.V (u i) A ≤ peaks u A B T i := le_max_left _ _
  have vote (i) (h : Active (u i) A B T) :
      Meets u (fees u B T) (fees u B T) (peaks u A B T) A A i :=
    ⟨priceLe h.1 h.2,le_rfl,priceLe h.1 h.2,hi i⟩
  have stop (P Q L) (fl : ∀ i, fees u B T i ≤ L i) (t : ∀ i, EfxTwin.V (u i) A ≤ L i)
      (s : Support u R L a b P Q) : peaks u A B T c < score (u c) P Q := by
    have fee (i) : costs u A B i ≤ L i :=
      (payCosts (hu i) (((sm (hu i)).monotone (empty_subset A)).trans (t i))).2
        ⟨fun g _ => ((sm (hu i)).monotone (erase_subset g _)).trans (t i),
         fun _ hg => (erasePrice hg).trans (fl i)⟩
    exact obstruct bl d (seated hu reg ab fee (fun i => lePrice.trans (fl i)) s)
  exact (transfer hu d reg.rot.last reg.rot.last (fun i => feeBound (hu i)) hi
    (omitOf hu e) st stop (vote a x) (vote b y) (feeBound (hu c))
    (fun r _ => ((sm (hu c)).monotone (erase_subset r _)).trans (hi c))).elim id id
end EfxSpare

open EfxSpare EfxThreeFree EfxTwin

theorem efx_twin_votes_of_completion {m : ℕ} (comp : Completion m) : VotePrinciple m := by
  intro u A B T hu _ _ _ _ bl st
  obtain ⟨a,b,P,Q,s,_,_⟩ := st
  have free : Free u A B T := ⟨_,_,_,_,s⟩
  have reg := region s.2.1
  exact ⟨ordinaryVote hu comp reg bl free,reverse hu comp reg bl free,
    reverse hu comp reg.sw (blSw bl) ⟨_,_,_,_,s.sw⟩⟩
