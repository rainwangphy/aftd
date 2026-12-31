import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidOutsideQuota
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidExchange
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_disjoint_large

Topic: social_choice   Node: f10406e106f6

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Take the demand guaranteed by the outside quota test. Promote both demands, buy H in full and buy the other just once. Its fresh voters outside H pay for the purchase and its seeds pay the shortfall on H. All demands touching H have a witness.

Use voter mass a/n, seeds D, voters S, integral t at least four and demands in F contained in S of mass at least 1+1/t. Call a demand large if its mass outside D exceeds one. Suppose H in F has at least a fresh quota and its number of seeds is minimal in comparison with each large demand avoiding its seeds and having more than a fresh quota outside H. If no scheme exists, there is a large demand disjoint from H.
-/

namespace EJRExchange
open EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1500000
variable {n a t : ℕ} {S D H G : Finset (Fin n)}

lemma pairAfford (hs : H ⊆ S) (gs : G ⊆ S)
    (big : n ≤ (H \ D).card*a) (buy : n ≤ ((G \ D) \ H).card*a) :
    afford S D a (promotions [H] [G]) := by
  have e : (G \ D) \ H ⊆ G ∩ rest S D {H} := by
    intro i hi
    obtain ⟨v,k⟩ := mem_sdiff.mp hi
    obtain ⟨ig,d⟩ := mem_sdiff.mp v
    simp [rest,gs ig,d,k,ig]
  have aff := promote (single hs big) (H:=G)
    (buy.trans (Nat.mul_le_mul_right a (card_le_card e)))
  have eq : promotions [H] [G] = insert G {H} := by ext; simp [promotions,or_comm]
  rwa [eq]

lemma twoTest (hs : H ⊆ S) (gs : G ⊆ S) (ht : 4≤t)
    (h : (t+1)*n ≤ H.card*(t*a)) (good : n+((H ∩ D).card+(H ∩ G).card)*a≤G.card*a) :
    (t*[H].length+[H].length+[G].length)*n+(∑ i ∈ S, surcharge D [H] [G] i)*a ≤
      ((t-1)*(∑ i ∈ S, deg [H] i)+(∑ i ∈ S, deg [H] i)+(∑ i ∈ S, deg [G] i))*a := by
  rw [oneSum hs,oneSum gs,incidence hs]
  simp only [List.length_singleton,mul_one]
  linarith only [h,good,congrArg (fun k => k*H.card*a) (Nat.sub_add_cancel (show 1≤t by omega))]

end EJRExchange
open EJRExchange EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1500000

theorem ejr_prepaid_disjoint_large {n a t : ℕ} {S D H : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (f : H ∈ F) (big : n ≤ (H \ D).card*a)
    (least : ∀ G ∈ F, n < (G \ D).card*a → Disjoint G (H ∩ D) →
      n < ((G \ D) \ H).card*a → (H ∩ D).card ≤ (G ∩ D).card)
    (fail : ¬possible S D F a t) :
    ∃ J ∈ F, Disjoint J H ∧ n < (J \ D).card*a := by
  obtain ⟨G,g,d,buy⟩ := ejr_prepaid_outside_quota ht ds h f big fail
  have hs := (h H f).1
  have gs := (h G g).1
  have le : (H ∩ D).card ≤ (G ∩ D).card := least G g
    (buy.trans_le (Nat.mul_le_mul_right a (card_le_card sdiff_subset))) d buy
  have eq : H ∩ G = (G \ D) ∩ H := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun x => ⟨⟨x.2,fun di => disjoint_left.mp d x.2 (mem_inter.mpr ⟨x.1,di⟩)⟩,x.1⟩,
      fun x => ⟨x.2,x.1.1⟩⟩
  have good : n+((H ∩ D).card+(H ∩ G).card)*a≤G.card*a := by
    rw [eq]
    linarith only [buy,Nat.mul_le_mul_right a le,
      congrArg (· * a) (card_sdiff_add_card_inter (G \ D) H),
      congrArg (· * a) (card_sdiff_add_card_inter G D)]
  by_contra! no
  apply fail
  have b : inside F [H] := by simpa [inside] using f
  refine ejr_prepaid_exchange (B:=[H]) (Z:=[H]) (Q:=[G]) ht
    (by omega : 0<t) le_rfl ds h b b (by simpa [inside] using g)
    (pairAfford hs gs big buy.le) ?_ ?_ ?_ (twoTest hs gs ht (h H f).2 good) ?_
  · intro i _
    simp only [more,nil,zero_add]
    split <;> omega
  · exact fun i _ _ => ⟨fun _ => (offOne ht G i).1,fun _ => (offOne ht G i).2⟩
  · intro i _ m z
    omega
  intro J j miss
  have dis : Disjoint J H := by
    apply disjoint_left.mpr
    intro i ij hi
    have v := miss i ij
    simp only [initial,occ,more,nil,zero_add,if_pos hi,mul_one] at v
    omega
  have sub : J ∩ rest S D [H].toFinset ⊆ J \ D :=
    fun i m => mem_sdiff.mpr ⟨(mem_inter.mp m).1,
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp m).2).1).2⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right a (card_le_card sub)).trans (no J j dis))
