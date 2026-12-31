import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDiscount
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_covered_by_seeds

Topic: social_choice   Node: ca985fa74109

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Buy each promoted mark t−1 times. Charge unit price on seeds and (t−1)/t outside. Reserve the same lower bound on revenue for every marked voter, including seeds.

Use voter mass a/n, seeds D, voters S, integral t at least four and demands in F contained in S of mass at least 1+1/t. Call a demand large if its mass outside D exceeds one. An affordable list of disjoint marks gives a scheme if every large demand contains a seed belonging to one of those marks.
-/

namespace EJRExchange
open EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1300000

lemma flat {t d m : ℕ} (ht : 4≤t) (hd : d≤1) (hm : m≤1) :
    let p := if d=0 then t-1 else t
    let u := (1-d)*(1-m)
    let h := 2*d+(t-1)*m
    let r := t*(1+d)+((t-1)^2+1)*m
    p≤t ∧ r≤t*(1+h) ∧ r+p*(t+1-h-u)+t*u≤t*(1+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp [show 4+k-1=3+k by omega,show 4+k+1-2=3+k by omega,
      show 4+k+1-(3+k)=2 by omega,show 4+k+1-(2+(3+k))=0 by omega] <;>
    repeat' first | apply And.intro | nlinarith

end EJRExchange
open EJRExchange EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1400000

theorem ejr_prepaid_covered_by_seeds {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {B : Blocks n}
    (ht : 4≤t) (ds : D ⊆ S) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (b : inside F B) (af : afford S D a B.toFinset) (dis : ∀ i ∈ S, deg B i ≤ 1)
    (cover : ∀ G ∈ F, n < (G \ D).card*a → ∃ i ∈ G, i ∈ D ∧ 0 < deg B i) :
    possible S D F a t := by
  let W := B.toFinset
  let L := copies B (t-1)
  let r := fun i => t*(1+jr D i)+((t-1)^2+1)*deg B i
  have eq (i : Fin n) : initial D L i = 2*jr D i+(t-1)*deg B i := by
    by_cases d : i ∈ D <;> simp [initial,bonus,jr,L,often,d]
  refine ⟨W,t,L,price t (S \ D),r,by omega,fun G g => b G (List.mem_toFinset.mp g),
    af,fun G g => b G ((EJRThree.mem B (t-1) G).mp g).2,
    fun G g => (EJRThree.mem B (t-1) G).mpr ⟨by omega,List.mem_toFinset.mp g⟩,?_,?_,?_⟩
  · intro i si
    have j : jr (rest S D W) i = (1-jr D i)*(1-deg B i) := by
      have hits : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := EJRReserve.pos_hits
      rcases (show deg B i=0 ∨ deg B i=1 by have := dis i si; omega) with e|e <;>
        by_cases d : i ∈ D <;> simp [rest,W,jr,si,d,hits,e]
    have p : price t (S \ D) i = if jr D i=0 then t-1 else t := by
      by_cases d : i ∈ D <;> simp [price,jr,si,d]
    simp only [j,p,eq]
    exact flat ht (by unfold jr; split <;> omega) (dis i si)
  · have v := valid h b
    unfold claim at v
    have e : (t-1)*t*t ≤ ((t-1)^2+1)*(t+1) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [show 4+k-1=3+k by omega]
      nlinarith
    simp only [L,long,r,sum_add_distrib,← mul_sum,sumJ ds,sum_const,smul_eq_mul,mul_one]
    apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    linarith only [Nat.mul_le_mul_left ((t-1)^2+1) v,Nat.mul_le_mul_right (B.length*n) e]
  intro G g low
  apply EJRDiscount.pay (by omega) (by omega) (h G g).2
  have e : G ∩ (S \ D) ⊆ G \ D := fun _ m =>
    mem_sdiff.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).2⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_right a (card_le_card e))
  by_contra! big
  obtain ⟨i,ig,d,m⟩ := cover G g big
  have one : deg B i=1 := by have := dis i ((h G g).1 ig); omega
  have z := low i ig
  rw [eq,one,mul_one,show jr D i=1 by simp [jr,d]] at z
  omega
