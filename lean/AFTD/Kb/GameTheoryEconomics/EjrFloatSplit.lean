import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatFull
import AFTD.Kb.GameTheoryEconomics.EjrFloatFinish
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove

/-!
# ejr_float_split

Topic: social_choice   Node: b0a6a275e9d3

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Add the two budgets pointwise. Seed discounts in the full branch pay exactly for the slot charge on the partial list. Use the mark sizes and total fresh mass for the remaining terms.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. Write face for total baseline balances at scale t before clipping. A wallet of X means V times face covers Vt times required expenditure, 3aX and a times the number of slots. Take disjoint marks whose total fresh mass covers n times their number. At any V either the full list passes the aggregate budget test of ejr_float_full or the partial list of t−1 copies per promoted mark has a wallet of X equal to the slot count.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}
variable {B : Blocks n}

lemma fresh_of_afford (af : afford S D a B.toFinset)
    (nodup : B.Nodup) (single : ∀ i ∈ S, deg B i ≤ 1) :
    B.length*n ≤ (∑ i ∈ S, (1-jr D i)*deg B i)*a := by
  have suf : rest S D B.toFinset ⊆ S := by
    unfold rest
    exact sdiff_subset.trans sdiff_subset
  have eq : (S \ D).card = (rest S D B.toFinset).card + ∑ i ∈ S, (1-jr D i)*deg B i := by
    rw [←sumJ (show S \ D ⊆ S from sdiff_subset),←sumJ suf,←sum_add_distrib]
    refine sum_congr rfl fun i si => ?_
    rw [flag si (single i si)]
    have q := single i si
    rcases (show deg B i=0 ∨ deg B i=1 by omega) with z|z <;>
      by_cases e : i ∈ D <;> simp [z,jr,si,e]
  unfold afford at af
  rw [eq,List.toFinset_card_of_nodup nodup,add_mul] at af
  omega

lemma fresh_each (big : ∀ G ∈ B, G ⊆ S ∧ n ≤ (G \ D).card*a) :
    B.length*n ≤ (∑ i ∈ S, (1-jr D i)*deg B i)*a := by
  apply priceSum
  intro G g
  have one : ∑ i ∈ G, (1-jr D i) = (G \ D).card := by
    calc
      _ = ∑ i ∈ G, if i ∉ D then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases d : i ∈ D <;> simp [jr,d]
      _ = _ := by rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,smul_eq_mul,mul_one]
  rw [one]
  exact big G g

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_split {n a t : ℕ} {S D : Finset (Fin n)} {B : Blocks n}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ins : inside F B) (single : ∀ i ∈ S, deg B i ≤ 1)
    (fresh : B.length*n ≤ (∑ i ∈ S, (1-jr D i)*deg B i)*a) (V : ℕ) :
    let M := copies B (t-1)
    V*t*((copies B (t+1)).length*n + (D.card+S.card)*a) ≤
      (∑ i ∈ S, net V t (jr D i) (deg B i))*a ∨
    wallet S D (rest S D B.toFinset) M a t V (slots S D t (initial D M)) := by
  intro M
  let U := rest S D B.toFinset
  have id (i : Fin n) (si : i ∈ S) :
    net V t (jr D i) (deg B i) + V*raw t (jr D i) (jr U i) (initial D M i) =
      2*V*t*(1+jr D i)+2*V*t*(t-1)*deg B i+2*V*((1-jr D i)*deg B i)+
        4*(jr D i*(t+1-initial D M i)) := by
    unfold M
    rw [EJRFloat.start]
    exact balance ht (scale D i) (single i si) (flag si (single i si)) V
  have eq := sum_congr (s₁:=S) (s₂:=S) rfl id
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds] at eq
  have mx := valid h ins
  unfold claim at mx
  refine or_iff_not_imp_left.mpr fun bad => ?_
  change wallet S D U M a t V (slots S D t (initial D M))
  unfold wallet slots face
  rw [show M.length=(t-1)*B.length from long B _]
  rw [long] at bad
  have e := Nat.sub_add_cancel (show 1≤t by omega)
  have q : (t-1)*(t+1)+1=t*t := by nlinarith only [e,congrArg (· * t) e]
  linarith only [lt_of_not_ge bad,Nat.mul_le_mul_left (2*V*(t-1)) mx,
    Nat.mul_le_mul_left (2*V) fresh,congrArg (· * a) eq,
    congrArg (fun j => 2*V*B.length*n*j) q,
    congrArg (fun j => V*t*B.length*n*j) e]
