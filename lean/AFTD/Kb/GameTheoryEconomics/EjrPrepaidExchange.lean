import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidCharge
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_exchange

Topic: social_choice   Node: d60fc439c18c

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Charge one per marked voter, plus one per seed and per extra purchase incidence on each full mark. On other marks use the extra purchase to remove ordinary eligibility wherever it hits.

Use voter mass a/n, seeds D, voters S, integral t at least four and demands in F contained in S of mass at least 1+1/t. Call a demand large if its mass outside D exceeds one. Let B be disjoint marks, Z a subfamily of full marks, Q an additional list of purchases, and 1≤K≤t. Promote Z and Q, assuming affordability. On voters outside the marks require Q degree at most t−1 for seeds and t+1−K otherwise. On each mark outside Z require seed indicator plus Q degree at most one. Buy t copies per mark, one more on Z and all of Q. If the fee test of ejr_prepaid_discount holds with U the fresh voters outside the marks, and the total incidence mass less the mass of the marks, their full-mark seeds and all Q incidences on full marks covers the purchase count, a scheme exists.
-/

namespace EJRExchange
open EJRStrip EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t : ℕ} {S D : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def listBuy (t : ℕ) (B Z Q : Blocks n) := copies B t ++ Z ++ Q
def promotions (Z Q : Blocks n) := Z.toFinset ∪ Q.toFinset
def surcharge (D : Finset (Fin n)) (Z Q : Blocks n) (i : Fin n) :=
  deg Z i * (jr D i + deg Q i)

lemma occ (B Z Q : Blocks n) (t : ℕ) (i : Fin n) :
    deg (listBuy t B Z Q) i = t*deg B i+deg Z i+deg Q i := by
  rw [listBuy,plus,plus,often]

lemma closed {t b z q d u K : ℕ} (kt : K≤t) (hb : b≤1) (hz : z≤b)
    (hd : d≤1) (hu : u≤1) (xy : d+z+q>0 → u=0)
    (off : b=0 → (d=1 → 1+q≤t) ∧ (d=0 → q+K≤t+1))
    (on : b=1 → z=0 → d+q≤1) :
    if b=0 ∧ d=0 then 2*d+(t*b+z+q)+u+K≤t+1
    else 1≤d+(b+z*(d+q)) ∧ d+(t*b+z+q)+u≤t+(b+z*(d+q)) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have zero := off rfl
    have : z=0 := by omega
    subst z
    simp only [mul_zero,zero_mul,add_zero,zero_add]
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · have := zero.2 rfl
      simp
      omega
    have := zero.1 rfl
    simp
    omega
  rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> simp <;> omega

end EJRExchange
open EJRExchange EJRStrip EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1800000

theorem ejr_prepaid_exchange {n a t K : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {B Z Q : Blocks n} (ht : 4≤t) (kp : 0<K) (kt : K≤t)
    (ds : D ⊆ S) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (b : inside F B) (z : inside F Z) (q : inside F Q)
    (af : afford S D a (promotions Z Q))
    (dis : ∀ i ∈ S, deg B i ≤ 1 ∧ deg Z i ≤ deg B i)
    (off : ∀ i ∈ S, deg B i=0 →
      (i ∈ D → 1+deg Q i≤t) ∧ (i ∉ D → deg Q i+K≤t+1))
    (on : ∀ i ∈ S, deg B i=1 → deg Z i=0 → jr D i+deg Q i≤1)
    (good : (t*B.length+Z.length+Q.length)*n+(∑ i ∈ S, surcharge D Z Q i)*a ≤
      ((t-1)*(∑ i ∈ S, deg B i)+(∑ i ∈ S, deg Z i)+(∑ i ∈ S, deg Q i))*a)
    (fees : ∀ G ∈ F, (∀ i ∈ G, initial D (listBuy t B Z Q) i ≤ t) →
      t*(G ∩ rest S D B.toFinset).card*a ≤ K*n) :
    possible S D F a t := by
  have pf : promotions Z Q ⊆ F := by
    intro G g
    exact (mem_union.mp g).elim (fun x => z G (List.mem_toFinset.mp x))
      (fun x => q G (List.mem_toFinset.mp x))
  have ins : inside F (listBuy t B Z Q) := by
    intro G g
    simp only [listBuy,List.mem_append,EJRThree.mem] at g
    exact g.elim (fun x => x.elim (fun e => b G e.2) (z G)) (q G)
  have uses : ∀ G ∈ promotions Z Q, G ∈ listBuy t B Z Q := by
    intro G g
    simp only [listBuy,List.mem_append]
    exact (mem_union.mp g).elim (fun x => Or.inl (Or.inr (List.mem_toFinset.mp x)))
      (fun x => Or.inr (List.mem_toFinset.mp x))
  refine ejr_prepaid_charge (w:=fun i => deg B i + surcharge D Z Q i)
    (by omega) kp ds h pf af ins uses ?_ ?_ fees
  case refine_2 =>
    simp only [occ,sum_add_distrib,← mul_sum]
    rw [listBuy,List.length_append,List.length_append,long]
    linarith only [good,congrArg (fun k => k*(∑ i ∈ S, deg B i)*a)
      (Nat.sub_add_cancel (show 1≤t by omega))]
  intro i si
  let u := jr (rest S D (promotions Z Q)) i
  have ud : u ≤ 1 := by unfold u jr; split <;> omega
  have dd : jr D i ≤ 1 := by unfold jr; split <;> omega
  have uu : jr D i+deg Z i+deg Q i>0 → u=0 := by
    by_cases d : i ∈ D
    · simp [u,jr,rest,d]
    have zm : i ∈ Z.toFinset.biUnion id ↔ 0 < deg Z i := EJRReserve.pos_hits
    have qm : i ∈ Q.toFinset.biUnion id ↔ 0 < deg Q i := EJRReserve.pos_hits
    by_cases e : 0 < deg Z i
    · simp [u,jr,rest,promotions,union_biUnion,zm,e]
    by_cases f : 0 < deg Q i
    · simp [u,jr,rest,promotions,union_biUnion,qm,f]
    rw [show jr D i=0 by simp [jr,d]]
    omega
  have rem : i ∈ rest S D B.toFinset ↔ deg B i=0 ∧ jr D i=0 := by
    simp only [rest,mem_sdiff,si,true_and,EJRReserve.pos_hits,jr]
    by_cases d : i ∈ D <;> simp [d]
  have aux := closed kt (dis i si).1 (dis i si).2 dd ud uu
    (fun e => by by_cases d : i ∈ D <;> simpa [jr,d] using off i si e) (on i si)
  have bn : bonus D i = 2*jr D i := by by_cases d : i ∈ D <;> simp [jr,bonus,d]
  simp only [initial,occ,bn,surcharge,rem]
  exact aux
