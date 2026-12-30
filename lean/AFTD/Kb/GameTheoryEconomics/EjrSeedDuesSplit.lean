import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesStart
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_dues_split

Topic: social_choice   Node: 2179707c3ae4

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

For disjoint marked claims with one fresh quota each and total mass at least 1+1/t each, either the full copies pay for themselves or the t−1 copies can reserve the remaining seed slots in the repair potential.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_split {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {B : Blocks n} (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ins : inside F B) (big : ∀ G ∈ B, n ≤ (G \ D).card*a)
    (single : ∀ i ∈ S, deg B i ≤ 1) :
    let M := copies B (t-1)
    let U := rest S D B.toFinset
    let N := copies B (t+1)
    N.length*n+(D.card+S.card)*a ≤ (∑ i ∈ S, full t (jr D i) (deg B i))*a ∨
      (t-1)*t*(M.length*n+(D.card+S.card)*a)+t*(t+1)*D.card*a ≤
        (∑ i ∈ S, cash t (jr D i) (jr U i) (initial D M i))*a := by
  intro M U N
  have id (i : Fin n) (si : i ∈ S) :
      (t-1)*(2*t*(1+jr D i)+2*t*(t-1)*deg B i+2*((1-jr D i)*deg B i)) +
      t*(t+1)*jr D i =
      cash t (jr D i) (jr U i) (initial D M i)+(t-1)*t*full t (jr D i) (deg B i) := by
    have ini : initial D M i = 2*jr D i+(t-1)*deg B i := by
      unfold M initial
      rw [often]
      by_cases d : i ∈ D <;> simp [bonus,jr,d]
    have mx : jr D i ≤ 1 := by unfold jr; split <;> omega
    have elig : jr U i = (1-jr D i)*(1-deg B i) := by
      have hits : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := EJRReserve.pos_hits
      rcases (show deg B i=0 ∨ deg B i=1 by have := single i si; omega) with e|e <;>
        by_cases d : i ∈ D <;> simp [U,rest,jr,hits,si,d,e]
    rw [ini]
    exact (ejr_seed_dues_start ht (single i si) mx elig).2.2.2.2
  have eq := sum_congr (s₁:=S) (s₂:=S) rfl id
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds] at eq
  have mx := valid h ins
  unfold claim at mx
  have mn := priceSum (S:=S) (a:=a) B (fun i => 1-jr D i) n (by
    intro G g
    refine ⟨(h G (ins G g)).1,?_⟩
    have one : ∑ i ∈ G, (1-jr D i) = (G \ D).card := by
      calc
        _ = ∑ i ∈ G, if i ∉ D then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases d : i ∈ D <;> simp [jr,d]
        _ = _ := by rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,smul_eq_mul,mul_one]
    rw [one]
    exact big G g)
  apply or_iff_not_imp_left.mpr
  intro bad
  rw [show M.length = (t-1)*B.length from long B _]
  rw [show N.length = (t+1)*B.length from long B _] at bad
  have pc : (t-1)*t > 0 := by exact Nat.mul_pos (by omega) (by omega)
  have x := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge bad) pc
  have e := Nat.sub_add_cancel (show 1≤t by omega)
  have q : (t-1)*(t+1)+1=t*t := by nlinarith only [e,congrArg (· * t) e]
  linarith only [x,Nat.mul_le_mul_left (2*(t-1)*(t-1)) mx,
    Nat.mul_le_mul_left (2*(t-1)) mn,congrArg (· * a) eq,
    congrArg (fun j => 2*(t-1)*B.length*n*j) q,
    congrArg (fun j => (t-1)*t*B.length*n*j) e]
