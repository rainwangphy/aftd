import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs

/-!
# ejr_prepaid_residual_union

Topic: social_choice   Node: ba9b2f9cacae

Provenance: helper lemma. IN-3506, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Structural step towards ejr_prepaid_schemes_exist after 93662. Charging a residual union once allows disjoint marks with arbitrarily overlapping residual demands. For tight demands and all marks promoted the inequality suffices whenever at most as many demands as marks avoid the marked seed, as used in 93675.

Let n,a,t be natural numbers, t≥2. Among n voters fix D⊆S and a family F of subsets of S with ta times their size at least (t+1)n each. Choose a disjoint list B from F and promotions P among its entries whose fresh union in S outside D has size times a at least n times their number. A mark is a voter on B. For each demand avoiding marked voters in D, require the part in a set U to have size times ta at least (t+1)n. Count losses on U outside D, one per unmarked voter, t−1 on voters in the promotions and t on remaining marked voters. Count gains t−1 per unmarked voter in D. If ta times total loss on S is at most (t−1)(t+1)n times the length of B plus ta times total gain, then the following price test can be met at scale K=t+1 with M consisting of t−1 copies of every entry of B. Take a set S among n voters, seed D and a family F of voter sets. Give each voter in D two initial hits. Choose promotions P in F whose union in S outside D has cardinality times a at least n times the size of P. A prepaid list M in F must contain every promotion and may repeat members. Write h for initial hits plus memberships in M, u for the indicator of voters in S outside D and the promotions. For some positive integer K assign natural prices c and balances r. On S require c≤K, r≤K(1+h) and r+c max(0,t+1−h−u)+Ku≤K(1+t). Require a times the sum of balances in S to be at least K times the sum of n times the list length and a times the combined sizes of D and S. For each member of F on which h never exceeds t require a times the sum of its prices to be at least Kn.
-/

namespace EJRPrepaid
open EJRThree Finset
set_option maxHeartbeats 1800000

def loss (t m d u z : ℕ) :=
  if d=1 ∨ z=0 then 0 else if m=1 then t-1+u else 1
def gain (t m d : ℕ) := if m=0 ∧ d=1 then t-1 else 0
def give (t m d u z : ℕ) :=
  if d=1 then (if m=1 then (t+1)*(t+1) else 3*t+1)
  else if m=1 then (if z=0 then (t+1)*t else t*t+(1-u))
  else t+(1-z)

lemma blockPoint {t m d u z : ℕ} (ht : 2≤t) (hm : m≤1) (hd : d+u≤1) (hz : z≤1) :
    let h := 2*d+(t-1)*m
    let r := give t m d u z
    r+loss t m d u z=(t+1)*(1+d+(t-1)*m)+gain t m d ∧
    t*z≤t+1 ∧ r≤(t+1)*(1+h) ∧
    r+t*z*(t+1-h-u)+(t+1)*u≤(t+1)*(1+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  have a : m=0 ∨ m=1 := by omega
  have b : d=0 ∧ u=0 ∨ d=0 ∧ u=1 ∨ d=1 ∧ u=0 := by omega
  have c : z=0 ∨ z=1 := by omega
  rcases a with rfl|rfl <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases c with rfl|rfl <;> simp [loss,gain,give,show 2+k-1=1+k by omega,
      show 2+k+1-(1+k)=2 by omega,show 2+k+1-(2+(1+k))=0 by omega,
      show 2+k+1-2=1+k by omega,show 2+k+1-1=2+k by omega] <;>
    repeat' first | apply And.intro | nlinarith

lemma jr1 {n : ℕ} (U : Finset (Fin n)) (i) : jr U i ≤ 1 := by
  unfold jr; split_ifs <;> omega

end EJRPrepaid
open EJRPrepaid EJRThree Finset

theorem ejr_prepaid_residual_union {n a t : ℕ} (ht : 2≤t)
    (S D U : Finset (Fin n)) (F P : Finset (Finset (Fin n))) (B : Blocks n)
    (ds : D ⊆ S) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (b : inside F B) (pb : ∀ G ∈ P, G ∈ B) (ok : afford S D a P)
    (w : ∀ i ∈ S, deg B i ≤ 1)
    (covers : ∀ G ∈ F, (∀ i ∈ G, i ∈ D → deg B i=0) →
      (t+1)*n ≤ (G ∩ U).card*(t*a))
    (bound : t*(∑ i ∈ S, loss t (deg B i) (jr D i) (jr (rest S D P) i) (jr U i))*a ≤
      (t-1)*(t+1)*B.length*n + t*(∑ i ∈ S, gain t (deg B i) (jr D i))*a) :
    ∃ c r, scheme S D F P a t (t+1) (copies B (t-1)) c r := by
  let M := copies B (t-1)
  let r := fun i => give t (deg B i) (jr D i) (jr (rest S D P) i) (jr U i)
  have ini (i : Fin n) : initial D M i = 2*jr D i+(t-1)*deg B i := by
    unfold initial M
    rw [often]
    by_cases d : i ∈ D <;> simp [bonus,jr,d]
  have point (i) (hi : i ∈ S) :=
    blockPoint ht (w i hi) (d:=jr D i) (u:=jr (rest S D P) i) (by
      by_cases id' : i ∈ D
      · have j : i ∉ rest S D P := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 id'
        simp [jr,id',j]
      simpa [jr,id'] using jr1 (rest S D P) i) (jr1 U i)
  refine ⟨fun i => t*jr U i,r,by omega,fun G g => b G (pb G g),ok,?_,?_,?_,?_,?_⟩
  · intro G g
    exact b G ((EJRThree.mem B _ G).mp g).2
  · intro G g
    exact (EJRThree.mem B _ G).mpr ⟨by omega,pb G g⟩
  · intro i hi
    dsimp only
    rw [ini]
    exact (point i hi).2
  · have eq := sum_congr (s₁:=S) (s₂:=S) rfl (fun i hi => (point i hi).1)
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,sumJ ds] at eq
    have v := valid h b
    unfold claim at v
    rw [long]
    unfold r
    apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    linarith only [bound,congrArg (fun j => t*j*a) eq,
      Nat.mul_le_mul_left ((t-1)*(t+1)) v]
  intro G g low
  have q := covers G g (by
    intro i ig d
    have v := low i ig
    rw [ini] at v
    simp only [jr,if_pos d,mul_one] at v
    by_contra z
    have m : deg B i=1 := by have := w i ((h G g).1 ig); omega
    rw [m,mul_one] at v
    omega)
  have e : ∑ i ∈ G, jr U i = (G ∩ U).card := by
    have f : G.filter (fun i => i ∈ U)=G ∩ U := by ext; simp
    unfold jr
    rw [← sum_filter,f,sum_const,smul_eq_mul,mul_one]
  rw [← mul_sum,e]
  linarith only [q]
