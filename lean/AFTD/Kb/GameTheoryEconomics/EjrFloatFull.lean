import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_float_full

Topic: social_choice   Node: 2f7d91d60142

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Check both endpoints with the new seed discount. Every demand meeting a full mark has a witness.

Let t≥4 and V≥4. Take disjoint affordable marked demands in F, and buy each t+1 times. At scale Vt give every voter on a mark balance Vt(t+1), other seeds 2Vt+4(t−1), and other voters Vt. If these balances cover expenditure and all demands missing the marks pay at prices (t−1)/t on fresh voters and 1−4/(Vt) on seeds, a prepaid scheme exists.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}
variable {B : Blocks n}

def net (V t k m : ℕ) := if m=1 then V*t*(t+1) else V*t*(1+k)+4*k*(t-1)
def cut (V t k : ℕ) := V*(t-1)+(V-4)*k

lemma start (D : Finset (Fin n)) (B : Blocks n) (k : ℕ) (i : Fin n) :
    initial D (copies B k) i = 2*jr D i + k*deg B i := by
  unfold initial
  rw [often]
  by_cases d : i ∈ D <;> simp [bonus,jr,d]

lemma flag {i : Fin n} (si : i ∈ S) (di : deg B i ≤ 1) :
    jr (rest S D B.toFinset) i = (1-jr D i)*(1-deg B i) := by
  have hit : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := EJRReserve.pos_hits
  rcases (show deg B i=0 ∨ deg B i=1 by omega) with e|e <;>
    by_cases d : i ∈ D <;> simp [rest,jr,hit,si,d,e]

lemma localNet {k m u : ℕ} (ht : 4≤t) (big : 4≤V)
    (dk : k≤1) (dm : m≤1) (e : u=(1-k)*(1-m)) :
    let h := 2*k+(t+1)*m
    cut V t k ≤ V*t ∧ net V t k m ≤ V*t*(1+h) ∧
      net V t k m + cut V t k*(t+1-h-u) + V*t*u ≤ V*t*(1+t) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le big
  subst u
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp [net,cut,show 4+l-1=3+l by omega,show 4+l+1-2=3+l by omega,
      show 4+l+1-(2+(4+l+1))=0 by omega] <;>
    repeat' first | apply And.intro | nlinarith

lemma balance {k m u : ℕ} (ht : 4≤t)
    (dk : k≤1) (dm : m≤1) (e : u=(1-k)*(1-m)) (V : ℕ) :
    let h := 2*k+(t-1)*m
    net V t k m + V*raw t k u h =
      2*V*t*(1+k)+2*V*t*(t-1)*m+2*V*((1-k)*m)+4*(k*(t+1-h)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  subst u
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp [net,raw,show 4+l-1=3+l by omega,show 4+l+1-2=3+l by omega,
      show 4+l+1-(2+(3+l))=0 by omega] <;> ring

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_full {n a t V : ℕ} {S D : Finset (Fin n)} {B : Blocks n}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (big : 4≤V) (ins : inside F B)
    (af : afford S D a B.toFinset) (single : ∀ i ∈ S, deg B i ≤ 1)
    (fund : V*t*((copies B (t+1)).length*n + (D.card+S.card)*a) ≤
      (∑ i ∈ S, net V t (jr D i) (deg B i))*a)
    (out : ∀ G ∈ F, (∀ i ∈ G, deg B i=0) →
      V*t*n ≤ (V*(t-1)*G.card+(V-4)*(G ∩ D).card)*a) :
    ∃ K L c r, scheme S D F B.toFinset a t K L c r := by
  refine ⟨V*t,copies B (t+1),fun i => cut V t (jr D i),fun i => net V t (jr D i) (deg B i),
    Nat.mul_pos (by omega) (by omega),fun G g => ins G (List.mem_toFinset.mp g),af,
    fun G g => ins G ((EJRThree.mem _ _ _).mp g).2,
    fun G g => (EJRThree.mem _ _ _).mpr ⟨by omega,List.mem_toFinset.mp g⟩,?_,fund,?_⟩
  · intro i si
    simp only [EJRFloat.start]
    exact localNet ht big (scale D i) (single i si) (flag si (single i si))
  intro G g low
  have fee : ∑ i ∈ G, cut V t (jr D i) = V*(t-1)*G.card+(V-4)*(G ∩ D).card := by
    have e : ∑ i ∈ G, jr D i = (G ∩ D).card := by
      rw [←liftSum G D G (Subset.refl _)]
      exact sum_congr rfl fun i m => by simp [jr,m]
    simp only [cut,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,e]
    ring
  rw [fee]
  apply out G g
  intro i m
  have z := low i m
  rw [EJRFloat.start] at z
  by_contra! ne
  linarith only [z,Nat.mul_le_mul_left (t+1) (show 1 ≤ deg B i by omega),Nat.zero_le (jr D i)]
