import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrFloatShift
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_float_pressure

Topic: social_choice   Node: c6ce6504bdef

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Compare both raw loss and aggregate price rises to s/V using the size and seed inequalities. The total number of voters in the purchased demand is at most 2ts, controlling initialization.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. For a natural function f and shift d define the rise at h>0 as f(d+h) and the energy as the sum of f at indices below d+h. Both are zero at zero hits. The bank is total energy on ordinary fresh voters. Let V≥4, Q>0, d≤b and assume the sum of f through b is at most I with 16tVI≤Q. Take an unwitnessed demand G paying less than n at baseline plus the ordinary rise divided by Qt. Suppose if active it has seed mass at least Vn/((V+1)t). It has a positive seed count s. The raw balance increment times Va plus sa covers Vtn, and 8V times the bank increment is at most 9Qs.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

lemma sumFare (G D : Finset (Fin n)) (t Q : ℕ) (z : Fin n → ℕ) :
    ∑ i ∈ G, fare Q t (jr D i) (z i) =
      ((t-1)*G.card + (G ∩ D).card)*Q + ∑ i ∈ G, z i := by
  have e : ∑ i ∈ G, jr D i = (G ∩ D).card := by
    rw [←liftSum G D G (Subset.refl _)]
    exact sum_congr rfl fun i m => by simp [jr,m]
  simp only [fare,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,e]
  ring

lemma short {g s w V : ℕ} (big : 4≤V) (ht : 4≤t) (_q : 0<Q) (size : (t+1)*n ≤ g*(t*a))
    (low : (((t-1)*g+s)*Q+w)*a < Q*t*n)
    (base : (t-1)*g*a+s*a < t*n → V*n ≤ (V+1)*t*s*a) :
    0<s ∧ V*t*n ≤ V*((t-1)*g+s)*a+s*a ∧ V*w ≤ Q*s ∧ g ≤ 2*t*s := by
  have h : (t-1)*g*a+s*a < t*n := by
    by_contra! p
    linarith only [low,Nat.mul_le_mul_left Q p,Nat.zero_le (w*a)]
  have pos : 0<n := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) low)
  have pa : 0<a := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (show 0<V*n by positivity) (base h))
  have p : 0<s := by
    by_contra! v
    have y := base h
    rw [show s=0 by omega] at y
    simp at y
    omega
  have e := Nat.sub_add_cancel (show 1≤t by omega)
  have z : V*t*n ≤ V*((t-1)*g+s)*a+s*a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
    linarith only [base h,Nat.mul_le_mul_left (V*(t-1)) size,
      congrArg (fun j => V*j*(t+1)*n) e]
  refine ⟨p,z,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pa
    linarith only [Nat.mul_lt_mul_of_pos_left low (show 0<V by omega),Nat.mul_le_mul_left Q z]
  have l : 0 < t-1 := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<4*(t-1)*a)
  have hh : 4*n ≤ 5*t*s*a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<V)
    linarith only [base h,Nat.mul_le_mul_right (t*s*a) big]
  linarith only [h,Nat.mul_le_mul_left t hh,
    congrArg (fun j => j*t*s*a) e,Nat.mul_le_mul_right (t*s*a) ht,Nat.zero_le (s*a),Nat.zero_le (t*t*s*a)]

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_pressure {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)}
    {M : Blocks n} {f : ℕ → ℕ} (ht : 4≤t) (q : 0<Q) (big : 4≤V)
    (db : d≤b) (first : ∑ j ∈ range (b+1), f j ≤ I) (tiny : 16*t*V*I ≤ Q)
    (gs : G ⊆ S) (size : (t+1)*n ≤ G.card*(t*a))
    (se : EJRBatch.active D a t G → V*n ≤ (V+1)*t*(G ∩ D).card*a)
    (low : ∀ i ∈ G, initial D M i ≤ t)
    (cheap : (∑ i ∈ G, fare Q t (jr D i) (boost U f d (initial D M) i))*a < Q*t*n) :
    0<(G ∩ D).card ∧
    V*t*n + V*face S D U t (initial D M)*a ≤
      V*face S D U t (initial D (G::M))*a + (G ∩ D).card*a ∧
    8*V*bank S U f d (initial D (G::M)) ≤ 8*V*bank S U f d (initial D M) +
      9*Q*(G ∩ D).card := by
  rw [sumFare] at cheap
  obtain ⟨p,raw,w,g⟩ := short big ht q size cheap (fun e => se (by
    unfold EJRBatch.active;rw [inter_comm];exact e))
  refine ⟨p,?_,?_⟩
  · rw [(ejr_float_move (U:=U) ht gs low).2]
    linarith only [raw]
  linarith only [w,Nat.mul_le_mul_left (V*I) g,Nat.mul_le_mul_right (G ∩ D).card tiny,
    Nat.mul_le_mul_left V (bankStep (M:=M) (U:=U) (D:=D) gs db first)]
