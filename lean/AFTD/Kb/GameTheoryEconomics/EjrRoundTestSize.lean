import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidRoundTest
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_round_test_size

Topic: social_choice   Node: 5abfeb90a2b0

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. At least one seed is necessary. Bound the shortfall by n/t−a whenever it is positive. Also reduce the universal test to the first size and first seed count in range, using monotonicity in both integers.

For all natural g,s with (t+1)n≤gta<(t+1)n+sa the arithmetic test requires (2n+(t−1)a) times the positive part of tn−((t−1)g+s)a to be at most na. For integer t≥4 this test holds whenever 2n²≤2n(ta)+(ta)².
-/

namespace EJRAtom
open Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000
variable {n a t L q : ℕ} {S D G : Finset (Fin n)} {F B : Finset (Finset (Fin n))}

def cell (n a t g s : ℕ) :=
  (t+1)*n ≤ g*(t*a) ∧ g*(t*a) < (t+1)*n+t*a ∧
  (t+1)*n+s*a ≤ g*(t*a)+a ∧ g*(t*a)<(t+1)*n+s*a

lemma first {g s : ℕ} (c : cell n a t g s) :
    roundTest n a t ↔ (2*n+(t-1)*a)*(t*n-((t-1)*g*a+s*a)) ≤ n*a := by
  refine ⟨fun h => h g s c.1 c.2.2.2,?_⟩
  intro u j k v w
  obtain ⟨_,b,d,_⟩ := c
  have gj : g≤j := by
    by_contra! low
    have e := Nat.mul_le_mul_right (t*a) (show j+1≤g by omega)
    linarith only [e,b,v]
  have sk : s≤k := by
    by_contra! low
    have e := Nat.mul_le_mul_right a (show k+1 ≤ s by omega)
    linarith only [e,d,w,Nat.mul_le_mul_right (t*a) gj]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gj))
      (Nat.mul_le_mul_right _ sk)) _)) u

end EJRAtom

open EJRAtom Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000

theorem ejr_round_test_size {n a t : ℕ} (ht : 4≤t)
    (size : 2*n*n ≤ 2*n*(t*a)+(t*a)*(t*a)) : roundTest n a t := by
  intro g s u v
  have d : a ≤ s*a := by
    have z : 1 ≤ s := by by_contra! w; rw [show s=0 by omega] at v; simp at v; omega
    simpa using Nat.mul_le_mul_right a z
  let L := 2*n+(t-1)*a
  have e := Nat.sub_add_cancel (show 1≤t by omega)
  have y : L*n ≤ L*t*a+n*t*a := by
    by_cases x : n≤t*a
    · linarith only [Nat.mul_le_mul_left L x,Nat.zero_le (n*t*a)]
    unfold L
    have z : t*a ≤ n := by omega
    linarith only [size,Nat.mul_le_mul_right a z,
      congrArg (fun k => k*a*n) e,congrArg (fun k => k*a*t*a) e]
  by_cases act : (t-1)*g*a+s*a ≤ t*n
  · apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
    change t*(L*(t*n-((t-1)*g*a+s*a))) ≤ _
    linarith only [y,Nat.mul_le_mul_left ((t-1)*L) u,Nat.mul_le_mul_left (L*t) d,
      congrArg (fun k => k*L*n) e,congrArg (fun k => k*t*L*n) e,
      congrArg (fun k => t*L*k) (Nat.sub_add_cancel act)]
  rw [Nat.sub_eq_zero_of_le (show t*n ≤ (t-1)*g*a+s*a by omega),Nat.mul_zero]
  exact Nat.zero_le _
