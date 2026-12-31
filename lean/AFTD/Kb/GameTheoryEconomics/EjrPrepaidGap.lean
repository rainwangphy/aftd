import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidMovingCover
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSparseFresh
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidNearQuota
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrFloatSplit

/-!
# ejr_prepaid_gap

Topic: social_choice   Node: 4798d7ef7562

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Mark a maximal disjoint family with a fresh quota on every mark. When the price initialization estimate fails at t≥160, V exceeds 200000t so every active fresh mass is in the range of the multiple-prefix proof.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let n>0, V≥4, and either t≥160 or 32tV≤2^⌊t/4⌋. Suppose each active demand has seed mass at least Vn/((V+1)t) and each with fresh mass below n pays at baseline even if seed prices decrease by 4/(Vt). A prepaid scheme exists.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I V : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}
variable {B : Blocks n}

lemma roomLarge (b : ℕ) (hb : 40≤b) : 6400000*(4*b+3)*(4*b+3) ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

lemma room_test (ht : 160≤t) (tiny : ¬32*t*V ≤ 2^(t/4)) : 200000*t ≤ V := by
  by_contra! low
  let b := t/4
  have e : t ≤ 4*b+3 := by unfold b;omega
  have y := roomLarge b (by unfold b;omega)
  have u := Nat.mul_le_mul e e
  exact tiny (by
    change 32*t*V ≤ 2^b
    linarith only [Nat.mul_le_mul_left (32*t) low.le,u,y])

lemma narrowSeed (ht : 4≤t) (big : 200000*t ≤ V)
    (act : EJRBatch.active D a t G) (se : V*n ≤ (V+1)*t*(G ∩ D).card*a) :
    100000*t*t*((G \ D).card*a-n) ≤ n := by
  unfold EJRBatch.active at act
  rw [inter_comm] at act
  have count := card_sdiff_add_card_inter G D
  have e := Nat.sub_add_cancel (by omega : 1≤t)
  have w : 100000*t*t ≤ (V+1)*(t-1) := by
    linarith only [Nat.mul_le_mul_right (t-1) big,congrArg (· * t) e,
      Nat.mul_le_mul_right t ht,Nat.zero_le t,Nat.zero_le (t-1)]
  by_cases x : n ≤ (G \ D).card*a
  · apply le_trans (Nat.mul_le_mul_right ((G \ D).card*a-n) w)
    have z := Nat.sub_add_cancel x
    linarith only [se,Nat.mul_lt_mul_of_pos_left act (Nat.succ_pos V),
      congrArg (fun k => (V+1)*(t-1)*k) z,congrArg (fun k => (V+1)*k*(G ∩ D).card*a) e,
      congrArg (fun k => (V+1)*k*n) e,congrArg (fun k => (V+1)*(t-1)*k*a) count]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge x),mul_zero]
  exact Nat.zero_le _

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_prepaid_gap {n a t V : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (big : 4≤V)
    (room : 160≤t ∨ 32*t*V ≤ 2^(t/4)) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (se : ∀ G ∈ F, EJRBatch.active D a t G → V*n ≤ (V+1)*t*(G ∩ D).card*a)
    (gap : ∀ G ∈ F, (G \ D).card*a < n →
      V*t*n ≤ (V*(t-1)*G.card+(V-4)*(G ∩ D).card)*a) :
    EJRStrip.possible S D F a t := by
  by_cases ok : 32*t*V ≤ 2^(t/4)
  · let A := F.filter (fun G => n ≤ (G \ D).card*a)
    have p : ∀ G ∈ A, G ⊆ S ∧ n ≤ (G \ D).card*a :=
      fun G g => ⟨(h G (mem_filter.mp g).1).1,(mem_filter.mp g).2⟩
    obtain ⟨B,ins,af,single,hit⟩ := EJRRepair.chooseMarks hn p
    refine ⟨_,ejr_prepaid_moving_cover ht big ok ds h
      (fun G g => (mem_filter.mp (ins G g)).1) af single
      (fresh_each fun G g => p G (ins G g)) ?_ (fun G g _ => se G g)⟩
    intro G g dis
    apply gap G g
    by_contra! hi
    obtain ⟨i,m,e⟩ := hit G (mem_filter.mpr ⟨g,hi⟩)
    exact e.ne' (dis i m)
  have l := room_test (room.resolve_right ok) ok
  exact ejr_prepaid_near_quota hn ht ds h fun G g ac => narrowSeed ht l ac (se G g ac)
