import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicTwoTransfers
import AFTD.Kb.GameTheoryEconomics.EpistemicIsolatedItems
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_transfer_payments

Topic: fair_division   Node: ec6a8d19c717

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For k≥1 and k+2 agents let the first two valuations assign item weights (k+1)², k(k+1), 1 on Q,T,L, respectively, and all remaining agents assign 1, k²+1, k. The assignment giving agent zero Q, agent one a token of T, and each other agent a token of T and a good of L is reverse epistemic EFX. All ordinary EFX comparisons hold except possibly from one to zero.
-/

namespace EpistemicLock
open Finset
set_option maxHeartbeats 1000000
variable {k : ℕ}
def main (i : Kid k) := if i.val < 2 then (k+1)^2 else 1
def token (i : Kid k) := if i.val < 2 then k*(k+1) else k^2+1
def left (i : Kid k) := if i.val < 2 then 1 else k
def wt (i : Kid k) (g : Good k) : ℕ :=
  if g ∈ Q k then main i else if g ∈ T k then token i else left i
lemma twt (i : Kid k) {g : Good k} (h : g ∈ T k) : wt i g = token i := by
  have e : g ∉ Q k := by rw [inQ]; exact not_lt.mpr ((inT g).mp h).1
  simp [wt,e,h]
lemma lwt (i : Kid k) {g : Good k} (h : g ∈ L k) : wt i g = left i := by
  rw [inL] at h
  simp only [wt,inQ,inT]
  split_ifs <;> omega
lemma payTok (i j : Kid k) (hj : 1 ≤ j.val) : wt i (tok j) = token i :=
  twt i ((inT _).mpr (by unfold tok; simp only; omega))
lemma payL (hk : 0 < k) (i j : Kid k) (hj : 2 ≤ j.val) : wt i (spare hk j) = left i :=
  lwt i ((inL _).mpr (by unfold spare; simp only; omega))
lemma payT (hk : 0 < k) (i : Kid k) : ∑ x ∈ T k, wt i x = (k+1)*token i := by
  rw [sum_congr rfl (fun g h => twt i h),sum_const,smul_eq_mul,sizeT hk]
lemma payQ (i : Kid k) : ∑ x ∈ Q k, wt i x = (k+1)*main i := by
  have eq (g : Good k) (h : g ∈ Q k) : wt i g = main i := if_pos h
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,sizeQ]
lemma delQ (i : Kid k) {g : Good k} (hg : g ∈ Q k) :
    ∑ x ∈ (Q k).erase g, wt i x = k*main i := by
  have eq (x : Good k) (h : x ∈ (Q k).erase g) : wt i x = main i := if_pos (mem_erase.mp h).2
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,card_erase_of_mem hg,sizeQ]
  simp
lemma pos (hk : 0 < k) (i : Kid k) (g : Good k) : 0 < wt i g := by
  unfold wt main token left
  split_ifs <;> positivity
lemma limit (hk : 0 < k) (i : Kid k) : left i ≤ token i := by
  unfold left token
  split <;> nlinarith
lemma ordinary_floor (hk : 0 < k) (i : Kid k) :
    token i ≤ ∑ x ∈ bundle_of (give false) i, wt i x := by
  by_cases r : i = target k
  · rw [r,gr,payQ]
    simp [target,main,token]
    nlinarith [Nat.mul_le_mul_right (k+1) (show k ≤ (k+1)^2 by nlinarith)]
  by_cases a : i = first k
  · rw [a,ga,sum_singleton,payTok _ _ (show 1 ≤ (first k).val from le_rfl)]
  have b : 2 ≤ i.val := by simp only [target, first, Fin.ext_iff] at r a; omega
  rw [gb hk _ b,← payTok i i (by omega)]
  exact single_le_sum (fun x _ => Nat.zero_le (wt i x)) (by simp)
lemma fair (hk : 0 < k) (i j : Kid k) (h : i ≠ first k ∨ j ≠ target k)
    (g : Good k) (hg : g ∈ bundle_of (give false) j) :
    ∑ x ∈ (bundle_of (give false) j).erase g, wt i x ≤ ∑ x ∈ bundle_of (give false) i, wt i x := by
  by_cases r : j = target k
  · subst j
    rw [gr] at hg ⊢
    rw [delQ _ hg]
    by_cases ir : i = target k
    · rw [ir,gr,payQ]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have ia := h.resolve_right (by simp)
    have ib : 2 ≤ i.val := by simp only [Ne,target,first,Fin.ext_iff] at ir ia; omega
    apply le_trans _ (ordinary_floor hk _)
    simp [main,token,not_lt.mpr ib]
    nlinarith
  by_cases a : j = first k
  · subst j
    rw [ga] at hg ⊢
    rw [mem_singleton.mp hg]
    simp
  have b : 2 ≤ j.val := by simp only [target,first,Fin.ext_iff] at r a; omega
  rw [gb hk j b] at hg ⊢
  have ne : tok j ≠ spare hk j := by simp [tok,spare]; omega
  apply le_trans _ (ordinary_floor hk _)
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl
  · simpa [ne,ne.symm,payL hk i j b] using limit hk i
  · rw [erase_insert_of_ne ne]
    simp [payTok i j (by omega : 1 ≤ j.val)]
lemma reverse (hk : 0 < k) (i : Kid k) (hi : i ≠ target k)
    (g : Good k) (hg : g ∈ Q k) :
    ∑ x ∈ (Q k).erase g, wt i x ≤ ∑ x ∈ bundle_of (give true) i, wt i x := by
  rw [delQ _ hg]
  by_cases a : i = first k
  · rw [a,gpaid,payT hk]
    simp [main,token,first]
    exact le_of_eq (by ring)
  have b : 2 ≤ i.val := by simp only [Ne,target,first,Fin.ext_iff] at hi a; omega
  rw [gbpaid hk _ b,sum_singleton,payL hk _ _ b]
  simp [main,left,not_lt.mpr b]

end EpistemicLock
open EpistemicLock Finset

theorem epistemic_transfer_payments {k : ℕ} (hk : 0 < k) :
    is_reefx_allocation (fun i : Kid k => v (wt i)) (give false) ∧
    ∀ i j : Kid k, (i ≠ first k ∨ j ≠ target k) → ∀ g ∈ bundle_of (give false) j,
      v (wt i) ((bundle_of (give false) j).erase g) ≤ v (wt i) (bundle_of (give false) i) := by
  have h (i j : Kid k) (l : i ≠ first k ∨ j ≠ target k) (g) (hg : g ∈ bundle_of (give false) j) :
      v (wt i) ((bundle_of (give false) j).erase g) ≤ v (wt i) (bundle_of (give false) i) :=
    Nat.cast_le.mpr (fair hk i j l g hg)
  refine ⟨?_,h⟩
  intro j
  by_cases r : j = target k
  · subst j
    refine ⟨give true,by rw [gr,gr],?_⟩
    rw [gr]
    intro i hi g hg
    exact Nat.cast_le.mpr (reverse hk i hi g hg)
  exact ⟨give false,rfl,fun i _ => h i j (.inr r)⟩
