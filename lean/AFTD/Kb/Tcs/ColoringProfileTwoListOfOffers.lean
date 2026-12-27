import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileTwoListSuffices
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfilePrefixGain

/-!
# coloring_profile_two_list_of_offers

Topic: information   Node: f62b7a6b9a5f

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Use the load of the exceptional row to set the slot weights. Apply the independent prefix bound to the proposed changes, factor the exceptional row out of the product and multiply by the positive private factors to recover the original anchor cost.

For each natural t, ColoringOffers.condition t implies ColoringDouble.comparison t. The sufficient condition replaces the joint cost test by a lower bound using independent gains on the original prefixes, with the final load of each row other than l capped at r i+u i+v i.
-/

namespace ColoringOffers
open ColoringDouble Finset
noncomputable section

variable {t : ℕ}

def pf (s k : Fin t → ℕ) (z : ℝ) (i : Fin t) := 1 - ((s i-k i:ℕ):ℝ)*z

def weights (h l : Fin t) (s k : Fin t → ℕ) (z : ℝ) (x : Fin (s h)) :=
  z * if x.val < k l then (pf s k z l)⁻¹ else 1

def finalOdds (l : Fin t) (s k : Fin t → ℕ) (z : ℝ) (i : Fin t) :=
  if i = l then 0 else (pf s k z i)⁻¹ - 1

def funded (h l : Fin t) (s r u v : Fin t → ℕ) (z : ℝ) :=
  let P := fun i => (factors s r u v z i)⁻¹ - 1
  let k := fun i => r i + u i
  ∃ (f : Fin t → ℕ) (G R : Fin t → ℝ),
    let w := weights h l s f z
    let Q := finalOdds l s f z
    ColoringAnchor.valid s f h ∧
    (∀ i, i ≠ l → f i ≤ k i + v i) ∧
    (∀ i, P i ≤ G i) ∧ (∀ i, G i ≤ Q i) ∧ (∀ i, 0 ≤ R i) ∧
    (∀ i, G i*width w (k i) + R i ≤ Q i*width w (f i)) ∧
    1 ≤ offer w k P G R

def condition (t : ℕ) : Prop :=
  ∀ (h l : Fin t) (s : Fin t → ℕ) (m : ℕ) (r u v : Fin t → ℕ) (z : ℝ),
    h ≠ l → (∀ i, s i ≤ s h) → (∀ i, 2 ≤ s i) → 0 < z → (s h:ℝ)*z < 1 →
    feasible h l s m r u v → test h l s m r u v z → funded h l s r u v z

lemma norm {h l : Fin t} {s k : Fin t → ℕ} {z : ℝ}
    (hp : ∀ i, 0 < pf s k z i)
    (good : 1 ≤ total (weights h l s k z) k (finalOdds l s k z)) :
    ColoringAnchor.cost s k h z ≤ 0 := by
  let d := pf s k z
  let a (x : Fin (s h)) (i : Fin t) := if x.val < k i then (1:ℝ) else d i
  have unit (x : Fin (s h)) (_ : x ∈ univ) :
      weights h l s k z x * (∏ i, bump (k i) (finalOdds l s k z i) x.val) * (∏ i, d i) =
      z * (∏ i, a x i) := by
    let v (i) := if i = l then (if x.val < k l then (d l)⁻¹ else 1) else 1
    have eq : weights h l s k z x = z * ∏ i, v i := by simp [v,d,weights]
    rw [eq,mul_assoc z _ (∏ i, bump (k i) (finalOdds l s k z i) x.val),mul_assoc z,← prod_mul_distrib,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have dn : d i ≠ 0 := (hp i).ne'
    by_cases il : i = l
    · subst i
      by_cases e : x.val < k l <;> simp [v,finalOdds,bump,a,e,dn]
    by_cases e : x.val < k i
    · change v i * bump (k i) (if i = l then 0 else (d i)⁻¹ - 1) x.val * d i = a x i
      simp [v,il,bump,a,e,dn]
    simp [v,il,bump,a,e]
  have cmp := mul_le_mul_of_nonneg_right good (prod_pos (s := univ) fun i _ => hp i).le
  unfold total at cmp
  change 1 * (∏ i, d i) ≤ _ * (∏ i, d i) at cmp
  rw [one_mul,sum_mul,sum_congr rfl unit,← mul_sum] at cmp
  exact sub_nonpos.mpr cmp

end
end ColoringOffers

open ColoringOffers ColoringDouble in
theorem coloring_profile_two_list_of_offers {t : ℕ} (pay : condition t) :
    comparison t := by
  intro h l s m r u v z ne top size zp lim fe te
  obtain ⟨f,G,R,valid,_,pg,gq,rn,step,good⟩ := pay h l s m r u v z ne top size zp lim fe te
  have lt (i : Fin t) (k : ℕ) : ((s i-k:ℕ):ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (top i))) zp.le).trans_lt lim
  have fp (i : Fin t) : 0 < pf s f z i := sub_pos.mpr (lt _ _)
  have wn (x) : 0 ≤ weights h l s f z x := by
    apply mul_nonneg zp.le
    split
    · exact (inv_pos.mpr (fp l)).le
    · exact zero_le_one
  have pp (i) : 0 ≤ (factors s r u v z i)⁻¹ - 1 := by
    have dp : 0 < factors s r u v z i := sub_pos.mpr (lt _ _)
    exact sub_nonneg.mpr ((one_le_inv₀ dp).mpr (sub_le_self _ (by positivity)))
  exact ⟨f,valid,ColoringOffers.norm fp
    (good.trans (coloring_profile_prefix_gain wn pp pg gq rn step))⟩
