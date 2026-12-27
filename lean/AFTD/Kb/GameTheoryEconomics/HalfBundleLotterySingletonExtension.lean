import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery_singleton_extension

Topic: fair_division   Node: 650f062e09f3

Provenance: original. Related work: OP-4146, conditional service of prescribed bundles. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for the unconditional share benchmark and universal_half_bundle_rate_iff_allocation_prices for the packing formulation. Motivated by the tight profile in experiments 80193 and 80876.

Fix natural numbers n,m, real-valued functions v,p,q on pairs of agents and bundles, real matrices x,y indexed by agents and goods, and a real c with 0 ≤ c and c ≤ 1. For each agent i assume v(i,∅) ≥ 0 and v(i,S) ≤ v(i,T) for S ⊆ T. Explicitly assume both p(i,·) and q(i,·) are probability distributions in Lottery ℝ on all bundles, each with nonnegative masses and total mass one. Assume half_bundle_lottery v q c. Suppose all x(i,e) ≥ 0. For every agent i and every nonempty bundle S assume p(i,S) equals q(i,S) plus the sum over goods e with {e} = S of x(i,e). There is no further equation imposed at the empty bundle. Suppose y(i,e) ≥ 0 for every i,e, each row sum of y is at most one and each column sum is at most one. For every i,e assume c x(i,e) ≤ (1 − c r(i,e)) y(i,e), where r(i,e) is the sum of q(j,S) over all agents j and all nonempty bundles S for which j=i or e belongs to S or both, counting each such pair once. Then half_bundle_lottery v p c holds.
-/

noncomputable section
namespace HalfTopUp
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1800000
variable {m n : ℕ}
abbrev Mat (n m : ℕ) := Fin n → Fin m → ℝ

def fee (r : Mat n m) (j : Fin n) (S : Bundle m) : ℝ :=
  ∑ i, ∑ e, if S ≠ ∅ ∧ (j = i ∨ e ∈ S) then r i e else 0

lemma fee_zero (r : Mat n m) (j) : fee r j ∅ = 0 := by simp [fee]

lemma fee_mono {r : Mat n m} (hr : ∀ i e, 0 ≤ r i e) (j) : Monotone (fee r j) := by
  intro S T h
  refine sum_le_sum fun i _ => sum_le_sum fun e _ => ?_
  by_cases a : S ≠ ∅ ∧ (j = i ∨ e ∈ S)
  · have b : T ≠ ∅ ∧ (j = i ∨ e ∈ T) :=
      ⟨(nonempty_of_ne_empty a.1 |>.mono h).ne_empty,a.2.imp id (fun he => h he)⟩
    simp [a,b]
  rw [if_neg a]
  split
  · exact hr _ _
  exact le_rfl

def clear (X : Fin n → Bundle m) (i : Fin n) (e : Fin m) :=
  X i = ∅ ∧ ∀ j, e ∉ X j

lemma refund (r : Mat n m) (hr : ∀ i e, 0 ≤ r i e) (X : Fin n → Bundle m) :
    (∑ i, ∑ e, r i e) ≤ (∑ i, ∑ e, if X i = ∅ ∧ ∀ j, e ∉ X j then r i e else 0)
      + ∑ j, fee r j (X j) := by
  let L (j i : Fin n) (e : Fin m) := if X j ≠ ∅ ∧ (j = i ∨ e ∈ X j) then r i e else 0
  have he : ∑ j, fee r j (X j) = ∑ i, ∑ e, ∑ j, L j i e := by
    unfold fee
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hn (j) (_ : j ∈ univ) : 0 ≤ L j i e := by
    unfold L
    split
    · exact hr _ _
    exact le_rfl
  split
  · exact le_add_of_nonneg_right (sum_nonneg hn)
  next h =>
    rw [zero_add]
    have hex : ∃ j, X j ≠ ∅ ∧ (j = i ∨ e ∈ X j) := by
      by_cases hi : X i = ∅
      · obtain ⟨j,hj⟩ := not_forall_not.mp (fun he => h ⟨hi,he⟩)
        exact ⟨j,ne_empty_of_mem hj,Or.inr hj⟩
      exact ⟨i,hi,Or.inl rfl⟩
    obtain ⟨j,hj⟩ := hex
    simpa [L,hj] using single_le_sum hn (mem_univ j)

lemma overlay (f : Fin n → Price m) (y : Mat n m) {W : ℝ}
    (hf : ∀ i A, 0 ≤ f i A) (hz : ∀ i, f i ∅ = 0)
    (hy : ∀ i e, 0 ≤ y i e) (hrow : ∀ i, ∑ e, y i e ≤ 1)
    (hcol : ∀ e, ∑ i, y i e ≤ 1)
    (hw : ∀ X : Fin n → Bundle m, (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∑ i, f i (X i)) ≤ W)
    (X : Fin n → Bundle m) (hx : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    (∑ i, ∑ e, y i e * f i {e}) +
      (∑ i, (f i (X i) - fee (fun j e => y j e * f j {e}) i (X i))) ≤ W := by
  classical
  let g (i : Fin n) (e : Fin m) := if clear X i e then f i {e} else 0
  obtain ⟨a,ha,hopt⟩ := round_pay g y hy hrow hcol
  let Y i := if X i = ∅ ∧ (∀ e, a i = some e → ∀ j, e ∉ X j) then bundle (a i) else X i
  have hm (i) (e) (he : e ∈ Y i) : e ∈ X i ∨ a i = some e ∧ ∀ j, e ∉ X j := by
    unfold Y at he
    split at he
    · next h =>
        have he' : a i = some e := by
          cases hh : a i <;> simp [hh,bundle] at he ⊢
          exact he.symm
        exact .inr ⟨he',h.2 _ he'⟩
    exact .inl he
  have hd (i j) (h : i ≠ j) : Disjoint (Y i) (Y j) := by
    apply disjoint_left.mpr
    intro e he he'
    rcases hm i e he with hi|⟨hi,hi'⟩ <;> rcases hm j e he' with hj|⟨hj,hj'⟩
    · exact disjoint_left.mp (hx i j h) hi hj
    · exact hj' i hi
    · exact hi' j hj
    exact h (ha i j e hi hj)
  have he (i) : f i (X i) + worth g i (a i) = f i (Y i) := by
    cases ha' : a i with
    | none => by_cases he : X i = ∅ <;> simp [Y,ha',worth,bundle,he]
    | some e =>
      by_cases he : X i = ∅ ∧ ∀ j, e ∉ X j
      · simp [Y,ha',worth,bundle,g,clear,he,hz]
      simp [Y,ha',worth,g,clear,he]
  have hb : (∑ i, f i (X i)) + score g a ≤ W := by
    unfold score
    rw [← sum_add_distrib]
    simp_rw [he]
    exact hw Y hd
  have h := refund (fun i e => y i e * f i {e})
    (fun i e => mul_nonneg (hy i e) (hf _ _)) X
  have hsum : (∑ i, ∑ e, y i e * f i {e}) ≤ revenue g y +
      ∑ i, fee (fun j e => y j e * f j {e}) i (X i) := by
    refine h.trans (add_le_add ?_ le_rfl)
    refine sum_le_sum fun i _ => sum_le_sum fun e _ => ?_
    by_cases hu : clear X i e
    · have hu' : X i = ∅ ∧ ∀ j, e ∉ X j := hu
      rw [if_pos hu',show g i e = f i {e} from if_pos hu]
    have hu' : ¬ (X i = ∅ ∧ ∀ j, e ∉ X j) := hu
    rw [if_neg hu',show g i e = 0 from if_neg hu,mul_zero]
  rw [sum_sub_distrib]
  linarith only [hsum,hopt,hb]

end HalfTopUp
end

noncomputable section
namespace HalfTopUp
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {m n : ℕ} {c : ℝ}

def risk (q : Fin n → Price m) (i : Fin n) (e : Fin m) :=
  ∑ j, ∑ S : Bundle m, if S ≠ ∅ ∧ (j = i ∨ e ∈ S) then q j S else 0

lemma total (r : Mat n m) (q : Fin n → Price m) :
    (∑ j, ∑ S, fee r j S * q j S) = ∑ i, ∑ e, risk q i e * r i e := by
  let A (j : Fin n) (S : Bundle m) (i : Fin n) (e : Fin m) :=
    (if S ≠ ∅ ∧ (j = i ∨ e ∈ S) then q j S else 0) * r i e
  have h (j S) : fee r j S * q j S = ∑ i, ∑ e, A j S i e := by
    simp only [fee,sum_mul,A,ite_mul,zero_mul]
    simp_rw [mul_comm (q j S)]
  simp_rw [h]
  have h1 (j) : (∑ S, ∑ i, ∑ e, A j S i e) = ∑ i, ∑ e, ∑ S, A j S i e := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [A,risk,sum_mul]

lemma prizes {v q : Fin n → Price m} (hl : half_bundle_lottery v q c)
    (f u : Fin n → Price m) (hf : ∀ i A, 0 ≤ f i A)
    (hu : ∀ i S A, A ⊆ S → v i S ≤ 2 * v i A → u i S ≤ f i A)
    (r : Mat n m) (hr : ∀ i e, 0 ≤ r i e) (h0 : 0 ≤ c) :
    ∃ X : Fin n → Bundle m, (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      c * (∑ i, ∑ S, (u i S - fee r i S) * q i S) ≤
        ∑ i, (f i (X i) - fee r i (X i)) := by
  classical
  obtain ⟨Ω,inst,w,B,A,hw,ha,hd,hs⟩ := hl
  let z (i : Fin n) S := max (u i S - fee r i S) 0
  let Z (i : Fin n) (S : Bundle m) (ω : Ω) :=
    if B ω i = S ∧ v i S ≤ 2 * v i (A ω i) then w ω else 0
  let take (ω : Ω) (i : Fin n) :=
    if v i (B ω i) ≤ 2 * v i (A ω i) ∧ fee r i (A ω i) ≤ f i (A ω i) then A ω i else ∅
  have sub (ω i) : take ω i ⊆ A ω i := by unfold take; split <;> simp
  have hZ (i S) : c * ((u i S - fee r i S) * q i S) ≤ ∑ ω, z i S * Z i S ω := by
    rw [← mul_sum,mul_left_comm]
    have hq : 0 ≤ q i S := by
      rw [← (hs i S).1]
      exact sum_nonneg fun ω _ => by split; exact hw.1 _; exact le_rfl
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg h0 hq)).trans
      (mul_le_mul_of_nonneg_left (hs i S).2 (le_max_right _ _))
  have hv (i ω) : (∑ S, z i S * Z i S ω) ≤
      w ω * (f i (take ω i) - fee r i (take ω i)) := by
    rw [sum_eq_single_of_mem (B ω i) (mem_univ _)]
    · have hn := mul_nonneg (hw.1 ω) (hf i ∅)
      have hg : fee r i (A ω i) ≤ fee r i (B ω i) := fee_mono hr i (ha ω i)
      by_cases h : v i (B ω i) ≤ 2 * v i (A ω i)
      · have h' := sub_le_sub (hu i _ _ (ha ω i) h) hg
        simp only [Z,z,take,h,true_and,ite_true]
        rw [mul_comm]
        split
        · next hh => exact mul_le_mul_of_nonneg_left (max_le h' (sub_nonneg.mpr hh)) (hw.1 ω)
        next hh =>
          rw [max_eq_right (h'.trans (sub_nonpos.mpr (not_le.mp hh).le)),mul_zero,fee_zero,sub_zero]
          exact hn
      simpa [Z,take,h,fee_zero] using hn
    intro S _ hne
    simp [Z,Ne.symm hne]
  have hall : c * (∑ i, ∑ S, (u i S - fee r i S) * q i S) ≤
      ∑ ω, w ω * ∑ i, (f i (take ω i) - fee r i (take ω i)) := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (sum_le_sum fun S _ => hZ i S) ?_
    rw [sum_comm]
    exact sum_le_sum fun ω _ => hv i ω
  have hΩ : (univ : Finset Ω).Nonempty := by
    by_contra h
    have h' := hw.2
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at h'
    norm_num at h'
  obtain ⟨ω,_,hm⟩ := exists_max_image univ
    (fun ω => ∑ i, (f i (take ω i) - fee r i (take ω i))) hΩ
  refine ⟨take ω,fun i j h => (hd ω i j h).mono (sub ω i) (sub ω j),hall.trans ?_⟩
  have hh := sum_le_sum (s:=univ) (fun t ht => mul_le_mul_of_nonneg_left (hm t ht) (hw.1 t))
  simpa [← sum_mul,hw.2] using hh

end HalfTopUp
end

open Finset

set_option maxHeartbeats 2400000 in
theorem half_bundle_lottery_singleton_extension
    {n m : ℕ} (v p q : Fin n → Finset (Fin m) → ℝ)
    (x y : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (_hq : ∀ i, q i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : half_bundle_lottery v q c)
    (hx : ∀ i e, 0 ≤ x i e)
    (hs : ∀ i S, S ≠ ∅ → p i S = q i S + ∑ e, if {e} = S then x i e else 0)
    (hy : ∀ i e, 0 ≤ y i e) (hrow : ∀ i, ∑ e, y i e ≤ 1)
    (hcol : ∀ e, ∑ i, y i e ≤ 1)
    (hr : ∀ i e, c * x i e ≤ (1 - c * (∑ j, ∑ S : Finset (Fin m),
      if S ≠ ∅ ∧ (j = i ∨ e ∈ S) then q j S else 0)) * y i e) :
    half_bundle_lottery v p c := by
  classical
  apply HalfMenus.access v p hv hp c hc hc'
  intro w
  let f i := HalfMenus.gain (v i) (w i)
  let u i := HalfMenus.uplift (v i) (p i) (w i)
  let r (i : Fin n) (e : Fin m) := y i e * f i {e}
  have hf (i A) : 0 ≤ f i A := HalfMenus.gain_nn (hv i) _ _
  have h0 (i) : f i ∅ = 0 := by simp [f,HalfMenus.gain]
  have hu (i S A) (h : A ⊆ S) (hh : v i S ≤ 2 * v i A) : u i S ≤ f i A := by
    have ht := HalfMenus.paid (v i) (w i) A S (by rwa [inter_eq_right.mpr h])
    unfold u HalfMenus.uplift
    split
    · exact max_le (sub_le_sub ht le_rfl) (hf _ _)
    exact hf _ _
  have hsingle (i) (e : Fin m) : u i {e} ≤ f i {e} := by
    have hn := (hv i).2 _ _ (empty_subset ({e} : Finset (Fin m)))
    apply hu _ _ _ Subset.rfl
    linarith [(hv i).1]
  have hval (i) : (∑ S, u i S * p i S) ≤
      (∑ S, u i S * q i S) + ∑ e, x i e * f i {e} := by
    have he (S) : u i S * p i S = u i S * q i S +
        ∑ e, if {e} = S then x i e * u i {e} else 0 := by
      by_cases he : S = ∅
      · subst S
        simp [u,HalfMenus.uplift_zero (hv i)]
      rw [hs i S he,mul_add,mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      by_cases h : ({e} : Finset (Fin m)) = S
      · subst S; simp [mul_comm]
      simp [h]
    simp_rw [he]
    rw [sum_add_distrib]
    apply add_le_add le_rfl
    rw [sum_comm]
    simpa using (sum_le_sum (s:=univ) fun e _ =>
      mul_le_mul_of_nonneg_left (hsingle i e) (hx i e))
  let U := univ.filter fun X : Fin n → Finset (Fin m) =>
    ∀ i j, i ≠ j → Disjoint (X i) (X j)
  have hU : U.Nonempty := ⟨fun _ => ∅,by simp [U]⟩
  obtain ⟨X,hX,hW⟩ := exists_max_image U (fun X => ∑ i, f i (X i)) hU
  have ht (i e) : 0 ≤ r i e := mul_nonneg (hy i e) (hf _ _)
  obtain ⟨A,ha,hw⟩ := HalfTopUp.prizes hl f u hf hu r ht hc
  have hcap := HalfTopUp.overlay f y hf h0 hy hrow hcol
    (fun Y hY => hW Y (mem_filter.mpr ⟨mem_univ _,hY⟩)) A ha
  have hcost : c * (∑ i, ∑ e, x i e * f i {e}) ≤
      (∑ i, ∑ e, r i e) - c * (∑ j, ∑ S, HalfTopUp.fee r j S * q j S) := by
    rw [HalfTopUp.total]
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun e _ => ?_
    have hh : c * x i e ≤ (1 - c * HalfTopUp.risk q i e) * y i e := hr i e
    simpa only [r,sub_mul,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hh (hf i {e})
  have hfull := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => hval i) hc
  rw [sum_add_distrib,mul_add] at hfull
  simp only [sub_mul,sum_sub_distrib] at hw
  change (∑ i, ∑ e, r i e) + _ ≤ _ at hcap
  rw [sum_sub_distrib] at hcap
  refine ⟨X,(mem_filter.mp hX).2,?_⟩
  change c * (∑ i, ∑ S, u i S * p i S) ≤ ∑ i, f i (X i)
  linarith only [hfull,hcost,hcap,hw]
