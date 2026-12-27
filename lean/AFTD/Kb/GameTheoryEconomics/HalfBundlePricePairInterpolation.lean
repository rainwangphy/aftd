import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBalancedPair
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException

/-!
# half_bundle_price_pair_interpolation

Topic: fair_division   Node: 9a8c7a7ccca8

Provenance: helper lemma. Helper for the two exceptional menus price estimate for OP-4146. Recovered from the earlier IN-2954 scratch proof.

Suppose the two menu loads are bounded by b and d, and K satisfies the upper rectangle inequality HalfScale.permits. For any nonnegative background fractional matching with row bound one and column bound 1/(1+t), where 0 ≤ t ≤ 1, multiply its revenue by 7/6−b−d+t l with l at most both b+d−2Kbd and 7/6−b−d. Add both expected request prices. This is at most 7W/6 when every cover offers an adequate side under monotone allocation prices vanishing at the empty set, and W caps the disjoint offers plus an avoiding matching.
-/

noncomputable section
namespace HalfScale
open Finset HalfMenus HalfReserve HalfPair
open scoped Classical
set_option maxHeartbeats 1800000
variable {m : ℕ} {p q u v : Price m} {b d E K : ℝ} {k : HalfPair.Rel m}

def permits (b d K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ x y z : ℝ, x ≤ 1 → y ≤ 1 → 0 ≤ z → x*y - x*d ≤ z → x*y - b*y ≤ z →
    x+y ≤ 7/6 + K*z

lemma unit (hb : 0 ≤ b) (hd : 0 ≤ d) (h : b ≤ 1/6 ∨ d ≤ 1/6) : permits b d 1 := by
  refine ⟨zero_le_one,?_⟩
  intro x y z hx hy _ hr hc
  have : x+y ≤ 1 + x*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  rcases h with h|h
  · linarith only [this,h,hc,mul_le_mul_of_nonneg_left hy hb]
  linarith only [this,h,hr,mul_le_mul_of_nonneg_right hx hd]

lemma thirds (hbd : b+d ≤ 2/3) : permits b d (4/3) := by
  refine ⟨by norm_num,?_⟩
  intro x y z hx hy hz hr hc
  rcases le_or_gt (x+y) 1 with h|h
  · linarith
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have h1 : (x+y-2/3)*(x*y) ≤ (x+y)*z := by
    linarith only [mul_le_mul_of_nonneg_left hr hy',mul_le_mul_of_nonneg_left hc hx',
      mul_le_mul_of_nonneg_left hbd (mul_nonneg hx' hy')]
  have h2 : x+y-1 ≤ x*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ x+y-2/3 by linarith),
    sq_nonneg (x+y-19/12)]

lemma halves (hbd : b+d ≤ 1/2) : permits b d (10/9) := by
  refine ⟨by norm_num,?_⟩
  intro x y z hx hy hz hr hc
  rcases le_or_gt (x+y) 1 with h|h
  · linarith
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have h1 : (x+y-1/2)*(x*y) ≤ (x+y)*z := by
    linarith only [mul_le_mul_of_nonneg_left hr hy',mul_le_mul_of_nonneg_left hc hx',
      mul_le_mul_of_nonneg_left hbd (mul_nonneg hx' hy')]
  have h2 : x+y-1 ≤ x*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ x+y-1/2 by linarith),
    mul_nonneg (show 0 ≤ 2-(x+y) by linarith) (show 0 ≤ 5-2*(x+y) by linarith)]

lemma rectangle (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    {k : HalfPair.Rel m} (hbd : permits b d K)
    (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b)
    (A B : Finset (Bundle m)) :
    mass p A + mass q B ≤ 7/6 + K*joint p q k A B := by
  have hm (r : Price m) (h : r ∈ Lottery ℝ (Bundle m)) (U : Finset (Bundle m)) :
      mass r U ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => h.1 i)).trans h.2.le
  apply hbd.2 _ _ _ (hm p hp A) (hm q hq B)
    (sum_nonneg fun S _ => sum_nonneg fun T _ => weight_nn hp hq k S T) _ _
  · unfold mass
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun S _ => ?_
    have hu : (∑ T ∈ B, if ¬ k S T then q T else 0) ≤ d :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun T _ _ => by split; exact hq.1 T; exact le_rfl)) (hr S)
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (hp.1 S)) _)
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun T _ => by by_cases h : k S T <;> simp [HalfPair.weight,h]
  unfold mass
  rw [sum_comm,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun T _ => ?_
  have hu : (∑ S ∈ A, if ¬ k S T then p S else 0) ≤ b :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun S _ _ => by split; exact hp.1 S; exact le_rfl)) (hc T)
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hu (hq.1 T)) _)
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_le_sum fun S _ => by by_cases h : k S T <;> simp [HalfPair.weight,h]

lemma integrate (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (u v : Price m) (hbd : permits b d K)
    (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b) (he : 0 ≤ E) :
    part p u E - part p u 0 + (part q v E - part q v 0) ≤
      7/6*E + K*(charge p q u v k E E - charge p q u v k E 0) := by
  suffices aux : ∀ (D : Finset ℝ) (l r : ℝ), l ≤ r →
      (∀ z, l < z → z < r → (∃ S, u S = z ∨ E-v S = z) → z ∈ D) →
      part p u r - part p u l + (part q v (E-l) - part q v (E-r)) ≤
        7/6*(r-l) + K*(charge p q u v k E r - charge p q u v k E l) by
    have h := aux (univ.image u ∪ univ.image fun S => E-v S) 0 E he (by
      rintro z _ _ ⟨S,he'|he'⟩
      · exact mem_union_left _ (mem_image.mpr ⟨S,mem_univ _,he'⟩)
      exact mem_union_right _ (mem_image.mpr ⟨S,mem_univ _,he'⟩))
    simpa only [sub_zero,sub_self] using h
  intro D
  refine Finset.strongInductionOn D ?_
  intro D ih l r hlr hd
  by_cases hx : ∃ z, l < z ∧ z < r ∧ ∃ S, u S = z ∨ E-v S = z
  · obtain ⟨z,h1,h2,hz⟩ := hx
    have hh := ih (D.erase z) (erase_ssubset (hd z h1 h2 hz))
    have hl' := hh l z h1.le (fun A hA hA' h =>
      mem_erase.mpr ⟨hA'.ne,hd A hA (hA'.trans h2) h⟩)
    have hr' := hh z r h2.le (fun A hA hA' h =>
      mem_erase.mpr ⟨hA.ne',hd A (h1.trans hA) hA' h⟩)
    linarith only [hl',hr']
  have hp' := part_le hp hlr (u:=u) (fun S hS => le_of_not_gt fun hS' =>
    hx ⟨u S,hS,hS',S,Or.inl rfl⟩)
  have hq' := part_le hq (show E-r ≤ E-l by linarith) (u:=v) (fun T hT => le_of_not_gt fun hT' =>
    hx ⟨E-v T,by linarith,by linarith,T,Or.inr rfl⟩)
  have ht := rectangle hp hq hbd hr hc (upper u r) (upper v (E-l))
  linarith only [hp',hq',mul_le_mul_of_nonneg_left (charge_le (k:=k) (u:=u) (v:=v) (E:=E) hp hq hlr) hbd.1,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hlr)]

lemma product (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hbd : permits b d K) (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b) (he : 0 ≤ E)
    (hu : ∀ S, u S ≤ E) (hv : ∀ T, v T ≤ E) (cost : Bundle m → Bundle m → ℝ)
    (hn : ∀ S T, 0 ≤ cost S T) (h : ∀ S T, k S T → u S + v T ≤ E + cost S T) :
    (∑ S, u S * p S) + (∑ T, v T * q T) ≤
      7/6*E + K*(∑ S, ∑ T, cost S T * (p S * q T)) := by
  have hp0 : part p u 0 ≤ 0 := sum_nonpos fun S _ =>
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hp.1 S)
  have hq0 : part q v 0 ≤ 0 := sum_nonpos fun T _ =>
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hq.1 T)
  have hc0 : 0 ≤ charge p q u v k E 0 := sum_nonneg fun S _ => sum_nonneg fun T _ =>
    mul_nonneg (le_max_left _ _) (weight_nn hp hq k S T)
  have hb : charge p q u v k E E ≤ ∑ S, ∑ T, cost S T * (p S * q T) := by
    refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
    unfold HalfPair.weight
    split
    · rename_i hk
      rw [min_eq_left (hu S)]
      exact mul_le_mul_of_nonneg_right (max_le (hn S T) (by linarith only [h S T hk]))
        (mul_nonneg (hp.1 S) (hq.1 T))
    rw [mul_zero]
    exact mul_nonneg (hn S T) (mul_nonneg (hp.1 S) (hq.1 T))
  have hh := integrate hp hq u v hbd hr hc he
  have hpE : part p u E = ∑ S, u S * p S := sum_congr rfl fun S _ => by rw [min_eq_left (hu S)]
  have hqE : part q v E = ∑ S, v S * q S := sum_congr rfl fun S _ => by rw [min_eq_left (hv S)]
  linarith only [hp0,hq0,mul_le_mul_of_nonneg_left hc0 hbd.1,mul_le_mul_of_nonneg_left hb hbd.1,hh,hpE,hqE]


variable {I : Type} [Fintype I] {g h : Price m}
variable {f : I → Fin m → ℝ} {a c : I → Option (Fin m)} {W : ℝ}

lemma priced (hf : ∀ i e, 0 ≤ f i e)
    (ha : valid a) (hc : valid c) (hap : apart a c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : permits b d K)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ S, under h (v S) S)
    (hw : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + g A + h B ≤ W) :
    (7/6 - (b+d)) * (∑ i, price f a c i) + (b+d - K*(2*b*d)) * (∑ i, low f a c i)
      + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6*W := by
  let M := ∑ i, price f a c i
  have hw' : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + h A + g B ≤ W := by
    intro t A B hd hv ho
    rw [union_comm] at ho
    linarith only [hw t B A hd.symm hv ho]
  have h0 : 0 ≤ W-M := by
    obtain ⟨X,hX⟩ := split_exists ha hc hap
    have h1 := joint_bound hf ha hc hap hw hX ∅ ∅
    simpa [fee,bill,tag,blocked,HalfPair.cost,cross,hg0,hh0,M] using h1
  have hc' (T) : (∑ S, if ¬ fit a c g h u v S T then p S else 0) ≤ b := by
    have he (S) : fit a c g h u v S T ↔ fit a c h g v u T S := ⟨fit_flip,fit_flip⟩
    simp_rw [he]
    exact bad_bound ha hc hap ht hs hg hp hb hp' T
  have h1 := product hp hq hbd (bad_bound ha hc hap hs ht hh hq hd hq') hc' h0
    (u:=fun S => u S - fee f a c S) (v:=fun T => v T - fee f a c T)
    (cap_alone hf ha hc hap hw hh0 hs) (cap_alone hf ha hc hap hw' hg0 ht)
    (HalfPair.cost f a c) (cost_nn hf a c) (by
      rintro S T ⟨X,hX,hS,hT⟩
      unfold M
      linarith only [joint_bound hf ha hc hap hw hX S T,hS,hT])
  simp only [sub_mul,sum_sub_distrib] at h1
  have h4 := cost_bound hf a c hp hq hb hd hp' hq'
  have h5 := fee_bound f a c hp hb hp'
  have h6 := fee_bound f a c hq hd hq'
  unfold M at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h4 hbd.1,h5,h6]

lemma weighted (f x : I → Fin m → ℝ) {t w l : ℝ}
    (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, (1+t)*(∑ i, x i e) ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hw : l ≤ w) :
    ∃ a c, valid a ∧ valid c ∧ apart a c ∧
      (w+t*l) * revenue f x ≤ w * (∑ i, price f a c i) + l * (∑ i, low f a c i) := by
  let y : Bool × I → Fin m → ℝ := fun k e => if k.1 then x k.2 e else t*x k.2 e
  let F : Bool × I → Fin m → ℝ := fun k e => if k.1 then w*f k.2 e else l*f k.2 e
  have hy (k : Bool × I) (e : Fin m) : 0 ≤ y k e := by
    unfold y
    split
    · exact hx _ _
    exact mul_nonneg ht (hx _ _)
  have hr' (k : Bool × I) : ∑ e, y k e ≤ 1 := by
    rcases k with ⟨_|_,i⟩
    · simpa [y,← mul_sum] using (mul_le_mul_of_nonneg_left (hr i) ht).trans (show t * 1 ≤ 1 by simpa using ht1)
    simpa [y] using hr i
  have hc' (e : Fin m) : ∑ k, y k e ≤ 1 := by
    simpa [Fintype.sum_prod_type,Fintype.sum_bool,y,← mul_sum,add_mul] using hc e
  obtain ⟨a,ha,h⟩ := round_pay F y hy hr' hc'
  refine ⟨fun i => a (true,i),fun i => a (false,i),?_,?_,?_,?_⟩
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact Bool.noConfusion (Prod.mk.inj (ha _ _ e hi hj)).1
  have he : revenue F y = (w+t*l) * revenue f x := by
    unfold revenue
    rw [Fintype.sum_prod_type,Fintype.sum_bool,add_mul w (t*l)]
    simp only [mul_sum]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun i _ => ?_
      refine sum_congr rfl fun e _ => ?_
      change x i e * (w * f i e) = _
      ring
    · refine sum_congr rfl fun i _ => ?_
      refine sum_congr rfl fun e _ => ?_
      change (t * x i e) * (l * f i e) = _
      ring
  rw [← he]
  apply h.trans
  simp only [score,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw1 (o : Option (Fin m)) : worth F (true,i) o = w * worth f i o := by
    cases o <;> simp [worth,F]
  have hw2 (o : Option (Fin m)) : worth F (false,i) o = l * worth f i o := by
    cases o <;> simp [worth,F]
  rw [hw1,hw2]
  unfold HalfPair.price low
  rcases le_total (worth f i (a (true,i))) (worth f i (a (false,i))) with ht'|ht'
  · rw [max_eq_right ht',min_eq_left ht']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht')]
  rw [max_eq_left ht',min_eq_right ht']

end HalfScale
end
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1800000

theorem half_bundle_price_pair_interpolation
    {I : Type} [Fintype I] {m : ℕ}
    (b d W t l K : ℝ) (f x : I → Fin m → ℝ) (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : HalfScale.permits b d K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : l ≤ b+d - K*(2*b*d)) (hw' : l ≤ 7/6 - (b+d))
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1)
    (hc : ∀ e, (1+t)*(∑ i, x i e) ≤ 1)
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    (7/6 - (b+d) + t*l)*revenue f x + (∑ S, u S * p S) + (∑ S, v S * q S) ≤ 7/6*W := by
  obtain ⟨a,c,ha,hc',hap,he⟩ := HalfScale.weighted f x hx hr hc ht0 ht1 hw'
  have h := HalfScale.priced hf ha hc' hap hb hd hbd hp hq hp' hq' hg hh hg0 hh0
    (u:=u) (v:=v) hs ht hw
  have h0 : 0 ≤ ∑ i, HalfPair.low f a c i := sum_nonneg fun i _ => HalfPair.low_nn hf _ _ i
  linarith only [h,he,mul_le_mul_of_nonneg_right hl h0]
