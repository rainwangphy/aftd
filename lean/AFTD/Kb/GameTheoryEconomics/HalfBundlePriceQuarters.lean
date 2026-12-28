import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceQuarterPairRounding
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMiddle
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceThirds
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTreeReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneBound
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneAverage
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSplitCertificate
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLeafIntegral

/-!
# half_bundle_price_quarters

Topic: fair_division   Node: 345826ec16bd

Provenance: helper lemma. OP-4146. Uses the six-way forest rounding with the balanced split and matching reserve methods of half_bundle_price_laminar_reserve and half_bundle_price_track_reserve.

Consider two bundle lotteries with positive per-item upper bounds b,d summing to at most one third, request bids and grant prices satisfying the two-cover property, and grant prices zero at the empty set. Let W bound every pair of disjoint grant prices plus the revenue of any partial matching avoiding the grants. For any nonnegative rectangular assignment matrix with row sums at most one, column sums at most three quarters and nonnegative edge prices, the sum of its revenue times 7/6−(b+d)/2 and both expected request bids is at most 7W/6.
-/

section
open Finset HalfMenus
open HalfZone (hits both fee)

namespace HalfSix
variable {m : ℕ}

def quota (Z S T : Bundle m) :=
  min (hits Z S + hits Z T - both Z S T)
    (min ((hits Z S + 1)/2 + hits Z T) (hits Z S + (hits Z T - both Z S T + 1)/2))

def extra (Z S T : Bundle m) := quota Z S T - 1 - fee (hits Z S) - fee (hits Z T)

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def tilt (n : ℕ) := if n = 3 then 0 else if n = 5 then 1 else 5
def spare (n k : ℕ) := (n-1)*k - 2*n*fee k
def gain (k l j : ℕ) :=
  min (k+l-j) (min ((k+1)/2 + l) (k+(l-j+1)/2)) - 1 - fee k - fee l
def upper (n k l j : ℕ) := 5*n*n*(gain k l j + gain l k j) + 2*tilt n*n*n*j
def lower (n k l : ℕ) := 2*tilt n*n*k*l
def gap (n k l j : ℕ) :=
  upper n k l j - (lower n k l + 15*(spare n k*l + spare n l*k))

lemma finite_check {n k l j : ℕ} (hn : 2 ≤ n) (hu : n ≤ 6) (hk : k ≤ n) (hl : l ≤ n)
    (hj : j ≤ min k l) (hs : k+l ≤ n+j) :
    gap n k l j ^ 2 ≤ 900*(spare n k*l)*(spare n l*k) := by
  have hall : ∀ a b c d : Fin 7, 2 ≤ a.val → b.val ≤ a.val → c.val ≤ a.val →
      d.val ≤ min b.val c.val → b.val+c.val ≤ a.val+d.val →
      gap a.val b.val c.val d.val ^ 2 ≤ 900*(spare a.val b.val*c.val)*(spare a.val c.val*b.val) := by
    decide +kernel
  exact hall ⟨n,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨j,by omega⟩ hn hk hl hj hs

lemma affine {n k : ℕ} (hn : 2 ≤ n) (hu : n ≤ 6) (hk : k ≤ n) :
    (spare n k:ℝ) = ((n:ℝ)-1)*k-2*n*fee k := by
  have h : 2*n*fee k ≤ (n-1)*k := by
    have aux : ∀ a b : Fin 7, 2 ≤ a.val → b.val ≤ a.val → 2*a.val*fee b.val ≤ (a.val-1)*b.val :=
      by decide +kernel
    exact aux ⟨n,by omega⟩ ⟨k,by omega⟩ hn hk
  simp only [spare,Nat.cast_sub h,Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_one,Nat.cast_ofNat]

lemma quadratic {U V P Q b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : U ≤ V + 15*(P+Q) ∨ (U-V-15*(P+Q))^2 ≤ 900*P*Q) :
    (U-V)*b*d ≤ 5*(P*b + Q*d) := by
  have h1 : (U-V-15*(P+Q))*b*d ≤ 15*P*b^2 + 15*Q*d^2 := by
    rcases h with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [h] : U-V-15*(P+Q) ≤ 0) hb.le) hd.le).trans (by positivity)
    rcases hp.eq_or_lt with he|he
    · rw [← he] at h ⊢
      have h' : U-V-15*(0+Q) = 0 := by nlinarith only [h,sq_nonneg (U-V-15*(0+Q))]
      rw [h']
      simp only [zero_mul,mul_zero,zero_add]
      positivity
    apply le_of_mul_le_mul_left _ (show 0 < 60 * P by positivity)
    linarith only [sq_nonneg (30*P*b-(U-V-15*(P+Q))*d),
      mul_le_mul_of_nonneg_right h (sq_nonneg d)]
  linarith only [h1,mul_le_mul_of_nonneg_left hbd (show 0 ≤ P*b+Q*d by positivity)]

lemma cost_bound {n k l j : ℕ} (hn : 2 ≤ n) (hu : n ≤ 6) (hk : k ≤ n) (hl : l ≤ n)
    (hj : j ≤ min k l) (hs : k+l ≤ n+j)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3) :
    ((upper n k l j:ℝ) - lower n k l)*b*d ≤
      5*(spare n k*l*b + (spare n l:ℝ)*k*d) := by
  apply quadratic hb hd hbd (by positivity) (by positivity)
  by_cases h : upper n k l j ≤ lower n k l + 15*(spare n k*l+spare n l*k)
  · left; exact_mod_cast h
  right
  have hh := finite_check hn hu hk hl hj hs
  have h' : (gap n k l j:ℝ)^2 ≤ 900*((spare n k:ℝ)*l)*(spare n l*k) := by exact_mod_cast hh
  simp only [gap,Nat.cast_sub (le_of_not_ge h),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h'
  rw [sub_sub] 
  exact h'

open HalfZone (flag flag_sum)
noncomputable section

def freq (p : Price m) (e : Fin m) : ℝ := ∑ S, flag S e * p S
def marg (Z : Bundle m) (p : Price m) : ℝ := ∑ S, (hits Z S:ℝ)*p S
def defect (Z : Bundle m) (p : Price m) : ℝ := ∑ S, (spare Z.card (hits Z S):ℝ)*p S
def shared (Z : Bundle m) (p q : Price m) : ℝ :=
  ∑ S, ∑ T, (both Z S T:ℝ)*(p S*q T)
def mixed (Z : Bundle m) (p q : Price m) : ℝ :=
  ∑ S, ∑ T, (((extra Z S T:ℝ) + extra Z T S)/2)*(p S*q T)

lemma msum (Z : Bundle m) (p : Price m) : ∑ e ∈ Z, freq p e = marg Z p := by
  unfold freq marg hits
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [← sum_mul,flag_sum]

lemma shared_sum (Z : Bundle m) (p q : Price m) :
    ∑ e ∈ Z, freq p e * freq q e = shared Z p q := by
  have diag (S T : Bundle m) : (∑ e ∈ Z, flag S e * flag T e) = (both Z S T:ℝ) := by
    have h (e : Fin m) : flag S e * flag T e = if e ∈ S then flag T e else 0 := by
      by_cases he : e ∈ S <;> simp [flag,he]
    simp_rw [h]
    rw [← sum_filter,filter_mem_eq_inter,inter_comm Z S,flag_sum,inter_comm T (S ∩ Z)]
    rfl
  unfold freq shared
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← diag,sum_mul]
  exact sum_congr rfl fun e _ => by ring

lemma capacity {p : Price m} {b : ℝ} (hp : p ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (Z : Bundle m) :
    (∀ e, freq p e ≤ b) ∧ 0 ≤ marg Z p ∧ marg Z p ≤ (Z.card:ℝ)*b ∧ 0 ≤ defect Z p := by
  have h (e : Fin m) : freq p e ≤ b := by
    unfold freq
    simpa [flag,ite_mul] using hp' e
  refine ⟨h,sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp.1 S),?_,
    sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp.1 S)⟩
  rw [← msum]
  simpa using sum_le_sum (s:=Z) (fun e _ => h e)

lemma cost_sum (Z : Bundle m) {b d : ℝ} {p q : Price m}
    (hn : 2 ≤ Z.card) (hu : Z.card ≤ 6) (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m)) :
    (Z.card:ℝ)*(10*Z.card*mixed Z p q +
      2*tilt Z.card*(Z.card*shared Z p q - marg Z p*marg Z q))*b*d ≤
      5*(defect Z p*marg Z q*b + defect Z q*marg Z p*d) := by
  have h (S T : Bundle m) :
      ((Z.card:ℝ)*(10*Z.card*(((extra Z S T:ℝ)+extra Z T S)/2)*(p S*q T) +
        2*tilt Z.card*(Z.card*(both Z S T:ℝ)*(p S*q T) -
        (hits Z S:ℝ)*p S*((hits Z T:ℝ)*q T))))*b*d ≤
      5*((spare Z.card (hits Z S):ℝ)*p S*((hits Z T:ℝ)*q T)*b +
        (hits Z S:ℝ)*p S*((spare Z.card (hits Z T):ℝ)*q T)*d) := by
    have hs := cost_bound hn hu (show (S ∩ Z).card ≤ Z.card from card_le_card inter_subset_right) 
      (show (T ∩ Z).card ≤ Z.card from card_le_card inter_subset_right) (HalfZone.card_inter_le_min Z S T)
      (HalfZone.card_add_le Z S T) hb hd hbd
    have he : both Z T S = both Z S T := by
      unfold both
      congr 1
      ext e
      simp only [mem_inter]
      tauto
    change ((upper Z.card (hits Z S) (hits Z T) (both Z S T):ℝ) -
      lower Z.card (hits Z S) (hits Z T))*b*d ≤ _ at hs
    simp only [upper,lower,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs
    unfold extra quota
    rw [he]
    unfold gain at hs
    unfold hits at hs ⊢
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (hp.1 S) (hq.1 T))]
  have hs := sum_le_sum (s:=univ) fun S _ => sum_le_sum (s:=univ) fun T _ => h S T
  rw [mul_comm (defect Z q) (marg Z p)]
  unfold defect mixed shared marg
  have expand (f g : Bundle m → ℝ) : (∑ i, f i)*(∑ j, g j) = ∑ i, ∑ j, f i*g j := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [expand,expand,expand]
  simp only [mul_sum,sum_mul,mul_assoc,mul_add,mul_sub,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib] at hs ⊢
  exact hs

lemma budget {N K L J T D E F b d : ℝ} (hn : 2 ≤ N) (hb : 0 < b) (hd : 0 < d)
    (hbd : b+d ≤ 1/3) (ht : 0 ≤ T) (ht' : T ≤ 5)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hk' : K ≤ N*b) (hl' : L ≤ N*d)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : N*(10*N*F+2*T*(N*J-K*L))*b*d ≤ 5*(D*L*b+E*K*d))
    (hj : 0 ≤ N*b*d-b*L-d*K+J) :
    2*N*F ≤ D+E+(N-1)*(N*b-K+ (N*d-L)) := by
  have hn' : 0 < N := by linarith
  have hf : 10*N*F+2*T*(N*J-K*L) ≤ 5*(D+E) := by
    apply le_of_mul_le_mul_left _ (show 0 < N*b*d by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hl' (show 0 ≤ D*b by positivity),
      mul_le_mul_of_nonneg_left hk' (show 0 ≤ E*d by positivity)]
  have hc : 2*T*(K*L-N*J) ≤ 5*(N-1)*(N*b-K+ (N*d-L)) := by
    have x := sub_nonneg.mpr hk'
    have y := sub_nonneg.mpr hl'
    have hs : N*b-K + (N*d-L) ≤ 2*(N-1) := by
      linarith only [hn,hk,hl,mul_le_mul_of_nonneg_left hbd hn'.le]
    linarith only [mul_nonneg (mul_nonneg ht hn'.le) hj,
      mul_le_mul_of_nonneg_right ht' (mul_nonneg x y),
      sq_nonneg ((N*b-K)-(N*d-L)),mul_le_mul_of_nonneg_right hs (add_nonneg x y)]
  linarith only [hf,hc]

lemma fee_eq (Z : Bundle m) (hn : 2 ≤ Z.card) (hu : Z.card ≤ 6) (p : Price m) :
    defect Z p = ((Z.card:ℝ)-1) * marg Z p -
      2*Z.card*(∑ S, (fee (hits Z S):ℝ)*p S) := by
  unfold defect marg
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [affine hn hu (show hits Z S ≤ Z.card from card_le_card inter_subset_right)]
  ring

end
end HalfSix
open HalfSix
set_option maxHeartbeats 2600000 in
theorem half_bundle_price_six_zone
    {m : ℕ} (Z : Bundle m) (b d : ℝ) (p q : Price m)
    (hn : 2 ≤ Z.card) (hu : Z.card ≤ 6) (hb : 0 < b) (hd : 0 < d)
    (hbd : b + d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, (fee (hits Z S):ℝ) * p S) + (∑ T, (fee (hits Z T):ℝ) * q T) +
      (∑ S, ∑ T, (((HalfSix.extra Z S T:ℝ) + HalfSix.extra Z T S)/2) * (p S * q T)) ≤
      ((Z.card:ℝ)-1)*((b+d)/2) := by
  obtain ⟨h1,h2,h3,h4⟩ := capacity hp hp' Z
  obtain ⟨g1,g2,g3,g4⟩ := capacity hq hq' Z
  have hj : 0 ≤ (Z.card:ℝ)*b*d-b*marg Z q-d*marg Z p+shared Z p q := by
    have h := sum_nonneg (s:=Z) fun e _ =>
      mul_nonneg (sub_nonneg.mpr (h1 e)) (sub_nonneg.mpr (g1 e))
    simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,
      nsmul_eq_mul,← mul_sum,← sum_mul,msum,shared_sum] at h
    linarith only [h]
  have ht : (tilt Z.card:ℝ) ≤ 5 := by
    unfold tilt
    split_ifs <;> norm_num
  have hh := budget (by exact_mod_cast hn : (2:ℝ) ≤ Z.card) hb hd hbd (Nat.cast_nonneg _) ht
    h2 g2 h3 g3 h4 g4 (cost_sum Z hn hu hb hd hbd hp hq) hj
  rw [fee_eq Z hn hu p,fee_eq Z hn hu q] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Z.card by exact_mod_cast (by omega : 0 < Z.card))
  unfold mixed at hh
  linarith only [hh]
end
section
open scoped Classical
open Finset HalfMenus HalfTrace
open HalfZone (hits both fee)

namespace HalfSix
noncomputable section
set_option maxHeartbeats 1600000

variable {m : ℕ} {F : Finset (Bundle m)} {S T X Y Z : Bundle m}
variable {c g h : Price m} {w : Fin m → ℝ}

-- Only the part of the second grant outside S has to be balanced.
lemma cap_union (hs : X ⊆ S) (ht : Y ⊆ T)
    (hx : hits Z X ≤ (hits Z S + 1)/2)
    (hy : hits Z (Y \ S) ≤ (hits Z (T \ S) + 1)/2) :
    hits Z (X ∪ Y) - 1 ≤ fee (hits Z S) + fee (hits Z T) + HalfSix.extra Z S T := by
  have dist (A B : Bundle m) : (A ∪ B) ∩ Z = (A ∩ Z) ∪ (B ∩ Z) := by
    ext e
    simp only [mem_union,mem_inter]
    tauto
  have subadd (A B : Bundle m) : hits Z (A ∪ B) ≤ hits Z A + hits Z B := by
    unfold hits
    rw [dist]
    exact card_union_le _ _
  have hc : hits Z (S ∪ T) + both Z S T = hits Z S + hits Z T := by
    have i : (S ∩ Z) ∩ (T ∩ Z) = (S ∩ Z) ∩ T := by
      ext e
      simp only [mem_inter]
      tauto
    unfold hits both
    rw [dist, ← i, card_union_add_card_inter]
  have diff : hits Z (T \ S) + both Z S T = hits Z T := by
    have sub : (S ∩ Z) ∩ T ⊆ T ∩ Z :=
      subset_inter inter_subset_right (inter_subset_left.trans inter_subset_right)
    have eq : (T ∩ Z) \ ((S ∩ Z) ∩ T) = (T \ S) ∩ Z := by
      ext e
      simp only [mem_sdiff,mem_inter]
      tauto
    unfold hits both
    rw [← eq, card_sdiff_add_card_eq_card sub]
  have hj : hits Z (X ∪ Y) ≤ hits Z (S ∪ T) :=
    card_le_card (inter_subset_inter (union_subset_union hs ht) (Subset.refl _))
  have hm : hits Z Y ≤ hits Z T :=
    card_le_card (inter_subset_inter ht (Subset.refl _))
  have sub : X ∪ Y ⊆ S ∪ (Y \ S) := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (hs he)
    by_cases h : e ∈ S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  have hs' : hits Z (X ∪ Y) ≤ hits Z (S ∪ (Y \ S)) :=
    card_le_card (inter_subset_inter sub (Subset.refl _))
  have hxy := subadd X Y
  have hout := subadd S (Y \ S)
  have hq : hits Z (X ∪ Y) ≤ HalfSix.quota Z S T := by
    unfold HalfSix.quota
    exact le_min (by omega) (le_min (by omega) (by omega))
  unfold HalfSix.extra
  omega

def directed (F : Finset (Bundle m)) (c : Price m) (S T : Bundle m) :=
  ∑ Z ∈ F, c Z * HalfSix.extra Z S T

lemma directed_loss (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hs : X ⊆ S) (ht : Y ⊆ T) (hd : Disjoint X Y)
    (hh : ∀ Z ∈ F, hits Z (X ∪ Y) - 1 ≤
      fee (hits Z S) + fee (hits Z T) + HalfSix.extra Z S T) :
    loss F c w (X ∪ Y) ≤ debit F c w S + debit F c w T + directed F c S T := by
  have h0 := sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hw e)
  have h1 := sum_le_sum_of_subset_of_nonneg ht (fun e _ _ => hw e)
  have h2 := sum_le_sum (s:=F) fun Z hZ => mul_le_mul_of_nonneg_left
    (show ((hits Z (X ∪ Y) - 1 : ℕ):ℝ) ≤
      ((fee (hits Z S) + fee (hits Z T) + HalfSix.extra Z S T : ℕ):ℝ)
      from Nat.cast_le.mpr (hh Z hZ)) (hc Z hZ)
  simp only [Nat.cast_add,mul_add,sum_add_distrib] at h2
  unfold loss debit directed
  rw [sum_union hd]
  linarith only [h0,h1,h2]

lemma directed_forms (F : Finset (Bundle m)) (hl : lam F)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e) {E : ℝ}
    (he : ∀ A B, Disjoint A B → g A + h B ≤ E + loss F c w (A ∪ B)) :
    bound g h (debit F c w) (debit F c w) (directed F c) E := by
  intro S
  obtain ⟨C,hc',hne,hcl,hp⟩ := lam_path F hl S
  refine ⟨C,hne,hcl,hp,?_⟩
  intro T X D hs ht
  obtain ⟨_,hbal,⟨V,hV⟩,_,_⟩ := lam_path F hl (T \ S)
  have hv := hbal V hV
  let Y := V ∪ ((T ∩ S) \ X)
  let Y' := ((T \ S) \ V) ∪ (T ∩ X)
  have subY : Y ⊆ T := union_subset (hv.1.trans sdiff_subset)
    (sdiff_subset.trans inter_subset_left)
  have subY' : Y' ⊆ T := union_subset (sdiff_subset.trans sdiff_subset) inter_subset_left
  have cov : T ⊆ Y ∪ Y' := by
    intro e he
    simp only [Y,Y',mem_union,mem_sdiff,mem_inter]
    tauto
  have hXs := (hc' X hs.1).1
  have d1 : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro e hx hy
    rcases mem_union.mp hy with he | he
    · exact (mem_sdiff.mp (hv.1 he)).2 (hXs hx)
    · exact (mem_sdiff.mp he).2 hx
  have d2 : Disjoint (S \ D) Y' := by
    refine disjoint_left.mpr ?_
    intro e hx hy
    rcases mem_union.mp hy with he | he
    · exact (mem_sdiff.mp (mem_sdiff.mp he).1).2 (mem_sdiff.mp hx).1
    · exact disjoint_left.mp ht (mem_inter.mp he).1 (mem_inter.mpr ⟨(mem_inter.mp he).2,hx⟩)
  have outY : Y \ S ⊆ V := by
    intro e he
    simp only [Y,mem_union,mem_sdiff,mem_inter] at he
    tauto
  have outY' : Y' \ S ⊆ (T \ S) \ V := by
    intro e he
    obtain ⟨hy,hn⟩ := mem_sdiff.mp he
    exact (mem_union.mp hy).resolve_right (fun h => hn (hXs (mem_inter.mp h).2))
  have pay (A B R : Bundle m) (ha : C A) (hb : B ⊆ T) (hd : Disjoint A B)
      (sub : B \ S ⊆ R) (hr : ∀ Z ∈ F, hits Z R ≤ (hits Z (T \ S) + 1)/2) :
      g A + h B ≤ E + debit F c w S + debit F c w T + directed F c S T := by
    have haa := hc' A ha
    have hi := directed_loss hc hw haa.1 hb hd fun Z hZ =>
      cap_union haa.1 hb (haa.2 Z hZ).1
        (le_trans (card_le_card (inter_subset_inter sub (Subset.refl Z))) (hr Z hZ))
    linarith only [he A B hd,hi]
  exact ⟨Y,Y',subY,subY',cov,d1,d2,
    pay X Y V hs.1 subY d1 outY (fun Z hZ => (hv.2 Z hZ).1),
    pay (S \ D) Y' _ (hcl D hs.2.1) subY' d2 outY' (fun Z hZ => (hv.2 Z hZ).2)⟩

-- The bad event for this order of the two menus costs at most d times E.
lemma one_order {p q u v a : Price m} {L : Bundle m → Bundle m → ℝ} {d E : ℝ}
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hd : 0 ≤ d) (he : 0 ≤ E) (hq' : ∀ e, (∑ T, if e ∈ T then q T else 0) ≤ d)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hu : ∀ S, u S - a S ≤ E) (hv : ∀ T, v T - a T ≤ E)
    (hl : ∀ S T, 0 ≤ L S T) (hf : bound g h a a L E) :
    (∑ S, u S*p S) + (∑ T, v T*q T) ≤ E + E*d +
      (∑ S, a S*p S) + (∑ T, a T*q T) + (∑ S, ∑ T, L S T * (p S * q T)) := by
  have row (S) : u S - a S + (∑ T, (v T - a T)*q T) ≤
      E + (∑ T, L S T*q T) + E*d := by
    have point (T) : (u S - a S + (v T - a T))*q T ≤
        E*q T + L S T*q T +
          E*(if ¬ (u S - a S + (v T - a T) ≤ E + L S T) then q T else 0) := by
      by_cases good : u S - a S + (v T - a T) ≤ E + L S T
      · rw [if_neg (not_not.mpr good),mul_zero,add_zero,← add_mul]
        exact mul_le_mul_of_nonneg_right good (hq.1 T)
      · rw [if_pos good,← add_mul,← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hu S,hv T,hl S T]) (hq.1 T)
    have inner := sum_le_sum (s:=univ) fun T _ => point T
    simp only [add_mul,sum_add_distrib,← mul_sum,hq.2,mul_one] at inner
    exact inner.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (HalfTrace.bad hs ht hq hd hq' hf S) he))
  have rearrange (S) : (∑ T, L S T*q T) * p S = ∑ T, L S T * (p S*q T) := by
    rw [sum_mul]
    exact sum_congr rfl fun T _ => by ring
  have total := sum_le_sum (s:=univ) fun S _ => mul_le_mul_of_nonneg_right (row S) (hp.1 S)
  simp only [add_mul,sum_add_distrib,← mul_sum,hp.2,mul_one,rearrange] at total
  simp only [sub_mul,sum_sub_distrib] at total
  linarith only [total]

lemma average_cost (F : Finset (Bundle m)) {b d : ℝ} {p q : Price m}
    (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 6)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, debit F c w S * p S) + (∑ T, debit F c w T * q T) +
      (∑ S, ∑ T, ((directed F c S T + directed F c T S)/2) * (p S * q T)) ≤
      (b+d)*(∑ e, w e) + ∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)*((b+d)/2)) := by
  have h (Z) (hz' : Z ∈ F) := mul_le_mul_of_nonneg_left
    (half_bundle_price_six_zone Z b d p q (hz Z hz').1 (hz Z hz').2 hb hd hbd hp hq hp' hq')
    (hc Z hz')
  have z := sum_le_sum h
  have single (p : Price m) :
      (∑ S, debit F c w S * p S) = (∑ S, (∑ e ∈ S, w e)*p S) +
        ∑ Z ∈ F, c Z * ∑ S, (fee (hits Z S):ℝ)*p S := by
    simp only [debit,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
    congr 1
    rw [sum_comm]
  have mid (S T) : (directed F c S T + directed F c T S)/2 =
      ∑ Z ∈ F, c Z * (((HalfSix.extra Z S T:ℝ) + HalfSix.extra Z T S)/2) := by
    unfold directed
    rw [← sum_add_distrib,Finset.sum_div]
    exact sum_congr rfl fun Z _ => by ring
  have joint : (∑ S, ∑ T, ((directed F c S T + directed F c T S)/2) * (p S * q T)) =
      ∑ Z ∈ F, c Z * (∑ S, ∑ T, (((HalfSix.extra Z S T:ℝ) + HalfSix.extra Z T S)/2) *
        (p S * q T)) := by
    simp only [mid,sum_mul,mul_sum,mul_assoc]
    conv_lhs =>
      arg 2; ext S; rw [sum_comm]
    rw [sum_comm]
  rw [single,single,joint]
  simp only [mul_add,sum_add_distrib] at z
  linarith only [z,item_avg hw hp',item_avg hw hq']

lemma average_eq (L : Bundle m → Bundle m → ℝ) (p q : Price m) :
    (∑ S, ∑ T, ((L S T + L T S)/2) * (p S * q T)) =
    ((∑ S, ∑ T, L S T * (p S * q T)) + (∑ T, ∑ S, L T S * (q T * p S)))/2 := by
  have point (S T) : ((L S T + L T S)/2) * (p S * q T) =
      (L S T * (p S * q T) + L T S * (q T * p S))/2 := by ring
  simp only [point,← Finset.sum_div,sum_add_distrib]
  rw [sum_comm (f := fun S T => L T S * (q T * p S))]

end
end HalfSix

set_option maxHeartbeats 2000000 in
theorem half_bundle_price_six_reserve
    {m : ℕ} (b d M W X : ℝ) (p q g h u v : Price m)
    (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hl : lam F) (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 6)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hx : X + (b+d)*(∑ e, w e) + (∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)*((b+d)/2))) ≤ 7/6 * M)
    (hprice : ∀ A B, Disjoint A B → M - loss F c w (A ∪ B) + g A + h B ≤ W) :
    6/7 * (X + (∑ S, u S * p S) + (∑ T, v T * q T)) ≤ W := by
  have hem : loss F c w ∅ = 0 := by simp [loss,hits]
  have he : 0 ≤ W - M := by
    have h := hprice ∅ ∅ (by simp)
    rw [empty_union,hem,hg0,hh0] at h
    linarith only [h]
  have h0 : debit F c w ∅ = 0 := by simp [debit,hits,fee]
  have hn (S T) : 0 ≤ HalfSix.directed F c S T :=
    sum_nonneg fun Z hZ => mul_nonneg (hc Z hZ) (Nat.cast_nonneg _)
  have h1 (S) : HalfSix.directed F c S ∅ = 0 := by
    refine sum_eq_zero fun Z _ => ?_
    have h : HalfSix.extra Z S ∅ = 0 := by
      have z : hits Z ∅ = 0 := by simp [hits]
      unfold HalfSix.extra HalfSix.quota fee
      rw [z]
      omega
    rw [h,Nat.cast_zero,mul_zero]
  have hf := HalfSix.directed_forms F hl hc hw (g:=g) (h:=h) (E:=W-M)
    (fun A B h => by linarith only [hprice A B h])
  have hr := HalfSix.directed_forms F hl hc hw (g:=h) (h:=g) (E:=W-M) (by
    intro A B h
    rw [union_comm]
    linarith only [hprice B A h.symm])
  have hu := HalfTrace.alone hs hh0 h0 h1 hf
  have hv := HalfTrace.alone ht hg0 h0 h1 hr
  have fwd := HalfSix.one_order hp hq hd.le he hq' hs ht hu hv hn hf
  have rev := HalfSix.one_order hq hp hb.le he hp' ht hs hv hu hn hr
  have pay := HalfSix.average_cost F hz hc hw hb hd hbd hp hq hp' hq'
  rw [HalfSix.average_eq] at pay
  linarith only [hx,fwd,rev,pay,mul_le_mul_of_nonneg_right hbd he]
end
section
noncomputable section
namespace HalfSixBoard
open Finset HalfTree HalfMenus HalfReserve HalfTrace
set_option maxHeartbeats 2000000
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {a : Fin n → ℝ} {w : Fin m → ℝ}
  {R S : Finset (Fin n)} {A B : Bundle m} {y : Fin n → Fin m → ℕ}

def side (y : Fin n → Fin m → ℕ) (R : Finset (Fin n)) (A : Bundle m) : Prop :=
  ∀ i ∈ R, ∀ e, 0 < y i e → e ∈ A

def part (y : Fin n → Fin m → ℕ) (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (w : Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) : Prop :=
  side y R A ∧ A.card = R.card + 1 ∧
  ∀ t s : ℝ, (∀ i ∈ R, s ≤ a i + t) →
    Shape f (fun i => a i + t) (fun e => w e - t) s R A

lemma size_bound (hr : ∀ i, ∑ j, y i j = 6) (hc : ∀ j, ∑ i, y i j ≤ 5)
    (hh : side y R A) : 6*R.card ≤ 5*A.card := by

  have eq (i) (hi : i ∈ R) : ∑ e ∈ A, y i e = 6 := by
    rw [← hr i]
    refine sum_subset (subset_univ _) ?_
    exact fun e _ he => Nat.eq_zero_of_not_pos fun hy => he (hh i hi e hy)
  calc
    _ = ∑ i ∈ R, 6 := by simp [mul_comm]
    _ = ∑ i ∈ R, ∑ e ∈ A, y i e := sum_congr rfl (fun i hi => (eq i hi).symm)
    _ = ∑ e ∈ A, ∑ i ∈ R, y i e := sum_comm
    _ ≤ ∑ _e ∈ A, 5 := sum_le_sum fun e _ =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => Nat.zero_le _)).trans (hc e)
    _ = _ := by simp [mul_comm]

lemma side_insert {i : Fin n} (h : side y R A)
    (hi : ∀ e, 0 < y i e → e ∈ A) : side y (insert i R) A := by
  intro j hj
  rcases mem_insert.mp hj with rfl|h'
  · exact hi
  exact h j h'

lemma merge {i : Fin n} {x z : Fin m} (hi : i ∉ R ∪ S)
    (hr : Disjoint R S) (hd : Disjoint A B) (hx : x ∈ A) (hz : z ∈ B)
    (hx' : 0 < y i x) (hz' : 0 < y i z)
    (hp : ∀ e, 0 < y i e → e = x ∨ e = z)
    (hle : ∀ j ∈ R ∪ S, a i ≤ a j)
    (he : ∀ i j, 0 < y i j → f i j = a i + w j)
    (h : part y f a w R A) (h' : part y f a w S B) :
    part y f a w (insert i (R ∪ S)) (A ∪ B) := by
  refine ⟨side_insert ?_ ?_,?_,?_⟩
  · intro j hj e hv
    rcases mem_union.mp hj with hj|hj
    · exact mem_union_left _ (h.1 _ hj _ hv)
    exact mem_union_right _ (h'.1 _ hj _ hv)
  · intro e hv
    rcases hp e hv with rfl|rfl
    · exact mem_union_left _ hx
    exact mem_union_right _ hz
  · rw [card_insert_of_notMem hi,card_union_of_disjoint hd,card_union_of_disjoint hr,
      h.2.1,h'.2.1]
    omega
  intro t s hmin
  refine splice hi hr hd hx hz (hmin i (mem_insert_self _ _)) ?_ ?_
    (h.2.2 t _ fun j hj => add_le_add (hle _ (mem_union_left _ hj)) le_rfl)
    (h'.2.2 t _ fun j hj => add_le_add (hle _ (mem_union_right _ hj)) le_rfl)
  · rw [he _ _ hx']; linarith
  rw [he _ _ hz']; linarith

lemma extract (hr : ∀ i, ∑ j, y i j = 6)
    (hsz : ∀ i, (univ.filter fun j => 0 < y i j).card = 2) (hc : ∀ j, ∑ i, y i j ≤ 5)
    (he : ∀ i j, 0 < y i j → f i j = a i + w j) (h : side y R A)
    (e) (he' : e ∈ A) :
    ∃ U V C D, R = U ∪ V ∧ A = C ∪ D ∧ Disjoint U V ∧ Disjoint C D ∧
      e ∈ C ∧ part y f a w U C ∧ side y V D := by
  induction R using Finset.strongInductionOn generalizing A e with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hne
    · refine ⟨∅,∅,{e},A.erase e,by simp,by simp [he'],by simp,by simp,by simp,?_,by simp [side]⟩
      exact ⟨by simp [side],by simp,fun _ _ _ => base_shape e⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image R a hne
    have her : side y (R.erase i) A := fun j hj => h j (mem_erase.mp hj).2
    obtain ⟨U,V,C,D,heq,hA,hUV,hCD,heC,hU,hV⟩ := ih (R.erase i) (erase_ssubset hi) her e he'
    have hR : R = insert i (U ∪ V) := by rw [← heq,insert_erase hi]
    have hi' : i ∉ U ∪ V := by rw [← heq]; simp
    have sepV : V ⊆ R.erase i := by rw [heq]; exact subset_union_right
    have hV' : V ⊂ R := lt_of_le_of_lt sepV (erase_ssubset hi)
    by_cases hc' : ∀ x, 0 < y i x → x ∈ D
    · refine ⟨U,insert i V,C,D,?_,hA,?_,hCD,heC,hU,side_insert hV hc'⟩
      · rw [hR,union_insert]
      rw [disjoint_insert_right]
      exact ⟨fun hiU => hi' (mem_union_left _ hiU),hUV⟩
    push Not at hc'
    obtain ⟨x,hx,hxn⟩ := hc'
    have hxC : x ∈ C := (mem_union.mp (hA ▸ h i hi x hx)).resolve_right hxn
    have second : ∃ z, 0 < y i z ∧ ∀ t, 0 < y i t → t = x ∨ t = z := by
      obtain ⟨u,v,_,hp⟩ := card_eq_two.mp (hsz i)
      have mem (t) : 0 < y i t ↔ t = u ∨ t = v := by
        simpa using (show t ∈ univ.filter (fun j => 0 < y i j) ↔ t ∈ ({u,v} : Bundle m)
          by rw [hp])
      rcases (mem x).mp hx with rfl|rfl
      · exact ⟨v,(mem _).mpr (Or.inr rfl),fun t => (mem t).mp⟩
      exact ⟨u,(mem _).mpr (Or.inl rfl),fun t ht => ((mem t).mp ht).symm⟩
    obtain ⟨z,hz,pair⟩ := second
    have hzD : z ∈ D := by
      apply (mem_union.mp (show z ∈ C ∪ D by rw [← hA]; exact h i hi z hz)).resolve_left
      intro hzC
      have hu := size_bound hr hc (side_insert (i:=i) hU.1 (by
        intro t ht
        rcases pair _ ht with rfl|rfl <;> assumption))
      rw [card_insert_of_notMem (show i ∉ U from fun hiU => hi' (mem_union_left _ hiU)),
        hU.2.1] at hu
      omega
    obtain ⟨V₁,V₂,D₁,D₂,heV,heD,hVV,hDD,hz',hv1,hv2⟩ := ih V hV' hV z hzD
    subst V D
    obtain ⟨du,dv⟩ := disjoint_union_right.mp hUV
    obtain ⟨dc,dd⟩ := disjoint_union_right.mp hCD
    have hn : i ∉ U ∪ V₁ := fun hiu => hi' (union_subset_union (Subset.refl _) subset_union_left hiu)
    have hr' : R = insert i (U ∪ V₁) ∪ V₂ := by rw [hR,insert_union,union_assoc]
    refine ⟨insert i (U ∪ V₁),V₂,C ∪ D₁,D₂,hr',?_,?_,
      disjoint_union_left.mpr ⟨dd,hDD⟩,mem_union_left _ heC,?_,hv2⟩
    · rw [hA,union_assoc]
    · exact disjoint_insert_left.mpr ⟨fun h2 => hi' (mem_union_right _ (mem_union_right _ h2)),
        disjoint_union_left.mpr ⟨dv,hVV⟩⟩
    exact merge hn du dc hxC hz' hx hz pair (fun j hj => hmin j (by
      rw [hr']; exact mem_union_left _ (mem_insert_of_mem hj))) he hU hv1

-- Continue in HalfSixBoard after extract.
variable {H D : ℝ}

def income (f : Fin n → Fin m → ℝ) (y : Fin n → Fin m → ℕ) (R : Finset (Fin n)) :=
  ∑ i ∈ R, ∑ j, (y i j : ℝ) * f i j

lemma side_income (hr : ∀ i, ∑ j, y i j = 6) (hc : ∀ j, ∑ i, y i j ≤ 5)
    (he : ∀ i j, 0 < y i j → f i j = a i + w j) (h : side y R A)
    (t : ℝ) (ht : ∀ e ∈ A, t ≤ w e) :
    income f y R ≤ 6 * (∑ i ∈ R, (a i + t)) + 5 * (∑ e ∈ A, (w e - t)) := by
  have row (i) (hi : i ∈ R) :
      (∑ j, (y i j : ℝ) * f i j) =
        6 * (a i + t) + ∑ j ∈ A, (y i j : ℝ) * (w j - t) := by
    have mass : (∑ j, (y i j : ℝ)) = 6 := by exact_mod_cast hr i
    calc
      _ = ∑ j, ((y i j : ℝ) * (a i + t) + (y i j : ℝ) * (w j - t)) := by
        refine sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (y i j) with hz|hp
        · simp [hz]
        rw [he i j hp]
        ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, mass]
        refine congrArg (6 * (a i + t) + ·) (Eq.symm ?_)
        refine sum_subset (subset_univ A) fun j _ hj => ?_
        have hz := Nat.eq_zero_of_not_pos fun hp => hj (h i hi j hp)
        simp [hz]
  have col : (∑ i ∈ R, ∑ j ∈ A, (y i j : ℝ) * (w j - t)) ≤
      5 * (∑ e ∈ A, (w e - t)) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    have bound : (∑ i ∈ R, y i j) ≤ 5 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => Nat.zero_le _)).trans (hc j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (sub_nonneg.mpr (ht j hj))
  unfold income
  rw [sum_congr rfl row, sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl col

def treeBudget (f : Fin n → Fin m → ℝ) (y : Fin n → Fin m → ℕ) (H D : ℝ)
    (R : Finset (Fin n)) (A : Bundle m) :=
  ∃ F c z, Tree f z c 0 R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 6) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ z e) ∧ (∃ e ∈ A, z e = 0) ∧
    H * (income f y R / 6) ≤ H * total F c + D * (∑ e ∈ A, z e)

def forestBudget (f : Fin n → Fin m → ℝ) (y : Fin n → Fin m → ℕ) (H D : ℝ)
    (R : Finset (Fin n)) (A : Bundle m) :=
  ∃ F c z, Forest f z c R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 6) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ z e) ∧
    H * (income f y R / 6) ≤ H * total F c + D * (∑ e ∈ A, z e)

lemma one_tree (hr : ∀ i, ∑ j, y i j = 6) (hc : ∀ j, ∑ i, y i j ≤ 5)
    (hab : ∀ i j, 0 ≤ a i + w j) (he : ∀ i j, 0 < y i j → f i j = a i + w j)
    (hH : 0 ≤ H) (hD : (5/6) * H ≤ D) (h : part y f a w R A) :
    treeBudget f y H D R A := by
  have size := size_bound hr hc h.1
  have card := h.2.1
  have small : A.card ≤ 6 := by omega
  have ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,heA,low⟩ := A.exists_min_image w ne
  obtain ⟨_,F,c,tr,hl,hF,hval⟩ := h.2.2 (w e) 0 (fun i _ => hab i e)
  have nn (j) (hj : j ∈ A) : 0 ≤ w j - w e := sub_nonneg.mpr (low j hj)
  refine ⟨F,c,(fun j => w j - w e),tr,hl,fun Z hZ =>
    ⟨⟨(hF _ hZ).1,(card_le_card (tree_inside tr _ hZ).2).trans small⟩,(hF _ hZ).2⟩,
    nn,⟨e,heA,sub_self _⟩,?_⟩
  rw [hval]
  simp only [sub_zero]
  have cost := side_income hr hc he h.1 (w e) low
  have nonneg : 0 ≤ ∑ j ∈ A, (w j - w e) := sum_nonneg nn
  linarith only [mul_le_mul_of_nonneg_left cost hH, mul_le_mul_of_nonneg_right hD nonneg]

lemma combine_budget (h : treeBudget f y H D R A) (h' : forestBudget f y H D S B)
    (hr : Disjoint R S) (hd : Disjoint A B) : forestBudget f y H D (R ∪ S) (A ∪ B) := by
  obtain ⟨F,c,w,tr,hl,hF,hw,hz,eq⟩ := h
  obtain ⟨G,d,v,fr,hl',hG,hv,eq'⟩ := h'
  have ins := tree_inside tr
  have ins' := (forest_pays fr ∅).1
  have hfg := HalfTree.apart ins ins' hd
  let k Z := if Z ∈ F then c Z else d Z
  let u e := if e ∈ A then w e else v e
  have kc (Z) (hZ : Z ∈ F) : k Z = c Z := if_pos hZ
  have kd (Z) (hZ : Z ∈ G) : k Z = d Z := if_neg (disjoint_right.mp hfg hZ)
  have uw (e) (he : e ∈ A) : u e = w e := if_pos he
  have uv (e) (he : e ∈ B) : u e = v e := if_neg (disjoint_right.mp hd he)
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨F ∪ G,k,u,Forest.add hr hd (tree_change tr uw kc) ⟨z,hz,(uw z hz).trans hz'⟩
    (forest_change fr uv kd),union_lam ins ins' hd hl hl',?_,?_,?_⟩
  · intro Z hZ
    rcases mem_union.mp hZ with h|h
    · rw [kc _ h]; exact hF _ h
    rw [kd _ h]; exact hG _ h
  · intro e he
    rcases mem_union.mp he with h|h
    · rw [uw _ h]; exact hw _ h
    rw [uv _ h]; exact hv _ h
  have rev : income f y (R ∪ S) = income f y R + income f y S := by
    unfold income
    rw [sum_union hr]
  rw [rev, concat_total hfg kc kd, sum_union hd, sum_congr (s₁:=A) (s₂:=A) rfl uw,
    sum_congr (s₁:=B) (s₂:=B) rfl uv]
  linarith only [eq,eq']

lemma gather_budget (hr : ∀ i, ∑ j, y i j = 6)
    (hsz : ∀ i, (univ.filter fun j => 0 < y i j).card = 2) (hc : ∀ j, ∑ i, y i j ≤ 5)
    (hab : ∀ i j, 0 ≤ a i + w j) (he : ∀ i j, 0 < y i j → f i j = a i + w j)
    (hH : 0 ≤ H) (hD : (5/6) * H ≤ D) (h : side y R A) :
    forestBudget f y H D R A := by
  induction A using Finset.strongInductionOn generalizing R with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with ha|ha
    · subst A
      have bound := size_bound hr hc h
      have rem : R = ∅ := card_eq_zero.mp (by rw [card_empty] at bound; omega)
      subst R
      exact ⟨∅,fun _ => 0,fun _ => 0,Forest.nil,by simp [lam],by simp,by simp,
        by simp [income,total]⟩
    obtain ⟨e,heA⟩ := ha
    obtain ⟨U,V,C,L,hR,hA,hUV,hCL,heC,hpart,hside⟩ := extract hr hsz hc he h e heA
    have sub : L ⊂ A := by
      rw [hA]
      exact ⟨subset_union_right,fun s => disjoint_left.mp hCL heC (s (mem_union_left _ heC))⟩
    have left := one_tree hr hc hab he hH hD hpart
    have right := ih L sub (R:=V) hside
    rw [hR,hA]
    exact combine_budget left right hUV hCL

end HalfSixBoard
end

open Finset HalfTree HalfMenus HalfReserve HalfTrace
set_option maxHeartbeats 2000000

theorem half_bundle_price_six_board
    {n m : ℕ} (b d W : ℝ) (f : Fin n → Fin m → ℝ) (y : Fin n → Fin m → ℕ)
    (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3)
    (_hf : ∀ i j, 0 ≤ f i j)
    (hr : ∀ i, ∑ j, y i j = 6)
    (hsz : ∀ i, (univ.filter fun j => 0 < y i j).card = 2)
    (hc : ∀ j, ∑ i, y i j ≤ 5)
    (a : Fin n → ℝ) (w : Fin m → ℝ)
    (hab : ∀ i j, 0 ≤ a i + w j) (he : ∀ i j, 0 < y i j → f i j = a i + w j)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ z A B, Disjoint A B → valid z → avoids z (A ∪ B) →
      score f z + g A + h B ≤ W) :
    6/7 * ((7/6 - (b+d)/2) * (revenue f (fun i j => (y i j:ℝ)) / 6) +
      (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  have hH : 0 ≤ 7/6 - (b+d)/2 := by linarith only [hbd]
  have hD : (5/6) * (7/6 - (b+d)/2) ≤ 7/6 - (b+d) := by linarith only [hbd]
  obtain ⟨F,c,z,fr,hl,hF,hz,bill⟩ := HalfSixBoard.gather_budget hr hsz hc hab he hH hD
    (R:=univ) (A:=univ) (fun _ _ j _ => mem_univ j)
  let M := (∑ e, z e) + HalfTree.total F c
  refine half_bundle_price_six_reserve b d M W _ p q g h u v F c z hb hd hbd hp hq hp' hq'
    hg0 hh0 hs ht hl (fun Z h => (hF Z h).1) (fun Z h => (hF Z h).2)
    (fun e => hz e (mem_univ _)) ?_ ?_
  · have scale : (∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)*((b+d)/2))) =
        HalfTree.total F c * ((b+d)/2) := by
      unfold HalfTree.total
      rw [sum_mul]
      exact sum_congr rfl fun Z _ => (mul_assoc _ _ _).symm
    rw [scale]
    change (7/6 - (b+d)/2) * (revenue f (fun i j => (y i j:ℝ)) / 6) ≤
      (7/6 - (b+d)/2) * HalfTree.total F c + (7/6 - (b+d)) * (∑ e, z e) at bill
    unfold M
    linarith only [bill]
  intro A B hdis
  obtain ⟨z',hz',hav,hprice⟩ := half_bundle_price_tree_reserve f z c univ F fr (A ∪ B)
  exact le_trans (add_le_add (add_le_add hprice le_rfl) le_rfl) (hw _ _ _ hdis hz' hav)
end
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1800000

namespace HalfQuarter

-- As in half_bundle_price_leaf_integral, peel just the nonintegral entries.
lemma natural_entries
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (y : I → G → ℝ) (hy : ∀ i j, 0 ≤ y i j)
    (hr : ∀ i, (∑ j, y i j) = 4) (hc : ∀ j, (∑ i, y i j) = 3)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) :
    ∀ i j, ∃ k : ℕ, y i j = (k : ℝ) := by
  classical
  have recover (A : Type) [Fintype A] [DecidableEq A] (v : A → ℝ) (a : A) (n : ℕ)
      (ha : 0 ≤ v a) (hs : (∑ x, v x) = (n : ℝ))
      (ho : ∀ x, x ≠ a → ∃ k : ℕ, v x = (k : ℝ)) :
      ∃ k : ℕ, v a = (k : ℝ) := by
    let r := ∑ x ∈ univ.erase a, ⌊v x⌋₊
    have he : (∑ x ∈ univ.erase a, v x) = (r : ℝ) := by
      unfold r
      rw [Nat.cast_sum]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨k,hk⟩ := ho x (mem_erase.mp hx).1
      rw [hk,Nat.floor_natCast]
    have h : (r : ℝ) + v a = (n : ℝ) := by
      rw [← he,sum_erase_add univ v (mem_univ a),hs]
    have le : (r : ℝ) ≤ (n : ℝ) := by linarith only [h,ha]
    have rn : r ≤ n := by exact_mod_cast le
    refine ⟨n - r, ?_⟩
    rw [Nat.cast_sub rn]
    linarith only [h]
  let E := univ.filter fun e : I × G => ¬ ∃ k : ℕ, y e.1 e.2 = (k : ℝ)
  have memE (i : I) (j : G) : (i,j) ∈ E ↔ ¬ ∃ k : ℕ, y i j = (k : ℝ) := by
    simp only [E,mem_filter,mem_univ,true_and]
  have pos (e : I × G) (he : e ∈ E) : 0 < y e.1 e.2 := by
    apply lt_of_le_of_ne (hy e.1 e.2)
    intro hz
    exact (memE e.1 e.2).mp he ⟨0,by rw [Nat.cast_zero]; exact hz.symm⟩
  intro i j
  by_contra h
  obtain ⟨e,he,hl⟩ := peel E ⟨(i,j),(memE i j).mpr h⟩ pos
  apply (memE e.1 e.2).mp he
  rcases hl with row | col
  · refine recover G (y e.1) e.2 4 (hy _ _) (by simpa using hr e.1) ?_
    intro x hne
    by_contra hx
    exact hne (congrArg Prod.snd (row (e.1,x) ((memE e.1 x).mpr hx) rfl))
  · refine recover I (fun x => y x e.2) e.1 3 (hy _ _) (by simpa using hc e.2) ?_
    intro x hne
    by_contra hx
    exact hne (congrArg Prod.fst (col (x,e.2) ((memE x e.2).mpr hx) rfl))

end HalfQuarter

theorem half_bundle_price_full_quarter
    {n m : ℕ} (b d W : ℝ) (f x : Fin n → Fin m → ℝ) (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b + d ≤ 1/3)
    (hf : ∀ i j, 0 ≤ f i j) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = 4) (hc : ∀ j, ∑ i, x i j = 3)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * ((7/6 - (b+d)/2) * (revenue f x / 4) + (∑ S, u S * p S) +
      (∑ S, v S * q S)) ≤ W := by
  classical
  let x' := fun i j => (2/3 : ℝ) * x i j
  have hx' (i j) : 0 ≤ x' i j := mul_nonneg (by norm_num) (hx i j)
  have hr' (i) : (∑ j, x' i j) = 8/3 := by
    unfold x'
    rw [← mul_sum,hr]
    norm_num
  have hc' (j) : (∑ i, x' i j) = 2 := by
    unfold x'
    rw [← mul_sum,hc]
    norm_num
  obtain ⟨z',a,w,hz',rz',cz',hrev,hcost,heq,peel⟩ :=
    half_bundle_price_variable_dual (fun _ => 8/3) f x' hx' hr' hc'
  let z := fun i j => (3/2 : ℝ) * z' i j
  have hz (i j) : 0 ≤ z i j := mul_nonneg (by norm_num) (hz' i j)
  have rz (i) : (∑ j, z i j) = 4 := by
    unfold z
    rw [← mul_sum,rz']
    norm_num
  have cz (j) : (∑ i, z i j) = 3 := by
    unfold z
    rw [← mul_sum,cz']
    norm_num
  have improve : revenue f x ≤ revenue f z := by
    change revenue f x' ≤ revenue f z' at hrev
    have ex : revenue f x' = 2/3 * revenue f x := by
      simp only [revenue,x',mul_sum,mul_assoc]
    have ez : revenue f z = 3/2 * revenue f z' := by
      simp only [revenue,z,mul_sum,mul_assoc]
    linarith only [hrev,ex,ez]
  have pos (i j) (hij : 0 < z i j) : 0 < z' i j := by
    unfold z at hij
    linarith only [hij]
  choose r hnat using HalfQuarter.natural_entries z hz rz cz
    (fun E hE hpos => peel E hE (fun e he => pos _ _ (hpos e he)))
  have rr (i) : (∑ j, r i j) = 4 := by
    have h := rz i
    simp_rw [hnat] at h
    exact_mod_cast h
  have cr (j) : (∑ i, r i j) = 3 := by
    have h := cz j
    simp_rw [hnat] at h
    exact_mod_cast h
  have supp (i j) (hij : 0 < r i j) : 0 < z' i j := by
    apply pos
    rw [hnat]
    exact_mod_cast hij
  obtain ⟨y,ysum,yr,ysz,yc⟩ := half_bundle_price_quarter_pair_rounding r rr cr
    (fun E hE hpos => peel E hE (fun e he => supp _ _ (hpos e he)))
  have tight (t i j) (hij : 0 < y t i j) : f i j = a i + w j := by
    apply heq i j
    apply supp
    have hle : y t i j ≤ ∑ s, y s i j :=
      single_le_sum (f:=fun s => y s i j) (fun _ _ => Nat.zero_le _) (mem_univ t)
    rw [ysum] at hle
    omega
  let Y := fun t i j => (y t i j : ℝ)
  have marg (i j) : (∑ t, Y t i j) = 9 * z i j := by
    unfold Y
    rw [hnat]
    exact_mod_cast ysum i j
  have total : (∑ t, revenue f (Y t)) = 9 * revenue f z := by
    unfold revenue
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul,marg,mul_assoc]
  -- Use a board earning at least the average revenue of the six.
  obtain ⟨t,_,best⟩ := exists_max_image univ (fun t => revenue f (Y t)) univ_nonempty
  have upper : (∑ s, revenue f (Y s)) ≤ ∑ _s : Fin 6, revenue f (Y t) := sum_le_sum best
  rw [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  norm_num at upper
  have enough : revenue f x / 4 ≤ revenue f (Y t) / 6 := by
    linarith only [improve,upper]
  have hH : 0 ≤ 7/6 - (b+d)/2 := by linarith only [hbd]
  refine le_trans ?_ (half_bundle_price_six_board b d W f (y t) p q g h u v hb hd hbd hf
    (yr t) (ysz t) (yc t) a w (fun i j => (hf i j).trans (hcost i j)) (tight t)
    hp hq hp' hq' hg0 hh0 hs ht hw)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left enough hH) le_rfl) le_rfl)
    (by norm_num)

open Finset
set_option maxHeartbeats 1200000

theorem half_bundle_price_quarter_pad
    {I G : Type} [Fintype I] [Fintype G] (f x : I → G → ℝ)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1) (hc : ∀ e, (∑ i, x i e) ≤ 3/4) :
    ∃ F X : (I ⊕ (I × Fin 2) ⊕ (G × Fin 3)) → (G ⊕ (G × Fin 3) ⊕ (I × Fin 4)) → ℝ,
      (∀ a b, 0 ≤ F a b) ∧ (∀ a b, 0 ≤ X a b) ∧
      (∀ a, (∑ b, X a b) = 4) ∧ (∀ b, (∑ a, X a b) = 3) ∧
      4 * (∑ i, ∑ e, x i e * f i e) = (∑ a, ∑ b, X a b * F a b) ∧
      (∀ i e, F (.inl i) (.inl e) = f i e) ∧
      (∀ a b, F (.inr a) b = 0) ∧ (∀ a b, F a (.inr b) = 0) := by
  classical
  let F : (I ⊕ (I × Fin 2) ⊕ (G × Fin 3)) → (G ⊕ (G × Fin 3) ⊕ (I × Fin 4)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => f i e
    | _, _ => 0
  let X : (I ⊕ (I × Fin 2) ⊕ (G × Fin 3)) → (G ⊕ (G × Fin 3) ⊕ (I × Fin 4)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => 4 * x i e
    | .inl i, .inr (.inl _) => 0
    | .inl i, .inr (.inr t) => if i = t.1 then 1 - (∑ e, x i e) else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl _), .inr (.inl _) => 0
    | .inr (.inl j), .inr (.inr t) => if j.1 = t.1 then 1 else 0
    | .inr (.inr s), .inl e =>
        if s.1 = e then 1 - (4/3) * (∑ i, x i e) else 0
    | .inr (.inr s), .inr (.inl t) => if s.1 = t.1 then 1 else 0
    | .inr (.inr s), .inr (.inr t) => (1/3) * x t.1 s.1
  refine ⟨F,X,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|a) (e|b) <;> simp [F,hf]
  · have hrow (i) : 0 ≤ 1 - (∑ e, x i e) := sub_nonneg.mpr (hr i)
    have hcol (e) : 0 ≤ 1 - (4/3) * (∑ i, x i e) := by linarith only [hc e]
    rintro (i|(j|s)) (e|(u|t)) <;> simp only [X] <;>
      first
      | exact le_rfl
      | exact mul_nonneg (by norm_num) (hx _ _)
      | split <;> first | exact le_rfl | exact zero_le_one | exact hrow _ | exact hcol _
  · rintro (i|(j|s)) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_four, X, sum_add_distrib] <;>
      simp [← mul_sum] <;> ring
  · rintro (e|(u|t)) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, X, sum_add_distrib] <;>
      simp [← mul_sum] <;> ring
  · simp [Fintype.sum_sum_type, F, X, mul_sum, ← mul_assoc]
  · intro i e
    rfl
  · intro a b
    cases b <;> rfl
  · intro a b
    cases a <;> rfl

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2500000

theorem half_bundle_price_quarters
    {I : Type} [Fintype I] {m : ℕ}
    (b d W : ℝ) (f x : I → Fin m → ℝ) (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (hbd : b+d ≤ 1/3)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1) (hc : ∀ e, (∑ i, x i e) ≤ 3/4)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * ((7/6 - (b+d)/2) * revenue f x + (∑ S, u S * p S) + (∑ T, v T * q T)) ≤ W := by
  classical
  let J := (I × Fin 2) ⊕ (Fin m × Fin 3)
  let K := (Fin m × Fin 3) ⊕ (I × Fin 4)
  let n := Fintype.card (I ⊕ J)
  let l := Fintype.card (Fin m ⊕ K)
  let σ : (I ⊕ J) ≃ Fin n := Fintype.equivFin _
  let τ : (Fin m ⊕ K) ≃ Fin l := Fintype.equivFin _
  let t : Fin m ↪ Fin l := ⟨fun e => τ (.inl e),fun _ _ he => Sum.inl.inj (τ.injective he)⟩
  obtain ⟨F,X,hF,hX,hR,hC,rev,he,hF1,hF2⟩ := half_bundle_price_quarter_pad f x hf hx hr hc
  let F' i e := F (σ.symm i) (τ.symm e)
  let X' i e := X (σ.symm i) (τ.symm e)
  have hR' (i) : ∑ e, X' i e = 4 := (Equiv.sum_comp τ.symm _).trans (hR _)
  have hC' (e) : ∑ i, X' i e = 3 :=
    (Equiv.sum_comp σ.symm (fun j => X j (τ.symm e))).trans (hC _)
  have rev' : revenue F' X' = 4 * revenue f x := by
    unfold revenue
    rw [rev]
    exact Fintype.sum_equiv σ.symm _ _ (fun i => Fintype.sum_equiv τ.symm _ _ (fun e => rfl))
  obtain ⟨hP,hP'⟩ := HalfCast.requests t p hb.le hp hp'
  obtain ⟨hQ,hQ'⟩ := HalfCast.requests t q hd.le hq hq'
  let pull := HalfCast.take t
  have he' : pull ∅ = ∅ := by simp [pull,HalfCast.take]
  have hw' (a : Fin n → Option (Fin l)) (A B : Bundle l) (hab : Disjoint A B) (ha : valid a)
      (hav : avoids a (A ∪ B)) : score F' a + (g ∘ pull) A + (h ∘ pull) B ≤ W := by
    obtain ⟨z,hz,hrev,hz'⟩ := HalfCast.transfer σ τ f F he hF1 hF2 a ha t (fun _ => rfl)
    have hd : Disjoint (pull A) (pull B) := disjoint_left.mpr fun e he he' =>
      disjoint_left.mp hab (mem_filter.mp he).2 (mem_filter.mp he').2
    have havo : avoids z (pull A ∪ pull B) := by
      intro i e he hz
      apply hav _ _ _ (hz' i e hz)
      simpa [pull,HalfCast.take] using he
    change score (fun i e => F (σ.symm i) (τ.symm e)) a + g (pull A) + h (pull B) ≤ W
    rw [← hrev]
    exact hw _ _ _ hd hz havo
  have hall := half_bundle_price_full_quarter b d W F' X' (HalfCast.push t p) (HalfCast.push t q)
    (g ∘ pull) (h ∘ pull) (u ∘ pull) (v ∘ pull) hb hd hbd (fun _ _ => hF _ _)
    (fun _ _ => hX _ _) hR' hC' hP hQ hP' hQ' (by simp [he',hg0]) (by simp [he',hh0])
    (HalfCast.covers t g u hs) (HalfCast.covers t h v ht) hw'
  rw [rev', HalfCast.lift_sum t p (u ∘ pull),HalfCast.lift_sum t q (v ∘ pull)] at hall
  simp only [Function.comp_apply,pull,HalfCast.back] at hall
  rw [show 4 * revenue f x / 4 = revenue f x by ring] at hall
  exact hall
