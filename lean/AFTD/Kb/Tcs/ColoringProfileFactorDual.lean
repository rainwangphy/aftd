import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileFactorMean
import AFTD.Kb.Tcs.ColoringProfileFactorDiscount
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_factor_dual

Topic: information   Node: cb420de0f199

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For at least two letters supported on at least two of t rows each with one proper support, assume each row has at most c letters, z>0 and cz<1. Set s=1−cz, R_i=z times row count, M=sum R_i/(s+R_i). If the factor test holds then the sum of prices z divided by incident products, discounted by disjoint count times z, is strictly below one.
-/

def coloring_profile_factor_test (t c : ℕ) (z M : ℝ) : Prop :=
  let s := 1-(c : ℝ)*z
  ∃ r w d L : ℝ, 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧ r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M ≤ 1 ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ t →
    ∀ a y X : ℝ, z ≤ y → y ≤ a → s+a ≤ 1 → (b = 2 → ∃ j : ℕ, y = j*z) →
      b*(a/(s+a)) ≤ M → M ≤ b*(a/(s+a))+((t : ℝ)-b)*(1-s) →
      2*z ≤ X → a ≤ X → X ≤ (M-((b : ℝ)/(s+a)-2)*z)/2 →
      ∃ C p : ℝ, (∀ j : ℕ, 0 < j → j ≤ c →
        C+p*((s+j*z)⁻¹-(s+a)⁻¹) ≤ r*(j*z)⁻¹+d*(s+j*z)⁻¹) ∧
      let price := (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/(s+a)^b)
      let cap := b*C+w*((b : ℝ)*(b-1 : ℝ)/y)+L
      price ≤ cap ∧ (b < t → price < cap)

namespace ColoringFactor
open Finset

lemma charge {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q))
    (B : Fin q → Finset ι) (F : Finset ι) (hf : ∀ x ∈ A, B x ⊆ F)
    (hz : ℝ) (g : ι → ℝ) :
    (∑ x ∈ A, hz*(∑ i ∈ B x, g i)) =
      ∑ i ∈ F, (((A.filter (fun y => i ∈ B y)).card : ℝ)*hz)*g i := by
  calc
    _ = ∑ x ∈ A, ∑ i ∈ F, if i ∈ B x then hz*g i else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hf x hx)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]

lemma count_bound {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q))
    (B : Fin q → Finset ι) (F : Finset ι) (hf : ∀ x ∈ A, B x ⊆ F)
    (hb : ∀ x ∈ A, 2 ≤ (B x).card) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let M := ∑ i ∈ F, R i/(s+R i)
    (∀ i ∈ F, s+R i ≤ 1) → ∀ x ∈ A, ∀ a : ℝ, 0 < a →
    (∑ i ∈ B x, (s+R i)⁻¹)*(s+a) = (B x).card →
    (A.card : ℝ)*z ≤ (M-(((B x).card : ℝ)/(s+a)-2)*z)/2 := by
  intro R M hl x hx a ha hmean
  let g (i) := (s+R i)⁻¹
  have hmass : (∑ y ∈ A, z*(∑ i ∈ B y, g i)) = M := by
    rw [charge A B F hf z g]
    exact sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm
  have hlow (y) (hy : y ∈ A.erase x) : 2*z ≤ z*(∑ i ∈ B y, g i) := by
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have hh (i) (hi : i ∈ B y) : 1 ≤ g i :=
      (one_le_inv₀ (add_pos_of_pos_of_nonneg hs (show 0 ≤ R i by unfold R; positivity))).mpr
        (hl i (hf _ (mem_of_mem_erase hy) hi))
    refine le_trans ?_ (sum_le_sum hh)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hb y (mem_of_mem_erase hy)
  have hsum := sum_le_sum hlow
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one] at hsum
  have hg : (∑ i ∈ B x, g i) = (B x).card/(s+a) := (eq_div_iff (add_pos hs ha).ne').mpr hmean
  rw [← add_sum_erase A _ hx,hg] at hmass
  linarith only [hsum,hmass]

end ColoringFactor

open Finset in
theorem coloring_profile_factor_dual
    {q t c : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (F : Finset ι) (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card)
    (hp : ∃ x ∈ A, (B x).card < t) (ht : F.card = t) (hn : 2 ≤ A.card)
    (hc : ∀ i ∈ F, (A.filter (fun x => i ∈ B x)).card ≤ c)
    {z : ℝ} (hz : 0 < z) (hcz : c*z < 1) :
    let s := 1-(c : ℝ)*z
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let M := ∑ i ∈ F, R i/(s+R i)
    coloring_profile_factor_test t c z M →
    (∑ x ∈ A, (z/∏ i ∈ B x, (s+R i))*ColoringHarmonic.phi
      (((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z)) < 1 := by
  intro s R M htest
  obtain ⟨r,w,d,L,hr,hw,hL,htot,hlocal⟩ := htest
  let P (pair : ι × ι) := ((A.filter (fun y => pair ∈ (B y).offDiag)).card : ℝ)*z
  let X := (A.card : ℝ)*z
  let f (i) := r*(R i)⁻¹+d*(s+R i)⁻¹
  let g (x) := ∑ p ∈ (B x).offDiag, (P p)⁻¹
  let cost (x) := (z/∏ i ∈ B x, (s+R i))*ColoringHarmonic.phi
      (((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z)
  let pay (x) := z*(∑ i ∈ B x, f i)+w*(z*g x)+L*z
  have hs : 0 < s := sub_pos.mpr hcz
  have hR (i) : 0 ≤ R i := by unfold R; positivity
  have hlim (i) (hi : i ∈ F) : s+R i ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hc i hi)) hz.le
    unfold s R
    linarith only [h]
  have hX : 2*z ≤ X := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hz.le
  have hL1 : 0 < 1+L*X := by unfold X; positivity
  have hpoint (x) (hx : x ∈ A) :
      (1+L*X)*cost x ≤ pay x ∧ ((B x).card < t → (1+L*X)*cost x < pay x) := by
    have hb' := hb x hx
    have hne : (B x).Nonempty := card_pos.mp (by omega)
    have hbt := (card_le_card (hf x hx)).trans ht.le
    have hj (i) (hi : i ∈ B x) : 0 < (A.filter (fun y => i ∈ B y)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩
    have hpos (i) (hi : i ∈ B x) : z ≤ R i :=
      le_mul_of_one_le_left hz.le (by exact_mod_cast hj i hi)
    obtain ⟨a,hza,ha1,hmean,_,hmin,hmax,_⟩ := coloring_profile_factor_mean (hf x hx) hne R hs hz
      (fun i _ => hR i) hlim hpos
    rw [ht] at hmax
    have ha := hz.trans_le hza
    have hax : a ≤ X := by
      have hi (i) (_ : i ∈ B x) : (s+X)⁻¹ ≤ (s+R i)⁻¹ :=
        inv_anti₀ (add_pos_of_pos_of_nonneg hs (hR i))
          (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le A _) hz.le) s)
      have hl := sum_le_sum hi
      rw [sum_const,nsmul_eq_mul,(eq_div_iff (add_pos hs ha).ne').mpr hmean,div_eq_mul_inv] at hl
      have hbp : (0 : ℝ) < (B x).card := by exact_mod_cast card_pos.mpr hne
      have hle := (inv_le_inv₀ (show 0 < s+X by unfold X; positivity) (add_pos hs ha)).mp
        (le_of_mul_le_mul_left hl hbp)
      linarith only [hle]
    obtain ⟨y,hzy,hya,hint,hy,hprice⟩ := coloring_profile_factor_pair A B x hx hb' hs hz ha
      (fun i h => hlim i (hf x hx h)) hmean
    have hu := ColoringFactor.count_bound A B F hf hb hs hz hlim x hx a ha hmean
    obtain ⟨C,p,hline,hcomp⟩ := hlocal _ hb' hbt a y X hzy hya ha1 hint hmin hmax hX hax hu
    have hC := ColoringFactor.weighted_line (B x) R (add_pos hs ha) hmean f
      (fun i hi => hline _ (hj i hi) (hc i (hf x hx hi)))
    let b := (B x).card
    let V := (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/(s+a)^b)
    have h1 : (1+L*X)*cost x ≤ z*V := by
      unfold cost V X b
      rw [div_mul_eq_mul_div,mul_div_assoc,mul_left_comm (1+L*_)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hL1.le) hz.le
    have h2 : z*(b*C+w*((b : ℝ)*(b-1 : ℝ)/y)+L) ≤ pay x := by
      have hg : (b : ℝ)*(b-1 : ℝ)/y = g x := ((eq_div_iff (hz.trans_le hzy).ne').mpr hy).symm
      rw [hg]
      unfold pay b
      linarith only [mul_le_mul_of_nonneg_left hC hz.le]
    exact ⟨h1.trans ((mul_le_mul_of_nonneg_left hcomp.1 hz.le).trans h2),
      fun hh => h1.trans_lt ((mul_lt_mul_of_pos_left (hcomp.2 hh) hz).trans_le h2)⟩
  obtain ⟨x,hx,hb'⟩ := hp
  have hc1 := sum_lt_sum (fun x hx => (hpoint x hx).1) ⟨x,hx,(hpoint x hx).2 hb'⟩
  rw [← mul_sum] at hc1
  have hrow (i) (_ : i ∈ F) : R i*f i ≤ r+d*(R i/(s+R i)) := by
    unfold f
    rcases (hR i).eq_or_lt with he|he
    · simpa [← he] using hr
    rw [div_eq_mul_inv,mul_add,mul_left_comm _ r,mul_inv_cancel₀ he.ne']
    exact le_of_eq (by ring)
  have hrows := sum_le_sum hrow
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,ht,← mul_sum] at hrows
  have hpair : ∑ x ∈ A, z*g x ≤ (t : ℝ)*(t-1 : ℝ) := by
    rw [← ht,← ColoringPairs.off_card]
    exact ColoringPairs.spend A (fun x => (B x).offDiag) F.offDiag
      (fun x hx => offDiag_mono (hf x hx)) hz
  have hsum : (∑ x ∈ A, pay x) ≤ 1+L*X := by
    unfold pay X
    rw [sum_add_distrib,sum_add_distrib,ColoringFactor.charge A B F hf z f,
      ← mul_sum,sum_const,nsmul_eq_mul]
    unfold M at htot
    unfold R at hrows htot
    linarith only [hrows,mul_le_mul_of_nonneg_left hpair hw,htot]
  apply lt_of_mul_lt_mul_left _ hL1.le
  rw [mul_one]
  exact hc1.trans_le hsum
