import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileSpreadPairDual
import AFTD.Kb.Tcs.ColoringProfileSparseRows
import AFTD.Kb.Tcs.ColoringProfileDualOfTilt
import AFTD.Kb.Tcs.ColoringProfileRowProduct
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileActivityCeiling
import AFTD.Kb.Tcs.ColoringProfileChordMonotone
import AFTD.Kb.Tcs.ColoringProfileTiltSpend
import AFTD.Kb.Tcs.ColoringProfileDualOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.ColoringProfileSpreadProduct
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.M

/-!
# coloring_profile_spread_residual

Topic: information   Node: f98a21439b06

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Given k<c common letters and nonempty residual letters in 2 to t−1 rows each, with row counts at most c−k, assume z>0 and cz<1. Suppose the spread test holds, or t≥4 with all integer core inequalities and either every residual row load at most 1/(2t) or t(c−k)z≤1. For s=1−(c−k)z and row factors s plus the row load, the common price kz divided by their full product plus the residual prices discounted by disjoint count times z is strictly below one.
-/

def coloring_profile_spread_test (t c : ℕ) (z : ℝ) : Prop :=
  ∀ k m : ℕ, k < c → 2 ≤ m → m ≤ t*(c-k) →
    let s := 1-((c : ℝ)-k)*z
    let M := (m : ℝ)*z
    (4 ≤ t ∧ (2*(t : ℝ)*(((m/2 : ℕ) : ℝ)*z) ≤ 1 ∨ t*(1-s) ≤ 1) ∧
      ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) ∨
    ∃ (j : ℕ) (D B r w d L : ℝ), 0 < j ∧ (c-k ≤ j ∨ m/2 ≤ j) ∧
      0 < D ∧ D^j*s^m ≤ (s^t)^j*(s+j*z)^m ∧
      B ≤ 1 - (k : ℝ)*z/D ∧ 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧
      r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M < B ∧
      ∀ b : ℕ, 2 ≤ b → b < t → b ≤ m → m ≤ b+(t-1)*(m/2-1) →
        let U := min (((m/2 : ℕ) : ℝ)*z) ((M-((b : ℝ)-2)*z)/2)
        ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ j*z → a ≤ U → (b = 2 → ∃ i : ℕ, y = i*z) →
          let H := (b : ℝ)*a-((b : ℝ)-1)*y
          let G := r*(b/a)+w*((b : ℝ)*(b-1 : ℝ)/y)+L*B+d*b
          let E := max D ((ColoringSpread.W s a t b M (j*z))^b)
          let T := max E ((ColoringInteger.W s z a)^b)
          (1+L*U ≤ G*T) ∨ (∀ v : ℝ, 0 ≤ v → v ≤ U →
            let C := 1+L*min U (v+H)
            C ≤ G*T ∨ C*ColoringRational.upper v ≤ G*(s+a)^b)

open Finset in
theorem coloring_profile_spread_residual
    {q t c k : ℕ} (A : Finset (Fin q)) (B : Fin q → Finset (Finset (Fin q)))
    (F : Finset (Finset (Fin q))) (hcard : F.card = t)
    (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card ∧ (B x).card < t)
    (hk : k < c) (hne : A.Nonempty)
    (hcap : ∀ i ∈ F, (A.filter (fun y => i ∈ B y)).card ≤ c-k)
    {z : ℝ} (hz : 0 < z) (hcz : c*z < 1)
    (htest : coloring_profile_spread_test t c z ∨
      (4 ≤ t ∧ (∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) ∧
        ((∀ i ∈ F, 2*(t : ℝ)*(((A.filter (fun y => i ∈ B y)).card : ℝ)*z) ≤ 1) ∨
          (t : ℝ)*(((c : ℝ)-k)*z) ≤ 1))) :
    let s := 1-((c : ℝ)-k)*z
    let R (I) := ((A.filter (fun x => I ∈ B x)).card : ℝ)*z
    let p (x) := z / ∏ i ∈ B x, (s+R i)
    (k : ℝ)*z/(∏ i ∈ F, (s+R i)) + (∑ x ∈ A, p x * ColoringHarmonic.phi
      (((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z)) < 1 := by
  intro s R p
  let n := A.card
  let m := ∑ x ∈ A, (B x).card
  let X := (n : ℝ)*z
  let M := (m : ℝ)*z
  let u := min (((c : ℝ)-k)*z) X
  have hn : 0 < n := card_pos.mpr hne
  have hk' : (k : ℝ) < c := by exact_mod_cast hk
  have h1 : 0 < ((c : ℝ)-k)*z := mul_pos (sub_pos.mpr hk') hz
  have hs : 0 < s := by
    unfold s
    linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  have hu : 0 < u := lt_min h1 (by unfold X; positivity)
  have hsu : s+u ≤ 1 := by
    unfold s
    linarith only [show u ≤ ((c : ℝ)-k)*z from min_le_left _ _]
  have hR (i) (_ : i ∈ F) : 0 ≤ R i := by unfold R; positivity
  have hi (i) (hi : i ∈ F) : R i ≤ u := by
    have hj : ((A.filter (fun y => i ∈ B y)).card : ℝ) ≤ (c : ℝ)-k := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast hcap i hi
    exact le_min (mul_le_mul_of_nonneg_right hj hz.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le A (fun y => i ∈ B y)) hz.le)
  have hM : (∑ x ∈ A, ((B x).card : ℝ)*z) = M := by
    unfold M m
    rw [Nat.cast_sum,sum_mul]
  have hcount : (∑ i ∈ F, R i) = M := by
    unfold R
    rw [ColoringPairs.count,← hM]
    exact sum_congr rfl fun x hx => by rw [inter_eq_right.mpr (hf _ hx)]
  have hmc : m ≤ t*(c-k) := by
    have hmp := sum_le_sum hcap
    rw [sum_const,smul_eq_mul,hcard] at hmp
    have he : ((∑ i ∈ F, (A.filter (fun x => i ∈ B x)).card : ℕ) : ℝ)*z = (m : ℝ)*z := by
      rw [Nat.cast_sum,sum_mul]
      exact hcount
    have hm : (∑ i ∈ F, (A.filter (fun x => i ∈ B x)).card) = m := by
      exact_mod_cast (mul_right_cancel₀ hz.ne' he)
    exact hm ▸ hmp
  have hrange (T : Finset (Fin q)) (hT : T ⊆ A) :
      2*T.card ≤ (∑ x ∈ T, (B x).card) ∧ (∑ x ∈ T, (B x).card) ≤ (t-1)*T.card := by
    have h₁ := sum_le_sum (f := fun _ => 2) (s := T) (fun x hx => (hb x (hT hx)).1)
    have h₂ := sum_le_sum (f := fun x => (B x).card) (g := fun _ => t-1) (s := T)
      (fun x hx => Nat.le_sub_one_of_lt (hb x (hT hx)).2)
    simpa [mul_comm] using And.intro h₁ h₂
  have hbounds := hrange _ (Subset.refl A)
  have hX : 0 ≤ X := by unfold X; positivity
  have hmX : n ≤ m/2 := by omega
  by_cases hlight : 4 ≤ t ∧ (∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) ∧
      ((∀ i ∈ F, 2*(t : ℝ)*R i ≤ 1) ∨ (t : ℝ)*(((c : ℝ)-k)*z) ≤ 1)
  · obtain ⟨ht,hcore,hlim⟩ := hlight
    have hfull (i) (h : i ∈ F) : (k : ℝ)*z+R i ≤ (s+R i)^t := by
      let e := (A.filter (fun y => i ∈ B y)).card
      have he : k+e ≤ c := by have := hcap i h; unfold e; omega
      have hv : (↑(k+e : ℕ) : ℝ)*z ≤ (1-((c : ℝ)-↑(k+e : ℕ))*z)^t := by
        rcases he.eq_or_lt with he|he
        · rw [he,sub_self,zero_mul,sub_zero,one_pow]
          exact hcz.le
        exact hcore _ he
      change (k : ℝ)*z+(e : ℝ)*z ≤ (s+(e : ℝ)*z)^t
      rw [Nat.cast_add,add_mul,show 1-((c : ℝ)-(k+e))*z = s+(e : ℝ)*z by unfold s; ring] at hv
      exact hv
    have hl := coloring_profile_sparse_rows A B F ht hcard hne hf hb hz hs
      (show 0 ≤ (k : ℝ)*z by positivity) (hcore k hk)
      (fun i h => (add_le_add_right (hi i h) s).trans hsu) (hlim.imp_right (by unfold s; simp)) hfull
    refine lt_of_le_of_lt (add_le_add (le_refl _) (sum_le_sum ?_)) hl
    intro x hx
    have hp : 0 ≤ p x := div_nonneg hz.le
      (prod_nonneg fun i hi => (add_pos_of_pos_of_nonneg hs (hR _ (hf x hx hi))).le)
    apply mul_le_of_le_one_right hp
    exact (ColoringPairs.anti (by positivity : 0 ≤
      ((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z)).trans
      (by simp [ColoringHarmonic.phi])
  have htest' := htest.resolve_right hlight
  rcases htest' k m hk (by omega) hmc with ⟨ht,hlim,hcore⟩|⟨j,D,Q,r,w,d,L,hj,hbound,hD,hpow,hB,hr,hw,hL,hbudget,ht⟩
  · exfalso
    refine hlight ⟨ht,hcore,?_⟩
    rcases hlim with h|h
    · left
      intro i hh
      refine le_trans ?_ h
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hi i hh).trans ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmX) hz.le))
    right
    simpa [s] using h
  have huj : u ≤ (j : ℝ)*z := by
    rcases hbound with h|h
    · apply le_trans (min_le_left _ _)
      apply mul_le_mul_of_nonneg_right _ hz.le
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast h
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hmX.trans h)) hz.le)
  have hDE := (ColoringRational.chord_comparison hs hz hj hD hpow).trans
    (coloring_profile_chord_monotone t hs hu huj (mul_nonneg (Nat.cast_nonneg _) hz.le))
  have h1 : 0 < 1+L*X := by positivity
  have hlow (T) (hT : T ⊆ F) : D ≤ ∏ i ∈ T, (s+R i) := by
    have hd := coloring_profile_row_product F R hs hu hR hi hsu T hT
    rw [hcard,hcount] at hd
    exact hDE.trans hd
  have hd := coloring_profile_spread_pair_dual A B F hf (fun x hx => (hb x hx).1)
    hs hz hsu hD hi (j*z) huj p (fun _ _ => rfl) (fun x hx => hlow _ (hf _ hx))
    (r/(1+L*X)) (w/(1+L*X)) (L*Q/(1+L*X)) (d/(1+L*X)) (div_nonneg hr h1.le) (div_nonneg hw h1.le)
  have hlocal (x) (hx : x ∈ A) :
      (B x).card + 2*(n-1) ≤ m ∧ m ≤ (B x).card + (t-1)*(n-1) := by
    have hm := hrange (A.erase x) (erase_subset _ _)
    rw [card_erase_of_mem hx] at hm
    unfold m n
    rw [← add_sum_erase A _ hx]
    exact ⟨Nat.add_le_add_left hm.1 _,Nat.add_le_add_left hm.2 _⟩
  dsimp only at hd
  rw [hcard,hM] at hd
  have hkD := div_le_div_of_nonneg_left (show 0 ≤ (k : ℝ)*z by positivity) hD (hlow _ (Subset.refl F))
  refine (add_le_add hkD (hd ?_)).trans_lt ?_
  · intro x hx a y hzy hya hab hint
    let b := (B x).card
    have hh := hlocal x hx
    have hXU : X ≤ min (((m/2 : ℕ) : ℝ)*z) ((M-((b : ℝ)-2)*z)/2) :=
      le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmX) hz.le)
        (coloring_profile_activity_ceiling hn hz hh.1)
    have haU := hab.trans ((min_le_right _ _).trans hXU)
    have htest' := ht b (hb x hx).1 (hb x hx).2 (by unfold b; omega)
      (hh.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmX 1)) _))
      a y hzy hya (hab.trans huj) haU hint
    have hpos : 0 < max D ((ColoringSpread.W s a t b M (j*z))^b) := hD.trans_le (le_max_left _ _)
    refine (ColoringTilt.point hs (hz.trans_le (hzy.trans hya)) hpos le_rfl hL
      (hb x hx).1 hya hX hXU htest').trans ?_
    exact le_of_eq (by unfold X b n; ring)
  · have hpay := coloring_profile_tilt_spend hL hX hbudget
    change Q ≤ 1 - (k : ℝ)*z/D at hB
    change _ + (r/(1+L*X)*t + w/(1+L*X)*((t : ℝ)*(t-1 : ℝ)) + L*Q/(1+L*X)*X + d/(1+L*X)*M) < 1
    unfold M at *
    linarith only [hB,hpay]
