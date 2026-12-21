import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerPairDual
import AFTD.Kb.Tcs.ColoringProfileRowProduct
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.M

/-!
# coloring_profile_integer_residual

Topic: information   Node: 4127a9d40c32

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let A be a nonempty finite set of residual letters with supports B(x) in t rows, 2≤|B(x)|<t. Let k<c with at most c−k letters of A in any row, z>0 and cz<1. Assume the scalar dual test coloring_profile_integer_dual_test t c z. Put s=1−(c−k)z and R(i)=z times the number of letters in row i. The price p(x) is z divided by the product of s+R over its support. Then kz divided by the product over all rows plus the sum over A of p(x) times φ of the total price on disjoint supports is less than one, where φ(v)=(1−exp(−v))/v for v>0 and 1 otherwise.
-/

def coloring_profile_integer_dual_test (t c : ℕ) (z : ℝ) : Prop :=
  ∀ k n m : ℕ, k < c → 1 ≤ n → 2*n ≤ m → m ≤ (t-1)*n → m ≤ t*(c-k) →
    let s := 1-((c : ℝ)-k)*z
    let X := (n : ℝ)*z
    let M := (m : ℝ)*z
    let u := min (((c : ℝ)-k)*z) X
    let D := Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+u)-Real.log s)/u))
    ∃ r w l d : ℝ, 0 ≤ r ∧ 0 ≤ w ∧
      (k : ℝ)*z/D + r*t + w*((t : ℝ)*(t-1 : ℝ)) + l*X + d*M < 1 ∧
      ∀ b : ℕ, 2 ≤ b → b < t → b + 2*(n-1) ≤ m → m ≤ b+(t-1)*(n-1) →
        ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ u → (b = 2 → ∃ j : ℕ, y = j*z) →
          min (ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) / (s+a)^b) (min (1/(ColoringInteger.W s z a)^b) (1/D)) ≤
            r*(b/a) + w*((b : ℝ)*(b-1 : ℝ)/y) + l + d*b

open Finset in
theorem coloring_profile_integer_residual
    {q t c k : ℕ} (A : Finset (Fin q)) (B : Fin q → Finset (Finset (Fin q)))
    (F : Finset (Finset (Fin q))) (hcard : F.card = t)
    (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card ∧ (B x).card < t)
    (hk : k < c) (hne : A.Nonempty)
    (hcap : ∀ i ∈ F, (A.filter (fun y => i ∈ B y)).card ≤ c-k)
    {z : ℝ} (hz : 0 < z) (hcz : c*z < 1)
    (htest : coloring_profile_integer_dual_test t c z) :
    let s := 1-((c : ℝ)-k)*z
    let R (I) := ((A.filter (fun x => I ∈ B x)).card : ℝ)*z
    let p (x) := z / ∏ i ∈ B x, (s+R i)
    (k : ℝ)*z/(∏ i ∈ F, (s+R i)) + (∑ x ∈ A, p x * ColoringHarmonic.phi
      (∑ y ∈ A.filter (fun y => Disjoint (B x) (B y)), p y)) < 1 := by
  intro s R p
  let n := A.card
  let m := ∑ x ∈ A, (B x).card
  let X := (n : ℝ)*z
  let M := (m : ℝ)*z
  let u := min (((c : ℝ)-k)*z) X
  let D := Real.exp ((t : ℝ)*Real.log s + M*((Real.log (s+u)-Real.log s)/u))
  have hD : 0 < D := Real.exp_pos _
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
  obtain ⟨r,w,l,d,hr,hw,hlt,ht⟩ := htest k n m hk hn hbounds.1 hbounds.2 hmc
  have hlow (T) (hT : T ⊆ F) : D ≤ ∏ i ∈ T, (s+R i) := by
    have hd := coloring_profile_row_product F R hs hu hR hi hsu T hT
    rw [hcard,hcount] at hd
    exact hd
  have hp (x) (hx : x ∈ A) : z ≤ p x := by
    apply (le_div_iff₀ (hD.trans_le (hlow _ (hf x hx)))).mpr
    apply mul_le_of_le_one_right hz.le
    apply prod_le_one (fun i h => (add_pos_of_pos_of_nonneg hs (hR _ (hf x hx h))).le)
    exact fun i h => (add_le_add_right (hi _ (hf x hx h)) s).trans hsu
  have hd := coloring_profile_integer_pair_dual A B F hf (fun x hx => (hb x hx).1)
    hs hz hsu hD hi p hp (fun _ _ => rfl) (fun x hx => hlow _ (hf _ hx)) r w l d hr hw
  have hlocal (x) (hx : x ∈ A) :
      (B x).card + 2*(n-1) ≤ m ∧ m ≤ (B x).card + (t-1)*(n-1) := by
    have hm := hrange (A.erase x) (erase_subset _ _)
    rw [card_erase_of_mem hx] at hm
    unfold m n
    rw [← add_sum_erase A _ hx]
    exact ⟨Nat.add_le_add_left hm.1 _,Nat.add_le_add_left hm.2 _⟩
  dsimp only at hd ht hlt
  have hbnd := hd (fun x hx => ht _ (hb x hx).1 (hb x hx).2 (hlocal x hx).1 (hlocal x hx).2)
  rw [hcard,hM] at hbnd
  have hkD := div_le_div_of_nonneg_left (show 0 ≤ (k : ℝ)*z by positivity) hD (hlow _ (Subset.refl F))
  exact (add_le_add hkD hbnd).trans_lt (by
    change (k : ℝ)*z/D + (r*t+w*((t : ℝ)*(t-1 : ℝ))+l*X+d*M) < 1
    change (k : ℝ)*z/D + r*t+w*((t : ℝ)*(t-1 : ℝ))+l*X+d*M < 1 at hlt
    linarith only [hlt])
