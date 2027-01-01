import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_trace_truncation

Topic: combinatorics   Node: 89db8eb7f019

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

For a finite product of input letters and independent auxiliary letters, use a common random seed to transform each pair. Assume the displayed one-coordinate covariance bound with coefficients e and L and L ≤ e r. Then for sufficiently small mean of an envelope F, any event density E supported where F equals one, obeying the specified conditional bounds upon dropping one of at most r fixed coordinates and bounded by the average transformed test g, has mean at most e times the sum of five times the mean of F and three times the output second moment of g. The threshold depends only on e, L, r and the conditional coefficient K.
-/

open Finset
open scoped BigOperators

namespace UFans
noncomputable section

variable {ι A B C D : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]

-- Average all the colours except the one at i.
private def fanCell (i : ι) (h : (ι → B) → ℝ) (b : B) : ℝ :=
  𝔼 y, h (Function.update y i b)

private lemma fan_mean (i : ι) (h : (ι → B) → ℝ) :
    (𝔼 b, fanCell i h b) = 𝔼 y, h y := by
  unfold fanCell
  rw [expect_comm]
  exact avupd i h

private lemma fan_left (i : ι) (h : (ι → B) → ℝ) (z : ℝ) :
    (𝔼 b, z * fanCell i h b) = 𝔼 y, z * h y := by
  rw [← mul_expect, fan_mean, mul_expect]

private lemma fan_jensen (i : ι) (h : (ι → B) → ℝ) :
    (𝔼 b, (fanCell i h b)^2) ≤ 𝔼 y, (h y)^2 := by
  calc
    _ ≤ 𝔼 b, 𝔼 y, (h (Function.update y i b))^2 := by
      refine expect_le_expect fun b _ => ?_
      unfold fanCell
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun y => h (Function.update y i b)) (fun _ => (1 : ℝ))
    _ = _ := by
      rw [expect_comm]
      exact avupd i (fun y => (h y)^2)

private lemma fan_singleton (i : ι) (h : (ι → B) → ℝ) (y : ι → B) :
    Coord h {i} y = fanCell i h (y i) - 𝔼 z, h z := by
  have hs : ({i} : Finset ι).powerset = {∅, {i}} := by
    ext T
    simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
  have h₀ : Coord h ∅ y = 𝔼 z, h z := by
    have mix₀ (z : ι → B) : mix ∅ y z = z := by funext j; simp [mix]
    simp [Coord,pin,mix₀]
  have h₁ : pin {i} h y = fanCell i h (y i) := by
    unfold pin fanCell
    refine expect_congr rfl fun z _ => congrArg h ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix]
    · simp [mix, hj, Function.update_of_ne hj]
  have hp := parts h {i} y
  rw [hs, sum_insert (by simp), sum_singleton, h₀, h₁] at hp
  linarith only [hp]

-- The variance charged by Cost is exactly a singleton term in the colour decomposition.
private lemma fan_variance (i : ι) (h : (ι → B) → ℝ) :
    (𝔼 b, (fanCell i h b - 𝔼 c, fanCell i h c)^2) =
      𝔼 y, (Coord h {i} y)^2 := by
  rw [← avupd i (fun y => (Coord h {i} y)^2)]
  simp only [fan_mean, fan_singleton, Function.update_self, Fintype.expect_const]

private lemma fan_bessel (S : Finset ι) (h : (ι → B) → ℝ) :
    (∑ i ∈ S, 𝔼 y, (Coord h {i} y)^2) ≤ 𝔼 y, (h y)^2 := by
  calc
    _ = ∑ T ∈ S.image (fun i => ({i} : Finset ι)), 𝔼 y, (Coord h T y)^2 := by
      rw [sum_image Finset.singleton_injective.injOn]
    _ ≤ ∑ T : Finset ι, 𝔼 y, (Coord h T y)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        expect_nonneg fun _ _ => sq_nonneg _
    _ = _ := parseval h

private def fanOut (Y : D → A → B → C) (g : D → (ι → C) → ℝ) (s : D)
    (x : ι → A) (y : ι → B) : ℝ :=
  g s (fun j => Y s (x j) (y j))

variable {e L : ℝ} {Y : D → A → B → C}

-- At fixed x, resample x i and all the colours. The averaged test w only sees
-- s and the output letter at i, so the one-coordinate hypothesis applies.
private lemma fan_point (ce : Cost Y e L) (he : 0 < e) (i : ι)
    (f : (ι → A) → ℝ) (g : D → (ι → C) → ℝ) (x : ι → A)
    (hf : (𝔼 a, f (Function.update x i a)) = 0) :
    (𝔼 s, 𝔼 a, 𝔼 y, f (Function.update x i a) * fanOut Y g s (Function.update x i a) y) ≤
      e * ((𝔼 a, (f (Function.update x i a))^2) +
        (𝔼 s, 𝔼 a, 𝔼 y, (fanOut Y g s (Function.update x i a) y)^2)) +
      L * (𝔼 s, 𝔼 a, 𝔼 y, (Coord (fanOut Y g s (Function.update x i a)) {i} y)^2) := by
  let w (s : D) (z : C) := 𝔼 y : ι → B, g s (Function.update (fun j => Y s (x j) (y j)) i z)
  have repl (s : D) (a : A) (b : B) :
      w s (Y s a b) = fanCell i (fanOut Y g s (Function.update x i a)) b := by
    unfold w fanCell fanOut
    refine expect_congr rfl fun y _ => congrArg (g s) ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  have h := ce (fun a => f (Function.update x i a)) hf w
  simp only [repl, fan_left, fan_variance] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) he.le) le_rfl)
  exact expect_le_expect fun s _ => expect_le_expect fun a _ =>
    fan_jensen i (fanOut Y g s (Function.update x i a))

private lemma fan_collapse (i : ι) (P : D → (ι → A) → ℝ) :
    (𝔼 x, 𝔼 s, 𝔼 a, P s (Function.update x i a)) = 𝔼 s, 𝔼 x, P s x := by
  rw [expect_comm]
  exact expect_congr rfl fun s _ => avupd i (P s)

private lemma fan_average (i : ι) (P : D → (ι → A) → ℝ) (F : (ι → A) → ℝ)
    (G V : D → (ι → A) → ℝ)
    (h : ∀ x, (𝔼 s, 𝔼 a, P s (Function.update x i a)) ≤
      e * ((𝔼 a, F (Function.update x i a)) + (𝔼 s, 𝔼 a, G s (Function.update x i a))) +
      L * (𝔼 s, 𝔼 a, V s (Function.update x i a))) :
    (𝔼 s, 𝔼 x, P s x) ≤ e * ((𝔼 x, F x) + (𝔼 s, 𝔼 x, G s x)) + L * (𝔼 s, 𝔼 x, V s x) := by
  have ha := expect_le_expect (s := univ) (fun x _ => h x)
  rw [fan_collapse i P, expect_add_distrib, ← mul_expect, expect_add_distrib,
    avupd i F, fan_collapse i G, ← mul_expect, fan_collapse i V] at ha
  exact ha

/-- In a clean sector, each active coordinate gives the same correlation bound
with its own variance cost. Their costs together use at most the test energy. -/
lemma high_sector {r : ℕ} (ce : Cost Y e L) (he : 0 < e) (hl : 0 ≤ L)
    (hr : L ≤ e*r) (S : Finset ι) (hs : r < S.card) (f : (ι → A) → ℝ)
    (hf : Clean S f) (g : D → (ι → C) → ℝ) :
    (𝔼 s, 𝔼 x, 𝔼 b : ι → B, f x * g s (fun i => Y s (x i) (b i))) ≤
      2*e * ((𝔼 x, (f x)^2) +
        (𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B, (g s (fun i => Y s (x i) (b i)))^2)) := by
  let H := fanOut Y g
  let P (s : D) (x : ι → A) := 𝔼 y, f x * H s x y
  let F (x : ι → A) := (f x)^2
  let G (s : D) (x : ι → A) := 𝔼 y, (H s x y)^2
  let V (i : ι) (s : D) (x : ι → A) := 𝔼 y, (Coord (H s x) {i} y)^2
  let R := 𝔼 s, 𝔼 x, P s x
  let U := (𝔼 x, F x) + (𝔼 s, 𝔼 x, G s x)
  let W (i : ι) := 𝔼 s, 𝔼 x, V i s x
  have each (i : ι) (hi : i ∈ S) : R ≤ e * U + L * W i :=
    fan_average (e := e) (L := L) i P F G (V i) fun x => fan_point ce he i f g x (hf.2 i hi x)
  have budget : (∑ i ∈ S, W i) ≤ U := by
    have hF : 0 ≤ 𝔼 x, F x := expect_nonneg fun _ _ => sq_nonneg _
    refine le_trans ?_ (le_add_of_nonneg_left hF : (𝔼 s, 𝔼 x, G s x) ≤ U)
    unfold W V G
    simp only [← expect_sum_comm]
    exact expect_le_expect fun s _ => expect_le_expect fun x _ => by rw [expect_sum_comm]; exact fan_bessel S (H s x)
  have un : 0 ≤ U := add_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
  have hL : L ≤ e * (S.card : ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.le) he.le)
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast (Nat.zero_le r).trans_lt hs
  have summed := sum_le_sum each
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at summed
  change R ≤ 2*e * U
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (S.card : ℝ) * (e * U) + L * ∑ i ∈ S, W i := by rw [mul_left_comm]; exact summed
    _ ≤ (S.card : ℝ) * (e * U) + (e * S.card) * U :=
      add_le_add le_rfl ((mul_le_mul_of_nonneg_left budget hl).trans
        (mul_le_mul_of_nonneg_right hL un))
    _ = _ := by ring

end
end UFans

open Finset
open scoped BigOperators

namespace UFans
noncomputable section
variable {ι A B C D : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]

private lemma fan_joint (Q : (ι → A) → (ι → B) → ℝ) :
    (𝔼 x, 𝔼 b, Q x b) =
      𝔼 z : ι → A × B, Q (fun i => (z i).1) (fun i => (z i).2) := by
  let p := Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => B)
  calc
    _ = 𝔼 z : (ι → A) × (ι → B), Q z.1 z.2 :=
      (eprod (fun z : (ι → A) × (ι → B) => Q z.1 z.2)).symm
    _ = _ := Fintype.expect_equiv p.symm _ _ (fun _ => rfl)

private lemma fan_clean_left {S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f) :
    Clean S (fun z : ι → A × B => f (fun i => (z i).1)) := by
  constructor
  · intro x y
    have hm : (fun i => (mix S x y i).1) =
        mix S (fun i => (x i).1) (fun i => (y i).1) := by
      funext i
      by_cases hi : i ∈ S <;> simp [mix, hi]
    simp only [hm, hf.1]
  intro i hi x
  have hu (a : A) (b : B) :
      (fun j => (Function.update x i (a,b) j).1) = Function.update (fun j => (x j).1) i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hj]
  rw [eprod]
  simp only [hu, Fintype.expect_const, hf.2 i hi]

private lemma fan_keep {S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f)
    (g : (ι → A) → ℝ) :
    (𝔼 x, f x * g x) = 𝔼 x, f x * Coord g S x := by
  calc
    _ = 𝔼 x, f x * ∑ T, Coord g T x := by simp only [split]
    _ = _ := by
      simp only [mul_sum, expect_sum_comm]
      exact sum_eq_single_of_mem S (mem_univ _) fun T _ h => ortho hf (clean g T) h.symm

-- Project the test using the induced output distribution. This is still a
-- function of the output alone, even when different pairs give the same letter.
private def fanJet (Y : A → B → C) (g : (ι → C) → ℝ) (S : Finset ι) (u : ι → C) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card) *
    (𝔼 z : ι → A × B, g (mix T u (fun i => Y (z i).1 (z i).2)))

private lemma fan_jet_eq (Y : A → B → C) (g : (ι → C) → ℝ) (S : Finset ι)
    (z : ι → A × B) :
    fanJet Y g S (fun i => Y (z i).1 (z i).2) =
      Coord (fun t : ι → A × B => g (fun i => Y (t i).1 (t i).2)) S z := by
  unfold fanJet Coord pin
  refine sum_congr rfl ?_
  intro T _
  congr 1
  refine expect_congr rfl fun t _ => congrArg g ?_
  funext i
  by_cases hi : i ∈ T <;> simp [mix, hi]

private lemma fan_joint_corr (Y : A → B → C) (g : (ι → C) → ℝ)
    {S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f) :
    (𝔼 x, 𝔼 b : ι → B, f x * g (fun i => Y (x i) (b i))) =
      𝔼 x, 𝔼 b : ι → B, f x * fanJet Y g S (fun i => Y (x i) (b i)) := by
  rw [fan_joint, fan_joint]
  simp only [fan_jet_eq]
  exact fan_keep (fan_clean_left (B := B) hf)
    (fun z : ι → A × B => g (fun i => Y (z i).1 (z i).2))

private lemma fan_joint_energy (Y : A → B → C) (g : (ι → C) → ℝ) :
    (∑ S, 𝔼 x : ι → A, 𝔼 b : ι → B, (fanJet Y g S (fun i => Y (x i) (b i)))^2) =
      𝔼 x : ι → A, 𝔼 b : ι → B, (g (fun i => Y (x i) (b i)))^2 := by
  simp only [fan_joint, fan_jet_eq]
  exact parseval (fun z : ι → A × B => g (fun i => Y (z i).1 (z i).2))

private lemma fan_high_sum (r : ℕ) (f : (ι → A) → ℝ) (x : ι → A) :
    f x - Low r f x = ∑ S ∈ univ.filter (fun S : Finset ι => r < S.card), Coord f S x := by
  apply sub_eq_iff_eq_add.mpr
  have h := sum_filter_add_sum_filter_not univ (fun S : Finset ι => r < S.card)
    (fun S => Coord f S x)
  simpa only [Low, not_lt, split] using h.symm

/-- A one-coordinate bound with a colour variance cost controls all sectors
above degree r. The projections on the test side use the joint input letters. -/
theorem high {e L : ℝ} {r : ℕ} {Y : D → A → B → C} (ce : Cost Y e L)
    (he : 0 < e) (hl : 0 ≤ L) (hr : L ≤ e*r)
    (f : (ι → A) → ℝ) (g : D → (ι → C) → ℝ) :
    (𝔼 s, 𝔼 x, 𝔼 b : ι → B, (f x - Low r f x) * g s (fun i => Y s (x i) (b i))) ≤
      2*e * ((𝔼 x, (f x)^2) +
        (𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B, (g s (fun i => Y s (x i) (b i)))^2)) := by
  let T := univ.filter (fun S : Finset ι => r < S.card)
  let K (S : Finset ι) (s : D) := fanJet (Y s) (g s) S
  let F (S : Finset ι) := 𝔼 x, (Coord f S x)^2
  let G (S : Finset ι) := 𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B,
    (K S s (fun i => Y s (x i) (b i)))^2
  have each (S : Finset ι) (hS : S ∈ T) :
      (𝔼 s, 𝔼 x, 𝔼 b : ι → B, Coord f S x * g s (fun i => Y s (x i) (b i))) ≤
        2*e * (F S + G S) := by
    refine le_trans (le_of_eq ?_) (high_sector ce he hl hr S (mem_filter.mp hS).2
      (Coord f S) (clean f S) (K S))
    exact expect_congr rfl fun s _ => fan_joint_corr (Y s) (g s) (clean f S)
  have eF : (∑ S, F S) = 𝔼 x, (f x)^2 := parseval f
  have eG : (∑ S, G S) =
      𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B, (g s (fun i => Y s (x i) (b i)))^2 := by
    unfold G K
    rw [← expect_sum_comm]
    exact expect_congr rfl fun s _ => fan_joint_energy (Y s) (g s)
  calc
    _ = ∑ S ∈ T, 𝔼 s, 𝔼 x, 𝔼 b : ι → B, Coord f S x * g s (fun i => Y s (x i) (b i)) := by
      simp only [fan_high_sum, T, sum_mul, expect_sum_comm]
    _ ≤ ∑ S ∈ T, 2*e * (F S + G S) := sum_le_sum each
    _ ≤ ∑ S, 2*e * (F S + G S) := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => ?_
      unfold F G
      exact mul_nonneg (by positivity) (add_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by rw [← mul_sum, sum_add_distrib, eF, eG]

end
end UFans

namespace UFans
open Finset
open scoped BigOperators Classical
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

def Bounded (r : ℕ) (b : ℝ) (F : (ι → A) → ℝ) (x : ι → A) : Prop :=
  ∀ S : Finset ι, S.card ≤ r → |Coord F S x| ≤ b

def Move (r : ℕ) (C a : ℝ) (F E : (ι → A) → ℝ) : Prop :=
  ∀ S : Finset ι, 0 < S.card → S.card ≤ r → ∀ x, ∃ T ⊆ S,
    T.card < S.card ∧ pin S E x ≤ C * pin T F x + a

lemma pin_bd {F : (ι → A) → ℝ} {x : ι → A} {r : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hx : Bounded r b F x) {S : Finset ι} (hs : S.card ≤ r) :
    pin S F x ≤ 2^r * b := by
  rw [← parts F S x]
  calc
    _ ≤ ∑ _T ∈ S.powerset, b := sum_le_sum fun T ht =>
      (le_abs_self _).trans (hx T ((card_le_card (mem_powerset.mp ht)).trans hs))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hb

lemma trim_step (F E : (ι → A) → ℝ) {r : ℕ} {C a b t q : ℝ}
    (ef : ∀ x, 0 ≤ E x ∧ E x ≤ F x ∧ F x ≤ 1)
    (hC : 0 ≤ C) (ht : 0 < t) (hb : 0 ≤ b) (hbt : b ≤ t)
    (hq : 0 < q) (pay : C * (2^r * b) + a ≤ q * t^2)
    (mv : Move (r+1) C a F E) :
    (𝔼 x, if Bounded (r+1) t F x then 0 else E x) ≤
    (𝔼 x, if Bounded r b F x then 0 else E x) + q * (𝔼 x, F x) := by
  let D (S : Finset ι) (x : ι → A) := if S.card = r+1 ∧ t < |Coord F S x| ∧
      pin S E x ≤ q*t^2 then (1 : ℝ) else 0
  have stable (S : Finset ι) (x y : ι → A) : D S (mix S x y) = D S x := by
    unfold D
    rw [(clean F S).1, pin_stable (Subset.refl _)]
  have nn (x : ι → A) (S : Finset ι) : 0 ≤ E x * D S x :=
    mul_nonneg (ef x).1 (by unfold D; split_ifs <;> norm_num)
  have point (x : ι → A) :
      (if Bounded (r+1) t F x then 0 else E x) ≤
      (if Bounded r b F x then 0 else E x) + ∑ S, E x * D S x := by
    by_cases ok : Bounded (r+1) t F x
    · rw [if_pos ok]
      exact add_nonneg (by split_ifs; exact le_rfl; exact (ef x).1) (sum_nonneg fun S _ => nn x S)
    rw [if_neg ok]
    split_ifs with bx
    · unfold Bounded at ok
      push Not at ok
      obtain ⟨S,hs,bad⟩ := ok
      have n : ¬ S.card ≤ r := fun h => ((bx S h).trans hbt).not_gt bad
      obtain ⟨T,_,lt,less⟩ := mv S (by omega) hs x
      have charge := (less.trans (add_le_add
        (mul_le_mul_of_nonneg_left (pin_bd hb bx (S := T) (by omega)) hC) le_rfl)).trans pay
      have one : D S x = 1 := if_pos ⟨by omega,bad,charge⟩
      rw [zero_add]
      have h := single_le_sum (f := fun W => E x * D W x) (fun W _ => nn x W) (mem_univ S)
      simpa only [one,mul_one] using h
    exact le_add_of_nonneg_right (sum_nonneg fun S _ => nn x S)
  have cost (S : Finset ι) : (𝔼 x, E x * D S x) ≤ q * (𝔼 x, (Coord F S x)^2) := by
    rw [← pin_sub S (f := E) (stable S), mul_expect]
    apply expect_le_expect
    intro x _
    unfold D
    split_ifs with h
    · rw [mul_one]
      exact h.2.2.trans (mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ ht.le h.2.1.le 2) hq.le)
    rw [mul_zero]
    positivity
  have tot := sum_le_sum (s := univ) (fun S _ => cost S)
  rw [← mul_sum, parseval] at tot
  have ff : (𝔼 x, (F x)^2) ≤ 𝔼 x, F x := expect_le_expect fun x _ =>
    pow_le_of_le_one ((ef x).1.trans (ef x).2.1) (ef x).2.2 (by decide)
  have av := expect_le_expect (s := univ) fun x _ => point x
  rw [expect_add_distrib, expect_sum_comm] at av
  exact av.trans (add_le_add le_rfl (tot.trans (mul_le_mul_of_nonneg_left ff hq.le)))

lemma trim (r : ℕ) {C t q : ℝ} (hc : 0 < C) (ht : 0 < t) (hq : 0 < q) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      (F E : (ι → A) → ℝ), (∀ x, 0 ≤ E x ∧ E x ≤ F x ∧ F x ≤ 1) →
      (𝔼 x, F x) ≤ a → Move r C a F E →
      (𝔼 x, if Bounded r t F x then 0 else E x) ≤ q * (𝔼 x, F x) := by
  induction r generalizing t q with
  | zero =>
    refine ⟨t,ht,?_⟩
    intro ι A _ _ _ _ F E ef small _
    have fn := expect_nonneg (s := univ) (f := F) fun x _ => (ef x).1.trans (ef x).2.1
    have ok (x : ι → A) : Bounded 0 t F x := by
      intro S hs
      have empty : S = ∅ := card_eq_zero.mp (by omega)
      have e (z : ι → A) : mix ∅ x z = z := by funext i; simp [mix]
      simpa [empty,Coord,pin,e,abs_of_nonneg fn] using small
    simp only [if_pos (ok _), Fintype.expect_const]
    exact mul_nonneg hq.le fn
  | succ r ih =>
    let b := min t ((q/4*t^2)/(C*2^r))
    have bp : 0 < b := by unfold b; positivity
    obtain ⟨a,ap,ind⟩ := ih bp (half_pos hq)
    refine ⟨min a (q/4*t^2), by positivity,?_⟩
    intro ι A _ _ _ _ F E ef small mv
    have recm : Move r C a F E := by
      intro S ps sr x
      obtain ⟨T,ts,lt,h⟩ := mv S ps (by omega) x
      exact ⟨T,ts,lt,h.trans (add_le_add le_rfl (min_le_left _ _))⟩
    have total := ind F E ef (small.trans (min_le_left _ _)) recm
    have pay : C * (2^r * b) + min a (q/4*t^2) ≤ q/2 * t^2 := by
      have h : C * 2^r * b ≤ q/4*t^2 := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity : 0 < C * 2^r)).mp (min_le_right _ _)
      linarith only [h,min_le_right a (q/4*t^2)]
    have red := trim_step F E ef hc.le ht bp.le (min_le_left _ _) (half_pos hq) pay mv
    exact red.trans ((add_le_add total le_rfl).trans (by linarith))
end
end UFans

namespace UFans
open Finset
open scoped BigOperators Classical
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

lemma left_energy (r : ℕ) (f : (ι → A) → ℝ) :
    (𝔼 x, f x * Low r f x) = 𝔼 x, (Low r f x)^2 := by
  let D := univ.filter (fun S : Finset ι => S.card ≤ r)
  have eq (S : Finset ι) : (𝔼 x, f x * Coord f S x) = 𝔼 x, (Coord f S x)^2 := by
    calc
      _ = 𝔼 x, (∑ T, Coord f T x) * Coord f S x := by simp only [UFans.split]
      _ = _ := by
        simp only [sum_mul, expect_sum_comm, sq]
        exact sum_eq_single_of_mem S (mem_univ S) (fun T _ h => ortho (clean f T) (clean f S) h)
  change (𝔼 x, f x * (∑ S ∈ D, Coord f S x)) = _
  simp only [mul_sum, expect_sum_comm, eq]
  exact (orthsum _ (clean f) D).symm

lemma mgate {p u a : ℝ} (hp : 0 ≤ p) (pp : p ≤ 1) (ha : 0 < a) :
    a^3 * (p*u) ≤ a^4 * p + u^4 := by
  rcases le_total u a with h|h
  · have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp) (pow_nonneg ha.le 3)
    linarith only [w,show 0 ≤ u^4 by positivity]
  · have up := ha.le.trans h
    have m : a^3 * (p*u) ≤ u^3 * (1*u) := mul_le_mul (pow_le_pow_left₀ ha.le h _)
      (mul_le_mul_of_nonneg_right pp up) (mul_nonneg hp up) (by positivity)
    linarith only [m, mul_nonneg (pow_nonneg ha.le 4) hp]

lemma small_low {r : ℕ} {f : (ι → A) → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ S : Finset ι, S.card ≤ r → ∀ x, pin S f x ≤ a^4/1152^r) :
    (𝔼 x, (Low r f x)^2) ≤ 2*a*(𝔼 x, f x) := by
  have h := ulam_trace_fourth r f _ (by positivity) hf hg
  have m := expect_le_expect (s := univ) (fun x _ => mgate (u := Low r f x) (hf x).1 (hf x).2 ha)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, left_energy] at m
  have z : (1152:ℝ)^r * (a^4/1152^r) = a^4 := by field_simp
  rw [z] at h
  apply le_of_mul_le_mul_left _ (show 0 < a^3 by positivity)
  linarith only [h,m]

lemma prep (r : ℕ) {C e : ℝ} (hc : 0 < C) (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      (F E : (ι → A) → ℝ), (∀ x, 0 ≤ E x ∧ E x ≤ F x ∧ F x ≤ 1) →
      (𝔼 x, F x) ≤ a → Move r C a F E → (∀ x, F x * E x = E x) →
      ∃ f : (ι → A) → ℝ, (∀ x, 0 ≤ f x) ∧ (𝔼 x, (f x)^2) ≤ (𝔼 x, F x) ∧
        (𝔼 x, (Low r f x)^2) ≤ 2*e^2*(𝔼 x, F x) ∧
        (𝔼 x, (1-f x)*E x) ≤ e*(𝔼 x, F x) := by
  let δ := (e^2)^4 / 1152^r
  let t := δ / 2^r
  have tp : 0 < t := by unfold t δ; positivity
  obtain ⟨a,ha,red⟩ := trim r hc tp he
  refine ⟨a,ha,?_⟩
  intro ι A _ _ _ _ F E ef small mv unit
  let u (x : ι → A) := if Bounded r t F x then F x else 0
  have hu (x) : 0 ≤ u x ∧ u x ≤ F x := by
    have n := (ef x).1.trans (ef x).2.1
    unfold u
    split_ifs
    · exact ⟨n,le_rfl⟩
    · exact ⟨le_rfl,n⟩
  have sm (S : Finset ι) (hs : S.card ≤ r) (x) : pin S u x ≤ (e^2)^4/1152^r := by
    by_cases hit : ∃ y, Bounded r t F (mix S x y)
    · obtain ⟨y,hy⟩ := hit
      have m := pin_bd tp.le hy hs
      rw [pin_stable (Subset.refl _)] at m
      have eq : 2^r*t = δ := by unfold t; field_simp
      rw [eq] at m
      exact le_trans (expect_le_expect (fun z _ => (hu (mix S x z)).2)) m
    push Not at hit
    unfold pin u
    simp only [if_neg (hit _), Fintype.expect_const]
    positivity
  have range (x) : 0 ≤ u x ∧ u x ≤ 1 := ⟨(hu x).1,(hu x).2.trans (ef x).2.2⟩
  refine ⟨u, fun x => (hu x).1, expect_le_expect fun x _ => ?_, ?_, ?_⟩
  · exact (pow_le_of_le_one (range x).1 (range x).2 (by decide)).trans (hu x).2
  · exact (small_low (show 0 < e^2 by positivity) range sm).trans
      (mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => (hu x).2) (by positivity))
  · refine le_trans ?_ (red F E ef small mv)
    apply expect_le_expect
    intro x _
    unfold u
    split_ifs
    · linarith only [unit x]
    simp


variable {B C D : Type} [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]

lemma from_low {e : ℝ} (he : 0 < e) {r : ℕ} {Y : D → A → B → C} (f : (ι → A) → ℝ)
    (g : D → (ι → C) → ℝ) {h : ℝ}
    (hL : (𝔼 x, (Low r f x)^2) ≤ 2*e^2*h) :
    (𝔼 s, 𝔼 x, 𝔼 b : ι → B, Low r f x * g s (fun i => Y s (x i) (b i))) ≤
    2*e*h + e * (𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B, (g s (fun i => Y s (x i) (b i)))^2) := by
  have scalar (u v : ℝ) : e * (u*v) ≤ u^2+e^2*v^2 := by
    nlinarith only [sq_nonneg (u-e*v),sq_nonneg u,sq_nonneg (e*v)]
  have a := expect_le_expect (s := univ) fun s _ =>
    expect_le_expect (s := univ) fun x _ => expect_le_expect (s := (univ : Finset (ι → B))) fun b _ =>
      scalar (Low r f x) (g s (fun i => Y s (x i) (b i)))
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at a
  simp only [← mul_expect]
  apply le_of_mul_le_mul_left _ he
  linarith only [a,hL]

end
end UFans

open UFans Finset
open scoped BigOperators

theorem ulam_trace_truncation {e L K : ℝ} {r : ℕ}
    (he : 0 < e) (hl : 0 ≤ L) (hr : L ≤ e*r) (hk : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ι A B C D : Type} [Fintype ι] [DecidableEq ι]
      [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
      (Y : D → A → B → C), Cost Y e L →
      ∀ (F E : (ι → A) → ℝ) (g : D → (ι → C) → ℝ),
      (∀ x, 0 ≤ E x ∧ E x ≤ F x ∧ F x ≤ 1) → (∀ x, F x * E x = E x) →
      (𝔼 x, F x) ≤ a → Move r K a F E →
      (∀ x, E x ≤ 𝔼 s, 𝔼 b : ι → B, g s (fun i => Y s (x i) (b i))) →
      (𝔼 x, E x) ≤ 5*e * (𝔼 x, F x) +
        3*e * (𝔼 s, 𝔼 x : ι → A, 𝔼 b : ι → B, (g s (fun i => Y s (x i) (b i)))^2) := by
  obtain ⟨a,ap,reduce⟩ := prep r hk he
  refine ⟨a,ap,?_⟩
  intro ι A B C D _ _ _ _ _ _ _ _ Y cost F E g ef unit small mv cert
  obtain ⟨f,fn,f2,lo,loss⟩ := reduce F E ef small mv unit
  have h := high cost he hl hr f g
  have l := from_low (Y := Y) he f g lo
  have approx : (𝔼 x, f x * E x) ≤ 𝔼 s, 𝔼 x, 𝔼 b : ι → B,
      f x * g s (fun i => Y s (x i) (b i)) := by
    rw [expect_comm (univ : Finset D)]
    apply expect_le_expect
    intro x _
    simp only [← mul_expect]
    exact mul_le_mul_of_nonneg_left (cert x) (fn x)
  simp only [sub_mul,one_mul,expect_sub_distrib] at h loss
  linarith only [approx,h,l,loss,mul_le_mul_of_nonneg_left f2 he.le]
