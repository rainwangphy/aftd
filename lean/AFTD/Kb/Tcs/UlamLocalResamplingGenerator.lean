import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_local_resampling_generator

Topic: combinatorics   Node: c2aaf3667efc

Provenance: helper lemma. IN-3959, OP-4544. Toward ulam_three_bounded_cover via ulam_three_regular_slices. Finite product argument in state/campaigns/ulam_anticode_conjecture/resampling.md, replacing the pass of sweep.md. Uses the orthogonal decomposition of ulam_trace_fourth and ulam_cell_smoothing. Compare arXiv:2307.01356 for the related global hypercontractivity problem.

On a uniform finite product take nonempty blocks of at most d coordinates with [0,1]-valued weights depending only on the respective blocks. Let 0<t≤1. Assume the expected weights touching any coordinate sum to at most t². After fixing any nonempty set of coordinates, the conditional expected weights on blocks strictly containing that set must also sum to at most t². The positive generator L resamples one block with rate equal to the sum of its old and proposed weights. On a support S write M_S for the sum of weights of all blocks contained in S. For every nonnegative integer r and real function f the sum over |S|≤r of the squared L² distances between the S component of Lf and M_S times the S component of f is at most C(r,d)t² times the squared L² norm of f. Here C(r,d) = 8(3·2^(r+2d))²+2·16^r.
-/

set_option maxHeartbeats 1600000
namespace UFilter
open UFans UPulse Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

def layer (ι : Type) [Fintype ι] (d : ℕ) : Finset (Finset ι) :=
  univ.filter (fun S => S.card ≤ d)

def touches (T S : Finset ι) : Prop := ¬ Disjoint T S
instance (T S : Finset ι) : Decidable (touches T S) := by unfold touches; infer_instance

def Local (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) : Prop :=
  ∀ T ∈ B, T.Nonempty ∧ (∀ x, 0 ≤ c T x ∧ c T x ≤ 1) ∧
    ∀ x y, c T (mix T x y) = c T x

/-- Blocks have size at most d. Each coordinate sees total expected weight
at most a. Given the values on a nonempty set, all strictly larger blocks
containing it have total conditional expected weight at most a. -/
def Load (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (d : ℕ) (a : ℝ) : Prop :=
  (∀ T ∈ B, T.card ≤ d) ∧
  (∀ i : ι, (∑ T ∈ B.filter (fun T => i ∈ T), 𝔼 x, c T x) ≤ a) ∧
  ∀ I : Finset ι, I.Nonempty → ∀ x, (∑ T ∈ B.filter (fun T => I ⊂ T), pin I (c T) x) ≤ a

def rate (c : Finset ι → (ι → A) → ℝ) (T : Finset ι) (x : ι → A) :=
  c T x + 𝔼 z, c T z

/-- Replace the tuple on a block by a fresh one. The transition rate is
the sum of the weights of the old and new tuples. This is the positive
operator, so one step of size b subtracts b times this operator. -/
def gen (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ T ∈ B, 𝔼 z, (c T x + c T (mix T z x)) * (f x - f (mix T z x))

/-- The multiplier on S retains the weights of the blocks inside S. -/
def mask (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ) (S : Finset ι) (x : ι → A) : ℝ :=
  ∑ T ∈ B.filter (fun T => T ⊆ S), c T x

def partners (d : ℕ) (T S : Finset ι) : Finset (Finset ι) :=
  (layer ι d).filter (fun R => touches T R ∧ R \ T = S \ T)


def gen_part (c : Finset ι → (ι → A) → ℝ) (T : Finset ι)
    (f : (ι → A) → ℝ) (x : ι → A) :=
  𝔼 z, (c T x + c T (mix T z x)) * (f x - f (mix T z x))

omit [Fintype ι] [Nonempty A] in
private lemma gen_keep {T S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f)
    (h : ¬ touches T S) (x z : ι → A) : f (mix T z x) = f x := by
  have dis : Disjoint T S := not_not.mp h
  have e : mix S (mix T z x) x = x := by
    funext i
    by_cases hi : i ∈ S
    · have ni : i ∉ T := fun ht => disjoint_left.mp dis ht hi
      simp [mix, hi, ni]
    simp [mix, hi]
  rw [← hf.1 (mix T z x) x, e]

omit [Nonempty A] in
lemma gen_disjoint (c : Finset ι → (ι → A) → ℝ) {T S : Finset ι}
    {f g : (ι → A) → ℝ} (hg : Clean S g) (h : ¬ touches T S) :
    (𝔼 x, gen_part c T f x * g x) = 0 := by
  let t : (ι → A) × (ι → A) → (ι → A) × (ι → A) :=
    fun z => (mix T z.2 z.1, mix T z.1 z.2)
  have ht : Function.Involutive t := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [t, mix, hi]
  let u : (ι → A) × (ι → A) → ℝ := fun z =>
    (c T z.1 + c T (t z).1) * (f z.1 - f (t z).1) * g z.1
  have hn (z) : u (t z) = -u z := by
    have eg : g (t z).1 = g z.1 := gen_keep hg h z.1 z.2
    unfold u
    rw [ht z, eg]
    ring
  have hh := exinv t ht u
  simp only [hn, expect_neg_distrib] at hh
  have hz : (𝔼 z, u z) = 0 := by linarith
  simpa only [gen_part, u, eprod, t, expect_mul] using hz

private lemma gen_clear {T S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f)
    (h : touches T S) (x : ι → A) : pin Tᶜ f x = 0 := by
  rw [pin_clean hf, if_neg]
  intro sub
  exact h (disjoint_left.mpr fun _ hi hj => mem_compl.mp (sub hj) hi)

private lemma gen_hit {c : Finset ι → (ι → A) → ℝ} {T R S : Finset ι}
    (hc : ∀ x y, c T (mix T x y) = c T x) {f g : (ι → A) → ℝ}
    (hf : Clean R f) (hg : Clean S g) (hr : touches T R) (hs : touches T S) :
    (𝔼 x, gen_part c T f x * g x) = 𝔼 x, rate c T x * f x * g x := by
  have e (x z : ι → A) : mix T z x = mix Tᶜ x z := by
    funext i
    by_cases hi : i ∈ T <;> simp [mix, hi]
  let u := fun x => c T x * f x
  have form (x) : gen_part c T f x = rate c T x * f x - pin Tᶜ u x := by
    have hf0 : (𝔼 z, f (mix T z x)) = 0 := by
      simp only [e]
      exact gen_clear hf hr x
    have hu : (𝔼 z, c T z * f (mix T z x)) = pin Tᶜ u x := by
      unfold pin u
      simp only [← e, hc]
    unfold gen_part rate
    simp only [hc, mul_sub, add_mul, expect_sub_distrib, expect_add_distrib,
      Fintype.expect_const, ← mul_expect, ← expect_mul, hf0, hu, mul_zero, zero_add]
  have zero : (𝔼 x, pin Tᶜ u x * g x) = 0 := by
    have h := pin_sub Tᶜ (f := g) (g := pin Tᶜ u) (pin_stable (Subset.refl _) u)
    simpa only [gen_clear hg hs, zero_mul, Fintype.expect_const, mul_comm] using h.symm
  simp only [form, sub_mul, expect_sub_distrib, zero, sub_zero]

private lemma gen_outside_left {c : Finset ι → (ι → A) → ℝ} {T R S : Finset ι}
    (hc : ∀ x y, c T (mix T x y) = c T x) {f g : (ι → A) → ℝ}
    (hf : Clean R f) (hg : Clean S g) (ne : ¬ R \ T ⊆ S \ T) :
    (𝔼 x, rate c T x * f x * g x) = 0 := by
  obtain ⟨i, hi, ni⟩ := Finset.not_subset.mp ne
  obtain ⟨ir, it⟩ := mem_sdiff.mp hi
  have is : i ∉ S := fun h => ni (mem_sdiff.mpr ⟨h, it⟩)
  have stay (x : ι → A) (a : A) : rate c T (Function.update x i a) = rate c T x := by
    have h : mix T (Function.update x i a) x = x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix, it]
      simp [mix, hj]
    unfold rate
    rw [← hc (Function.update x i a) x, h]
  rw [← avupd i (fun x => rate c T x * f x * g x)]
  simp only [stay, stable_upd hg is, ← expect_mul, ← mul_expect, hf.2 i ir, mul_zero,
    zero_mul, Fintype.expect_const]

private lemma gen_outside {c : Finset ι → (ι → A) → ℝ} {T R S : Finset ι}
    (hc : ∀ x y, c T (mix T x y) = c T x) {f g : (ι → A) → ℝ}
    (hf : Clean R f) (hg : Clean S g) (ne : R \ T ≠ S \ T) :
    (𝔼 x, rate c T x * f x * g x) = 0 := by
  by_cases h : R \ T ⊆ S \ T
  · simpa only [mul_right_comm (rate c T _) (g _) (f _)] using
      gen_outside_left hc hg hf (fun h' => ne (Subset.antisymm h h'))
  exact gen_outside_left hc hf hg h

private lemma gen_member {T R S : Finset ι} {r d : ℕ}
    (ht : T.card ≤ d) (hs : S.card ≤ r) (hr : touches T R) (he : R \ T = S \ T) :
    R ∈ partners (r+d) T S := by
  have sub : R ⊆ S ∪ T := by
    intro i hi
    by_cases h : i ∈ T
    · exact mem_union_right _ h
    have ht' : i ∈ R \ T := mem_sdiff.mpr ⟨hi,h⟩
    rw [he] at ht'
    exact mem_union_left _ (mem_sdiff.mp ht').1
  have le : R.card ≤ r + d :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hs ht))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, le⟩, hr, he⟩

private lemma gen_line {c : Finset ι → (ι → A) → ℝ} {T S : Finset ι} {r d : ℕ}
    (hc : ∀ x y, c T (mix T x y) = c T x) (ht : T.card ≤ d)
    (f g : (ι → A) → ℝ) (hs : S.card ≤ r) (hg : Clean S g) (h : touches T S) :
    (𝔼 x, gen_part c T f x * g x) =
      ∑ R ∈ partners (r+d) T S, 𝔼 x, rate c T x * Coord f R x * g x := by
  have expand (x) : gen_part c T f x = ∑ R, gen_part c T (Coord f R) x := by
    simp only [gen_part, ← expect_sum_comm, ← mul_sum, sum_sub_distrib, UFans.split]
  simp only [expand, sum_mul, expect_sum_comm]
  calc
    _ = ∑ R ∈ partners (r+d) T S, 𝔼 x, gen_part c T (Coord f R) x * g x := by
      symm
      apply sum_subset (subset_univ _)
      intro R _ hn
      by_cases hr : touches T R
      · rw [gen_hit hc (clean f R) hg hr h]
        exact gen_outside hc (clean f R) hg (fun he => hn (gen_member ht hs hr he))
      simp only [gen_part, gen_keep (clean f R) hr, sub_self, mul_zero, Fintype.expect_const,
        zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro R hr
      exact gen_hit hc (clean f R) hg (mem_filter.mp hr).2.1 h

lemma gen_pair {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {d r : ℕ}
    (hc : Local B c) (hd : ∀ T ∈ B, T.card ≤ d) (f g : (ι → A) → ℝ)
    (S : Finset ι) (hs : S.card ≤ r) (hg : Clean S g) :
    (𝔼 x, gen B c f x * g x) = ∑ T ∈ B.filter (fun T => touches T S),
      ∑ R ∈ partners (r+d) T S, 𝔼 x, rate c T x * Coord f R x * g x := by
  change (𝔼 x, (∑ T ∈ B, gen_part c T f x) * g x) = _
  simp only [sum_mul, expect_sum_comm]
  calc
    _ = ∑ T ∈ B.filter (fun T => touches T S), 𝔼 x, gen_part c T f x * g x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro T ht hn
      exact gen_disjoint c hg (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
    _ = _ := by
      apply sum_congr rfl
      intro T ht
      obtain ⟨hb,h⟩ := mem_filter.mp ht
      exact gen_line (hc T hb).2.2 (hd T hb) f g hs hg h


omit [Fintype ι] in
lemma local_charge_groups (D : Finset (Finset ι)) (S : Finset ι) (g : Finset ι → ℝ)
    {r : ℕ} {a : ℝ} (hs : S.card ≤ r) (ha : 0 ≤ a)
    (ht : ∀ T ∈ D, touches T S)
    (h : ∀ I : Finset ι, I.Nonempty → (∑ T ∈ D.filter (fun T => T ∩ S = I), g T) ≤ a) :
    (∑ T ∈ D, g T) ≤ (2:ℝ)^r * a := by
  have maps : ∀ T ∈ D, T ∩ S ∈ S.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  calc
    _ = ∑ I ∈ S.powerset, ∑ T ∈ D.filter (fun T => T ∩ S = I), g T :=
      (sum_fiberwise_of_maps_to (g := fun T => T ∩ S) maps g).symm
    _ ≤ ∑ _I ∈ S.powerset, a := by
      apply sum_le_sum
      intro I _
      by_cases p : I.Nonempty
      · exact h I p
      have empty : D.filter (fun T => T ∩ S = I) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T mt
        obtain ⟨td,e⟩ := mem_filter.mp mt
        exact p (e ▸ not_disjoint_iff_nonempty_inter.mp (ht T td))
      rw [empty, sum_empty]
      exact ha
    _ = (2:ℝ)^S.card * a := by rw [sum_const, card_powerset, nsmul_eq_mul]; norm_cast
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) ha

lemma local_charge_pin {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    (hc : Local B c) (S T : Finset ι) (ht : T ∈ B) (x : ι → A) :
    pin S (c T) x = pin (T ∩ S) (c T) x := by
  have eq : pin T (c T) = c T := by
    funext z
    simp only [pin, (hc T ht).2.2, Fintype.expect_const]
  rw [inter_comm, ← pin_pin, eq]

lemma fee_partial {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d r : ℕ} {a : ℝ} (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a)
    (f : (ι → A) → ℝ) (S : Finset ι) (hs : S.card ≤ r) (hf : Clean S f) :
    (∑ T ∈ B.filter (fun T => touches T S ∧ ¬ T ⊆ S), 𝔼 x, c T x * f x ^ 2) ≤
      (2:ℝ)^r * a * (𝔼 x, f x ^ 2) := by
  let D := B.filter (fun T => touches T S ∧ ¬ T ⊆ S)
  have cost (x : ι → A) : (∑ T ∈ D, pin S (c T) x) ≤ (2:ℝ)^r * a := by
    refine local_charge_groups D S _ hs ha (fun T ht => (mem_filter.mp ht).2.1) ?_
    intro I hi
    have sub : D.filter (fun T => T ∩ S = I) ⊆ B.filter (fun T => I ⊂ T) := by
      intro T ht
      obtain ⟨td,e⟩ := mem_filter.mp ht
      obtain ⟨tb,_,ns⟩ := mem_filter.mp td
      refine mem_filter.mpr ⟨tb, ?_⟩
      rw [← e]
      exact ⟨inter_subset_left, fun h => ns (h.trans inter_subset_right)⟩
    calc
      _ = ∑ T ∈ D.filter (fun T => T ∩ S = I), pin I (c T) x := by
        apply sum_congr rfl
        intro T ht
        obtain ⟨td,e⟩ := mem_filter.mp ht
        rw [local_charge_pin hc S T (mem_filter.mp td).1, e]
      _ ≤ ∑ T ∈ B.filter (fun T => I ⊂ T), pin I (c T) x := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro T ht _
        exact expect_nonneg (fun y _ => ((hc T (mem_filter.mp ht).1).2.1 (mix I x y)).1)
      _ ≤ _ := hl.2.2 I hi x
  calc
    _ = ∑ T ∈ D, 𝔼 x, pin S (c T) x * f x ^ 2 := by
      refine sum_congr rfl fun T _ => ?_
      exact (pin_sub S (f := c T) (g := fun x => f x ^ 2)
        (fun x y => by rw [hf.1])).symm
    _ = 𝔼 x, (∑ T ∈ D, pin S (c T) x) * f x ^ 2 := by
      simp only [sum_mul, expect_sum_comm]
    _ ≤ 𝔼 x, ((2:ℝ)^r * a) * f x ^ 2 :=
      expect_le_expect (fun x _ => mul_le_mul_of_nonneg_right (cost x) (sq_nonneg _))
    _ = _ := (mul_expect _ _ _).symm

omit [Nonempty A] in
lemma fee_mean {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d r : ℕ} {a : ℝ} (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a)
    (f : (ι → A) → ℝ) (S : Finset ι) (hs : S.card ≤ r) (_hf : Clean S f) :
    (∑ T ∈ B.filter (fun T => touches T S), (𝔼 z, c T z) * (𝔼 x, f x ^ 2)) ≤
      (2:ℝ)^r * a * (𝔼 x, f x ^ 2) := by
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun x _ => sq_nonneg _)
  refine local_charge_groups _ S _ hs ha (fun T ht => (mem_filter.mp ht).2) ?_
  intro I hi
  obtain ⟨i,hi⟩ := hi
  refine le_trans ?_ (hl.2.1 i)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro T ht
    obtain ⟨td,e⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨(mem_filter.mp td).1, ?_⟩
    exact (mem_inter.mp (show i ∈ T ∩ S by rw [e]; exact hi)).1
  · intro T ht _
    exact expect_nonneg fun z _ => ((hc T (mem_filter.mp ht).1).2.1 z).1

omit [Nonempty A] in
lemma mask_term_sum {β : Type} (D : Finset β) (h : β → (ι → A) → ℝ)
    {M K : ℝ} (hd : (D.card : ℝ) ≤ M) (hk : 0 ≤ K)
    (hh : ∀ t ∈ D, (𝔼 x, h t x ^ 2) ≤ K) :
    (𝔼 x, (∑ t ∈ D, h t x)^2) ≤ M^2 * K := by
  have h0 : 0 ≤ (D.card : ℝ) := by positivity
  calc
    _ ≤ 𝔼 x, (D.card : ℝ) * ∑ t ∈ D, h t x ^ 2 :=
      expect_le_expect fun x _ => sq_sum_le_card_mul_sum_sq (s := D) (f := fun t => h t x)
    _ = (D.card : ℝ) * ∑ t ∈ D, 𝔼 x, h t x ^ 2 := by rw [← mul_expect, expect_sum_comm]
    _ ≤ (D.card : ℝ) * ∑ _t ∈ D, K :=
      mul_le_mul_of_nonneg_left (sum_le_sum hh) h0
    _ = (D.card : ℝ)^2 * K := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ M^2 * K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hd 2) hk

omit [Fintype ι] [DecidableEq ι] in
lemma mask_term_card {S : Finset ι} {D : Finset (Finset ι)} {r : ℕ}
    (hs : S.card ≤ r) (hd : D ⊆ S.powerset) : (D.card : ℝ) ≤ 2^r := by
  have h : D.card ≤ 2^r := by
    refine (card_le_card hd).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hs
  exact_mod_cast h

lemma mask_term_mix {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    (hc : Local B c) {T U : Finset ι} (ht : T ∈ B) (htu : T ⊆ U)
    (x y : ι → A) : c T (mix U x y) = c T x := by
  have e : pin T (c T) = c T := by
    funext z
    simp only [pin, (hc T ht).2.2, Fintype.expect_const]
  simpa only [e] using pin_stable htu (c T) x y

lemma mask_term_pin_le {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d : ℕ} {a : ℝ} (hc : Local B c) (hl : Load B c d a)
    {T U : Finset ι} (ht : T ∈ B) (htu : ¬ T ⊆ U) (x : ι → A) :
    pin U (c T) x ≤ a := by
  have e : pin T (c T) = c T := by
    funext z
    simp only [pin, (hc T ht).2.2, Fintype.expect_const]
  have ep := pin_pin U T (c T) x
  rw [e] at ep
  rw [ep]
  obtain ⟨i, hi, ni⟩ := not_subset.mp htu
  by_cases h : (U ∩ T).Nonempty
  · have ss : U ∩ T ⊂ T :=
      ⟨inter_subset_right, fun h' => ni (mem_inter.mp (h' hi)).1⟩
    refine le_trans ?_ (hl.2.2 _ h x)
    exact single_le_sum (f := fun V => pin (U ∩ T) (c V) x)
      (fun V hV => expect_nonneg fun _ _ => ((hc V (mem_filter.mp hV).1).2.1 _).1)
      (mem_filter.mpr ⟨ht, ss⟩)
  · have ez : U ∩ T = ∅ := not_nonempty_iff_eq_empty.mp h
    have mix0 (y : ι → A) : mix ∅ x y = y := by funext j; simp [mix]
    simp only [ez, pin, mix0]
    refine le_trans ?_ (hl.2.1 i)
    exact single_le_sum (f := fun V => 𝔼 z, c V z)
      (fun V hV => expect_nonneg fun _ _ => ((hc V (mem_filter.mp hV).1).2.1 _).1)
      (mem_filter.mpr ⟨ht, hi⟩)

lemma mask_term_term {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d : ℕ} {a : ℝ} (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a)
    {f : (ι → A) → ℝ} {S U T : Finset ι} (hf : Clean S f) (hu : ¬ S ⊆ U)
    (ht : T ∈ B) :
    (𝔼 x, pin U (fun y => c T y * f y) x ^ 2) ≤ a * (𝔼 x, f x ^ 2) := by
  by_cases htu : T ⊆ U
  · have zero (x : ι → A) : pin U (fun y => c T y * f y) x = 0 := by
      unfold pin
      simp only [mask_term_mix hc ht htu, ← mul_expect]
      change c T x * pin U f x = 0
      rw [pin_clean hf U, if_neg hu, mul_zero]
    simp only [zero, zero_pow (by decide : 2 ≠ 0), Fintype.expect_const]
    exact mul_nonneg ha (expect_nonneg fun _ _ => sq_nonneg _)
  · calc
      _ ≤ 𝔼 x, a * (𝔼 y, f (mix U x y) ^ 2) := by
        refine expect_le_expect fun x _ => ?_
        refine (expect_mul_sq_le_sq_mul_sq univ (fun y => c T (mix U x y))
          (fun y => f (mix U x y))).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => sq_nonneg _)
        refine le_trans ?_ (mask_term_pin_le hc hl ht htu x)
        refine expect_le_expect fun y _ => ?_
        exact pow_le_of_le_one ((hc T ht).2.1 _).1 ((hc T ht).2.1 _).2 (by decide)
      _ = _ := by rw [← mul_expect, avmix U (fun z => f z ^ 2)]

lemma mask_term_expansion {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    (hc : Local B c) {f : (ι → A) → ℝ} {S : Finset ι} (hf : Clean S f) (x : ι → A) :
    Coord (fun y => mask B c S y * f y) S x - mask B c S x * f x =
      ∑ U ∈ S.powerset.erase S, (-1:ℝ)^(S.card - U.card) *
        pin U (fun y => mask B c S y * f y) x := by
  have st (y : ι → A) : mask B c S (mix S x y) = mask B c S x := by
    unfold mask
    exact sum_congr rfl fun T ht =>
      mask_term_mix hc (mem_filter.mp ht).1 (mem_filter.mp ht).2 x y
  have hp : pin S (fun y => mask B c S y * f y) x = mask B c S x * f x := by
    simp only [pin, st, hf.1, Fintype.expect_const]
  rw [Coord, ← sum_erase_add _ _ (mem_powerset_self S), hp, Nat.sub_self, pow_zero,
    one_mul, add_sub_cancel_right]

lemma mask_error {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d r : ℕ} {a : ℝ} (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a)
    (f : (ι → A) → ℝ) (S : Finset ι) (hs : S.card ≤ r) (hf : Clean S f) :
    (𝔼 x, (Coord (fun y => mask B c S y * f y) S x - mask B c S x * f x)^2) ≤
      (16:ℝ)^r * a * (𝔼 x, f x ^ 2) := by
  have hh : 0 ≤ a * (𝔼 x, f x ^ 2) :=
    mul_nonneg ha (expect_nonneg fun _ _ => sq_nonneg _)
  have h16 : (16:ℝ)^r * a * (𝔼 x, f x ^ 2) =
      ((2:ℝ)^r)^2 * (((2:ℝ)^r)^2 * (a * (𝔼 x, f x ^ 2))) := by
    have p : ((2:ℝ)^r)^2 * ((2:ℝ)^r)^2 = 16^r := by
      rw [sq ((2:ℝ)^r), ← mul_pow, ← mul_pow]
      norm_num
    rw [← mul_assoc (((2:ℝ)^r)^2), p, mul_assoc]
  simp only [mask_term_expansion hc hf, h16]
  refine mask_term_sum (S.powerset.erase S)
    (fun U x => (-1:ℝ)^(S.card - U.card) * pin U (fun y => mask B c S y * f y) x)
    (mask_term_card hs (erase_subset _ _)) (mul_nonneg (sq_nonneg _) hh) ?_
  intro U hu
  have hsub : ¬ S ⊆ U := fun su => (mem_erase.mp hu).1
    (Subset.antisymm (mem_powerset.mp (mem_erase.mp hu).2) su)
  have sign : ((-1:ℝ)^(S.card - U.card))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hpin (x : ι → A) : pin U (fun y => mask B c S y * f y) x =
      ∑ T ∈ B.filter (fun T => T ⊆ S), pin U (fun y => c T y * f y) x := by
    simp only [pin, mask, sum_mul, expect_sum_comm]
  simp only [mul_pow, sign, one_mul, hpin]
  refine mask_term_sum (B.filter (fun T => T ⊆ S))
    (fun T x => pin U (fun y => c T y * f y) x)
    (mask_term_card hs (fun T ht => mem_powerset.mpr (mem_filter.mp ht).2)) hh ?_
  exact fun T ht => mask_term_term hc hl ha hf hsub (mem_filter.mp ht).1


variable {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ} {d r : ℕ} {a t : ℝ}

omit [DecidableEq ι] in
lemma mem_layer {S : Finset ι} : S ∈ layer ι r ↔ S.card ≤ r := by
  simp [layer]

lemma mem_partners {T S R : Finset ι} :
    R ∈ partners r T S ↔ R.card ≤ r ∧ touches T R ∧ R \ T = S \ T := by
  simp [partners, mem_layer]

lemma partners_bound (T S : Finset ι) (ht : T.card ≤ d) (m : ℕ) :
    ((partners m T S).card : ℝ) ≤ (2:ℝ)^d := by
  have h : (partners m T S).card ≤ (T.powerset).card := by
    refine card_le_card_of_injOn (fun R => R ∩ T) ?_ ?_
    · exact fun R _ => mem_powerset.mpr inter_subset_right
    intro R hR Q hQ eq
    have sd := (mem_partners.mp hR).2.2.trans (mem_partners.mp hQ).2.2.symm
    dsimp at eq
    rw [← sdiff_union_inter R T, ← sdiff_union_inter Q T, sd, eq]
  rw [card_powerset] at h
  exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ht)

def fee (a : ℝ) (c : Finset ι → (ι → A) → ℝ) (T S : Finset ι)
    (f : (ι → A) → ℝ) : ℝ :=
  (if T ⊆ S then a else 1) * (𝔼 x, c T x * f x ^ 2) + (𝔼 z, c T z) * (𝔼 x, f x ^ 2)

omit [Nonempty A] in
lemma fee_pos (hc : Local B c) (ha : 0 ≤ a) (S T : Finset ι)
    (hT : T ∈ B) (f : (ι → A) → ℝ) : 0 ≤ fee a c T S f := by
  have h := fun x => (hc T hT).2.1 x |>.1
  exact add_nonneg (mul_nonneg (by split <;> first | assumption | norm_num)
    (expect_nonneg fun x _ => mul_nonneg (h _) (sq_nonneg _))) (mul_nonneg
    (expect_nonneg fun x _ => h _) (expect_nonneg fun x _ => sq_nonneg _))

lemma coeff_tangent (ht : 0 ≤ t) (ht' : t ≤ 1) (x y v p : ℝ)
    (hv : 0 ≤ v) (hp : 0 ≤ p) (u w : Prop) [Decidable u] [Decidable w] :
    t * ((v+p)*x*y - (if u ∧ w then v*x*y else 0)) ≤
    ((if u then t^2 else 1)* (v*x^2) + p*x^2) +
    ((if w then t^2 else 1)* (v*y^2) + p*y^2) := by
  have aux (q : ℝ) (hq : 0 ≤ q) : t * (q*x*y) ≤ q*x^2 + q*y^2 := by
    have : t*(x*y) ≤ x^2+y^2 := by
      nlinarith only [mul_nonneg ht (sq_nonneg (x-y)), mul_nonneg
        (sub_nonneg.mpr ht') (add_nonneg (sq_nonneg x) (sq_nonneg y)),
        sq_nonneg x, sq_nonneg y]
    linarith only [mul_le_mul_of_nonneg_left this hq]
  have e := aux p hp
  by_cases hu : u <;> by_cases hw : w <;> simp only [hu, hw, and_self, and_false,
    false_and, if_true, if_false]
  · linarith only [e, mul_nonneg (sq_nonneg t) (mul_nonneg hv (sq_nonneg x)),
      mul_nonneg (sq_nonneg t) (mul_nonneg hv (sq_nonneg y))]
  · linarith only [e, mul_nonneg hv (sq_nonneg (t*x-y)), mul_nonneg hv (sq_nonneg (t*x+y))]
  · linarith only [e, mul_nonneg hv (sq_nonneg (x-t*y)), mul_nonneg hv (sq_nonneg (x+t*y))]
  · linarith only [e, aux v hv]

/-- If both supports contain the block, the supports agree and we keep
the full local weight in the main term. Otherwise the weight can be
charged to a proper intersection with at least one of the supports. -/
lemma cross_fee (hc : Local B c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {T S R : Finset ι} (hT : T ∈ B) (eq : R \ T = S \ T) (f g : (ι → A) → ℝ) :
    t * ((𝔼 x, rate c T x * f x * g x) -
        (if T ⊆ S ∧ R = S then 𝔼 x, c T x * f x * g x else 0)) ≤
      fee (t^2) c T R f + fee (t^2) c T S g := by
  have heq : (T ⊆ S ∧ R = S) ↔ (T ⊆ R ∧ T ⊆ S) := by
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨a,a⟩
    rintro ⟨a,b⟩
    refine ⟨b,?_⟩
    rw [← sdiff_union_of_subset a, ← sdiff_union_of_subset b, eq]
  have aux := Finset.expect_le_expect (s := univ) fun x _ => coeff_tangent ht ht'
    (f x) (g x) (c T x) (𝔼 z, c T z) ((hc T hT).2.1 x).1
    (expect_nonneg fun z _ => ((hc T hT).2.1 z).1) (T ⊆ R) (T ⊆ S)
  simp only [← mul_expect, expect_sub_distrib, expect_add_distrib] at aux
  simp only [heq, fee, rate]
  split_ifs at aux ⊢ <;> simpa only [Fintype.expect_const] using aux


lemma row_fee {W : Finset ι → Finset ι → ℝ} (hd : ∀ T ∈ B, T.card ≤ d)
    (wn : ∀ T ∈ B, ∀ S, 0 ≤ W T S) (m : ℕ) :
    (∑ S ∈ layer ι r, ∑ T ∈ B.filter (fun T => touches T S),
      ∑ _R ∈ partners m T S, W T S) ≤
    2^d * ∑ S ∈ layer ι r, ∑ T ∈ B.filter (fun T => touches T S), W T S := by
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (partners_bound _ _ (hd _ (mem_filter.mp hT).1) _)
    (wn _ (mem_filter.mp hT).1 _)

lemma flip_sum (r m : ℕ) (B : Finset (Finset ι)) (W : Finset ι → Finset ι → ℝ) :
    (∑ S ∈ layer ι r, ∑ T ∈ B.filter (fun T => touches T S),
      ∑ R ∈ partners m T S, W T R) =
    ∑ R ∈ layer ι m, ∑ T ∈ B.filter (fun T => touches T R),
      ∑ _S ∈ partners r T R, W T R := by
  simp only [partners, sum_filter]
  simp only [ite_sum_zero]
  rw [sum_comm, sum_comm (s := layer ι m)]
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro S _
  by_cases hs : touches T S <;> by_cases hr : touches T R <;> simp [hs, hr, eq_comm]

lemma paired (S : Finset ι) (f g : (ι → A) → ℝ) (hg : Clean S g) :
    (𝔼 x, Coord f S x * g x) = 𝔼 x, f x * g x := by
  conv_rhs => enter [2, x]; rw [← UFans.split f x]
  simp only [sum_mul,expect_sum_comm]
  exact (sum_eq_single_of_mem S (mem_univ _) fun T _ ht => ortho (clean _ _) hg ht).symm

omit [Nonempty A] in
lemma paired_mask (hc : Local B c) {S : Finset ι} (hs : S.card ≤ r)
    (d : ℕ) (f g : (ι → A) → ℝ) :
    (𝔼 x, mask B c S x * Coord f S x * g x) =
      ∑ T ∈ B.filter (fun T => touches T S), ∑ R ∈ partners (r+d) T S,
        if T ⊆ S ∧ R = S then 𝔼 x, c T x * Coord f R x * g x else 0 := by
  simp only [mask, sum_mul, expect_sum_comm, sum_filter (p := fun T => T ⊆ S),
    sum_filter (p := fun T => touches T S)]
  apply sum_congr rfl
  intro T ht
  by_cases h : T ⊆ S
  · obtain ⟨i,hi⟩ := (hc T ht).1
    have hit : touches T S := fun nd => disjoint_left.mp nd hi (h hi)
    have hh : S ∈ partners (r+d) T S := mem_partners.mpr ⟨by omega, hit, rfl⟩
    rw [if_pos hit, sum_eq_single_of_mem S hh]
    · simp [h]
    intro R _ ne
    simp [ne]
  · simp [h]


lemma fee_total (hc : Local B c) (hl : Load B c d a) (ha : 0 ≤ a) {S : Finset ι}
    (hs : S.card ≤ r) (f : (ι → A) → ℝ) (hf : Clean S f) :
    (∑ T ∈ B.filter (fun T => touches T S), fee a c T S f) ≤
       (3 * 2^r * a) * (𝔼 x, f x ^ 2) := by
  simp only [fee, sum_add_distrib]
  let D := B.filter (fun T => touches T S)
  rw [← sum_filter_add_sum_filter_not D (fun T => T ⊆ S)
    (fun T => (if T ⊆ S then a else 1) * (𝔼 x, c T x * f x ^ 2))]
  have first : (∑ T ∈ D.filter (fun T => T ⊆ S), (if T ⊆ S then a else 1) *
      (𝔼 x, c T x * f x ^ 2)) ≤ 2^r * a * (𝔼 x, f x ^ 2) := by
    have bound : D.filter (fun T => T ⊆ S) ⊆ S.powerset :=
      fun _ h => mem_powerset.mpr (mem_filter.mp h).2
    have card : ((D.filter (fun T => T ⊆ S)).card:ℝ) ≤ 2^r := by
      have he := card_le_card bound
      rw [card_powerset] at he
      exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    refine le_trans (sum_le_sum (g := fun _ => a * (𝔼 x, f x ^ 2)) ?_) ?_
    · intro T ht
      rw [if_pos (mem_filter.mp ht).2]
      apply mul_le_mul_of_nonneg_left _ ha
      exact expect_le_expect fun x _ => mul_le_of_le_one_left (sq_nonneg _)
        ((hc T (mem_filter.mp (mem_filter.mp ht).1).1).2.1 x).2
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right card ha)
      (expect_nonneg fun _ _ => sq_nonneg _)
  have second : (∑ T ∈ D.filter (fun T => ¬ T ⊆ S), (if T ⊆ S then a else 1) *
      (𝔼 x, c T x * f x ^ 2)) ≤ 2^r * a * (𝔼 x, f x ^ 2) := by
    unfold D
    rw [filter_filter]
    refine le_trans (sum_le_sum ?_) (fee_partial hc hl ha f S hs hf)
    intro T hT
    simp [(mem_filter.mp hT).2.2]
  linarith only [first, second, fee_mean hc hl ha f S hs hf]

def charge (r d : ℕ) : ℝ := 2^d * (3 * 2^(r+d))

lemma row_all (hc : Local B c) (hl : Load B c d a)
    (ha : 0 ≤ a) {s : ℕ} (hs : s ≤ r+d)
    (F : Finset ι → (ι → A) → ℝ) (m : ℕ)
    (hf : ∀ S, Clean S (F S)) :
    (∑ S ∈ layer ι s, ∑ T ∈ B.filter (fun T => touches T S),
      ∑ _R ∈ partners m T S, fee a c T S (F S)) ≤
    charge r d * a * ∑ S ∈ layer ι s, 𝔼 x, F S x ^ 2 := by
  refine (row_fee (W := fun T S => fee a c T S (F S)) hl.1
    (fun T hT S => fee_pos hc ha S T hT _) m).trans ?_
  calc
    _ ≤ 2^d * ∑ S ∈ layer ι s, 3*2^(r+d)*a*(𝔼 x, F S x ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun S hS => fee_total hc hl ha ((mem_layer.mp hS).trans hs) _ (hf S)
    _ = _ := by rw [← mul_sum]; unfold charge; ring

def err (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :=
  Coord (gen B c f) S x - Coord (fun y => mask B c S y * Coord f S y) S x

lemma err_clean (B : Finset (Finset ι)) (c : Finset ι → (ι → A) → ℝ)
    (f : (ι → A) → ℝ) (S : Finset ι) : Clean S (err B c f S) := by
  unfold err
  constructor
  · intro x y
    dsimp only
    rw [(clean _ S).1, (clean _ S).1]
  intro i hi x
  rw [expect_sub_distrib,(clean _ _).2 i hi,(clean _ _).2 i hi,sub_zero]

lemma charge_pair (hc : Local B c) (hl : Load B c d (t^2)) (ht : 0 < t) (ht' : t ≤ 1)
    (r : ℕ) (f : (ι → A) → ℝ) (g : Finset ι → (ι → A) → ℝ)
    (hg : ∀ S, Clean S (g S)) :
    (∑ S ∈ layer ι r, 𝔼 x, err B c f S x * g S x) ≤ charge r d * t *
      ((𝔼 x, f x ^ 2) + ∑ S ∈ layer ι r, 𝔼 x, g S x ^ 2) := by
  apply le_of_mul_le_mul_left _ ht
  have row := row_all hc hl (sq_nonneg _) (Nat.le_add_right r d) g (r+d) hg
  have col := row_all (r := r) hc hl (sq_nonneg _) (le_refl (r+d)) (Coord f) r (clean _)
  rw [← flip_sum r (r+d) B (fun T S => fee (t^2) c T S (Coord f S))] at col
  have par : (∑ S ∈ layer ι (r+d), 𝔼 x, (Coord f S x)^2) ≤ 𝔼 x, f x ^ 2 := by
    rw [← parseval f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ ((add_le_add (col.trans
    (mul_le_mul_of_nonneg_left par (by unfold charge; positivity))) row).trans (le_of_eq (by ring)))
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hs := mem_layer.mp hS
  simp only [err, sub_mul, expect_sub_distrib]
  rw [paired _ _ _ (hg S), paired _ _ _ (hg S), gen_pair hc hl.1 _ _ _ hs (hg S),
    paired_mask hc hs d, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro T hT
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun R hR => cross_fee hc ht.le ht' (mem_filter.mp hT).1
    (mem_partners.mp hR).2.2 _ _


lemma charge_sq (hc : Local B c) (hl : Load B c d (t^2)) (ht : 0 < t) (ht' : t ≤ 1)
    (r : ℕ) (f : (ι → A) → ℝ) :
    (∑ S ∈ layer ι r, 𝔼 x, err B c f S x ^ 2) ≤
      4 * (charge r d)^2 * t^2 * (𝔼 x, f x ^ 2) := by
  let p := charge r d * t
  have pp : 0 < p := by unfold p charge; positivity
  let g := fun (S : Finset ι) (x : ι → A) => err B c f S x / (2*p)
  have hg (S) : Clean S (g S) := by
    constructor
    · intro x y
      simp only [g, (err_clean B c f S).1]
    intro i hi x
    simp only [g, ← expect_div, (err_clean B c f S).2 i hi, zero_div]
  have h := charge_pair hc hl ht ht' r f g hg
  let y := ∑ S ∈ layer ι r, 𝔼 x, err B c f S x ^ 2
  have hy : y / (2*p) ≤ p * ((𝔼 x, f x ^ 2) + y / (2*p)^2) := by
    simpa only [g,mul_div_assoc',← sq,div_pow,← expect_div, ← sum_div] using h
  field_simp at hy
  change y ≤ _
  rw [show 4 * charge r d ^ 2 * t ^ 2 = 4*p^2 by unfold p; ring]
  linarith

def price (r d : ℕ) : ℝ := 8 * charge r d ^ 2 + 2 * 16^r

lemma diagonal (hc : Local B c) (hl : Load B c d (t^2)) (ht : 0 < t) (ht' : t ≤ 1)
    (r : ℕ) (f : (ι → A) → ℝ) :
    (∑ S ∈ layer ι r, 𝔼 x,
      (Coord (gen B c f) S x - mask B c S x * Coord f S x)^2) ≤
      price r d * t^2 * (𝔼 x, f x ^ 2) := by
  have par : (∑ S ∈ layer ι r, 𝔼 x, (Coord f S x)^2) ≤ 𝔼 x, f x ^ 2 := by
    rw [← parseval f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _
  let P := fun S x => mask B c S x * Coord f S x
  have aux : (∑ S ∈ layer ι r, 𝔼 x, (Coord (P S) S x - P S x)^2) ≤
      (16:ℝ)^r * t^2 * (𝔼 x, f x ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left par (show 0 ≤ 16^r*t^2 by positivity))
    rw [mul_sum]
    exact sum_le_sum fun S hS => mask_error hc hl (sq_nonneg _) _ S (mem_layer.mp hS) (clean f S)
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left (charge_sq hc hl ht ht' r f)
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left aux (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_of_eq (by unfold price; ring)))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have aux' (u v w : ℝ) : (u-w)^2 ≤ 2*(u-v)^2 + 2*(v-w)^2 := by
    nlinarith only [sq_nonneg (u-2*v+w)]
  exact aux' _ _ _


end
end UFilter

open scoped BigOperators

theorem ulam_local_resampling_generator {ι A : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] {B : Finset (Finset ι)} {c : Finset ι → (ι → A) → ℝ}
    {d : ℕ} {t : ℝ} (hc : UFilter.Local B c) (hl : UFilter.Load B c d (t^2))
    (ht : 0 < t) (ht' : t ≤ 1) (r : ℕ) (f : (ι → A) → ℝ) :
    (∑ S ∈ UFilter.layer ι r, 𝔼 x, (UFans.Coord (UFilter.gen B c f) S x -
      UFilter.mask B c S x * UFans.Coord f S x)^2) ≤
      UFilter.price r d * t^2 * (𝔼 x, f x ^ 2) := by
  exact UFilter.diagonal hc hl ht ht' r f
