import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_cell_smoothing

Topic: combinatorics   Node: a285ba252483

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_uniform_order_pair, toward ulam_anticode_conjecture (arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6). See state/campaigns/ulam_anticode_conjecture/product.md. Compare the finite product conclusion of arXiv:math/0703683 Theorem 1.14 and Proposition 1.15, and the discrete induction of https://theoryofcomputing.org/articles/v012a004/ Section 2.

On a finite uniform product suppose functions f and g in [0,1] respect coordinate relations L and R, with maximal correlation at most ρ below one on each coordinate for the two classes of functions. If smoothing multiplies each orthogonal component on j active coordinates by s to the j for s in [0,1], then the smoothed pairing is at most the original pairing plus 2(1−s)/(1−ρ).
-/

set_option maxHeartbeats 1800000
namespace UPulse
open UFans Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

def Live (L : ι → A → A → Prop) (f : (ι → A) → ℝ) : Prop :=
  ∀ i x a b, L i a b → f (Function.update x i a) = f (Function.update x i b)

def Atom (L : ι → A → A → Prop) (H : ℝ) : Prop :=
  ∀ i (u : A → ℝ), (∀ a b, L i a b → u a = u b) → ∀ a, u a ^ 2 ≤ H * 𝔼 b, u b ^ 2

def Gap (L R : ι → A → A → Prop) (ρ : ℝ) : Prop :=
  ∀ i (u v : A → ℝ), (∀ a b, L i a b → u a = u b) →
    (∀ a b, R i a b → v a = v b) → (𝔼 a, u a) = 0 → (𝔼 a, v a) = 0 →
    (𝔼 a, u a * v a)^2 ≤ ρ^2 * (𝔼 a, u a ^ 2) * (𝔼 a, v a ^ 2)

def en (f : (ι → A) → ℝ) (S : Finset ι) : ℝ := 𝔼 x, Coord f S x ^ 2

def infLow (d : ℕ) (f : (ι → A) → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => i ∈ S ∧ S.card ≤ d), en f S

def smooth (s : ℝ) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S, s ^ S.card * Coord f S x

def jump (f : (ι → A) → ℝ) (S : Finset ι) (i : ι) (x : ι → A) :=
  pin (insert i S) f x - pin S f x

variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}

lemma Live.pin (lf : Live L f) (S : Finset ι) : Live L (UFans.pin S f) := by
  intro i x a b hab
  unfold UFans.pin
  refine expect_congr rfl fun y _ => ?_
  by_cases hi : i ∈ S
  · have move (c : A) : mix S (Function.update x i c) y =
        Function.update (mix S x y) i c := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix, hi]
      simp [mix, hj]
    rw [move, move]
    exact lf i _ a b hab
  · apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hi]
    simp [mix, hj]

lemma Live.coord (lf : Live L f) (S : Finset ι) : Live L (Coord f S) := by
  intro i x a b hab
  unfold Coord
  refine sum_congr rfl fun T _ => ?_
  rw [lf.pin T i x a b hab]

lemma Live.smooth (lf : Live L f) (s : ℝ) : Live L (UPulse.smooth s f) := by
  intro i x a b hab
  unfold UPulse.smooth
  refine sum_congr rfl fun T _ => ?_
  rw [lf.coord T i x a b hab]

lemma pin_clean {S : Finset ι} (hf : Clean S f) (T : Finset ι) (x : ι → A) :
    pin T f x = if S ⊆ T then f x else 0 := by
  unfold pin
  by_cases h : S ⊆ T
  · rw [if_pos h]
    have keep (y : ι → A) : f (mix T x y) = f x := by
      have e : mix S (mix T x y) y = mix S x y := by
        funext i
        by_cases hi : i ∈ S
        · simp [mix, hi, h hi]
        simp [mix, hi]
      exact (hf.1 _ y).symm.trans ((congrArg f e).trans (hf.1 x y))
    simp only [keep, Fintype.expect_const]
  · rw [if_neg h]
    obtain ⟨i, hi, ni⟩ := Finset.not_subset.mp h
    rw [← avupd i (fun y => f (mix T x y))]
    refine expect_eq_zero fun y _ => ?_
    have move (a : A) : mix T x (Function.update y i a) =
        Function.update (mix T x y) i a := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix, ni]
      simp [mix, hj]
    simp only [move, hf.2 i hi]

lemma sm_pin_smooth (s : ℝ) (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :
    pin S (smooth s f) x = ∑ T ∈ S.powerset, s ^ T.card * Coord f T x := by
  have e : (univ : Finset (Finset ι)).filter (fun T => T ⊆ S) = S.powerset := by
    ext T
    simp
  unfold pin smooth
  rw [expect_sum_comm, ← e, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_expect]
  change s ^ T.card * pin S (Coord f T) x = _
  rw [pin_clean (clean f T), mul_ite, mul_zero]

lemma coord_smooth (s : ℝ) (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :
    Coord (smooth s f) S x = s ^ S.card * Coord f S x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h : (∑ T ∈ S.powerset, (Coord (smooth s f) T x - s ^ T.card * Coord f T x)) = 0 := by
      rw [sum_sub_distrib, parts, sm_pin_smooth, sub_self]
    have hs : S ∈ S.powerset := by simp
    rw [sum_eq_single_of_mem S hs] at h
    · exact sub_eq_zero.mp h
    · intro T hT ne
      exact sub_eq_zero.mpr (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT, ne⟩))

-- Smooth just the coordinates in W, adding one coordinate at a time.
private def sm_part (s : ℝ) (f : (ι → A) → ℝ) (W : Finset ι) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, s ^ (S ∩ W).card * Coord f S x

private lemma sm_step (s : ℝ) (f : (ι → A) → ℝ) {W : Finset ι} {i : ι}
    (hi : i ∉ W) (x : ι → A) :
    sm_part s f (insert i W) x =
      s * sm_part s f W x + (1-s) * (𝔼 a, sm_part s f W (Function.update x i a)) := by
  unfold sm_part
  rw [expect_sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_expect]
  by_cases hs : i ∈ S
  · have hn : i ∉ S ∩ W := fun h => hi (mem_inter.mp h).2
    rw [inter_insert_of_mem hs, card_insert_of_notMem hn, pow_succ, (clean f S).2 i hs x]
    ring
  · rw [inter_insert_of_notMem hs]
    simp only [stable_upd (clean f S) hs, Fintype.expect_const]
    ring

private lemma sm_part_range (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (W : Finset ι) (x : ι → A) :
    0 ≤ sm_part s f W x ∧ sm_part s f W x ≤ 1 := by
  induction W using Finset.induction_on generalizing x with
  | empty => simpa [sm_part, UFans.split] using hf x
  | @insert i W hi ih =>
    have he0 : 0 ≤ 𝔼 a, sm_part s f W (Function.update x i a) :=
      expect_nonneg fun _ _ => (ih _).1
    have he1 : (𝔼 a, sm_part s f W (Function.update x i a)) ≤ 1 :=
      expect_le univ_nonempty fun _ _ => (ih _).2
    have h1 : 0 ≤ 1-s := sub_nonneg.mpr hs'
    rw [sm_step s f hi]
    constructor
    · exact add_nonneg (mul_nonneg hs (ih x).1) (mul_nonneg h1 he0)
    · exact (add_le_add (mul_le_mul_of_nonneg_left (ih x).2 hs)
        (mul_le_mul_of_nonneg_left he1 h1)).trans (by linarith)

lemma smooth_range (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : ι → A) :
    0 ≤ smooth s f x ∧ smooth s f x ≤ 1 := by
  simpa only [sm_part, inter_univ, smooth] using sm_part_range hs hs' hf univ x

lemma smooth_mean (s : ℝ) (f : (ι → A) → ℝ) :
    (𝔼 x, smooth s f x) = 𝔼 x, f x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have e (g : (ι → A) → ℝ) : Coord g ∅ (fun _ => a) = 𝔼 x, g x := by
    have h (y : ι → A) : mix ∅ (fun _ => a) y = y := by funext j; simp [mix]
    simp [Coord, pin, h]
  simpa only [e, card_empty, pow_zero, one_mul] using coord_smooth s f ∅ (fun _ => a)


-- Two letters are in the same class exactly when every allowed test agrees.
-- This also handles relations presented by a set of generating pairs.
private def ms_class (T : A → A → Prop) (a : A) : Finset A := by
  classical
  exact univ.filter fun b => ∀ v : A → ℝ, (∀ i j, T i j → v i = v j) → v a = v b

private lemma ms_mem {T : A → A → Prop} {a b : A} :
    b ∈ ms_class T a ↔ ∀ v : A → ℝ, (∀ i j, T i j → v i = v j) → v a = v b := by
  classical
  simp only [ms_class, mem_filter, mem_univ, true_and]

private lemma ms_sym {T : A → A → Prop} {a b : A} (h : b ∈ ms_class T a) :
    a ∈ ms_class T b :=
  ms_mem.mpr fun v hv => (ms_mem.mp h v hv).symm

private lemma ms_same {T : A → A → Prop} {a b : A} (h : b ∈ ms_class T a) :
    ms_class T a = ms_class T b := by
  ext c
  rw [ms_mem, ms_mem]
  exact ⟨fun p v hv => (ms_mem.mp h v hv).symm.trans (p v hv),
         fun p v hv => (ms_mem.mp h v hv).trans (p v hv)⟩

private def ms_avg (T : A → A → Prop) (u : A → ℝ) (a : A) : ℝ :=
  𝔼 b ∈ ms_class T a, u b

private lemma ms_live (T : A → A → Prop) (u : A → ℝ) (a b : A) (h : T a b) :
    ms_avg T u a = ms_avg T u b := by
  have hb : b ∈ ms_class T a := ms_mem.mpr fun _ hv => hv a b h
  unfold ms_avg
  rw [ms_same hb]

-- Averaging on a class preserves the pairing with a class function.
private lemma ms_pair {T : A → A → Prop} (u v : A → ℝ)
    (hv : ∀ a b, T a b → v a = v b) :
    (𝔼 a, ms_avg T u a * v a) = 𝔼 a, u a * v a := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine congrArg (fun y : ℝ => y / Fintype.card A) ?_
  have row (s : Finset A) : univ.filter (fun b => b ∈ s) = s := by ext; simp
  calc
    _ = ∑ a, ∑ b, if b ∈ ms_class T a then u b / (ms_class T a).card * v a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, row, ← sum_mul, ← Finset.sum_div, ms_avg, Finset.expect_eq_sum_div_card]
    _ = ∑ b, ∑ a, if a ∈ ms_class T b then u b / (ms_class T b).card * v b else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      by_cases h : b ∈ ms_class T a
      · rw [if_pos h, if_pos (ms_sym h), ms_same h, ms_mem.mp h v hv]
      rw [if_neg h, if_neg (show a ∉ ms_class T b from fun e => h (ms_sym e))]
    _ = ∑ b, u b * v b := by
      refine sum_congr rfl fun b _ => ?_
      have hb : b ∈ ms_class T b := ms_mem.mpr fun _ _ => rfl
      have hp : (0 : ℝ) < (ms_class T b).card := by
        exact_mod_cast (show 0 < (ms_class T b).card from card_pos.mpr ⟨b,hb⟩)
      rw [← sum_filter, row, sum_const, nsmul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ hp.ne']

private lemma ms_one (gap : Gap L R ρ) (i : ι) (u : A → ℝ)
    (hu : ∀ a b, L i a b → u a = u b) (hz : (𝔼 a, u a) = 0) :
    (𝔼 a, ms_avg (R i) u a ^ 2) ≤ ρ^2 * (𝔼 a, u a ^ 2) := by
  let v := ms_avg (R i) u
  have hv : ∀ a b, R i a b → v a = v b := ms_live _ _
  have vz : (𝔼 a, v a) = 0 := by
    simpa only [v, mul_one, hz] using ms_pair (T := R i) u (fun _ => 1) (fun _ _ _ => rfl)
  have h : (𝔼 a, v a ^ 2) = 𝔼 a, u a * v a := by
    simpa only [v, sq] using ms_pair (T := R i) u v hv
  have e := gap i u v hu hv hz vz
  rw [← h, sq] at e
  have nn : 0 ≤ 𝔼 a, v a ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with z | p
  · exact z.ge.trans (mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _))
  exact le_of_mul_le_mul_right e p

private def ms_put (T : A → A → Prop) (i : ι) (f : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  𝔼 b ∈ ms_class T (x i), f (Function.update x i b)

private lemma ms_upd (T : A → A → Prop) (i : ι) (f : (ι → A) → ℝ) (x : ι → A) (a : A) :
    ms_put T i f (Function.update x i a) = ms_avg T (fun b => f (Function.update x i b)) a := by
  simp only [ms_put, Function.update_self, Function.update_idem, ms_avg]

private lemma ms_keep (rg : Live R g) (i : ι) (f : (ι → A) → ℝ) :
    (𝔼 x, ms_put (R i) i f x * g x) = 𝔼 x, f x * g x := by
  rw [← avupd i (fun x => ms_put (R i) i f x * g x), ← avupd i (fun x => f x * g x)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [ms_upd]
  exact ms_pair (T := R i) (fun a => f (Function.update x i a))
    (fun a => g (Function.update x i a)) (rg i x)

private lemma ms_shrink (gap : Gap L R ρ) (i : ι) (f : (ι → A) → ℝ)
    (lf : ∀ x a b, L i a b → f (Function.update x i a) = f (Function.update x i b))
    (cf : ∀ x, (𝔼 a, f (Function.update x i a)) = 0) :
    (𝔼 x, ms_put (R i) i f x ^ 2) ≤ ρ^2 * (𝔼 x, f x ^ 2) := by
  rw [← avupd i (fun x => ms_put (R i) i f x ^ 2), ← avupd i (fun x => f x ^ 2), mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp_rw [ms_upd]
  exact ms_one gap i (fun a => f (Function.update x i a)) (lf x) (cf x)

-- Only the still unprocessed coordinates need to satisfy the left conditions.
private lemma ms_ind (gap : Gap L R ρ) (rg : Live R g) (S : Finset ι) (f : (ι → A) → ℝ)
    (lf : ∀ i ∈ S, ∀ x a b, L i a b → f (Function.update x i a) = f (Function.update x i b))
    (cf : ∀ i ∈ S, ∀ x, (𝔼 a, f (Function.update x i a)) = 0) :
    (𝔼 x, f x * g x)^2 ≤ (ρ^2)^S.card * (𝔼 x, f x ^ 2) * (𝔼 x, g x ^ 2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simpa only [card_empty, pow_zero, one_mul] using expect_mul_sq_le_sq_mul_sq univ f g
  | @insert i S hi ih =>
    let u := ms_put (R i) i f
    have lu : ∀ j ∈ S, ∀ x a b, L j a b →
        u (Function.update x j a) = u (Function.update x j b) := by
      intro j hj x a b h
      have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp only [u, ms_put, Function.update_of_ne ne, Function.update_comm ne.symm]
      exact expect_congr rfl fun t _ => lf j (mem_insert_of_mem hj) (Function.update x i t) a b h
    have cu : ∀ j ∈ S, ∀ x, (𝔼 a, u (Function.update x j a)) = 0 := by
      intro j hj x
      have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
      simp only [u, ms_put, Function.update_of_ne ne, Function.update_comm ne.symm]
      rw [expect_comm]
      exact expect_eq_zero fun t _ => cf j (mem_insert_of_mem hj) (Function.update x i t)
    have drop : (𝔼 x, u x ^ 2) ≤ ρ^2 * (𝔼 x, f x ^ 2) :=
      ms_shrink gap i f (lf i (mem_insert_self i S)) (cf i (mem_insert_self i S))
    rw [← ms_keep rg i f]
    calc
      _ ≤ (ρ^2)^S.card * (𝔼 x, u x ^ 2) * (𝔼 x, g x ^ 2) := ih u lu cu
      _ ≤ (ρ^2)^S.card * (ρ^2 * (𝔼 x, f x ^ 2)) * (𝔼 x, g x ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left drop (by positivity))
          (expect_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by rw [card_insert_of_notMem hi, pow_succ (ρ^2) S.card, ← mul_assoc]

lemma mix_sector (gap : Gap L R ρ) (lf : Live L f) (rg : Live R g) {S : Finset ι}
    (cf : Clean S f) (_cg : Clean S g) :
    (𝔼 x, f x * g x)^2 ≤ (ρ^2)^S.card * (𝔼 x, f x ^ 2) * (𝔼 x, g x ^ 2) :=
  ms_ind gap rg S f (fun i _ => lf i) cf.2


private lemma smx_diag (f g : (ι → A) → ℝ) :
    (𝔼 x, f x * g x) = ∑ S : Finset ι, 𝔼 x, Coord f S x * Coord g S x := by
  calc
    _ = (𝔼 x, (∑ S, Coord f S x) * (∑ T, Coord g T x)) := by
      simp only [UFans.split]
    _ = _ := by
      simp_rw [sum_mul, mul_sum, expect_sum_comm]
      refine sum_congr rfl fun S _ => sum_eq_single_of_mem S (mem_univ _) ?_
      intro T _ h
      exact ortho (clean f S) (clean g T) h.symm

private lemma smx_factor (rp : 0 ≤ ρ) (rh : ρ < 1) (sp : 0 ≤ s) (sh : s ≤ 1) (d : ℕ) :
    (1 - (s^d)^2) * ρ^d ≤ 2*(1-s)/(1-ρ) := by
  let K := 2*(1-s)/(1-ρ)
  have hp : 0 < 1-ρ := sub_pos.mpr rh
  have kp : 0 ≤ K :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr sh)) hp.le
  have hK : K * (1-ρ) = 2*(1-s) := div_mul_cancel₀ _ hp.ne'
  change _ ≤ K
  induction d with
  | zero => simpa only [pow_zero, one_pow, sub_self, zero_mul] using kp
  | succ d ih =>
    have mp : (s^d)^2 * ρ^(d+1) ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (pow_nonneg sp _) (pow_le_one₀ sp sh))
        (pow_nonneg rp _) (pow_le_one₀ rp rh.le)
    have b : 0 ≤ 1 - s^2 := sub_nonneg.mpr (pow_le_one₀ sp sh)
    calc
      _ = (1 - (s^d)^2) * ρ^d * ρ + ((s^d)^2 * ρ^(d+1)) * (1 - s^2) := by
        rw [pow_succ s d, pow_succ ρ d]
        ring
      _ ≤ K * ρ + (1 - s^2) :=
        add_le_add (mul_le_mul_of_nonneg_right ih rp) (mul_le_of_le_one_left b mp)
      _ ≤ K := by linarith only [hK, sq_nonneg (1-s)]

private lemma smx_scalar (rp : 0 ≤ ρ) (rh : ρ < 1) (sp : 0 ≤ s) (sh : s ≤ 1)
    (d : ℕ) {a b z : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (hz : z^2 ≤ (ρ^2)^d * a * b) :
    (s^d)^2 * z ≤ z + 2*(1-s)/(1-ρ) * ((a+b)/2) := by
  have h : -z ≤ ρ^d * ((a+b)/2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [neg_sq, mul_pow]
    refine hz.trans ?_
    rw [← pow_mul ρ 2 d, Nat.mul_comm 2 d, pow_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a-b)]) (sq_nonneg _)
  have p : 0 ≤ 1 - (s^d)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (pow_nonneg sp _) (pow_le_one₀ sp sh))
  calc
    _ = z + (1 - (s^d)^2) * (-z) := by ring
    _ ≤ z + (1 - (s^d)^2) * (ρ^d * ((a+b)/2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h p)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (smx_factor rp rh sp sh d)
        (by positivity))

private lemma smx_energy (f : (ι → A) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ S, en f S) ≤ 1 := by
  unfold en
  rw [UFans.parseval]
  exact expect_le univ_nonempty fun x _ => pow_le_one₀ (hf x).1 (hf x).2

end
end UPulse
open UFans Finset UPulse
open scoped BigOperators

theorem ulam_cell_smoothing {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    {L R : ι → A → A → Prop} {ρ s : ℝ} {f g : (ι → A) → ℝ}
    (gap : Gap L R ρ) (rp : 0 ≤ ρ) (rh : ρ < 1)
    (lf : Live L f) (rg : Live R g)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (sp : 0 ≤ s) (sh : s ≤ 1) :
    (𝔼 x, smooth s f x * smooth s g x) ≤ (𝔼 x, f x * g x) + 2*(1-s)/(1-ρ) := by
  let K := 2*(1-s)/(1-ρ)
  have kp : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr sh))
    (sub_nonneg.mpr rh.le)
  have sector (S : Finset ι) :
      (𝔼 x, Coord (smooth s f) S x * Coord (smooth s g) S x) ≤
        (𝔼 x, Coord f S x * Coord g S x) + K * ((en f S + en g S)/2) := by
    have pt (x : ι → A) : Coord (smooth s f) S x * Coord (smooth s g) S x =
        (s^S.card)^2 * (Coord f S x * Coord g S x) := by
      rw [coord_smooth, coord_smooth]
      ring
    simp_rw [pt]
    rw [← mul_expect]
    exact smx_scalar rp rh sp sh S.card
      (show 0 ≤ en f S from expect_nonneg fun _ _ => sq_nonneg _)
      (show 0 ≤ en g S from expect_nonneg fun _ _ => sq_nonneg _)
      (mix_sector gap (lf.coord S) (rg.coord S) (clean f S) (clean g S))
  rw [smx_diag (smooth s f) (smooth s g), smx_diag f g]
  refine (sum_le_sum (s := univ) fun S _ => sector S).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← Finset.sum_div, sum_add_distrib]
  exact add_le_add le_rfl (mul_le_of_le_one_right kp
    (by linarith only [smx_energy f hf, smx_energy g hg]))
