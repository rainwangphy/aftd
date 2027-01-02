import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSharedPhaseErasure
import AFTD.Kb.Tcs.UlamTieAndCellComparison
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamPositivePriorityWalk
import AFTD.Kb.Tcs.UlamTwoWindowPairing
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamConditionalInputBudget
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_erased_cell_model

Topic: combinatorics   Node: c177e4e554dc

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/erase-3959.md and guide-3959.md.

In a finite product with a shared phase, split each input into a uniform tie and an independent fiber. Suppose the output has conditional correlation at most ρ with the input at each tie, (l+2)ρ≤l+1, ρ≥0. Erase ties on J equal disjoint windows with pairwise uniform differences of shifts, so that one minus the erased mass is at most σ² with (k+2)σ≤k+1, σ≥0. For a model satisfying UPanel.Valid and η>0 with |J|η²≥1, the resulting uniform product representations satisfy both correlation and marginal requirements of ulam_tie_and_cell_comparison. The error from erasing window ties in the intermediate pairing is at most η for unit interval tests with input independent of the phase.
-/

set_option maxHeartbeats 2400000
namespace UPanel
open Finset UFans UPulse UTwin
open scoped BigOperators
noncomputable section
variable {ι A Z D E J Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Field Z] [Fintype Z] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
  [Fintype J] [Fintype Ω] [Nonempty Ω]

structure Panel (ι A Z D E : Type) where
  e : Z → A ≃ Z × D
  Q : Z → ι → A → E → A → E → Prop
  g : Z → (ι → A) → (ι → E) → ℝ
  era : A → Bool

def τ (V : Panel ι A Z D E) (θ : Z) (x : A) := (V.e θ x).1
def erased (V : Panel ι A Z D E) (x : A) : Prop := V.era x = true
instance (V : Panel ι A Z D E) : DecidablePred (erased V) := fun x => by unfold erased; infer_instance
def noise (V : Panel ι A Z D E) (θ : Z) (u : A × Z) :=
  if erased V u.1 then u.2 else τ V θ u.1

def Valid (V : Panel ι A Z D E) (J : Type) [Fintype J] (p₀ ρ : ℝ) (k : ℕ) : Prop :=
  (∀ θ x d, 0 ≤ V.g θ x d ∧ V.g θ x d ≤ 1) ∧
  (∀ θ, UCell.GapAt (V.e θ) (V.Q θ) ρ) ∧
  (∀ θ, ULatent.Exposed (V.Q θ) ∅ (V.g θ)) ∧
  (∃ L R p, p₀ ≤ p ∧ UShift.Windows (τ V) L R p) ∧
  ∃ (b : A → Z) (tag : A → J) (shift : J → Z → Z) (u σ : ℝ),
    UErase.Runs (erased V) (τ V) b tag shift u ∧
    0 ≤ σ ∧ ((k:ℝ)+2)*σ ≤ k+1 ∧ 1-u*Fintype.card J ≤ σ^2

variable {k l : ℕ} {p₀ ρ : ℝ} {V : Panel ι A Z D E}
lemma noise_gap (h : Valid V J p₀ ρ k) (θ : Z) :
    (∀ g : Z → ℝ, (𝔼 u : A × Z, g (noise V θ u)) = 𝔼 z, g z) ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ ((k:ℝ)+2)*σ ≤ k+1 ∧
      UPulse.Gap (fun _ : ι => fun a b : A × Z => a.1 = b.1)
        (fun _ : ι => fun a b : A × Z => noise V θ a = noise V θ b) σ := by
  obtain ⟨_, _, _, ⟨L, R, p, _, win⟩, b, tag, shift, u, σ, run, hn, hk, hs⟩ := h
  -- Erasure removes precisely the centered part of a test on the erased runs.
  have uni (g : Z → ℝ) : (𝔼 t : A × Z, g (noise V θ t)) = 𝔼 z, g z := by
    have row (x : A) : (𝔼 z, g (noise V θ (x,z))) =
        g (τ V θ x) - UErase.part (erased V) (τ V)
          (fun _ z => g z - 𝔼 w, g w) θ x := by
      by_cases hx : erased V x
      · simp only [noise, UErase.part, hx, if_true]
        ring
      · simp only [noise, UErase.part, hx, if_false, sub_zero, Fintype.expect_const]
    rw [UFans.eprod]
    simp only [row, expect_sub_distrib, win.uni θ g, UErase.part_mean run,
      Fintype.expect_const, sub_self, mul_zero, sub_zero]
  refine ⟨uni, σ, hn, hk, ?_⟩
  intro i f v hf hv _ hv0
  -- Choose a representative that has the requested tie under either erasure outcome.
  let pick (z : Z) : A × Z := ((V.e θ).symm (z, Classical.arbitrary D), z)
  have section_eq (z : Z) : noise V θ (pick z) = z := by
    simp [noise, pick, τ]
  let g (z : Z) := v (pick z)
  have fac (t : A × Z) : v t = g (noise V θ t) :=
    hv t (pick (noise V θ t)) (section_eq _).symm
  have center : (𝔼 z, g z) = 0 := by
    rw [← uni g]
    refine Eq.trans ?_ hv0
    exact expect_congr rfl fun t _ => (fac t).symm
  have vsq : (𝔼 t, v t ^ 2) = 𝔼 z, g z ^ 2 := by
    refine Eq.trans ?_ (uni (fun z => g z ^ 2))
    exact expect_congr rfl fun t _ => congrArg (fun y : ℝ => y ^ 2) (fac t)
  let F (x : A) := f (x, 0)
  have left (x : A) (z : Z) : f (x,z) = F x := hf (x,z) (x,0) rfl
  have fsq : (𝔼 t, f t ^ 2) = 𝔼 x, F x ^ 2 := by
    simp only [UFans.eprod, left, Fintype.expect_const]
  let m (x : A) := if erased V x then (0:ℝ) else g (τ V θ x)
  have avg (x : A) : (𝔼 z, v (x,z)) = m x := by
    calc
      _ = 𝔼 z, g (noise V θ (x,z)) := expect_congr rfl fun z _ => fac (x,z)
      _ = _ := by
        by_cases hx : erased V x <;> simp [noise, m, hx, center, Fintype.expect_const]
  have dot : (𝔼 t, f t * v t) = 𝔼 x, F x * m x := by
    rw [UFans.eprod]
    refine expect_congr rfl fun x _ => ?_
    simp only [left, ← mul_expect, avg]
  have msq : (𝔼 x, m x ^ 2) = (1-u*Fintype.card J) * (𝔼 z, g z ^ 2) := by
    have eq (x : A) : m x ^ 2 = g (τ V θ x) ^ 2 -
        UErase.part (erased V) (τ V) (fun _ z => g z ^ 2) θ x := by
      by_cases hx : erased V x <;> simp [m, UErase.part, hx]
    simp only [eq, expect_sub_distrib, win.uni θ (fun z => g z ^ 2),
      UErase.part_mean run, sub_mul, one_mul]
  rw [dot, fsq, vsq]
  calc
    _ ≤ (𝔼 x, F x ^ 2) * (𝔼 x, m x ^ 2) := expect_mul_sq_le_sq_mul_sq univ F m
    _ = (1-u*Fintype.card J) * (𝔼 x, F x ^ 2) * (𝔼 z, g z ^ 2) := by rw [msq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (expect_nonneg fun _ _ => sq_nonneg _))
      (expect_nonneg fun _ _ => sq_nonneg _)

lemma map_all {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : X → Y) (hp : ∀ g : Y → ℝ, (𝔼 a, g (P a)) = 𝔼 u, g u) (f : (ι → Y) → ℝ) :
    (𝔼 x, f (P ∘ x)) = 𝔼 y, f y := by
  have aux (S : Finset ι) : (𝔼 x, 𝔼 y, f (mix S (P ∘ x) y)) = 𝔼 y, f y := by
    induction S using Finset.induction_on with
    | empty =>
      have e (x y : ι → Y) : mix ∅ x y = y := by funext i; simp [mix]
      simp only [e, Fintype.expect_const]
    | @insert i S hi ih =>
      rw [← ih, ← avupd i (fun x => 𝔼 y, f (mix (insert i S) (P ∘ x) y))]
      refine expect_congr rfl fun x _ => ?_
      rw [expect_comm, ← avupd i (fun y => f (mix S (P ∘ x) y))]
      refine expect_congr rfl fun y _ => ?_
      have a (u : X) :
          mix (insert i S) (P ∘ Function.update x i u) y =
            mix S (P ∘ x) (Function.update y i (P u)) := by
        funext j
        by_cases j' : j = i
        · subst j; simp [mix,hi]
        simp [mix,j']
      simp_rw [a]
      exact hp (fun v => f (mix S (P ∘ x) (Function.update y i v)))
  have eq (x y : ι → Y) : mix univ x y = x := by funext; simp [mix]
  simpa only [eq, Fintype.expect_const] using aux univ

lemma product {X Y : Type} [Fintype X] [Fintype Y]
    (f : (ι → X × Y) → ℝ) :
    (𝔼 w, f w) = 𝔼 x : ι → X, 𝔼 y : ι → Y, f (fun i => (x i, y i)) := by
  rw [← UFans.eprod (fun w : (ι → X) × (ι → Y) => f (fun i => (w.1 i,w.2 i)))]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => X)
    (fun _ => Y)) _ _ (fun _ => rfl)

def input (V : Panel ι A Z D E) (θ : Z) (z : ι → Z) (d : ι → D × E) (i : ι) :=
  (V.e θ).symm (z i,(d i).1)

def output (V : Panel ι A Z D E) (θ : Z) (z : ι → Z) (d : ι → D × E) :=
  V.g θ (input V θ z d) (fun i => (d i).2)

lemma joint_law (V : Panel ι A Z D E) (θ : Z)
    (g : (ι → Z) → (ι → A) → (ι → E) → ℝ) :
    (𝔼 z, 𝔼 d, g z (input V θ z d) (fun i => (d i).2)) =
      𝔼 x, 𝔼 u, g (τ V θ ∘ x) x u := by
  let h (v : ι → Z × D) := 𝔼 u, g (fun i => (v i).1) ((V.e θ).symm ∘ v) u
  have a := map_all (V.e θ).symm
    (fun b => Fintype.expect_equiv (V.e θ).symm _ b (fun _ => rfl))
    (fun x => 𝔼 u, g (τ V θ ∘ x) x u)
  rw [← a]
  have b : (𝔼 v, h v) = 𝔼 v, 𝔼 u, g (τ V θ ∘ (V.e θ).symm ∘ v) ((V.e θ).symm ∘ v) u := by
    refine expect_congr rfl fun v _ => ?_
    have e : (τ V θ ∘ (V.e θ).symm ∘ v) = fun i => (v i).1 := by funext i; simp [τ]
    rw [e]
  rw [← b, product h]
  refine expect_congr rfl fun z _ => ?_
  rw [product]
  rfl

lemma noisy_law (V : Panel ι A Z D E) (θ : Z)
    (f : (ι → A) → ℝ) (g : (ι → Z) → ℝ) :
    (𝔼 w : ι → A × Z, f (fun i => (w i).1) * g (noise V θ ∘ w)) =
      𝔼 x, f x * (𝔼 y, g (UErase.feed (erased V) (τ V) ∅ θ x y)) := by
  rw [product]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun y _ => ?_
  have eq : noise V θ ∘ (fun i => (x i, y i)) = UErase.feed (erased V) (τ V) ∅ θ x y := by
    funext i
    by_cases h : erased V (x i) <;> simp [noise,UErase.feed,h]
  rw [eq]

def channel (F : Ω → Panel ι A Z D E) :
    UTwin.Coupling ι A (Ω × Z) (ι → Z) (A × Z) (D × E) where
  sample _ x i := (x i).1
  noisy o x := noise (F o.1) o.2 ∘ x
  exactInput o := input (F o.1) o.2

def observed (F : Ω → Panel ι A Z D E) (o : Ω × Z) := output (F o.1) o.2

def jointMean (V : Panel ι A Z D E) (f : (ι → A) → ℝ) :=
  𝔼 θ, 𝔼 x, 𝔼 d, f x * V.g θ x d

def outMean (V : Panel ι A Z D E) :=
  𝔼 θ, 𝔼 x, 𝔼 d, V.g θ x d

def copy (f : Ω → (ι → A) → ℝ) (o : Ω × Z) := f o.1

lemma input_site (V : Panel ι A Z D E) (θ : Z) (z : ι → Z) :
    Site (input V θ z) := by
  intro x i a
  refine ⟨(V.e θ).symm (z i,a.1),?_⟩
  funext j
  by_cases b : j = i <;> simp [input,b]

lemma correct (F : Ω → Panel ι A Z D E) (h : ∀ o, Valid (F o) J p₀ ρ k) :
    UTwin.Correct (channel F) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro o x i a
    exact ⟨a.1,by funext j; by_cases b : j = i <;> simp [channel,b]⟩
  · intro o z
    exact input_site _ _ _
  · intro o f
    change (𝔼 x : ι → A × Z, f (fun i => (x i).1)) = _
    rw [product]
    simp
  · intro o a
    exact map_all _ (noise_gap (h o.1) o.2).1 a
  · intro o a
    simpa only [Fintype.expect_const, channel] using
      joint_law (F o.1) o.2 (fun _ x _ => a x)

lemma obs_range (F : Ω → Panel ι A Z D E) (h : ∀ o, Valid (F o) J p₀ ρ k) :
    ∀ o z y, 0 ≤ observed F o z y ∧ observed F o z y ≤ 1 :=
  fun o _ _ => (h o.1).1 o.2 _ _

lemma fits (F : Ω → Panel ι A Z D E) (h : ∀ o, Valid (F o) J p₀ ρ k)
    (rp : 0 ≤ ρ) (rb : ((l:ℝ)+2)*ρ ≤ l+1) (f : Ω → (ι → A) → ℝ) :
    UTwin.Fits (channel F) (copy f) (observed F) k l := by
  constructor
  · rintro ⟨o,θ⟩
    obtain ⟨σ,sp,sb,gap⟩ := (noise_gap (h o) θ).2
    refine ⟨_,_,σ,gap,sp,sb,?_,?_⟩
    · intro i x a b e
      have eq : (fun j => (Function.update x i a j).1) = fun j => (Function.update x i b j).1 := by
        funext j
        by_cases p : j = i <;> simp [p,e]
      exact congrArg (f o) eq
    intro i x a b e
    have eq : noise (F o) θ ∘ Function.update x i a =
        noise (F o) θ ∘ Function.update x i b := by
      funext j
      by_cases p : j = i <;> simp [p,e]
    exact congrArg (fun z => 𝔼 y, output (F o) θ z y) eq
  rintro ⟨o,θ⟩ z
  let V := F o
  refine ⟨(fun _ (a b : D × E) => a.1 = b.1),
    (fun i a b => V.Q θ i ((V.e θ).symm (z i,a.1)) a.2 ((V.e θ).symm (z i,b.1)) b.2),
    ρ,?_,rp,rb,?_,?_⟩
  · intro i
    exact (h o).2.1 θ (z i) i
  · intro i x a b e
    refine congrArg (f o) ?_
    funext j
    by_cases p : j = i <;> simp [channel,input,p,e]
  intro i x a b e
  have ee (u : D × E) : input V θ z (Function.update x i u) =
      Function.update (input V θ z x) i ((V.e θ).symm (z i,u.1)) := by
    funext j
    by_cases p : j = i <;> simp [input,p]
  have dd (u : D × E) : (fun j => (Function.update x i u j).2) =
      Function.update (fun j => (x j).2) i u.2 := by
    funext j
    by_cases p : j = i <;> simp [p]
  change output V θ z (Function.update x i a) = output V θ z (Function.update x i b)
  simp only [output,ee,dd]
  exact (h o).2.2.1 θ i (notMem_empty _) _ _ _ _ _ _ e

lemma means_eq (F : Ω → Panel ι A Z D E) (f : Ω → (ι → A) → ℝ) :
    means (copy f) (observed F) =
      𝔼 o, (𝔼 x, f o x) * outMean (F o) := by
  unfold means outMean
  rw [UFans.eprod]
  refine expect_congr rfl fun o _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun θ _ => ?_
  exact congrArg (fun z => (𝔼 x, f o x) * z)
    (joint_law (F o) θ (fun _ => (F o).g θ))

lemma joint_eq (F : Ω → Panel ι A Z D E) (f : Ω → (ι → A) → ℝ) :
    joint (channel F) (copy f) (observed F) = 𝔼 o, jointMean (F o) (f o) := by
  unfold joint jointMean
  rw [UFans.eprod]
  refine expect_congr rfl fun o _ => expect_congr rfl fun θ _ => ?_
  exact joint_law (F o) θ (fun _ x d => f o x * (F o).g θ x d)

lemma erase_cost {η : ℝ} (he : 0 < η) (size : 1 ≤ Fintype.card J * η^2)
    (hv : Valid V J p₀ ρ k)
    (f : (ι → A) → ℝ) (g : Z → (ι → Z) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ θ z, 0 ≤ g θ z ∧ g θ z ≤ 1) :
    (𝔼 θ, 𝔼 x, f x * UErase.test (erased V) (τ V) g ∅ θ x) ≤
      (𝔼 θ, 𝔼 x, f x * g θ (τ V θ ∘ x)) + η := by
  obtain ⟨_,_,_,_,b,tag,shift,u,σ,run,_⟩ := hv
  let a (θ) (x : ι → A) := UErase.test (erased V) (τ V) g ∅ θ x
  let d (x : ι → A) := 𝔼 θ, (g θ (τ V θ ∘ x) - a θ x)
  have b₀ : Fintype.card J * (𝔼 x, d x ^ 2) ≤ 1 := by
    refine le_trans (le_add_of_nonneg_right (expect_nonneg (s := univ) fun θ _ =>
      expect_nonneg (s := univ) fun x _ => sq_nonneg (a θ x))) ?_
    refine (ulam_shared_phase_erasure run g).trans ?_
    exact expect_le univ_nonempty fun θ _ => expect_le univ_nonempty fun x _ =>
      pow_le_one₀ (hg θ _).1 (hg θ _).2
  have jp : 0 < (Fintype.card J:ℝ) :=
    pos_of_mul_pos_left (zero_lt_one.trans_le size) (sq_nonneg _)
  have bd : (𝔼 x, |d x|) ≤ η := by
    apply le_of_sq_le_sq _ he.le
    refine (UFans.jensen _).trans ?_
    simp only [sq_abs]
    exact le_of_mul_le_mul_left (b₀.trans size) jp
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ bd
  simp only [← expect_sub_distrib]
  rw [expect_comm]
  refine expect_le_expect fun x _ => ?_
  simp only [← mul_sub, ← mul_expect]
  have e : (𝔼 θ, (UErase.test (erased V) (τ V) g ∅ θ x - g θ (τ V θ ∘ x))) = -d x := by
    simp only [a,d,expect_sub_distrib, neg_sub]
  rw [e]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (hf x).1).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hf x).2)

lemma noisy_error {η : ℝ} (he : 0 < η) (size : 1 ≤ Fintype.card J * η^2)
    (F : Ω → Panel ι A Z D E) (h : ∀ o, Valid (F o) J p₀ ρ k)
    (f : Ω → (ι → A) → ℝ) (hf : ∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) :
    noisyPair (channel F) (copy f) (observed F) ≤
      tiePair (channel F) (copy f) (observed F) + η := by
  unfold noisyPair tiePair
  rw [UFans.eprod, UFans.eprod, ← Fintype.expect_const (ι := Ω) η, ← expect_add_distrib]
  refine expect_le_expect fun o _ => ?_
  let V := F o
  let G (θ : Z) (z : ι → Z) := 𝔼 d, output V θ z d
  have pos (θ : Z) (z : ι → Z) : 0 ≤ G θ z ∧ G θ z ≤ 1 :=
    ⟨expect_nonneg fun d _ => ((h o).1 θ _ _).1,
      expect_le univ_nonempty fun d _ => ((h o).1 θ _ _).2⟩
  refine le_trans ?_ ((erase_cost he size (h o) (f o) G (hf o) pos).trans ?_)
  · exact le_of_eq (expect_congr rfl fun θ _ => noisy_law V θ (f o) (G θ))
  refine add_le_add (le_of_eq ?_) le_rfl
  refine expect_congr rfl fun θ _ => ?_
  have j := joint_law V θ (fun z x _ => f o x * G θ z)
  simp only [← expect_mul,Fintype.expect_const] at j
  exact j.symm

end
end UPanel
open UPanel UTwin
open scoped BigOperators

theorem ulam_erased_cell_model {ι A Z D E J Ω : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Field Z] [Fintype Z] [Fintype D] [Nonempty D]
    [Fintype E] [Nonempty E] [Fintype J] [Fintype Ω] [Nonempty Ω]
    {k l : ℕ} {p₀ ρ η : ℝ} (he : 0 < η) (size : 1 ≤ Fintype.card J * η^2)
    (F : Ω → UPanel.Panel ι A Z D E) (h : ∀ o, UPanel.Valid (F o) J p₀ ρ k)
    (rp : 0 ≤ ρ) (rb : ((l:ℝ)+2)*ρ ≤ l+1)
    (f : Ω → (ι → A) → ℝ) (hf : ∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) :
    UTwin.Correct (UPanel.channel F) ∧
    UTwin.Fits (UPanel.channel F) (UPanel.copy f) (UPanel.observed F) k l ∧
    (∀ o z y, 0 ≤ UPanel.observed F o z y ∧ UPanel.observed F o z y ≤ 1) ∧
    UTwin.means (UPanel.copy f) (UPanel.observed F) =
      (𝔼 o, (𝔼 x, f o x) * UPanel.outMean (F o)) ∧
    UTwin.joint (UPanel.channel F) (UPanel.copy f) (UPanel.observed F) =
      (𝔼 o, UPanel.jointMean (F o) (f o)) ∧
    UTwin.noisyPair (UPanel.channel F) (UPanel.copy f) (UPanel.observed F) ≤
      UTwin.tiePair (UPanel.channel F) (UPanel.copy f) (UPanel.observed F) + η := by
  exact ⟨UPanel.correct F h, UPanel.fits F h rp rb f, UPanel.obs_range F h,
    UPanel.means_eq F f, UPanel.joint_eq F f, UPanel.noisy_error he size F h f hf⟩
