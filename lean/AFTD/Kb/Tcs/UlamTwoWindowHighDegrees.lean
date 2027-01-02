import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_two_window_high_degrees

Topic: combinatorics   Node: 3b4db7dde827

Provenance: helper lemma. IN-3959. For the priority coupling toward ulam_three_regular_slices, OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/shift-3959.md.

Use the two-window hypotheses and the parameters h,H,K,p of ulam_two_window_projection. Let f be a real function on an arbitrary number of letters with centered components zero below degree (j+1)h. For each phase θ take a test gθ. On every fixed support the corresponding component of gθ is an orthogonal sum over exceptional sets B of at most j labels of functions seeing all ties and the letters in B. Suppose the averaged inner product of f and gθ equals the average squared norm of gθ, as for orthogonal projections. The latter is at most 3(j+1)/K times the squared norm of f.
-/

set_option maxHeartbeats 1300000
namespace UShift
open Finset UFans
open scoped BigOperators
noncomputable section
variable {ι A Z : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Field Z] [Fintype Z]
variable {τ : Z → A → Z} {L R : A → ℝ} {p : ℝ}

def masks (ι : Type) [Fintype ι] (j : ℕ) := (univ : Finset (Finset ι)).filter (fun B => B.card ≤ j)

/-- An orthogonal sum of functions seeing all the ties and at most j full letters. -/
def Few (j : ℕ) (τ : Z → A → Z) (g : Z → (ι → A) → ℝ) : Prop :=
  ∃ b : Z → Finset ι → (ι → A) → ℝ,
    (∀ θ x, (∑ B ∈ masks ι j, b θ B x) = g θ x) ∧
    (∀ θ, ∀ B ∈ masks ι j, ∀ C ∈ masks ι j, B ≠ C → (𝔼 x, b θ B x * b θ C x) = 0) ∧
    (∀ θ, ∀ B ∈ masks ι j, ∀ x y, (∀ i ∈ B, x i = y i) →
      τ θ ∘ x = τ θ ∘ y → b θ B x = b θ B y)


omit [Fintype ι] in
lemma pack (S : Finset ι) (h j : ℕ) (big : (j+1)*h ≤ S.card) :
    ∃ T : Fin (j+1) → Finset ι, (∀ i, T i ⊆ S ∧ (T i).card = h) ∧
      ∀ B : Finset ι, B.card ≤ j → ∃ i, Disjoint (T i) B := by
  induction j generalizing S with
  | zero =>
    obtain ⟨U, hu, cu⟩ := exists_subset_card_eq (show h ≤ S.card by simpa using big)
    refine ⟨fun _ => U, fun _ => ⟨hu, cu⟩, ?_⟩
    intro B hb
    have be : B = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    exact ⟨0, by simp [be]⟩
  | succ j ih =>
    change (j+1+1)*h ≤ S.card at big
    rw [Nat.add_mul, one_mul] at big
    obtain ⟨U, hu, cu⟩ := exists_subset_card_eq (show h ≤ S.card by omega)
    have room : (j+1)*h ≤ (S \ U).card := by
      rw [card_sdiff_of_subset hu, cu]
      omega
    obtain ⟨T, ht, avoid⟩ := ih (S \ U) room
    refine ⟨Fin.cons (α := fun _ : Fin (j+1+1) => Finset ι) U T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using And.intro hu cu
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(ht i).1.trans sdiff_subset, (ht i).2⟩
    intro B hb
    by_cases hd : Disjoint U B
    · exact ⟨0, by simpa only [Fin.cons_zero] using hd⟩
    obtain ⟨x, hx, xb⟩ := not_disjoint_iff.mp hd
    have lt : (B \ U).card < B.card :=
      card_lt_card ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub xb)).2 hx⟩
    obtain ⟨i, hi⟩ := avoid (B \ U) (by omega)
    refine ⟨i.succ, ?_⟩
    rw [Fin.cons_succ]
    exact disjoint_left.mpr fun _ hy yb =>
      disjoint_left.mp hi hy (mem_sdiff.mpr ⟨yb, (mem_sdiff.mp ((ht i).1 hy)).2⟩)



def put (T : Finset ι) (x : ι → A) (y : T → A) : ι → A :=
  fun i => if hi : i ∈ T then y ⟨i, hi⟩ else x i

lemma avg_put (T : Finset ι) (f : (ι → A) → ℝ) :
    (𝔼 x, 𝔼 y, f (put T x y)) = 𝔼 x, f x := by
  let t : (ι → A) × (T → A) → (ι → A) × (T → A) :=
    fun z => (put T z.1 z.2, fun i => z.1 i.val)
  have ht : Function.Involutive t := by
    intro z
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ T <;> simp [t, put, hi]
    · funext i
      simp only [t, put, dif_pos i.property]
  simpa only [UFans.eprod, t, Fintype.expect_const] using UFans.exinv t ht (fun z => f z.1)

lemma center_put {S T : Finset ι} {f : (ι → A) → ℝ} (cf : UFans.Clean S f)
    (ts : T ⊆ S) (x : ι → A) (i : T) (y : T → A) :
    (𝔼 u, f (put T x (Function.update y i u))) = 0 := by
  have e (u : A) : put T x (Function.update y i u) = Function.update (put T x y) i.val u := by
    funext k
    by_cases h : k = i.val
    · subst k
      simp only [put, dif_pos i.property, Function.update_self]
    rw [Function.update_of_ne h]
    by_cases hk : k ∈ T
    · have hk' : (⟨k, hk⟩ : T) ≠ i := fun he => h (congrArg Subtype.val he)
      simp only [put, dif_pos hk, Function.update_of_ne hk']
    · simp only [put, dif_neg hk]
  simp_rw [e]
  exact cf.2 i.val (ts i.property) (put T x y)



variable {K h j : ℕ} {H : ℝ}

lemma block_charge (w : Windows τ L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    {S T : Finset ι} (ts : T ⊆ S) (ht : T.card = h)
    {f : (ι → A) → ℝ} (cf : Clean S f)
    (g : Z → (ι → A) → ℝ)
    (cg : ∀ θ x (y z : T → A), τ θ ∘ y = τ θ ∘ z → g θ (put T x y) = g θ (put T x z)) :
    2*K*(𝔼 θ, 𝔼 x, f x * g θ x) ≤
      3*(𝔼 x, f x ^ 2) + (K:ℝ)*(𝔼 θ, 𝔼 x, g θ x ^ 2) := by
  have eq : Fintype.card T = h := by simpa using ht
  have one (x : ι → A) :
      2*K*(𝔼 θ, 𝔼 y, f (put T x y) * g θ (put T x y)) ≤
      3*(𝔼 y, f (put T x y) ^ 2) + (K:ℝ)*(𝔼 θ, 𝔼 y, g θ (put T x y) ^ 2) := by
    obtain ⟨a,_,proj,hb⟩ := tie_bound w (fun y => f (put T x y)) (center_put cf ts x)
      hk distinct ph (by rwa [eq]) (by rwa [eq])
    have test (θ : Z) :
        2 * (𝔼 y, f (put T x y) * g θ (put T x y)) ≤
        (𝔼 y, Lift τ a θ y ^ 2) + 𝔼 y, g θ (put T x y) ^ 2 := by
      obtain ⟨v,hv⟩ := (Function.factorsThrough_iff (f := fun y : T → A => τ θ ∘ y)
        (fun y => g θ (put T x y))).mp (fun ⦃y z⦄ he => cg θ x y z he)
      have e (y) : v (τ θ ∘ y) = g θ (put T x y) := (congrFun hv y).symm
      have hh := proj θ v
      simp only [e,sub_mul,expect_sub_distrib] at hh
      rw [sub_eq_zero.mp hh,mul_expect, ← expect_add_distrib]
      exact expect_le_expect fun y _ => by nlinarith only [sq_nonneg (Lift τ a θ y - g θ (put T x y))]
    have hq := expect_le_expect (s := univ) fun θ _ => test θ
    rw [← mul_expect,expect_add_distrib] at hq
    unfold power at hb
    linarith only [hb,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) K)]
  have c := expect_le_expect (s := univ) fun x _ => one x
  rw [← mul_expect, expect_add_distrib, ← mul_expect, ← mul_expect,
    expect_comm, expect_comm (f := fun x θ => 𝔼 y, g θ (put T x y) ^ 2)] at c
  have ev (θ : Z) := avg_put T (fun x => f x * g θ x)
  have ev2 (θ : Z) := avg_put T (fun x => g θ x ^ 2)
  simpa only [ev, ev2, avg_put T (fun x => f x ^ 2)] using c

lemma orth_sq {B X : Type} [Fintype X] (D : Finset B) (b : B → X → ℝ)
    (hb : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (𝔼 x, b i x * b j x) = 0) :
    (𝔼 x, (∑ i ∈ D, b i x)^2) = ∑ i ∈ D, 𝔼 x, (b i x)^2 := by
  classical
  simp only [sq,sum_mul,mul_sum,expect_sum_comm]
  exact sum_congr rfl fun i hi => sum_eq_single_of_mem i hi fun j hj ne => hb j hj i hi ne



lemma few_charge (w : Windows τ L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    {S : Finset ι} (big : (j+1)*h ≤ S.card)
    {f : (ι → A) → ℝ} (cf : Clean S f)
    {g : Z → (ι → A) → ℝ} (cg : Few j τ g) :
    2*K*(𝔼 θ, 𝔼 x, f x * g θ x) ≤
      3*(j+1:ℝ)*(𝔼 x, f x ^ 2) + (K:ℝ)*(𝔼 θ, 𝔼 x, g θ x ^ 2) := by
  classical
  obtain ⟨b,bs,bo,bt⟩ := cg
  obtain ⟨T, ht, hit⟩ := pack S h j big
  have avoid (B : Finset ι) : ∃ i, B ∈ masks ι j → Disjoint (T i) B := by
    by_cases H : B ∈ masks ι j
    · obtain ⟨i, hx⟩ := hit B (mem_filter.mp H).2
      exact ⟨i,fun _ => hx⟩
    exact ⟨0,fun h => (H h).elim⟩
  choose owner own using avoid
  let D (i) := (masks ι j).filter (fun B => owner B = i)
  let u (i) (θ : Z) (x : ι → A) := ∑ B ∈ D i, b θ B x
  have splitB (a : Finset ι → ℝ) : (∑ i, ∑ B ∈ D i, a B) = ∑ B ∈ masks ι j, a B := by
    simp only [D,sum_filter]
    rw [sum_comm]
    simp
  have tot (θ x) : (∑ i, u i θ x) = g θ x :=
    (splitB (fun B => b θ B x)).trans (bs θ x)
  have en (θ) : (∑ i, 𝔼 x, u i θ x ^ 2) = 𝔼 x, g θ x ^ 2 := by
    calc
      _ = ∑ i, ∑ B ∈ D i, 𝔼 x, b θ B x ^ 2 := by
        exact sum_congr rfl fun i _ => orth_sq (D i) (b θ) fun B hb C hc =>
          bo θ B (mem_filter.mp hb).1 C (mem_filter.mp hc).1
      _ = _ := by
        rw [splitB, ← orth_sq _ _ (bo θ)]
        simp only [bs]
  have one (i) := block_charge w hk distinct ph nh large (ht i).1 (ht i).2 cf (u i)
  have test (i) (θ x) (y z : T i → A) (e : τ θ ∘ y = τ θ ∘ z) :
      u i θ (put (T i) x y) = u i θ (put (T i) x z) := by
    refine sum_congr rfl fun B hb => ?_
    obtain ⟨hB,hi⟩ := mem_filter.mp hb
    have dj : Disjoint (T i) B := hi ▸ own B hB
    apply bt θ B hB
    · intro k hk'
      have nk : k ∉ T i := fun h => disjoint_left.mp dj h hk'
      simp [put,nk]
    funext k
    by_cases h : k ∈ T i
    · simpa [put,h] using congrFun e (⟨k,h⟩ : T i)
    simp [put,h]
  have sm := sum_le_sum (s := univ) fun i _ => one i (test i)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ← expect_sum_comm, ← expect_sum_comm (f := fun θ i => 𝔼 x, u i θ x ^ 2)] at sm
  simp only [en,← expect_sum_comm, ← mul_sum,tot,Nat.cast_succ] at sm
  linarith only [sm]

lemma split_dot (f g : (ι → A) → ℝ) :
    (∑ S, 𝔼 x, Coord f S x * Coord g S x) = 𝔼 x, f x * g x := by
  have he : (𝔼 x, (∑ S, Coord f S x) * (∑ S, Coord g S x)) =
      ∑ S, 𝔼 x, Coord f S x * Coord g S x := by
    simp only [sum_mul,mul_sum,expect_sum_comm]
    exact sum_congr rfl fun S hs => sum_eq_single_of_mem S hs fun T _ ne =>
      ortho (clean _ _) (clean _ _) ne
  simpa only [UFans.split] using he.symm


lemma high_corr (w : Windows τ L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, Coord f S x = 0)
    {g : Z → (ι → A) → ℝ} (cg : ∀ S, Few j τ (fun θ => Coord (g θ) S)) :
    2*K*(𝔼 θ, 𝔼 x, f x * g θ x) ≤
      3*(j+1:ℝ)*(𝔼 x, f x ^ 2) + (K:ℝ)*(𝔼 θ, 𝔼 x, g θ x ^ 2) := by
  have step (S : Finset ι) :
      2*K*(𝔼 θ, 𝔼 x, Coord f S x * Coord (g θ) S x) ≤
      3*(j+1:ℝ)*(𝔼 x, Coord f S x ^ 2) + (K:ℝ)*(𝔼 θ, 𝔼 x, Coord (g θ) S x ^ 2) := by
    rcases lt_or_ge S.card ((j+1)*h) with lt | ge
    · simp only [cf S lt,zero_mul,Fintype.expect_const,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        sq_nonneg _)
    exact few_charge w hk distinct ph nh large ge (clean f S) (cg S)
  have sm := sum_le_sum (s := univ) fun S _ => step S
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, parseval,
    ← expect_sum_comm, ← expect_sum_comm (f := fun θ S => 𝔼 x, Coord (g θ) S x ^ 2)] at sm
  simpa only [split_dot, parseval] using sm

end
end UShift

open scoped BigOperators

theorem ulam_two_window_high_degrees {ι A Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Field Z] [Fintype Z]
    {τ : Z → A → Z} {L R : A → ℝ} {p H : ℝ} {K h j : ℕ}
    (w : UShift.Windows τ L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, UFans.Coord f S x = 0)
    {g : Z → (ι → A) → ℝ} (cg : ∀ S, UShift.Few j τ (fun θ => UFans.Coord (g θ) S))
    (proj : (𝔼 θ, 𝔼 x, f x * g θ x) = 𝔼 θ, 𝔼 x, g θ x ^ 2) :
    (K:ℝ)*(𝔼 θ, 𝔼 x, g θ x ^ 2) ≤ 3*(j+1:ℝ)*(𝔼 x, f x ^ 2) := by
  have a := UShift.high_corr w hk distinct ph nh large cf cg
  rw [proj] at a
  linarith only [a]
