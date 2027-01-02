import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoWindowPairing
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamConditionalInputBudget

/-!
# ulam_two_window_smoothing

Topic: combinatorics   Node: 4ba5786c1e10

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/energy-3959.md.

For each ε>0, positive lower bound on the two equal window masses and conditional correlation bound ρ with ρ²<1, there is s in [0,1) and a characteristic cutoff independent of the finite alphabet and dimension. In the two-window model, for any [0,1] input test independent of the shared phase and any [0,1] phase-dependent test seeing all output observations, replacing the input test by its s-smoothed version increases the averaged pairing by at most ε.
-/

set_option maxHeartbeats 2200000

namespace UWindow
open Finset UFans UPulse
open scoped BigOperators
noncomputable section
variable {ι A Z D E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Field Z] [Fintype Z] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

def cut (m : ℕ) (s : ℝ) (f : (ι → A) → ℝ) (x : ι → A) :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card < m),
    (s^S.card-1)*Coord f S x

def tail (m : ℕ) (s : ℝ) (f : (ι → A) → ℝ) (x : ι → A) :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => m ≤ S.card),
    (s^S.card-1)*Coord f S x

variable {ρ p₀ p ε s : ℝ}


open Filter Topology in
private lemma cutoff_left (m : ℕ) (he : 0 < ε) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ 1 - s^m ≤ ε/2 := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun s : ℝ => s^m) (𝓝[<] 1) (𝓝 1) := by
    simpa only [one_pow] using hid.pow m
  have hp : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s :=
    hid.eventually (Ioi_mem_nhds zero_lt_one)
  have hl : ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 := self_mem_nhdsWithin
  have hs : ∀ᶠ s : ℝ in 𝓝[<] 1, 1 - ε/2 < s^m :=
    hpow.eventually (Ioi_mem_nhds (show 1 - ε/2 < 1 by linarith))
  obtain ⟨s, sp, sl, se⟩ := (hp.and (hl.and hs)).exists
  exact ⟨s, sp.le, sl, by linarith only [se]⟩

lemma cutoff (hp : 0 < p₀) (hr : ρ^2 < 1) (he : 0 < ε) :
    ∃ (K j h : ℕ) (r H s : ℝ), 0 < K ∧ 0 < r ∧ 0 < H ∧
      (h:ℝ) ≤ H^2 ∧ (K:ℝ)^3 * H ≤ p₀ * h ∧ r^2 ≤ (j:ℝ)+1 ∧
      ((j:ℝ)+1)*r^2 ≤ K ∧ 5*(1-ρ^2)+2 ≤ 2*r*(ε/2)*(1-ρ^2) ∧
      0 ≤ s ∧ s < 1 ∧ 1-s^((j+1)*h) ≤ ε/2 := by
  have gap : 0 < 1-ρ^2 := sub_pos.mpr hr
  let r := (5*(1-ρ^2)+2) / (ε*(1-ρ^2))
  have rp : 0 < r := div_pos (add_pos (mul_pos (by norm_num) gap) (by norm_num)) (mul_pos he gap)
  have cost : 5*(1-ρ^2)+2 ≤ 2*r*(ε/2)*(1-ρ^2) := by
    apply le_of_eq
    calc
      _ = r * (ε*(1-ρ^2)) := (div_mul_cancel₀ _ (mul_pos he gap).ne').symm
      _ = _ := by ring
  let j := ⌈r^2⌉₊
  have hj : r^2 ≤ (j:ℝ)+1 := (Nat.le_ceil (r^2)).trans (le_add_of_nonneg_right zero_le_one)
  let K := ⌈((j:ℝ)+1)*r^2⌉₊
  have hk : ((j:ℝ)+1)*r^2 ≤ K := Nat.le_ceil _
  have kp : 0 < K := Nat.ceil_pos.mpr (by positivity)
  let m := ⌈(K:ℝ)^3 / p₀⌉₊
  have hm : (K:ℝ)^3 / p₀ ≤ m := Nat.le_ceil _
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨s, sp, sl, se⟩ := cutoff_left ((j+1)*(m^2)) he
  refine ⟨K, j, m^2, r, (m:ℝ), s, kp, rp, mp, ?_, ?_, hj, hk, cost, sp, sl, se⟩
  · simp only [Nat.cast_pow, le_refl]
  calc
    _ ≤ ((m:ℝ)*p₀)*m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hm) mp.le
    _ = _ := by rw [Nat.cast_pow]; ring

lemma decompose (m : ℕ) (hs : 0 ≤ s) (hs' : s ≤ 1) (f : (ι → A) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∀ x, smooth s f x - f x = cut m s f x + tail m s f x) ∧
    (𝔼 x, cut m s f x ^ 2) ≤ (1-s^m)^2 ∧
    (𝔼 x, tail m s f x ^ 2) ≤ 1 ∧
    (∀ S : Finset ι, S.card < m → ∀ x, Coord (tail m s f) S x = 0) := by
  let F := fun (S : Finset ι) (x : ι → A) => (s ^ S.card - 1) * Coord f S x
  have cf (S : Finset ι) : Clean S (F S) := by
    constructor
    · intro x y
      simp only [F, (clean f S).1]
    · intro i hi x
      simp only [F, ← mul_expect, (clean f S).2 i hi x, mul_zero]
  have bound (R : Finset (Finset ι)) (a : ℝ) (ha : ∀ S ∈ R, 1 - s ^ S.card ≤ a) :
      (𝔼 x, (∑ S ∈ R, F S x)^2) ≤ a^2 := by
    have total : (∑ S ∈ R, 𝔼 x, Coord f S x ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ S, 𝔼 x, Coord f S x ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ R) fun _ _ _ =>
            expect_nonneg fun _ _ => sq_nonneg _
        _ = 𝔼 x, f x ^ 2 := UFans.parseval f
        _ ≤ 1 := expect_le univ_nonempty fun x _ => pow_le_one₀ (hf x).1 (hf x).2
    rw [orthsum F cf]
    refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg a) total)
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    simp only [F, mul_pow, ← mul_expect]
    rw [sub_sq_comm (s ^ S.card) 1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hs hs')) (ha S hS) 2)
      (expect_nonneg fun _ _ => sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have full : (∑ S, F S x) = smooth s f x - f x := by
      simp only [F, sub_mul, one_mul, sum_sub_distrib, UFans.split, smooth]
    have parts := sum_filter_add_sum_filter_not univ (fun S : Finset ι => S.card < m)
      (fun S => F S x)
    simpa only [cut, tail, F, not_lt] using full.symm.trans parts.symm
  · refine bound ((univ : Finset (Finset ι)).filter (fun S => S.card < m)) (1-s^m) ?_
    intro S hS
    have h : S.card < m := (mem_filter.mp hS).2
    exact sub_le_sub_left (pow_le_pow_of_le_one hs hs' h.le) 1
  · have ht := bound ((univ : Finset (Finset ι)).filter (fun S => m ≤ S.card)) 1
      (fun S _ => sub_le_self _ (pow_nonneg hs _))
    simpa only [tail, F, one_pow] using ht
  · intro S hS x
    unfold Coord
    refine sum_eq_zero fun T hT => ?_
    have pz : pin T (tail m s f) x = 0 := by
      change (𝔼 y, ∑ U ∈ (univ : Finset (Finset ι)).filter (fun U => m ≤ U.card),
        F U (mix T x y)) = 0
      rw [expect_sum_comm]
      refine sum_eq_zero fun U hU => ?_
      have hu : m ≤ U.card := (mem_filter.mp hU).2
      have nt : ¬ U ⊆ T := fun ut =>
        (not_le_of_gt hS) (hu.trans (card_le_card (ut.trans (mem_powerset.mp hT))))
      change pin T (F U) x = 0
      rw [pin_clean (cf U), if_neg nt]
    rw [pz, mul_zero]

lemma smoothing {K j h : ℕ} {r H : ℝ}
    (hr : ρ^2 < 1) (he : 0 < ε) (hk : 0 < K) (rp : 0 < r) (hp : 0 < H)
    (hn : (h:ℝ) ≤ H^2) (hl : (K:ℝ)^3 * H ≤ p * h)
    (hj : r^2 ≤ (j:ℝ)+1) (hK : ((j:ℝ)+1)*r^2 ≤ K)
    (hc : 5*(1-ρ^2)+2 ≤ 2*r*(ε/2)*(1-ρ^2)) (hs : 0 ≤ s) (hs' : s < 1)
    (sm : 1-s^((j+1)*h) ≤ ε/2)
    (e : Z → A ≃ Z × D) {L R : A → ℝ} (w : UShift.Windows (fun θ a => (e θ a).1) L R p)
    (dist : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (Q : Z → ι → A → E → A → E → Prop) (gap : ∀ θ, UCell.GapAt (e θ) (Q θ) ρ)
    (f : (ι → A) → ℝ) (g : Z → (ι → A) → (ι → E) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ θ x u, 0 ≤ g θ x u ∧ g θ x u ≤ 1)
    (ex : ∀ θ, ULatent.Exposed (Q θ) ∅ (g θ)) :
    (𝔼 θ, 𝔼 x, 𝔼 u, smooth s f x * g θ x u) ≤ (𝔼 θ, 𝔼 x, 𝔼 u, f x * g θ x u) + ε := by
  let m := (j+1)*h
  obtain ⟨dec,low,high,vanish⟩ := decompose m hs hs'.le f hf
  have pp := sub_pos.mpr hr
  have gs : (𝔼 θ, 𝔼 x, 𝔼 u, g θ x u ^ 2) ≤ 1 :=
    expect_le univ_nonempty fun θ _ => expect_le univ_nonempty fun x _ =>
      expect_le univ_nonempty fun u _ => pow_le_one₀ (hg θ x u).1 (hg θ x u).2
  have loss : (𝔼 θ, 𝔼 x, 𝔼 u, tail m s f x * g θ x u) ≤ ε/2 := by
    have h₀ := ulam_two_window_pairing (r := r) (j := j) (N := 0) e w hk dist hp hn hl hj hK Q gap hr
      (fun _ (_ : Unit) => ∅) (fun θ _ => g θ) (by simp) (fun θ _ x d => (hg θ x d).1)
      (fun θ _ => ex θ) vanish
    simp only [Fintype.sum_unique, Nat.cast_zero, add_zero,mul_one] at h₀
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
    apply le_of_mul_le_mul_right _ pp
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) pp.le) (h₀.trans ?_)
    have a := mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 4*(1-ρ^2))
    have b := mul_le_mul_of_nonneg_left gs (by positivity : 0 ≤ 1-ρ^2+2)
    linarith only [a,b,hc]
  have small : (𝔼 θ, 𝔼 x, 𝔼 u, cut m s f x * g θ x u) ≤ ε/2 := by
    have q : (𝔼 x, |cut m s f x|) ≤ 1 - s^m := by
      apply le_of_sq_le_sq _ (sub_nonneg.mpr (pow_le_one₀ hs hs'.le))
      simpa only [sq_abs] using (UFans.jensen (fun x => |cut m s f x|)).trans
        (by simpa only [sq_abs] using low : (𝔼 x, |cut m s f x| ^ 2) ≤ (1-s^m)^2)
    refine expect_le univ_nonempty fun θ _ => le_trans ?_ (q.trans sm)
    refine expect_le_expect fun x _ => expect_le univ_nonempty fun u _ => ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hg θ x u).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hg θ x u).2)
  apply sub_le_iff_le_add'.mp
  simp only [← expect_sub_distrib, ← sub_mul, dec, add_mul, expect_add_distrib]
  linarith only [small,loss]

end
end UWindow
open scoped BigOperators

theorem ulam_two_window_smoothing {ρ p₀ ε : ℝ} (hp : 0 < p₀)
    (hr : ρ^2 < 1) (he : 0 < ε) :
    ∃ (K : ℕ) (s : ℝ), 0 < K ∧ 0 ≤ s ∧ s < 1 ∧
    ∀ {ι A Z D E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      [Field Z] [Fintype Z] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
      (e : Z → A ≃ Z × D) {L R : A → ℝ} {p : ℝ}, p₀ ≤ p →
      UShift.Windows (fun θ a => (e θ a).1) L R p →
      (∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k) →
      ∀ Q : Z → ι → A → E → A → E → Prop, (∀ θ, UCell.GapAt (e θ) (Q θ) ρ) →
      ∀ (f : (ι → A) → ℝ) (g : Z → (ι → A) → (ι → E) → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ θ x u, 0 ≤ g θ x u ∧ g θ x u ≤ 1) →
      (∀ θ, ULatent.Exposed (Q θ) ∅ (g θ)) →
      (𝔼 θ, 𝔼 x, 𝔼 u, UPulse.smooth s f x * g θ x u) ≤
        (𝔼 θ, 𝔼 x, 𝔼 u, f x * g θ x u) + ε := by
  obtain ⟨K,j,h,r,H,s,hk,rp,hp',hn,hl,hj,hK,hc,hs,hs',sm⟩ := UWindow.cutoff hp hr he
  refine ⟨K,s,hk,hs,hs',?_⟩
  intro ι A Z D E _ _ _ _ _ _ _ _ _ _ e L R p pp w dist Q gap f g hf hg ex
  exact UWindow.smoothing hr he hk rp hp' hn
    (hl.trans (mul_le_mul_of_nonneg_right pp (Nat.cast_nonneg h))) hj hK hc hs hs' sm
    e w dist Q gap f g hf hg ex
