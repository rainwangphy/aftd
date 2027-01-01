import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamTwoTrackMatching
import AFTD.Kb.Tcs.UlamDisjointEdgeExpectation
import AFTD.Kb.Tcs.UlamMatchingCoverage
import AFTD.Kb.Tcs.UlamAbsoluteFluctuations

/-!
# ulam_linear_threshold_cost

Topic: combinatorics   Node: f5945d8bf64d

Provenance: original. Related work: IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Toward the uniform case at common length three in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/matching.md.

Let n be at least eight, and let a family F of permutations have longest common subsequence at least three in every pair. For a real n by n matrix of total sum zero write S for its assignment sum on a uniform permutation. Suppose that S is at least a threshold on F and at most the same threshold outside F. If all absolute two by two alternating sums are at most b, where b is nonnegative, then the density of F times the variance of S is at most 296 times b squared.
-/

set_option maxHeartbeats 1800000
namespace UWeak
open UBound Finset
open scoped BigOperators

variable {n : ℕ}
lemma profit (A : Fin n → Fin n → ℝ) {M : Finset (Edge n)} (m : Good M)
    (p : Word n) (θ : ℝ)
    (upper : ∀ H ⊆ M, ∀ q : Word n, (∀ e ∈ H, q e.1 = p e.2 ∧ q e.2 = p e.1) →
      (∀ i, (∀ e ∈ H, i ≠ e.1 ∧ i ≠ e.2) → q i = p i) → score A q ≤ θ) :
    zsum A M p + 2*score A p - (∑ e ∈ M, gap A p e) ≤ 2*θ := by
  classical
  let H := M.filter (fun e => gap A p e < 0)
  have sub : H ⊆ M := filter_subset _ _
  obtain ⟨τ,sw,fix,eq⟩ := flip_set A (m.sub sub)
  have a := upper H sub (τ.trans p)
    (fun e h => by simp [(sw e h).1,(sw e h).2])
    (fun i h => by simp [fix i h])
  rw [eq] at a
  have e : zsum A M p = ∑ i ∈ M, gap A p i - 2*(∑ i ∈ H, gap A p i) := by
    unfold H
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : gap A p i < 0
    · rw [if_pos h,abs_of_neg h]; ring
    rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
    ring
  linarith only [a,e]

lemma four_sq (r s t v u : ℝ) (vp : 0 ≤ v) (h : r+s+t ≤ 2*u) :
    v^2 ≤ 4*((r-v)^2 + s^2 + t^2 + 4*(max u 0)^2) := by
  have hu : 0 ≤ max u 0 := le_max_right _ _
  have hyp : v ≤ (v-r) - s - t + 2*max u 0 := by linarith [le_max_left u 0]
  have sq := pow_le_pow_left₀ vp hyp 2
  nlinarith only [sq,sq_nonneg (v-r+s),sq_nonneg (t+2*max u 0),
    sq_nonneg ((v-r)-s+t-2*max u 0)]

lemma cancel_mean (A : Fin n → Fin n → ℝ) {M : Finset (Edge n)} (m : Good M)
    (hn : 8 ≤ n) (F : Fam n) (anti : Anti F (n-3)) (θ : ℝ)
    (high : ∀ p ∈ F, θ ≤ score A p) (low : ∀ p ∉ F, score A p ≤ θ) :
    (F.card:ℝ)*(𝔼 p, zsum A M p)^2 ≤
      296*(n.factorial:ℝ)*(𝔼 p, score A p^2) := by
  classical
  let V := 𝔼 p, score A p^2
  let μ := 𝔼 p, zsum A M p
  have μp : 0 ≤ μ := expect_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨σ,rel⟩ := ulam_two_track_matching M m.1 m.2.1 m.2.2
  obtain ⟨τ,_,_,eq⟩ := flip_set A m
  let L (p : Word n) := (zsum A M p - μ)^2 + score A p^2 + score A (τ.trans p)^2
  let G := F.image (fun a => σ.symm.trans a)
  have size : G.card = F.card := card_image_of_injective _ (by
    intro x y h
    apply Equiv.ext
    intro i
    simpa using congrArg (fun z : Word n => z (σ i)) h)
  have term (p : Word n) (hp : p ∈ G) : μ^2 ≤ 4*(L p + 4*(max θ 0)^2) := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp hp
    have base : σ.trans p ∈ F := by
      have eqx : σ.trans p = x := by rw [← ex]; ext i; simp
      rwa [eqx]
    have b := profit A m p θ (by
      intro H h q a b
      apply low
      intro bad
      have le := rel H h p q a b
      have ge := anti _ base _ bad
      omega)
    apply four_sq _ _ _ _ _ μp
    rw [eq]
    linarith only [b]
  have cnt : (Fintype.card (Word n) : ℝ) = n.factorial := by
    simp [Word,Fintype.card_perm]
  have tbound : (F.card:ℝ) * (max θ 0)^2 ≤ n.factorial*V := by
    calc
      _ = ∑ _p ∈ F, (max θ 0)^2 := by simp
      _ ≤ ∑ p ∈ F, score A p^2 := by
        refine sum_le_sum fun p hp => ?_
        rcases le_total θ 0 with h|h
        · simp [max_eq_right h,sq_nonneg]
        rw [max_eq_left h]
        exact pow_le_pow_left₀ h (high p hp) _
      _ ≤ ∑ p : Word n, score A p^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by rw [← Fintype.card_mul_expect,cnt]
  have lbound : (∑ p ∈ G, L p) ≤ n.factorial*(70*V) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ G)
      (fun p _ _ => by unfold L; positivity)).trans ?_
    rw [← Fintype.card_mul_expect,cnt]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold L
    rw [expect_add_distrib,expect_add_distrib,reindex τ (fun p => score A p^2)]
    have w := ulam_absolute_fluctuations A m hn
    change (𝔼 p, (zsum A M p - μ)^2) ≤ 68*V at w
    unfold V at *
    linarith only [w]
  have res := sum_le_sum term
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,size] at res
  change (F.card:ℝ)*μ^2 ≤ 296*n.factorial*V
  linarith only [res,lbound,tbound]
end UWeak
open UWeak UBound Finset
open scoped BigOperators

theorem ulam_linear_threshold_cost {n : ℕ} (hn : 8 ≤ n)
    (F : Fam n) (anti : Anti F (n-3)) (A : Fin n → Fin n → ℝ)
    (center : ∑ i, ∑ j, A i j = 0) (θ b : ℝ)
    (high : ∀ p ∈ F, θ ≤ ∑ i, A i (p i))
    (low : ∀ p ∉ F, (∑ i, A i (p i)) ≤ θ) (_bp : 0 ≤ b)
    (moves : ∀ i j x y, |A i x + A j y - A i y - A j x| ≤ b) :
    (F.card:ℝ)*(𝔼 p : Word n, (∑ i, A i (p i))^2) ≤ 296*(n.factorial:ℝ)*b^2 := by
  let V := 𝔼 p, score A p ^ 2
  have vp : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  let f (e : Edge n) := 𝔼 p, gap A p e ^ 2
  have fs (i j) : f (i,j) = f (j,i) := by
    refine expect_congr rfl fun p _ => ?_
    simp only [gap]
    ring
  have fz (i) : f (i,i) = 0 := by
    refine expect_eq_zero fun p _ => ?_
    simp only [gap]
    ring
  obtain ⟨M,m,largest⟩ := ulam_matching_coverage f fs fz (by omega)
  change (∑ i, ∑ j, 𝔼 p, gap A p (i,j) ^ 2) ≤ _ at largest
  rw [moment_total A center] at largest
  have np : 0 < (4:ℝ)*n := by
    have : 0 < n := by omega
    positivity
  have loc : V ≤ ∑ e ∈ M, f e := le_of_mul_le_mul_left largest np
  let μ := 𝔼 p, zsum A M p
  have pay : V ≤ b*μ := by
    refine loc.trans ?_
    have mm : μ = ∑ e ∈ M, 𝔼 p, |gap A p e| := expect_sum_comm _ _ _
    rw [mm,mul_sum]
    refine sum_le_sum fun e he => ?_
    rw [mul_expect]
    refine expect_le_expect fun p _ => ?_
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right (moves _ _ _ _) (abs_nonneg _)
  have gain : (F.card:ℝ)*μ^2 ≤ 296*(n.factorial:ℝ)*V := cancel_mean A m hn F anti θ high low
  change (F.card:ℝ)*V ≤ _
  rcases vp.eq_or_lt with z|v
  · rw [← z,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ v
  calc
    _ = (F.card:ℝ)*V^2 := by ring
    _ ≤ (F.card:ℝ)*(b*μ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp pay _) (by positivity)
    _ = b^2*((F.card:ℝ)*μ^2) := by ring
    _ ≤ b^2*(296*(n.factorial:ℝ)*V) := mul_le_mul_of_nonneg_left gain (sq_nonneg _)
    _ = _ := by ring
