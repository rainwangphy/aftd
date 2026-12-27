import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousLowMemory
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousResetPrice

/-!
# condorcet_oblivious_reset_barrier

Topic: social_choice   Node: 733194f77bf5

Provenance: original. Related work: OP-4157, IN-2930. Necessary conditions for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. The fixed point and independent draws are motivated by https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For background on binary renewal correlations see https://doi.org/10.1007/s10955-022-02893-8. This statement concerns stationary transitions, with no claim on arbitrary mixtures of reply laws.

For every natural N and nonnegative real t satisfying 4t³=1 there exist a natural r and a real η>0 with the following property. Let Ω be finite with nonnegative masses d summing to 1, C any type, X₀,…,X₃ and Y maps from Ω to C, b:C→ℕ bounded by N, k a natural, and p_n,q_n:C→[0,1] for all natural n. Write E for expectation against d, H(x)=[k≤b(x)], L(x)=1−H(x), and Uᵢ=[b(Xⱼ)<b(Xᵢ) for every j≠i]. Suppose E f(X₀)=E f(Y) for every real function f on C, E H(Y)=1−t, and the probability that all four input bins are below k is at most t⁴. For each i and every real f on C suppose E(Uᵢ f(Y))=E(U₀ f(Y)). For i≠0 and every nonnegative real f on C suppose E([b(Xᵢ)=b(X₀)] f(X₀)) ≤ E f(X₀)/30000000000000. Assume p₀=q₀=H and for every n and real f on C, E(p_(n+1)(Y) f(Y))=E(p_n(X₀) H(Y) f(Y)), E(f(X₀) q_(n+1)(X₀))=E(f(X₀) q_n(Y)). Assume for every f:C→[0,1] and z∈[0,1] there exists a∈[0,1] such that for every g:C→[−1,1], E(L(X₀) g(X₀) ((1−L(Y))f(Y)+L(Y)z−a)) ≤ η. Suppose E(L(Y)(1−q_n(Y))) ≥ t²−η for every n≤r. Then the probability that every input bin is at most the reply bin is at most 1−(t−t⁴)−η.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_reset_barrier
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1) :
    ∃ r : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X : Ω → Fin 4 → C)
      (Y : Ω → C) (b : C → ℕ) (k : ℕ) (p q : ℕ → C → ℝ),
      let L := fun x => (1:ℝ)-(if k ≤ b x then 1 else 0)
      (∀ o, 0 ≤ d o) → (∑ o, d o = 1) →
      (∀ x, b x ≤ N) →
      (∀ f : C → ℝ, ∑ o, d o * f (X o 0) = ∑ o, d o * f (Y o)) →
      (∑ o, d o * (if k ≤ b (Y o) then (1:ℝ) else 0) = 1-t) →
      (∑ o, d o * (if ∀ i, b (X o i) < k then (1:ℝ) else 0) ≤ t^4) →
      (∀ i : Fin 4, ∀ f : C → ℝ,
        (∑ o, d o * (if ∀ j, j ≠ i → b (X o j) < b (X o i) then f (Y o) else 0)) =
        ∑ o, d o * (if ∀ j, j ≠ 0 → b (X o j) < b (X o 0) then f (Y o) else 0)) →
      (∀ i : Fin 4, i ≠ 0 → ∀ f : C → ℝ, (∀ x, 0 ≤ f x) →
        (∑ o, d o * (if b (X o i) = b (X o 0) then f (X o 0) else 0)) ≤
        (1/30000000000000)*(∑ o, d o * f (X o 0))) →
      (∀ n x, 0 ≤ p n x ∧ p n x ≤ 1) →
      (∀ x, p 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
        ∑ o, d o * p n (X o 0) * (if k ≤ b (Y o) then f (Y o) else 0)) →
      (∀ x, q 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o 0) * q (n+1) (X o 0)) =
        ∑ o, d o * f (X o 0) * q n (Y o)) →
      (∀ n x, 0 ≤ q n x ∧ q n x ≤ 1) →
      (∀ f : C → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        ∀ g : C → ℝ, (∀ x, |g x| ≤ 1) →
          (∑ o, d o * L (X o 0) * g (X o 0) *
             ((1-L (Y o))*f (Y o)+L (Y o)*z-a)) ≤ η) →
      (∀ n, n ≤ r → t^2 - η ≤ ∑ o, d o * L (Y o) * (1-q n (Y o))) →
      (∑ o, d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0)) ≤ 1-(t-t^4)-η := by
  have ht1 : t < 16/25 := by
    by_contra! h
    linarith only [pow_le_pow_left₀ (by norm_num) h 3,hc]
  obtain ⟨r,κ,hκ,barrier⟩ := condorcet_oblivious_low_memory N (9/25) (1-t)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  let η := κ/(2*(r:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hmul : (2*(r:ℝ)+1)*η = κ := mul_div_cancel₀ _ (by positivity)
  refine ⟨r,η,hη,?_⟩
  intro Ω C inst d X Y b k p q L hd hs hb stat high low sym coll hp init step qinit forward hq reset pair
  have mass : ∑ o, d o * L (Y o) = t := by
    simp only [L,mul_sub,mul_one,sum_sub_distrib,hs,high]
    ring
  have hL (x : C) : 0 ≤ L x ∧ L x ≤ 1 := by
    unfold L
    split <;> norm_num
  have hq0 (x : C) : L x * q 0 x = 0 := by
    rw [qinit]
    unfold L
    split <;> norm_num
  have price (n : ℕ) (hn : n ≤ r) :
      (∑ o, d o * L (Y o) * max (q n (Y o)-(1-t)) 0) ≤ κ := by
    have a := condorcet_oblivious_reset_price d (fun o => X o 0) Y L q t η hd hη.le
      hL stat mass hq hq0 forward reset n (pair n hn)
    apply a.trans
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right (by gcongr) hη.le
  have ll : (∑ o, d o * (if ∀ i, b (X o i) < k then (1:ℝ) else 0)) ≤ (1-(1-t))^4 := by
    simpa using low
  have bnd := barrier d X Y b k p q hd hs hb stat high ll sym coll hp init step qinit forward price
  linarith only [bnd,hmul,show 0 ≤ (r:ℝ)*η by positivity]
