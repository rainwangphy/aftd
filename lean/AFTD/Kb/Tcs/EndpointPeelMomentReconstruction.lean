import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointPeelMarginal
import AFTD.Kb.Tcs.EndpointPeelRead
import AFTD.Kb.Tcs.EndpointPeelMixed

/-!
# endpoint_peel_moment_reconstruction

Topic: graphs   Node: aefbf9ba3c76

Provenance: helper lemma. Fixed-core reconstruction in arXiv:2612.02091v1, Corollary 4.6 and Appendix G.4. The endpoint moment argument is an auxiliary derivation for the reflected-spine case.

For four infinite real sequences representing two pairs of streams, take the first N entries of each. Suppose the two pairs have equal unnormalized one-time first and second moments at every time below N, and equal two-time product moments for every earlier and later time below N, when a fair endpoint choice reveals the next item of the selected stream. Then one common ordering of the two streams matches every one of those N entries.
-/

open Finset

theorem endpoint_peel_top_term {t : ℕ} (a b : Finset ℕ → ℝ)
    (he : ∑ S ∈ (range t).powerset, a S = ∑ S ∈ (range t).powerset, b S)
    (h : ∀ S ⊂ range t, a S = b S) : a (range t) = b (range t) := by
  classical
  have hm : range t ∈ (range t).powerset := mem_powerset.mpr (by rfl)
  have hsum : ∑ S ∈ (range t).powerset.erase (range t), a S =
      ∑ S ∈ (range t).powerset.erase (range t), b S := by
    apply sum_congr rfl
    intro S hS
    obtain ⟨hne,hs⟩ := mem_erase.mp hS
    exact h S (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hne⟩)
  have ha := sum_erase_add (s := (range t).powerset) a hm
  have hb := sum_erase_add (s := (range t).powerset) b hm
  linarith

theorem endpoint_peel_read_local {x y u v : ℕ → ℝ} {r t : ℕ}
    (h : ∀ i < t, x i = u i ∧ y i = v i) (hr : r < t) (S : Finset ℕ) :
    endpoint_peel_read x y S r = endpoint_peel_read u v S r := by
  unfold endpoint_peel_read
  split
  · apply (h _ _).1
    have hh := card_le_card (inter_subset_left (s₁ := range r) (s₂ := S))
    simpa using lt_of_le_of_lt (by simpa using hh : (range r ∩ S).card ≤ r) hr
  · apply (h _ _).2
    have hh := card_le_card (Finset.sdiff_subset (s := range r) (t := S))
    exact lt_of_le_of_lt (by simpa using hh) hr

theorem endpoint_peel_extend {x y u v : ℕ → ℝ} {t : ℕ}
    (h : ∀ i < t, x i = u i ∧ y i = v i)
    (hm : endpoint_peel_marginal id x y t = endpoint_peel_marginal id u v t)
    (hd : endpoint_peel_marginal (fun z => z^2) x y t =
      endpoint_peel_marginal (fun z => z^2) u v t)
    (hc : ∀ r < t, endpoint_peel_mixed x y r t = endpoint_peel_mixed u v r t) :
    (∀ i < t + 1, x i = u i ∧ y i = v i) ∨
    (∀ i < t + 1, x i = v i ∧ y i = u i) := by
  have isolate (f : ℝ → ℝ)
      (he : endpoint_peel_marginal f x y t = endpoint_peel_marginal f u v t) :
      f (x t) + f (y t) = f (u t) + f (v t) := by
    have ht := endpoint_peel_top_term
      (fun S => f (x S.card) + f (y S.card))
      (fun S => f (u S.card) + f (v S.card)) he (by
        intro S hS
        have hst : S.card < t := by simpa using card_lt_card hS
        rw [(h _ hst).1,(h _ hst).2])
    simpa using ht
  have h1 : x t + y t = u t + v t := isolate id hm
  have h2 : (x t)^2 + (y t)^2 = (u t)^2 + (v t)^2 := isolate _ hd
  have hz : (x t - u t) * (x t - v t) = 0 := by
    have hsq := congrArg (fun a : ℝ => a^2) h1
    nlinarith [sq_nonneg (x t), congrArg (fun a : ℝ => (x t - y t) * a) h1,
      congrArg (fun a : ℝ => (u t + v t) * a) h1]
  rcases mul_eq_zero.mp hz with hx|hx
  · left
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ t) with hi|rfl
    · exact h _ hi
    · exact ⟨by linarith,by linarith⟩
  · have hxv : x t = v t := by linarith
    have hyu : y t = u t := by linarith
    by_cases hh : x t = y t
    · left
      intro i hi
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ t) with hi|rfl
      · exact h _ hi
      · exact ⟨by linarith,by linarith⟩
    right
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ t) with hi|rfl
    · have ht := endpoint_peel_top_term
        (fun S => endpoint_peel_read x y S i * x S.card + endpoint_peel_read y x S i * y S.card)
        (fun S => endpoint_peel_read u v S i * u S.card + endpoint_peel_read v u S i * v S.card)
        (hc i hi) (by
          intro S hS
          have hs : S.card < t := by simpa using card_lt_card hS
          rw [endpoint_peel_read_local h hi S,
            endpoint_peel_read_local (fun k hk => (h k hk).symm) hi S,(h _ hs).1,(h _ hs).2])
      have hin : i ∈ range t := mem_range.mpr hi
      have hsub : range i ⊆ range t := range_mono hi.le
      simp only [endpoint_peel_read,hin,if_true,inter_eq_left.mpr hsub,card_range] at ht
      rw [← (h i hi).1, ← (h i hi).2, ← hyu, ← hxv] at ht
      have hp : (x i - y i) * (x t - y t) = 0 := by linarith [ht]
      have he : x i = y i := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hh))
      exact ⟨he.trans (h _ hi).2,he.symm.trans (h _ hi).1⟩
    · exact ⟨hxv,hyu⟩

theorem endpoint_peel_moment_reconstruction (N : ℕ) (x y u v : ℕ → ℝ)
    (hm : ∀ t < N, endpoint_peel_marginal id x y t = endpoint_peel_marginal id u v t)
    (hd : ∀ t < N, endpoint_peel_marginal (fun z => z^2) x y t =
      endpoint_peel_marginal (fun z => z^2) u v t)
    (hc : ∀ t < N, ∀ r < t, endpoint_peel_mixed x y r t = endpoint_peel_mixed u v r t) :
    (∀ i < N, x i = u i ∧ y i = v i) ∨ (∀ i < N, x i = v i ∧ y i = u i) := by
  induction N with
  | zero => exact Or.inl (by simp)
  | succ t ih =>
    rcases ih (fun i hi => hm i (by omega)) (fun i hi => hd i (by omega))
      (fun i hi => hc i (by omega)) with h|h
    · exact endpoint_peel_extend h (hm _ (by omega)) (hd _ (by omega)) (hc _ (by omega))
    · have hs (f : ℝ → ℝ) : endpoint_peel_marginal f u v t = endpoint_peel_marginal f v u t := by
        unfold endpoint_peel_marginal
        apply sum_congr rfl
        intro S _
        exact add_comm _ _
      have hc' (r : ℕ) : endpoint_peel_mixed u v r t = endpoint_peel_mixed v u r t := by
        unfold endpoint_peel_mixed
        apply sum_congr rfl
        intro S _
        exact add_comm _ _
      exact Or.symm (endpoint_peel_extend h ((hm _ (by omega)).trans (hs _))
        ((hd _ (by omega)).trans (hs _)) (fun r hr => (hc _ (by omega) r hr).trans (hc' r)))
