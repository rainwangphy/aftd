import AFTD.Prelude
import AFTD.Kb.Tcs.SingleParityCheckCode
import AFTD.Kb.Tcs.IsMdsCode

/-!
# single_parity_check_is_mds_code

Topic: information   Node: 4afb8b4e5f5c

Provenance: formalization of a published result. Source: arXiv:2612.27234 Section 3, line 558

For any finite field $K$ with decidable equality and any natural number $n \ge 2$, the single-parity-check code of length $n$ over $K$ is an MDS code of dimension $n - 1$.
-/

/-- The single-parity-check code of length n ≥ 2 over K is an MDS code of dimension n - 1. -/
theorem single_parity_check_is_mds_code {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (n : ℕ) (hn : 2 ≤ n) :
    is_mds_code n (n - 1) (single_parity_check_code K n) := by
  unfold is_mds_code
  constructor
  · let f : (Fin n → K) →ₗ[K] K := {
      toFun := fun v => ∑ i, v i
      map_add' := by intro a b; exact Finset.sum_add_distrib
      map_smul' := by intro c v; simp [Finset.mul_sum]
    }
    have hker : single_parity_check_code K n = LinearMap.ker f := by
      ext v
      simp [single_parity_check_code, f, LinearMap.mem_ker]
    have hsurj : Function.Surjective f := by
      intro c
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨fun i => if i = i0 then c else 0, ?_⟩
      change ∑ i : Fin n, (if i = i0 then c else 0) = c
      simp [i0]
    have hrange : Module.finrank K (LinearMap.range f) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj]
      simp
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [← hker] at hrn
    rw [hrange, Module.finrank_fin_fun] at hrn
    omega
  · intro v hv hvne
    have hsum : ∑ i : Fin n, v i = 0 := hv
    have hn2 : n - (n - 1) + 1 = 2 := by omega
    rw [hn2]
    by_contra h
    have hle : hammingNorm v ≤ 1 := by omega
    have hne : hammingNorm v ≠ 0 := hammingNorm_ne_zero_iff.mpr hvne
    have hcard : hammingNorm v = 1 := by omega
    let s : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)
    have hs_card : s.card = 1 := by simpa [hammingNorm, s] using hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs_card
    have hva : v a ≠ 0 := by
      have : a ∈ s := by simp [ha]
      simpa [s] using this
    have hzero : ∀ b, b ≠ a → v b = 0 := by
      intro b hb
      by_contra hvb
      have : b ∈ s := by simp [s, hvb]
      rw [ha] at this
      simp at this
      exact hb this
    have hsum_eq : ∑ i : Fin n, v i = v a := by
      apply Finset.sum_eq_single a
      · intro b _ hb
        exact hzero b hb
      · intro h
        simp at h
    rw [hsum_eq] at hsum
    exact hva hsum
