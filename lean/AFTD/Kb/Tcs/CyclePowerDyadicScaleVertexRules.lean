import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_scale_vertex_rules

Topic: combinatorics   Node: feb8b81a0606

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, write D = 2^m and measure vertices from p. A pair v < w with w ≥ D−1 and w−v < D has a nonnegative covering root. Every root contains its last vertex, and the two parent rules and uniqueness of the owner hold in vertex coordinates at every scale K = 2^i, 1 ≤ i < m.
-/

theorem cycle_power_dyadic_scale_vertex_rules (m : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (D : ℕ) (hd : D = 2^m) (hm : 1 ≤ m) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∀ v w, v < w → w < v+D → D ≤ w+1 →
      ∃ q, q ≤ v ∧ w < q+D ∧ X q v ∧ X q w) ∧
    (∀ q, X q (q+D-1)) ∧
    ∀ i K, 1 ≤ i → i < m → K = 2^i →
    (∀ q v w, q ≤ v → v < q+K → w+K = v+D → 2*v < 2*q+K → X q w → X q v) ∧
    (∀ q v w, q ≤ v → v < q+K → w+K = v+D → 2*q+K ≤ 2*v → X q v → X q w) ∧
    (∀ q t v w, q ≤ v → t ≤ v → v < q+K → v < t+K → w+K = v+D →
      X q v → X q w → X t v → X t w → q = t) := by
  have eD : (2:ℕ)^m = D := hd.symm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v w hv hw hd
    obtain ⟨b,hb,h1,h2⟩ := hcover (w-v) (by omega) (by omega) (p+(v:ℤ))
    refine ⟨v-b, by omega, by omega, ?_, ?_⟩
    · rwa [show p + ((v-b : ℕ):ℤ) = p + (v:ℤ) - (b:ℤ) by omega,
        show v-(v-b) = b by omega]
    · rwa [show p + ((v-b : ℕ):ℤ) = p + (v:ℤ) - (b:ℤ) by omega,
        show w-(v-b) = b+(w-v) by omega]
  · intro q
    have ht := hexact 0 (by omega) (p+(q:ℤ))
    simp at ht
    rw [show q+D-1-q=2^m-1 by omega]
    exact ht.2
  · intro i K hi hi' ei
    have ehalf : K = 2*2^(i-1) := by
      rw [ei, ← pow_succ', Nat.sub_add_cancel hi]
    have pr := fun q => cycle_power_dyadic_tight_class_parent m i hi hi'
      (x (p+(q:ℕ))) (htight _)
    refine ⟨?_,?_,?_⟩
    · intro q v w hq hb hw hl hx
      exact (pr q (v-q) (by omega)).1 (by omega)
        (by rwa [show v-q + 2^m - 2^i = w-q by omega])
    · intro q v w hq hb hw hl hx
      rw [show w-q = v-q + 2^m - 2^i by omega]
      exact (pr q (v-q) (by omega)).2 (by omega) hx
    · intro q t v w hq ht hb hc hw h1 h2 h3 h4
      have := rt1h_own m x hexact i hi' (p+q) (p+t) (v-q) (w-q) (v-t) (w-t)
        (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4
      omega
