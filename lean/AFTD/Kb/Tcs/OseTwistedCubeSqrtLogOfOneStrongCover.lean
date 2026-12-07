import AFTD.Prelude
import AFTD.Kb.Tcs.OseScaledHammingSubcubeCover
import AFTD.Kb.Tcs.OseTwoLayerCubeExactHilbertDistortion
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_twisted_cube_sqrt_log_of_one_strong_cover

Topic: algorithms   Node: 81a2d25d04ac

Provenance: original. Related work: OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

For natural n ≥ 2 and natural k, let X be Bool × {0,1}^n with any metric, and let r,s be positive real numbers with s²+2rs=1. For all n-bit words x,y with Hamming distance h, assume d((false,x),(false,y))=sqrt(h), d((false,x),(true,y))=sqrt(r²+h), and d((true,x),(true,y))=min(s h,sqrt(h)). For any k subsets of X each of which is one-strongly Euclidean in X, if every (true,x) belongs to at least one subset, the whole X embeds into a real Hilbert space with distortion at most sqrt(floor(log base two of 2k)+2). Here Nat.log 2 0 is zero.
-/

theorem ose_twisted_cube_sqrt_log_of_one_strong_cover (n k : ℕ) (hn : 2≤n)
    (r s : ℝ) (hr : 0<r) (hs : 0<s) (hid : s^2+2*r*s=1)
    (M : MetricSpace (Bool × (Fin n → Bool))) : letI := M
    (∀ (x y : Fin n → Bool),dist (false,x) (false,y)=Real.sqrt (hammingDist x y : ℝ)) →
    (∀ (x y : Fin n → Bool),dist (false,x) (true,y)=Real.sqrt (r^2+(hammingDist x y:ℝ))) →
    (∀ (x y : Fin n → Bool),dist (true,x) (true,y)=min (s*(hammingDist x y:ℝ)) (Real.sqrt (hammingDist x y:ℝ))) →
    ∀ (U : Fin k → Set (Bool × (Fin n → Bool))), (∀ i,IsOneStronglyEuclidean (U i)) →
    (∀ x : Fin n → Bool,∃ i,(true,x) ∈ U i) →
    EmbedsIntoHilbertWithDistortion (Bool × (Fin n → Bool)) (Real.sqrt ((Nat.log 2 (2*k) : ℝ)+2)) := by
  intro hAA hAB hBB U hU hcov
  let z : ℝ := min (n:ℝ) ((1/s)^2)
  let d := ⌊z⌋₊
  have hz : 0≤z := le_min (by positivity) (sq_nonneg _)
  have hd : (d:ℝ)≤z := Nat.floor_le hz
  have hsn : z < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd' : d≤n := by exact_mod_cast hd.trans (min_le_left _ _)
  have hlim : z ≤ (Nat.log 2 (2*k):ℝ)+2 := by
    by_cases h : 2≤d
    · have h2 := ose_scaled_hamming_subcube_cover h hd' (fun x => (true,x)) s hs (by
        intro x y hxy
        rw [hBB,min_eq_left]
        let q : ℝ := hammingDist x y
        have hq : 0≤q := by dsimp [q]; positivity
        have hb : q ≤ (1/s)^2 :=
          (show q≤(d:ℝ) by dsimp [q]; exact_mod_cast hxy).trans (hd.trans (min_le_right _ _))
        have hb' : s^2*q≤1 := by
          have he : s^2*(1/s)^2=1 := by field_simp
          exact (mul_le_mul_of_nonneg_left hb (sq_nonneg s)).trans he.le
        change s*q ≤ Real.sqrt q
        have hh := mul_le_mul_of_nonneg_right hb' hq
        nlinarith [Real.sq_sqrt hq,Real.sqrt_nonneg q,mul_nonneg hs.le hq]) U hU hcov
      have hlog : d ≤ Nat.log 2 (2*k) := Nat.le_log_of_pow_le (by decide) h2
      have hreal : (d:ℝ) ≤ (Nat.log 2 (2*k):ℝ) := by exact_mod_cast hlog
      linarith
    · have hsmall : (d:ℝ)≤1 := by exact_mod_cast (show d≤1 by omega)
      have h0 : (0:ℝ)≤ (Nat.log 2 (2*k):ℝ) := by positivity
      linarith
  apply (ose_two_layer_cube_exact_hilbert_distortion n hn r s hr hs hid M hAA hAB hBB _).2
  have he : min (Real.sqrt (n:ℝ)) (1/s) = Real.sqrt z := by
    dsimp [z]
    rw [Real.sqrt_monotone.map_min,Real.sqrt_sq (by positivity)]
  rw [he]
  exact Real.sqrt_le_sqrt hlim
