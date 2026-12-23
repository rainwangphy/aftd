import AFTD.Prelude
import AFTD.Kb.Physics.CompleteBipartiteRandomizedNegativity
import AFTD.Kb.Physics.TraceNormRightDerivativeBySignedFrame
import AFTD.Kb.Physics.K33SignedTangentCertificate
import AFTD.Kb.Physics.CompleteBipartiteIndex
import AFTD.Kb.Physics.CompleteBipartiteEdgeDiff
import AFTD.Kb.Physics.CompleteBipartitePtMatrix
import AFTD.Kb.Physics.CompleteBipartiteRandomizedNegativityEqTraceNormPt
import AFTD.Kb.Tcs.MatrixTraceNorm

/-!
# op_2906_k33_rare_failure_slope

Topic: quantum_mechanics   Node: 60b5ec5ace7c

Provenance: formalization of a published result. Source: knowledgebase

For m = 3, the one-sided rare-failure derivative lim_{ε ↓ 0} (complete_bipartite_randomized_negativity 3 (1 - ε) - complete_bipartite_randomized_negativity 3 1) / ε of the bipartite negativity of K_{3,3} is equal to 1.
-/

open Matrix Finset Filter Topology TraceTangent
namespace K33Cert
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
abbrev X := complete_bipartite_index 3
abbrev Col := Fin 48

def decode (i : Fin 64) : X :=
  (fun k => ⟨bit (i.val/8) k.val,Nat.mod_lt _ (by decide)⟩,
   fun k => ⟨bit i.val k.val,Nat.mod_lt _ (by decide)⟩)
def encode (x : X) :=
  8*(4*(x.1 0).val + 2*(x.1 1).val + (x.1 2).val) +
    (4*(x.2 0).val + 2*(x.2 1).val + (x.2 2).val)
def unrank : Fin 64 ≃ X := Equiv.ofBijective decode (by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have h : ∀ i : Fin 64, encode (decode i)=i.val := by decide +kernel
    intro i j e
    exact Fin.ext ((h i).symm.trans ((congrArg encode e).trans (h j)))
  · simp [X,complete_bipartite_index])
def ix (x : X) := (unrank.symm x).val
lemma ix_unrank (i : Fin 64) : ix (unrank i) = i.val := by simp [ix]
lemma ix_eq (x y : X) : ix x=ix y ↔ x=y :=
  ⟨fun h => unrank.symm.injective (Fin.ext h),fun h => congrArg ix h⟩
lemma ix_sum (f : ℕ → ℤ) : (∑ x : X, f (ix x)) = isum 64 f := by
  rw [←Equiv.sum_comp unrank,is_sum,←Fin.sum_univ_eq_sum_range]
  simp only [ix_unrank]
lemma distance (x y : X) :
    (∑ e : Fin 3 × Fin 3, complete_bipartite_edge_diff x y e)=dist (ix x) (ix y) := by
  obtain ⟨i,rfl⟩ := unrank.surjective x
  obtain ⟨j,rfl⟩ := unrank.surjective y
  rw [ix_unrank,ix_unrank,Fintype.sum_prod_type]
  simp only [dist,ns_sum,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ => sum_congr rfl fun l _ => ?_
  change complete_bipartite_edge_diff (decode i) (decode j) (u,l) = _
  simp [complete_bipartite_edge_diff,decode,Fin.ext_iff,dif]

def curve (t : ℝ) (x y : X) := (k0 (ix x) (ix y) : ℝ) * (1-2*t)^dist (ix x) (ix y) / 64
def scaledK (s : ℕ → ℕ → ℤ) (x y : X) := (s (ix x) (ix y) : ℝ) / 64
lemma at_zero : curve 0 = scaledK k0 := by funext x y; simp [curve,scaledK]
lemma deriv (x y : X) : HasDerivAt (fun t => curve t x y) (scaledK k1 x y) 0 := by
  have l : HasDerivAt (fun t : ℝ => 1-2*t) (-2) 0 := by
    simpa only [mul_one,zero_sub] using (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub 1)
  have h := (((l.fun_pow (dist (ix x) (ix y))).const_mul (k0 (ix x) (ix y) : ℝ)).div_const 64)
  convert h using 1 <;> first | rfl | skip
  simp [scaledK,k1]
  ring
lemma neg (t : ℝ) : complete_bipartite_randomized_negativity 3 (1-t) =
    ((mat (curve t)).traceNorm-1)/2 := by
  rw [complete_bipartite_randomized_negativity_eq_traceNorm_pt]
  congr 3
  ext x y
  simp only [complete_bipartite_pt_matrix,Matrix.of_apply,mat,curve,k0,distance]
  push_cast
  rw [show (1:ℂ)-2*(1-t) = -1*(1-2*t) by ring,mul_pow]
  ring

def witness : Matrix X X ℂ := Matrix.of fun x y => (w (ix x) (ix y):ℂ) / 360
lemma unitary : witness*witnessᴴ=1 := by
  ext x y
  have h := (k33_signed_tangent_certificate.1 (ix x) (ix y)
    (unrank.symm x).isLt (unrank.symm y).isLt).1
  unfold orth at h
  simp only [←ix_sum,ix_eq] at h
  have c := congrArg (fun z : ℤ => (z:ℂ)) h
  simp only [Int.cast_sum, Int.cast_mul] at c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [witness,of_apply,conjTranspose_apply,Complex.star_def,map_div₀,map_ofNat,
    map_intCast, div_mul_div_comm, ←Finset.sum_div]
  rw [c]
  split <;> norm_num

lemma tr (s : ℕ → ℕ → ℤ) (hs : lower s=46080) : test witness (scaledK s) = 2 := by
  have z : (∑ x : X, ∑ y : X, w (ix x) (ix y) * s (ix y) (ix x)) = 46080 := by
    unfold lower at hs
    simp only [←ix_sum] at hs
    exact hs
  have h := congrArg (fun n : ℤ => (n:ℝ)) z
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at h
  simp only [test,witness,scaledK,of_apply,
    show ∀ a : ℤ, ((a:ℂ)/360).re=(a:ℝ)/360 by
      intro a; rw [←show ((360:ℝ):ℂ)=360 by norm_num, Complex.div_ofReal_re];simp,
    div_mul_div_comm,←Finset.sum_div]
  rw [h]
  norm_num
end
end K33Cert
namespace K33Cert
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
def coeff (p : ℕ → ℤ) (t : ℝ) (k : Col) :=
  (p k.val:ℝ)/588349440 * (if k.val < 4 then 1 else t)
def cost (k : ℕ) := |wt k|
def vec (t : ℝ) (k : Col) (x : X) := (v (ix x) k.val:ℝ) + t*(d (ix x) k.val:ℝ)
def approx (p : ℕ → ℤ) (t : ℝ) (x y : X) :=
  ∑ k, coeff p t k*(vec t k x*vec t k y)
def total (p : ℕ → ℤ) (s : ℕ → ℕ → ℕ → ℤ) (x y : X) :=
  (isum 48 (fun k => p k*s (ix x) (ix y) k):ℝ)/588349440

lemma charge (t : ℝ) (ht : 0 ≤ t) (k : Col) : |coeff wt t k| ≤ coeff cost t k := by
  unfold coeff cost
  rw [abs_mul,abs_div,Int.cast_abs,abs_of_pos (by norm_num : (0:ℝ) < 588349440),
    abs_of_nonneg (show (0:ℝ) ≤ if k.val < 4 then 1 else t by split <;> positivity)]

lemma expand_total (p : ℕ → ℤ) (s : ℕ → ℕ → ℕ → ℤ) (x y : X) :
    total p s x y = ∑ k : Col, (p k.val:ℝ)*(s (ix x) (ix y) k.val:ℝ)/588349440 := by
  simp only [total,is_sum,←Fin.sum_univ_eq_sum_range,Int.cast_sum,Int.cast_mul,Finset.sum_div]

lemma initial (p : ℕ → ℤ) (x y : X) : approx p 0 x y = total p s0 x y := by
  rw [expand_total,approx]
  apply sum_congr rfl
  intro k _
  by_cases hk : k.val < 4 <;> simp [coeff,vec,s0,hk]
  ring

lemma differential (p : ℕ → ℤ) (x y : X) :
    HasDerivAt (fun t => approx p t x y) (total p s1 x y) 0 := by
  rw [expand_total]
  have term (k : Col) : HasDerivAt (fun t => coeff p t k * (vec t k x*vec t k y))
      ((p k.val:ℝ)*(s1 (ix x) (ix y) k.val:ℝ)/588349440) 0 := by
    have col (u : X) : HasDerivAt (fun t => vec t k u) (d (ix u) k.val:ℝ) 0 := by
      have h := (((hasDerivAt_id' (0:ℝ)).mul_const (d (ix u) k.val:ℝ)).const_add (v (ix u) k.val:ℝ))
      rw [one_mul] at h
      exact h
    have hc : HasDerivAt (fun t => coeff p t k)
        (if k.val < 4 then 0 else (p k.val:ℝ)/588349440) 0 := by
      by_cases hk : k.val < 4
      · simp only [coeff,hk,if_true,mul_one]
        exact hasDerivAt_const _ _
      · simp only [coeff,hk,if_false]
        have h := (hasDerivAt_id' (0:ℝ)).const_mul ((p k.val:ℝ)/588349440)
        rw [mul_one] at h
        exact h
    convert hc.fun_mul ((col x).fun_mul (col y)) using 1 <;> first | rfl | skip
    by_cases hk : k.val < 4 <;> simp [coeff,vec,s1,hk] <;> ring
  exact HasDerivAt.fun_sum (fun k _ => term k)

lemma frame_eq (s : ℕ → ℕ → ℕ → ℤ) (r : ℕ → ℕ → ℤ) (x y : X)
    (h : isum 48 (fun k => wt k*s (ix x) (ix y) k) = scale*r (ix x) (ix y)) :
    total wt s x y = scaledK r x y := by
  rw [total,h,scaledK]
  norm_num [scale]
  ring

lemma paid (s : ℕ → ℕ → ℕ → ℤ) (h : price s=1176698880) :
    (∑ x : X, total cost s x x) = 2 := by
  unfold total cost
  rw [←Finset.sum_div,←Int.cast_sum,ix_sum (fun i => isum 48 fun k => |wt k| * s i i k)]
  unfold price at h
  rw [h]
  norm_num

lemma dapprox (x y : X) : HasDerivAt (fun t => approx wt t x y) (scaledK k1 x y) 0 := by
  have h := (k33_signed_tangent_certificate.1 (ix x) (ix y)
    (unrank.symm x).isLt (unrank.symm y).isLt).2
  rw [←frame_eq s1 k1 x y h.2]
  exact differential wt x y
lemma result : Tendsto (fun t => ((mat (curve t)).traceNorm-(mat (curve 0)).traceNorm)/t)
    (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨h,r0,r1,l0,l1⟩ := k33_signed_tangent_certificate
  refine trace_norm_right_derivative_by_signed_frame curve (approx wt) (scaledK k1)
    (coeff wt) (coeff cost) vec witness 2 2 unitary ?_ charge (fun _ _ _ => rfl)
    ?_ deriv dapprox ?_ (tr k1 l1) ?_ ?_
  · intro t x y
    simp only [curve,k0,symmetry (ix x) (ix y)]
  · intro x y
    rw [at_zero,initial]
    exact (frame_eq s0 k0 x y (h _ _ (unrank.symm x).isLt (unrank.symm y).isLt).2.1).symm
  · rw [at_zero]
    exact tr k0 l0
  · change (∑ i, approx cost 0 i i)=2
    simp only [initial]
    exact paid s0 r0
  · rw [←paid s1 r1]
    exact HasDerivAt.fun_sum (fun x _ => differential cost x x)
end
end K33Cert

set_option maxHeartbeats 2200000

open Topology in
/-- The one-sided rare-failure derivative of negativity for K_{3,3} equals 1. -/
theorem op_2906_k33_rare_failure_slope :
    Filter.Tendsto
      (fun ε : ℝ => (complete_bipartite_randomized_negativity 3 (1 - ε) - complete_bipartite_randomized_negativity 3 1) / ε)
      (𝓝[>] (0 : ℝ))
      (nhds 1) := by
  have h := K33Cert.result.div_const 2
  rw [show (2:ℝ)/2=1 by norm_num] at h
  refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [K33Cert.neg,show complete_bipartite_randomized_negativity 3 1 =
    ((TraceTangent.mat (K33Cert.curve 0)).traceNorm-1)/2 by simpa using K33Cert.neg 0]
  ring
