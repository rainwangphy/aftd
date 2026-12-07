import AFTD.Prelude
import AFTD.Kb.Tcs.OseNonEuclideanSquareSumProductCover
import AFTD.Kb.Tcs.EmbedsIntoHilbertWithDistortion
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_many_non_euclidean_factors_logarithmic

Topic: algorithms   Node: 6ec4f517a3bf

Provenance: helper lemma. OP-1304 and arXiv:2611.08546, §§1–2. The source proves the logarithmic distortion bound for covers by two-strong subsets.

Let n,b,k be naturals with (b+2)^3 ≤ n^2. For each i : Fin n choose a metric on Fin (b+2) such that the resulting factor does not embed in Hilbert space with distortion one. Give the full word set Fin n → Fin (b+2) a metric P whose squared distances equal the sum of the squared factor distances on corresponding coordinates. If U : Fin k → Set (Fin n → Fin (b+2)) covers the word set and each U i is one-strongly Euclidean in P, then the word metric embeds in a real Hilbert space with distortion at most Real.log(k:ℝ).
-/

theorem ose_many_non_euclidean_factors_logarithmic (n b k : ℕ) (hsize : (b+2)^3≤n^2)
    (M : Fin n → MetricSpace (Fin (b+2)))
    (hbad : ∀ i,¬@EmbedsIntoHilbertWithDistortion (Fin (b+2)) (M i) 1)
    (P : MetricSpace (Fin n → Fin (b+2))) : letI := P
    letI : PseudoMetricSpace (Fin n → Fin (b+2)) := P.toPseudoMetricSpace
    (∀ x y : Fin n → Fin (b+2),dist x y^2=∑ i,(letI := M i; dist (x i) (y i)^2)) →
    ∀ U : Fin k → Set (Fin n → Fin (b+2)), (⋃ i,U i)=Set.univ →
      (∀ i,IsOneStronglyEuclidean (U i)) →
      EmbedsIntoHilbertWithDistortion (Fin n → Fin (b+2)) (Real.log (k:ℝ)) := by
  classical
  letI : MetricSpace (Fin n → Fin (b+2)) := P
  letI : PseudoMetricSpace (Fin n → Fin (b+2)) := P.toPseudoMetricSpace
  intro hdist U hcov hU
  have hn : 0<n := by
    by_contra! h
    have hn0 : n=0 := by omega
    subst n
    simpa using hsize
  have hcount := ose_non_euclidean_square_sum_product_cover n b k hn M hbad id hdist U hU (fun x =>
    Set.mem_iUnion.mp (show x ∈ ⋃ i,U i by rw [hcov]; trivial))
  let q : ℝ := b+2
  let p : ℝ := b+1
  have hq : 0<q := by dsimp [q]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  have hcnt : q^n ≤ (k:ℝ)*p^n := by
    dsimp [q,p]
    exact_mod_cast hcount.trans (Nat.mul_le_mul_left k (Nat.sub_le ..))
  have hk : (0:ℝ)<k := pos_of_mul_pos_left ((pow_pos hq n).trans_le hcnt) (pow_nonneg hp.le n)
  have hlog := Real.log_le_log (pow_pos hq n) hcnt
  rw [Real.log_pow,Real.log_mul hk.ne' (pow_ne_zero _ hp.ne'),Real.log_pow] at hlog
  have hl : q⁻¹ ≤ Real.log q-Real.log p := by
    rw [←Real.log_div hq.ne' hp.ne']
    have hh := Real.one_sub_inv_le_log_of_pos (div_pos hq hp)
    have eq : 1-(q/p)⁻¹=q⁻¹ := by rw [inv_div]; dsimp [p,q]; field_simp <;> ring
    rwa [eq] at hh
  have hlog' : (n:ℝ)/q ≤ Real.log (k:ℝ) := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hm : q^3 ≤ (n:ℝ)^2 := by dsimp [q]; exact_mod_cast hsize
  have hsq : √q ≤ Real.log (k:ℝ) := by
    refine le_trans ((le_div_iff₀ hq).mpr ?_) hlog'
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hq.le) (Nat.cast_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hq.le]; nlinarith
  let d (i : Fin n) (a z : Fin (b+2)) : ℝ := letI := M i; dist a z
  let W := Fin n → Fin (b+2)
  let f (x : W) : EuclideanSpace ℝ (Fin n × Fin (b+2)) := WithLp.toLp 2 (fun j => d j.1 (x j.1) j.2)
  refine ⟨EuclideanSpace ℝ (Fin n × Fin (b+2)),inferInstance,inferInstance,inferInstance,f,fun x y => ?_⟩
  have he : dist (f x) (f y)^2 =
      ∑ i,∑ a,(d i (x i) a-d i (y i) a)^2 := by
    rw [EuclideanSpace.dist_sq_eq,Fintype.sum_prod_type]; simp [f,Real.dist_eq,sq_abs]
  have low (i : Fin n) : d i (x i) (y i)^2 ≤ ∑ a,(d i (x i) a-d i (y i) a)^2 := by
    letI := M i
    have h := Finset.single_le_sum (f:=fun a => (d i (x i) a-d i (y i) a)^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ (x i))
    simpa only [d,dist_self,zero_sub,neg_sq,dist_comm (y i) (x i)] using h
  have high (i : Fin n) : (∑ a,(d i (x i) a-d i (y i) a)^2) ≤ q*d i (x i) (y i)^2 := by
    letI := M i
    calc _ ≤ ∑ _a : Fin (b+2),d i (x i) (y i)^2 := Finset.sum_le_sum fun a _ => by
          rw [←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le (x i) (y i) a) 2
         _ = _ := by simp [q]
  have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => low i)
  have h₂ := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => high i)
  have hxy : dist x y^2=∑ i,d i (x i) (y i)^2 := hdist x y
  rw [←he,←hxy] at h₁
  rw [←he,←Finset.mul_sum,←hxy] at h₂
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp h₁,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (dist_nonneg : 0≤dist x y))
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rwa [mul_pow,Real.sq_sqrt hq.le]
