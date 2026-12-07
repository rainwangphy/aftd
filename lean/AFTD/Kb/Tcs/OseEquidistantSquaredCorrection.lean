import AFTD.Prelude

/-!
# ose_equidistant_squared_correction

Topic: algorithms   Node: 68fc53df0945

Provenance: helper lemma. OP-1304, arXiv:2611.08546 §§1–2. Related cut-cone constructions: arXiv:2512.18975. Finite approximation preserving every one-strong piece is derived here.

For every finite type X, every symmetric nonnegative real array e on X times X with zero diagonal, and every real R with each row sum at most R, there exists f from X to EuclideanSpace ℝ (X ⊕ (X × X)) such that dist(f x,f y)^2 = R − e x y whenever x and y are distinct.
-/

namespace OSERound
private theorem pair_gram {X : Type*} [Fintype X] [DecidableEq X]
    (a : X → X → ℝ) (hn : ∀ i j,0≤a i j) (hs : ∀ i j,a i j = a j i) (x y : X) :
    let w := fun (x i j : X) => (if i=x then Real.sqrt (a i j) else 0) +
      (if j=x then Real.sqrt (a i j) else 0)
    ∑ i,∑ j,w x i j*w y i j = (if x=y then 2*∑ j,a x j else 0)+2*a x y := by
  intro w
  have hp (i j : X) : w x i j*w y i j =
      (if i=x then if i=y then a i j else 0 else 0) +
      (if i=x then if j=y then a i j else 0 else 0) +
      (if j=x then if i=y then a i j else 0 else 0) +
      (if j=x then if j=y then a i j else 0 else 0) := by
    dsimp [w]; split_ifs <;> nlinarith [Real.sq_sqrt (hn i j)]
  simp_rw [hp]
  simp only [Finset.sum_add_distrib]
  by_cases h : x=y
  · subst y
    simp [Finset.sum_ite_irrel,hs _ x,Finset.sum_comm]
    <;> ring
  · simp [Finset.sum_ite_irrel,h,Ne.symm h,hs y x,Finset.sum_comm]
    <;> ring
end OSERound

theorem ose_equidistant_squared_correction {X : Type*} [Fintype X]
    (e : X → X → ℝ) (hn : ∀ x y,0≤e x y) (hs : ∀ x y,e x y=e y x) (hd : ∀ x,e x x=0)
    (R : ℝ) (hr : ∀ x,(∑ y,e x y)≤R) :
    ∃ f : X → EuclideanSpace ℝ (X ⊕ (X×X)), ∀ x y, x≠y → dist (f x) (f y)^2 = R-e x y := by
  classical
  let W := X ⊕ (X×X)
  let S (x : X) := ∑ y,e x y
  let single (x i : X) := if i=x then Real.sqrt (2*(R-S x)) else 0
  let pair (x i j : X) := (if i=x then Real.sqrt (e i j) else 0) +
      (if j=x then Real.sqrt (e i j) else 0)
  let v (x : X) : EuclideanSpace ℝ W := WithLp.toLp 2 (Sum.elim (single x) (fun p => pair x p.1 p.2))
  have hip (x y : X) : inner ℝ (v x) (v y) =
      (if x=y then 2*R else 0)+2*e x y := by
    rw [PiLp.inner_apply,Fintype.sum_sum_type]
    change (∑ i,inner ℝ (single x i) (single y i))+
      (∑ p : X×X,inner ℝ (pair x p.1 p.2) (pair y p.1 p.2)) = _
    simp only [RCLike.inner_apply,conj_trivial]
    rw [Fintype.sum_prod_type]
    have hpair := OSERound.pair_gram e hn hs y x
    change (∑ i,∑ j,pair y i j*pair x i j) = _ at hpair
    rw [hpair]
    by_cases h : x=y
    · subst y
      have hn' : 0≤2*(R-S x) := by have := hr x; dsimp [S]; linarith
      simp [single,ite_mul,mul_ite,-Real.sqrt_mul,Real.mul_self_sqrt hn',S] <;> ring_nf
      all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (sub_nonneg.mpr (hr x))] <;> ring
    · simp [single,ite_mul,mul_ite,h,Ne.symm h,hs y x]
  have hnorm (x : X) : ‖v x‖^2=2*R := by rw [←real_inner_self_eq_norm_sq,hip]; simp [hd]
  refine ⟨fun x => (2:ℝ)⁻¹ • v x,?_⟩
  intro x y h
  rw [dist_smul₀,mul_pow,dist_eq_norm,norm_sub_sq_real,hnorm,hnorm,hip,if_neg h]
  norm_num; ring
