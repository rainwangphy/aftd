import AFTD.Prelude
import AFTD.Kb.Tcs.OddCofactorPackingRigid
import AFTD.Kb.Tcs.RowEntropyForbiddenPatterns
import AFTD.Kb.Tcs.DyadicUniqueSumObstruction
import AFTD.Kb.Tcs.OddCofactorDyadicRepresentations

/-!
# odd_cofactor_balanced_packing_impossible

Topic: graphs   Node: 968b28c3088f

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

On arbitrary types I and J take strictly positive families x and y, each summing to one. Suppose the two sums of x(i) log(2x(i)) over I and y(j) log(2y(j)) over J converge to nonnegative real numbers. Then there is no injection f from (I×J)×ℕ into ℕ satisfying x(i)y(j)·2/(2k+1) ≤ 1/(f((i,j),k)+1) for every triple.
-/

theorem odd_cofactor_balanced_packing_impossible {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (sx : HasSum x 1) (sy : HasSum y 1)
    {a b : ℝ} (da : HasSum (fun i => x i * Real.log (2*x i)) a) (ha : 0 ≤ a)
    (db : HasSum (fun j => y j * Real.log (2*y j)) b) (hb : 0 ≤ b) :
    ¬∃ f : (ι × κ) × ℕ → ℕ, Function.Injective f ∧
      ∀ u : (ι × κ) × ℕ, (x u.1.1 * y u.1.2) * (2 / (2*(u.2:ℝ)+1)) ≤
        1/((f u:ℝ)+1) := by
  classical
  rintro ⟨f,hf,fit⟩
  obtain ⟨sur,tight⟩ := odd_cofactor_packing_rigid x y hx hy sx sy da ha db hb f hf fit
  let g (i : ι) (j : κ) (k : ℕ) := f ((i,j),k) + 1
  have gp (i : ι) (j : κ) (k : ℕ) : 0 < g i j k := Nat.succ_pos _
  have key (i : ι) (j : κ) (k : ℕ) : 2*x i*y j * (g i j k : ℝ) = 2*k+1 := by
    have h := tight ((i,j),k)
    dsimp only at h
    unfold g
    push_cast
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)] at h
    linarith only [h]
  obtain ⟨⟨⟨i,j⟩,k⟩,hg⟩ := sur 0
  have hone : g i j k = 1 := by simp [g,hg]
  have hxy := key i j k
  rw [hone,Nat.cast_one,mul_one] at hxy
  have hx1 : x i ≤ 1 := by
    simpa only [sx.tsum_eq] using sx.summable.le_tsum i (fun r _ => (hx r).le)
  have hy1 : y j ≤ 1 := by
    simpa only [sy.tsum_eq] using sy.summable.le_tsum j (fun r _ => (hy r).le)
  have hk : k = 0 := by
    by_contra hn
    have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h := mul_le_mul hx1 hy1 (hy j).le zero_le_one
    linarith only [h,hkp,hxy]
  subst k
  norm_num at hxy
  let U (r : ι) := g r j 0
  let V (s : κ) := g i s 0
  have ux (r : ι) : (U r:ℝ) * x r = x i := by
    have h := key r j 0
    norm_num at h
    apply mul_right_cancel₀ (hy j).ne'
    unfold U
    linarith only [h,hxy]
  have vy (s : κ) : (V s:ℝ) * y s = y j := by
    have h := key i s 0
    norm_num at h
    apply mul_right_cancel₀ (hx i).ne'
    unfold V
    linarith only [h,hxy]
  have gh (r : ι) (s : κ) (d : ℕ) : g r s d = U r*V s*(2*d+1) := by
    have hreal : (g r s d : ℝ) = U r*(V s:ℝ)*(2*(d:ℝ)+1) := by
      apply mul_left_cancel₀ (show 2*x r*y s ≠ 0 from
        (mul_pos (mul_pos (by norm_num) (hx _)) (hy _)).ne')
      rw [key]
      symm
      calc
        _ = 2*((U r:ℝ)*x r)*((V s:ℝ)*y s)*(2*d+1) := by ring
        _ = _ := by rw [ux,vy,hxy,one_mul]
    exact_mod_cast hreal
  have bij : Function.Bijective (fun z : (ι × κ) × ℕ => U z.1.1 * V z.1.2 * (2*z.2+1)-1) := by
    have heq : (fun z : (ι × κ) × ℕ => U z.1.1 * V z.1.2 * (2*z.2+1)-1) = f := by
      funext z
      rw [← gh]
      exact Nat.add_sub_cancel _ _
    rw [heq]
    exact ⟨hf,sur⟩
  let A (r : ℕ) := ∃ u, U u = 2^r
  let B (s : ℕ) := ∃ v, V v = 2^s
  have a0 : A 0 := ⟨i,hone.trans (pow_zero _).symm⟩
  have b0 : B 0 := ⟨j,hone.trans (pow_zero _).symm⟩
  have px (r : ι) : 0 < U r := gp _ _ _
  have py (s : κ) : 0 < V s := gp _ _ _
  have mx (r : ι) : x r ≤ x i := by
    rw [← ux r]
    exact le_mul_of_one_le_left (hx _).le (by exact_mod_cast (show 1 ≤ U r from px _))
  have my (s : κ) : y s ≤ y j := by
    rw [← vy s]
    exact le_mul_of_one_le_left (hy _).le (by exact_mod_cast (show 1 ≤ V s from py _))
  obtain ⟨rep,uni⟩ := odd_cofactor_dyadic_representations U V bij px py
  refine dyadic_unique_sum_obstruction A B a0 b0
    (row_entropy_forbidden_patterns x hx sx da ha _ (hx i) mx A ?_ a0)
    (row_entropy_forbidden_patterns y hy sy db hb _ (hy j) my B ?_ b0) rep uni
  · rintro k ⟨r,hr⟩
    have h := ux r
    rw [hr,Nat.cast_pow,Nat.cast_ofNat] at h
    exact ⟨r,h⟩
  rintro k ⟨s,hs⟩
  have h := vy s
  rw [hs,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨s,h⟩
