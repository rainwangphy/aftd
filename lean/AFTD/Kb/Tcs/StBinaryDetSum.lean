import AFTD.Prelude

/-!
# st_binary_det_sum

Topic: graphs   Node: 0fdce644b7e9

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md.

For a binary symmetric matrix whose ij entry depends on the two local Boolean choices at i and j, sum the determinants over all choices. The result is the determinant obtained by summing each entry over the choices in its indices, using one common choice on the diagonal.
-/

open scoped BigOperators

private theorem st_binary_det_involutions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (sym : ∀ i j, A i j = A j i) :
    A.det = ∑ σ : Equiv.Perm ι, if σ⁻¹ = σ then (∏ i, A i (σ i)) else 0 := by
  let f (σ : Equiv.Perm ι) := ∏ i, A i (σ i)
  have unit : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  have expansion : A.det = ∑ σ : Equiv.Perm ι, f σ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [unit, one_mul]
    exact Finset.prod_congr rfl fun i _ => sym (σ i) i
  have reverse (σ : Equiv.Perm ι) : f σ⁻¹ = f σ := by
    symm
    unfold f
    refine Fintype.prod_equiv σ _ _ ?_
    intro i
    change A i (σ i) = A (σ i) (σ.symm (σ i))
    rw [σ.symm_apply_apply]
    exact sym i (σ i)
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  change A.det = ∑ σ : Equiv.Perm ι, if σ⁻¹ = σ then f σ else 0
  rw [expansion, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun σ _ => inv_inv σ)
  · intro σ _
    simp only [inv_inv, reverse]
    by_cases h : σ⁻¹ = σ
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h), sub_zero, twice]
  · intro σ _ h fixed
    exact h (by rw [if_pos fixed, sub_self])

open Finset

private theorem st_binary_diagonal {α : Type*} [Fintype α]
    (F : α → α → ZMod 2) (sym : ∀ a b, F a b = F b a) :
    (∑ a, F a a) = ∑ a, ∑ b, F a b := by
  classical
  have twice : ∀ z : ZMod 2, z + z = 0 := by decide
  have vanish : (∑ p : α × α, if p.1 ≠ p.2 then F p.1 p.2 else 0) = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_
      (fun _ _ => mem_univ _) (fun p _ => Prod.swap_swap p)
    · rintro ⟨x,y⟩ _
      simp only [Prod.swap_prod_mk, sym y x, ne_comm (a:=y) (b:=x)]
      exact twice _
    · rintro ⟨x,y⟩ _ h e
      simp at e
      simp [e.1] at h
  rw [Fintype.sum_prod_type] at vanish
  symm
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans ?_ vanish
  refine sum_congr rfl fun a _ => ?_
  have point : (∑ b, if a = b then F a b else 0) = F a a := by simp
  rw [← point, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : a = b <;> simp [h]

private theorem st_binary_local_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → Bool → ZMod 2)
    (sym : ∀ i j a b, w i j a b = w j i b a)
    (σ : Equiv.Perm ι) (inv : σ⁻¹ = σ) :
    (∑ x : ι → Bool, ∏ i, w i (σ i) (x i) (x (σ i))) =
      ∏ i, if i = σ i then ∑ a, w i i a a else ∑ a, ∑ b, w i (σ i) a b := by
  let F (x y : ι → Bool) := ∏ i, w i (σ i) (x i) (y (σ i))
  have invol (i : ι) : σ (σ i) = i := by
    have e : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
    rwa [inv] at e
  have fs (x y : ι → Bool) : F x y = F y x := by
    unfold F
    refine Fintype.prod_equiv σ _ _ ?_
    intro i
    rw [invol, sym i (σ i)]
  change (∑ x, F x x) = _
  rw [st_binary_diagonal F fs]
  have inner (x : ι → Bool) : (∑ y, F x y) = ∏ i, ∑ b, w i (σ i) (x i) b := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Bool)]
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ (fun _ => rfl)
  simp_rw [inner]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i a => ∑ b, w i (σ i) a b)]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = σ i
  · rw [if_pos h, ← h]
    exact (st_binary_diagonal _ (sym i i)).symm
  · rw [if_neg h]

open scoped BigOperators

theorem st_binary_det_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → Bool → Bool → ZMod 2)
    (sym : ∀ i j a b, w i j a b = w j i b a) :
    (∑ x : ι → Bool, (Matrix.of fun i j => w i j (x i) (x j)).det) =
      (Matrix.of fun i j => if i = j then ∑ a, w i i a a
        else ∑ a, ∑ b, w i j a b).det := by
  classical
  let M (x : ι → Bool) : Matrix ι ι (ZMod 2) :=
    Matrix.of fun i j => w i j (x i) (x j)
  let B : Matrix ι ι (ZMod 2) :=
    Matrix.of fun i j => if i = j then ∑ a, w i i a a else ∑ a, ∑ b, w i j a b
  have symB (i j : ι) : B i j = B j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [B, Matrix.of_apply, if_neg h, if_neg (Ne.symm h)]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => sym i j a b
  have expand (x : ι → Bool) := st_binary_det_involutions (M x)
    (fun i j => sym i j (x i) (x j))
  change (∑ x : ι → Bool, (M x).det) = B.det
  rw [st_binary_det_involutions B symB]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  by_cases hs : σ⁻¹ = σ
  · simp only [if_pos hs]
    exact st_binary_local_product w sym σ hs
  · simp only [if_neg hs, Finset.sum_const_zero]
