import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_alternating_zero_count

Topic: graphs   Node: 49aaf5398fec

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Sum the binary characters over the parameter and both arguments. The count is a power of two times the sum of the radical sizes. In codimension one, reduce the latter sum modulo two to the sum of the determinants. Pair inverse permutations. Each involution uses at most half as many off-diagonal entries as the dimension, so a nonzero parameter translation preserves that product.

Let V and L be finite vector spaces over the two-element field with dim V≥3 and dim L<dim V. For a linear family indexed by L of alternating bilinear forms on V, the number of ordered pairs x,y in V at which every form vanishes is divisible by four.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3800
namespace Q3798Fourier
noncomputable section
abbrev F := ZMod 2
variable {V L : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup L] [Module F L] [Fintype L]

lemma dbl (x : V) : x+x=0 := by
  rw [←two_smul F x,show (2:F)=0 by decide,zero_smul]

lemma count (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V=2^Module.finrank F V := by
  rw [Module.card_eq_pow_finrank (K:=F), ZMod.card]

lemma pair_off (f : V → F) {y : V} (ny : y≠0) (h : ∀ x, f (x+y)=f x) :
    ∑ x, f x=0 := by
  apply sum_involution (fun x _ => x+y)
  · intro x _;rw [h,dbl]
  · intro x _ _ e;exact ny (add_left_cancel (e.trans (add_zero x).symm))
  · exact fun _ _ => mem_univ _
  · intro x _;rw [add_assoc,dbl,add_zero]

lemma tiny {n : ℕ} (σ : Equiv.Perm (Fin n)) (inv : σ⁻¹=σ)
    (h : 3 ≤ n) :
    2*(univ.filter fun i => i < σ i).card ≤ n := by
  let S := univ.filter fun i => i < σ i
  have d (i) : σ (σ i)=i := by
    have p : σ⁻¹ (σ i)=i := σ.symm_apply_apply i
    rwa [inv] at p
  have dis : Disjoint S (S.image σ) := by
    rw [disjoint_left]
    intro i hi e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    have h1 := (mem_filter.mp hi).2
    rw [d] at h1
    exact h1.not_ge (mem_filter.mp hj).2.le
  have c := card_le_univ (S ∪ S.image σ)
  rw [card_union_of_disjoint dis,card_image_of_injective _ σ.injective,Fintype.card_fin] at c
  rw [two_mul];exact c

lemma fixed {n : ℕ} (D : L → Fin n → Fin n → F)
    (sym : ∀ l i j, D l i j=D l j i) (diag : ∀ l i, D l i i=0)
    (ad : ∀ l k i j, D (l+k) i j=D l i j + D k i j)
    (hn : 3 ≤ n) (size : Module.finrank F L+1=n)
    (σ : Equiv.Perm (Fin n)) (inv : σ⁻¹=σ) :
    ∑ l, ∏ i, D l (σ i) i = 0 := by
  classical
  let S := univ.filter fun i => i < σ i
  let f (l : L) (i : S) := D l (σ i.val) i.val
  have sm : S.card < Module.finrank F L := by
    have b : 2*S.card ≤ n := tiny σ inv hn
    omega
  have less : Fintype.card (↥S → F) < Fintype.card L := by
    rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,count L]
    exact Nat.pow_lt_pow_right (by decide) sm
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f less
  have pos : a+b≠0 := fun z => ne (add_right_cancel (z.trans (dbl b).symm))
  have eq (i) (hi : i < σ i) : D a (σ i) i=D b (σ i) i :=
    congrFun e ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have d (i) : σ (σ i)=i := by
    have t : σ⁻¹ (σ i)=i := σ.symm_apply_apply i
    rwa [inv] at t
  apply pair_off _ pos
  intro l
  refine prod_congr rfl fun i _ => ?_
  rw [ad,ad,add_eq_left]
  rcases lt_trichotomy i (σ i) with h|h|h
  · rw [eq i h,dbl]
  · rw [←h,diag,diag,add_zero]
  have q := eq (σ i) (by rw [d];exact h)
  rw [d] at q
  rw [sym a,sym b,q,dbl]

lemma detsum (B : L → LinearMap.BilinForm F V)
    (ad : ∀ l k x y, B (l+k) x y = B l x y+B k x y)
    (sym : ∀ l x y, B l x y=B l y x) (diag : ∀ l x, B l x x=0)
    {n : ℕ} (b : Module.Basis (Fin n) F V)
    (hn : 3 ≤ n) (size : Module.finrank F L+1=n) :
    ∑ l, (LinearMap.BilinForm.toMatrix b (B l)).det = 0 := by
  classical
  let D := fun l i j => B l (b i) (b j)
  let f := fun (σ : Equiv.Perm (Fin n)) =>
    ((Equiv.Perm.sign σ:ℤ):F)*(∑ l, ∏ i, D l (σ i) i)
  have same (σ : Equiv.Perm (Fin n)) : f σ⁻¹=f σ := by
    unfold f
    rw [Equiv.Perm.sign_inv]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    apply Fintype.prod_equiv σ.symm
    intro i
    change D l (σ.symm i) i = D l (σ (σ.symm i)) (σ.symm i)
    rw [σ.apply_symm_apply]
    exact sym _ _ _
  simp_rw [Matrix.det_apply',LinearMap.BilinForm.toMatrix_apply]
  rw [sum_comm]
  simp_rw [←mul_sum]
  change (∑ σ, f σ)=0
  apply sum_involution (fun σ _ => σ⁻¹)
  · intro σ _;rw [same,dbl]
  · intro σ _ nz inv
    exact nz (by
      unfold f
      rw [fixed D (fun l i j => sym _ _ _) (fun l i => diag _ _) (fun l k i j => ad _ _ _ _)
        hn size σ inv,mul_zero])
  · exact fun _ _ => inv_inv _
  · exact fun _ _ => mem_univ _

open scoped Classical in
lemma rad (B : LinearMap.BilinForm F V) (sym : ∀ x y, B x y=B y x)
    {n : ℕ} (b : Module.Basis (Fin n) F V) :
    (∑ x, if ∀ y, B x y=0 then (1:F) else 0) = (LinearMap.BilinForm.toMatrix b B).det := by
  classical
  by_cases h : B.Nondegenerate
  · have d := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B:=B) b).mp h
    rw [sum_eq_single 0,if_pos (by simp)]
    · exact (by decide : ∀ z : F, z ≠ 0 → 1=z) _ d
    · exact fun x _ hx => if_neg (fun g => hx (h.1 x g))
    · simp
  have z : (LinearMap.BilinForm.toMatrix b B).det = 0 := by
    by_contra ne
    exact h ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mpr ne)
  have ex : ∃ a : V, a≠0 ∧ ∀ y, B a y=0 := by
    by_contra! no
    have l (x) (hx : ∀ y, B x y=0) : x=0 := Classical.byContradiction fun ne =>
      let ⟨y,hy⟩ := no x ne
      hy (hx y)
    exact h ⟨l,fun y hy => l y (fun x => (sym y x).trans (hy x))⟩
  obtain ⟨a,na,ea⟩ := ex
  rw [z]
  apply pair_off _ na
  intro x
  simp only [map_add,LinearMap.add_apply,ea,add_zero]

def sign (x : F) : ℤ := if x=0 then 1 else -1

open scoped Classical in
lemma ortho (f : L → F) (h : ∀ x y, f (x+y)=f x+f y) :
    ∑ x, sign (f x) = if ∀ x, f x=0 then (Fintype.card L:ℤ) else 0 := by
  classical
  split
  · next a => simp [a, sign]
  next a =>
    push Not at a
    obtain ⟨y,hy⟩ := a
    have n : y≠0 := by
      intro e;subst y
      have p := h 0 0;rw [zero_add,dbl] at p;exact hy p
    apply sum_involution (fun x _ => x+y)
    · intro x _
      rw [h];exact (by decide : ∀ a b : F, b≠0 → sign a+sign (a+b)=0) _ _ hy
    · intro x _ _ e;exact n (add_left_cancel (e.trans (add_zero x).symm))
    · exact fun _ _ => mem_univ _
    · intro x _;rw [add_assoc,dbl,add_zero]


end
end Q3798Fourier

open scoped Classical in
theorem quartic_alternating_zero_count {V L : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup L] [Module (ZMod 2) L] [Fintype L]
    (B : L → LinearMap.BilinForm (ZMod 2) V)
    (ad : ∀ l k x y, B (l+k) x y = B l x y+B k x y)
    (sym : ∀ l x y, B l x y=B l y x) (diag : ∀ l x, B l x x=0)
    (pos : 3 ≤ Module.finrank (ZMod 2) V)
    (lt : Module.finrank (ZMod 2) L < Module.finrank (ZMod 2) V) :
    4 ∣ (∑ x : V, ∑ y : V, if ∀ l : L, B l x y=0 then 1 else (0:ℕ)) := by
  classical
  let N := ∑ x : V, ∑ y : V, if ∀ l : L, B l x y=0 then 1 else (0:ℕ)
  let K := ∑ l : L, ∑ x : V, if ∀ y : V, B l x y=0 then 1 else (0:ℕ)
  let S := ∑ x : V, ∑ y : V, ∑ l : L, Q3798Fourier.sign (B l x y)
  have t : S = Fintype.card L*(N:ℤ) := by
    unfold S N
    simp only [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Q3798Fourier.ortho _ (fun l k => ad l k x y)]
    split <;> simp
  have t' : S = Fintype.card V*(K:ℤ) := by
    have e (x : V) : (∑ y : V, ∑ l : L, Q3798Fourier.sign (B l x y)) =
        ∑ l : L, ∑ y : V, Q3798Fourier.sign (B l x y) := sum_comm
    unfold S K
    simp_rw [e]
    rw [sum_comm]
    simp only [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
    rw [Q3798Fourier.ortho _ (fun a b => map_add (B l x) a b)]
    split <;> simp
  have eq : Fintype.card L*N=Fintype.card V*K := by exact_mod_cast t.symm.trans t'
  rw [Q3798Fourier.count L,Q3798Fourier.count V] at eq
  let d := Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) L
  have p : N=2^d*K := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^Module.finrank (ZMod 2) L)
    rw [eq,←mul_assoc,←pow_add,show Module.finrank (ZMod 2) L+d=Module.finrank (ZMod 2) V by
      unfold d;omega]
  change 4 ∣ N
  rw [p]
  by_cases more : 2 ≤ d
  · rw [show d=2+(d-2) by omega,pow_add,mul_assoc]
    exact dvd_mul_right _ _
  have a : Module.finrank (ZMod 2) L+1=Module.finrank (ZMod 2) V := by unfold d at more;omega
  let b := Module.finBasis (ZMod 2) V
  have ek : 2 ∣ K := by
    rw [←ZMod.natCast_eq_zero_iff]
    unfold K
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp_rw [fun l => Q3798Fourier.rad (B l) (sym l) b]
    exact Q3798Fourier.detsum B ad sym diag b pos a
  rw [show d=1 by unfold d;omega,pow_one]
  exact Nat.mul_dvd_mul (dvd_refl 2) ek
