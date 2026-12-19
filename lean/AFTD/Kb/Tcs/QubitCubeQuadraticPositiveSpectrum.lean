import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# qubit_cube_quadratic_positive_spectrum

Topic: quantum   Node: 77785d9fec9f

Provenance: original. Related work: OP-3544, IN-2286. A rounding lemma for the commutator approach to the compression objective of arXiv:2612.14414 equation (3). The unweighted radius argument uses a vertex of a cube section. The weighted version is needed for unequal contributions of coupled traceless two-level generators. See the cube section survey at https://www.math.cmu.edu/users/ttkocz/mypapers/mathematics/sec-proj-surv.pdf and experiments 69144, 69145, 69149 and 69155.

Let I be any finite index type with decidable equality. For every real symmetric matrix A indexed by I there exists a real vector x indexed by I with |x_i| at most 1 for every i such that xᵀAx is at least the sum over the eigenvalues of A, counted with multiplicities, of the maximum of zero and that eigenvalue.
-/

namespace QCubeSection
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

def fit (s : Finset J) (v : J → I → ℝ) (x : J → ℝ) (i : I) :=
  ∑ j ∈ s, x j * v j i

def val (s : Finset J) (w x : J → ℝ) := ∑ j ∈ s, w j * (x j)^2

def sat (y : I → ℝ) := univ.filter (fun i => |y i| = 1)

lemma norm (s : Finset J) (v : J → I → ℝ) (x : J → ℝ)
    (hg : ∀ j k, ∑ i, v j i * v k i = if j=k then 1 else 0) :
    ∑ i,(fit s v x i)^2 = ∑ j ∈ s, (x j)^2 := by
  have b (j : J) (h : j ∈ s) : ∑ i,x j * v j i * fit s v x i = (x j)^2 := by
    simp only [fit,mul_sum]
    rw [sum_comm]
    have t (k : J) : ∑ i,x j * v j i * (x k * v k i) =
        x j * x k * (if j=k then 1 else 0) := by
      rw [← hg,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp [t,mul_ite,h,sq]
  calc
    _ = ∑ i,∑ j ∈ s, x j * v j i * fit s v x i := by
      simp only [← sum_mul,sq,fit]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl b

lemma direction (s : Finset J) (v : J → I → ℝ) (x : J → ℝ)
    (h : (sat (fit s v x)).card < s.card) :
    ∃ u : J → ℝ, (∃ j ∈ s,u j ≠ 0) ∧
      ∀ i ∈ sat (fit s v x), fit s v u i = 0 := by
  let t := sat (fit s v x)
  let f : (s → ℝ) →ₗ[ℝ] (t → ℝ) :=
    { toFun := fun a i => ∑ j : s, a j * v j i
      map_add' := by intro a b; funext i; simp [add_mul,sum_add_distrib]
      map_smul' := by intro r a; funext i; simp [mul_assoc,mul_sum] }
  have n : ¬ Function.Injective f := by
    intro e
    have y := LinearMap.finrank_le_finrank_of_injective e
    simp at y
    exact (not_le_of_gt h) y
  rw [injective_iff_map_eq_zero] at n
  push Not at n
  obtain ⟨a,ha,na⟩ := n
  let u := fun j => if hj : j ∈ s then a ⟨j,hj⟩ else 0
  refine ⟨u,?_,?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp na
    exact ⟨j,j.property,by simpa [u,j.property] using hj⟩
  · intro i hi
    have e := congrFun ha (⟨i,hi⟩ : t)
    rw [fit,← Finset.sum_attach]
    rw [Finset.attach_eq_univ]
    refine Eq.trans ?_ e
    change _ = ∑ j : s, a j * v j i
    exact sum_congr rfl (fun j _ => by simp [u,j.property])

lemma hit {y z : I → ℝ} (hy : ∀ i, |y i| ≤ 1)
    (hn : ∃ i,z i ≠ 0) (h : ∀ i ∈ sat y,z i = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, |y i+t*z i| ≤ 1) ∧
      (sat y).card < (sat (fun i => y i+t*z i)).card := by
  let a := univ.filter fun i => z i ≠ 0
  let f := fun i => if 0<z i then (1-y i)/z i else (-1-y i)/z i
  have ne : a.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,lo⟩ := exists_min_image a f ne
  have nz := (mem_filter.mp hj).2
  have p : 0 ≤ f j := by
    have e := abs_le.mp (hy j)
    unfold f
    split
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  refine ⟨f j,p,?_,card_lt_card ?_⟩
  · intro i
    have e := abs_le.mp (hy i)
    rcases lt_trichotomy (z i) 0 with d|d|d
    · have w := lo i (mem_filter.mpr ⟨mem_univ _,d.ne⟩)
      rw [show f i = (-1-y i)/z i from if_neg (not_lt.mpr d.le)] at w
      exact abs_le.mpr ⟨by linarith [(le_div_iff_of_neg d).mp w],
        by linarith [mul_nonpos_of_nonneg_of_nonpos p d.le]⟩
    · simpa [d] using hy i
    · have w := lo i (mem_filter.mpr ⟨mem_univ _,d.ne'⟩)
      rw [show f i = (1-y i)/z i from if_pos d] at w
      exact abs_le.mpr ⟨by linarith [mul_nonneg p d.le],by linarith [(le_div_iff₀ d).mp w]⟩
  · refine ⟨fun i hi => ?_,fun no => nz (h j (no ?_))⟩
    · simpa [sat,h i hi] using hi
    · simp only [sat,mem_filter,mem_univ,true_and]
      unfold f
      split <;> rw [div_mul_cancel₀ _ nz] <;> ring_nf <;> norm_num

end
end QCubeSection

namespace QCubeSection
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma grow (s : Finset J) (w x u : J → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hw : ∀ j ∈ s,0 ≤ w j) (h : 0 ≤ ∑ j ∈ s,w j*x j*u j) :
    val s w x ≤ val s w (fun j => x j+t*u j) := by
  have l : val s w (fun j => x j+t*u j) =
      val s w x + 2*t*(∑ j ∈ s,w j*x j*u j) + t^2 * val s w u := by
    simp only [val,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have p : 0 ≤ val s w u := sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)
  rw [l]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma push (s : Finset J) (v : J → I → ℝ) (w x : J → ℝ)
    (hg : ∀ j k, ∑ i, v j i * v k i = if j=k then 1 else 0)
    (hw : ∀ j ∈ s,0 ≤ w j) (hx : ∀ i,|fit s v x i| ≤ 1) :
    ∃ y : J → ℝ, (∀ i,|fit s v y i| ≤ 1) ∧ val s w x ≤ val s w y ∧
      (s.card:ℝ) ≤ ∑ j ∈ s, y j ^ 2 := by
  suffices aux : ∀ n : ℕ, ∀ z : J → ℝ, (∀ i,|fit s v z i| ≤ 1) →
      val s w x ≤ val s w z → s.card ≤ (sat (fit s v z)).card + n →
      ∃ y : J → ℝ, (∀ i,|fit s v y i| ≤ 1) ∧ val s w x ≤ val s w y ∧
        (s.card:ℝ) ≤ ∑ j ∈ s, y j ^ 2 from
    aux s.card x hx le_rfl (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hv hcount
    by_cases h : s.card ≤ (sat (fit s v z)).card
    · refine ⟨z,hz,hv,?_⟩
      rw [← norm s v z hg]
      calc
        _ ≤ ((sat (fit s v z)).card:ℝ) := by exact_mod_cast h
        _ = ∑ i ∈ sat (fit s v z),(fit s v z i)^2 := by
          symm
          rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => by
            rw [← sq_abs,(mem_filter.mp hi).2,one_pow])]
          simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    obtain ⟨u,⟨j,hj,hne⟩,hu⟩ := direction s v z (lt_of_not_ge h)
    have f : ∃ i,fit s v u i ≠ 0 := by
      by_contra! e
      have p : 0 < ∑ l ∈ s,(u l)^2 :=
        sum_pos' (fun _ _ => sq_nonneg _) ⟨j,hj,sq_pos_of_ne_zero hne⟩
      rw [← norm s v u hg] at p
      simp [e] at p
    obtain ⟨a,fa,ha,hs⟩ : ∃ a : J → ℝ, (∃ i,fit s v a i ≠ 0) ∧
        (∀ i ∈ sat (fit s v z),fit s v a i=0) ∧ 0 ≤ ∑ j ∈ s,w j*z j*a j := by
      rcases le_total 0 (∑ j ∈ s,w j*z j*u j) with e|e
      · exact ⟨u,f,hu,e⟩
      refine ⟨-u,?_,?_,?_⟩
      · simpa [fit,neg_mul,sum_neg_distrib] using f
      · intro i hi
        simpa [fit,neg_mul,sum_neg_distrib] using hu i hi
      · simpa [mul_neg,sum_neg_distrib] using e
    obtain ⟨t,ht,ok,step⟩ := hit hz fa ha
    let y := fun j => z j+t*a j
    have he : fit s v y = fun i => fit s v z i+t*fit s v a i := by
      funext i
      simp [fit,y,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    exact ih (n-1) (by omega) y (by rw [he]; exact ok)
      (hv.trans (grow s w z a t ht hw hs)) (by rw [he]; omega)

end
end QCubeSection

namespace QCubeSection
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

lemma attain (s : Finset J) (v : J → I → ℝ)
    (hg : ∀ j k, ∑ i, v j i * v k i = if j=k then 1 else 0)
    (w : J → ℝ) (hw : ∀ j ∈ s,0 ≤ w j) :
    ∃ x : J → ℝ, (∀ i,|fit s v x i| ≤ 1) ∧ (∑ j ∈ s,w j) ≤ val s w x := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,by simp [fit],by simp [val]⟩
    obtain ⟨k,hk,min⟩ := exists_min_image s w hs
    let d := fun j => w j-w k
    have hd (j) (hj : j ∈ s) : 0 ≤ d j := sub_nonneg.mpr (min _ hj)
    obtain ⟨x,hx,he⟩ := ih (s.erase k) (erase_ssubset hk) d
      (fun j hj => hd j (mem_of_mem_erase hj))
    let z := fun j => if j=k then 0 else x j
    have f (i) : |fit s v z i| ≤ 1 := by
      rw [fit,← add_sum_erase _ _ hk]
      have g : ∀ j ∈ s.erase k, z j * v j i = x j * v j i := by
        intro j hj
        simp [z,(mem_erase.mp hj).1]
      rw [sum_congr rfl g]
      simpa [z,fit] using hx i
    have p : (∑ j ∈ s,d j) ≤ val s d z := by
      rw [val,← add_sum_erase _ d hk,← add_sum_erase _ (fun j => d j*(z j)^2) hk]
      have g : ∀ j ∈ s.erase k, d j * (z j)^2 = d j * (x j)^2 := by
        intro j hj
        simp [z,(mem_erase.mp hj).1]
      rw [sum_congr rfl g]
      simpa [d,val] using he
    obtain ⟨y,hy,py,ty⟩ := push s v d z hg hd f
    refine ⟨y,hy,?_⟩
    have u := p.trans py
    simp only [val,d,sub_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at u
    unfold val
    nlinarith only [u,mul_le_mul_of_nonneg_left ty (hw k hk)]

end
end QCubeSection

namespace QCubeSection
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

open Matrix

lemma quad (A : Matrix I I ℝ) (v : I → I → ℝ) (w : I → ℝ)
    (hg : ∀ j k, ∑ i, v j i * v k i = if j=k then 1 else 0)
    (ev : ∀ j, A *ᵥ v j = w j • v j)
    (s : Finset I) (x : I → ℝ) :
    (fit s v x) ⬝ᵥ (A *ᵥ fit s v x) = val s w x := by
  have g : fit s v x = ∑ j ∈ s,x j • v j := by
    funext i
    simp [fit,Finset.sum_apply]
  have u (j : I) (hj : j ∈ s) :
      (fit s v x) ⬝ᵥ (A *ᵥ (x j • v j)) = w j * (x j)^2 := by
    rw [Matrix.mulVec_smul,ev,dotProduct_smul,dotProduct_smul,g,sum_dotProduct]
    have d (k : I) : (x k • v k) ⬝ᵥ v j = x k * (if k=j then 1 else 0) := by
      rw [smul_dotProduct]
      simp only [dotProduct,smul_eq_mul,hg]
    simp [d,mul_ite,hj]
    <;> ring
  conv_lhs => rhs; rhs; rw [g]
  rw [Matrix.mulVec_sum,dotProduct_sum]
  exact sum_congr rfl u

lemma spectral (A : Matrix I I ℝ) (ha : A.IsHermitian) :
    ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧
      (∑ j, max 0 (ha.eigenvalues j)) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let v : I → I → ℝ := fun j => ⇑(ha.eigenvectorBasis j)
  let w := ha.eigenvalues
  have g (j k) : ∑ i, v j i * v k i = if j=k then 1 else 0 := by
    have t := orthonormal_iff_ite.mp ha.eigenvectorBasis.orthonormal j k
    simpa [v,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using t
  have e (j) : A *ᵥ v j = w j • v j := ha.mulVec_eigenvectorBasis j
  let s := univ.filter (fun j => 0 ≤ w j)
  obtain ⟨x,hx,h⟩ := attain s v g w (fun j hj => (mem_filter.mp hj).2)
  refine ⟨fit s v x,hx,?_⟩
  rw [quad A v w g e]
  have f (j) : max 0 (ha.eigenvalues j) = if 0 ≤ w j then w j else 0 := by
    change max 0 (w j) = _
    split
    · exact max_eq_right (by assumption)
    · exact max_eq_left (le_of_not_ge (by assumption))
  simp only [f,← sum_filter]
  exact h

end
end QCubeSection

open Matrix in
theorem qubit_cube_quadratic_positive_spectrum {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ha : A.IsHermitian) :
    ∃ x : I → ℝ, (∀ i, |x i| ≤ 1) ∧
      (∑ j, max 0 (ha.eigenvalues j)) ≤ x ⬝ᵥ (A *ᵥ x) := by
  exact QCubeSection.spectral A ha
