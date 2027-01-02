import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cm_cycle_of_even_faces

Topic: combinatorics   Node: 0a47010cdf00

Provenance: helper lemma. IN-3827. OP-4706, arXiv:2612.45590, Questions 7.1 and 7.2. Rank-nullity version of the parity argument following Question 7.2, using cardinality for the augmented chain index.

Let x<y in a naturally graded finite poset satisfying the interval homology condition over K with vertex labeling o. Suppose grade(x)+d < grade(y), and for each 1≤k≤d there are evenly many k-element chains in the open interval. There is a nonzero K-valued chain supported on the d-element chains of that interval with zero simplicial boundary.
-/

open Finset
open scoped Classical

namespace CmParity

variable {L : Type*} [Fintype L] [PartialOrder L] {K : Type*} [Field K]

def face (x y : L) (k : ℕ) (S : Finset L) : Prop :=
  S.card = k ∧ (∀ z ∈ S, x < z ∧ z < y) ∧ IsChain (· ≤ ·) (S : Set L)

abbrev Chains (K : Type*) (x y : L) (k : ℕ) := {S : Finset L // face x y k S} → K

noncomputable def bd (K : Type*) [Field K] (o : L ↪ ℕ) :
    (Finset L → K) →ₗ[K] (Finset L → K) where
  toFun := @simplicial_boundary L _ (Classical.typeDecidableEq L)
    (LinearOrder.lift' o o.injective) K _
  map_add' := by
    intro a b
    funext S
    simp only [Pi.add_apply,simplicial_boundary,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro v _
    split <;> simp [mul_add]
  map_smul' := by
    intro c a
    funext S
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,simplicial_boundary,mul_sum]
    refine sum_congr rfl ?_
    intro v _
    split <;> ring

omit [PartialOrder L] in
lemma square (o : L ↪ ℕ) (c : Finset L → K) : bd K o (bd K o c) = 0 := by
  funext S
  exact @simplicial_boundary_boundary L _ (Classical.typeDecidableEq L)
    (LinearOrder.lift' o o.injective) K _ c S

/-- Extend a chain by zero on every set outside the selected faces. -/
noncomputable def expand {x y : L} {k : ℕ} :
    Chains K x y k →ₗ[K] (Finset L → K) where
  toFun a S := if h : face x y k S then a ⟨S,h⟩ else 0
  map_add' := by
    intro a b
    funext S
    by_cases h : face x y k S <;> simp [h]
  map_smul' := by
    intro c a
    funext S
    by_cases h : face x y k S <;> simp [h]

omit [Fintype L] in
lemma on_face {x y : L} {k : ℕ} (a : Chains K x y k) (S : Finset L)
    (f : face x y k S) : expand a S = a ⟨S,f⟩ := by simp [expand,f]

omit [Fintype L] in
lemma off_face {x y : L} {k : ℕ} (a : Chains K x y k) (S : Finset L)
    (f : ¬face x y k S) : expand a S = 0 := by simp [expand,f]

omit [Fintype L] in
lemma inj {x y : L} {k : ℕ} :
    Function.Injective (expand (K := K) (x := x) (y := y) (k := k)) := by
  intro a b h
  funext S
  exact (on_face a S.val S.property).symm.trans
    ((congrFun h _).trans (on_face b S.val S.property))

omit [Fintype L] in
lemma full {x y : L} {k : ℕ} (c : Finset L → K)
    (h : ∀ S, c S ≠ 0 → face x y k S) :
    ∃ a : Chains K x y k, expand a = c := by
  refine ⟨fun S => c S.val,?_⟩
  funext S
  by_cases f : face x y k S
  · rw [on_face _ S f]
  · rw [off_face _ S f]
    exact (not_ne_iff.mp (mt (h S) f)).symm

lemma lowered {x y : L} {k : ℕ} (o : L ↪ ℕ) (a : Chains K x y k)
    (S : Finset L) (h : bd K o (expand a) S ≠ 0) : face x y (k-1) S ∧ 0 < k := by
  by_contra bad
  apply h
  change @simplicial_boundary L _ (Classical.typeDecidableEq L)
    (LinearOrder.lift' o o.injective) K _ (expand a) S = 0
  let : DecidableEq L := @LinearOrder.toDecidableEq L (LinearOrder.lift' o o.injective)
  rw [Subsingleton.elim (Classical.typeDecidableEq L) (inferInstance : DecidableEq L)]
  unfold simplicial_boundary
  refine sum_eq_zero fun v _ => ?_
  split
  · rename_i hv
    have no : ¬face x y k (insert v S) := by
      rintro ⟨sz,sub,chain⟩
      rw [card_insert_of_notMem hv] at sz
      refine bad ⟨⟨by omega,fun z hz => sub z (mem_insert_of_mem hz),?_⟩,by omega⟩
      exact fun _ ha _ hb ne => chain (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne
    rw [off_face a _ no,mul_zero]
  · rfl

noncomputable def differential (K : Type*) [Field K] (o : L ↪ ℕ) (x y : L) (k : ℕ) :
    Chains K x y k →ₗ[K] Chains K x y (k-1) where
  toFun a S := bd K o (expand a) S.val
  map_add' := by
    intro a b
    funext S
    simp only [map_add,Pi.add_apply]
  map_smul' := by
    intro c a
    funext S
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

lemma compatibility {x y : L} {k : ℕ} (o : L ↪ ℕ) (a : Chains K x y k) :
    expand (differential K o x y k a) = bd K o (expand a) := by
  funext S
  by_cases f : face x y (k-1) S
  · rw [on_face _ S f]
    rfl
  · rw [off_face _ S f]
    exact (not_ne_iff.mp (fun h => f (lowered o a S h).1)).symm

variable {o : L ↪ ℕ}

lemma empty_rank (K : Type*) [Field K] (o : L ↪ ℕ) (x y : L) :
    Module.finrank K (LinearMap.ker (differential K o x y 0)) = 1 := by
  have top : LinearMap.ker (differential K o x y 0) = ⊤ := by
    refine top_unique (fun a _ => LinearMap.mem_ker.mpr ?_)
    apply inj
    rw [compatibility,map_zero]
    funext S
    by_contra! h
    have h' := (lowered o a S h).2
    omega
  rw [top,finrank_top]
  unfold Chains
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_one_iff]
  refine ⟨⟨∅,rfl,by simp,by simp⟩,?_⟩
  intro S
  exact Subtype.ext (card_eq_zero.mp S.property.1)

variable [GradeOrder ℕ L]

lemma exact_at (cm : interval_order_cohen_macaulay K o)
    {x y : L} (lt : x < y) {k : ℕ} (gap : grade ℕ x + k + 1 < grade ℕ y) :
    LinearMap.range (differential K o x y (k+1)) =
      LinearMap.ker (differential K o x y k) := by
  apply SetLike.ext
  intro a
  change Chains K x y k at a
  constructor
  · rintro ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply inj
    rw [compatibility,map_zero]
    exact (congrArg (bd K o) (compatibility o w)).trans (square o _)
  · intro h
    have f (S) (ne : expand a S ≠ 0) : face x y k S := by
      by_contra bad
      exact ne (off_face a S bad)
    have zero : bd K o (expand a) = 0 := by
      rw [← compatibility,LinearMap.mem_ker.mp h,map_zero]
    obtain ⟨b,hb,eq⟩ := cm x y lt k gap _ f zero
    obtain ⟨w,rfl⟩ := full (x := x) (y := y) (k := k+1) b hb
    exact ⟨w,inj ((compatibility o w).trans eq)⟩

lemma odd_right {a b c : ℕ} (rank : a + b = c) (p : Odd a) (q : Even c) : Odd b := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  exact ⟨v-u-1,by omega⟩

lemma odd_rank (cm : interval_order_cohen_macaulay K o)
    {x y : L} (lt : x < y) (d : ℕ) (gap : grade ℕ x + d < grade ℕ y)
    (pairs : ∀ k : ℕ, 0 < k → k ≤ d →
      Even (Fintype.card {S : Finset L // face x y k S})) :
    Odd (Module.finrank K (LinearMap.ker (differential K o x y d))) := by
  induction d with
  | zero => rw [empty_rank]; exact odd_one
  | succ k ih =>
    have prev := ih (by omega) (fun i pos ik => pairs i pos (by omega))
    have rank := (differential K o x y (k+1)).finrank_range_add_finrank_ker
    rw [exact_at cm lt (by omega)] at rank
    have dim : Module.finrank K (Chains K x y (k+1)) =
        Fintype.card {S : Finset L // face x y (k+1) S} :=
      Module.finrank_fintype_fun_eq_card K
    rw [dim] at rank
    exact odd_right rank prev (pairs (k+1) (by omega) le_rfl)

end CmParity

theorem cm_cycle_of_even_faces {L : Type*} [Fintype L] [PartialOrder L]
    [GradeOrder ℕ L] {K : Type*} [Field K] {o : L ↪ ℕ}
    (cm : interval_order_cohen_macaulay K o) (x y : L) (lt : x < y) (d : ℕ)
    (gap : grade ℕ x + d < grade ℕ y)
    (pairs : ∀ k : ℕ, 0 < k → k ≤ d → Even (Fintype.card
      {S : Finset L // S.card = k ∧ (∀ z ∈ S, x < z ∧ z < y) ∧
        IsChain (· ≤ ·) (S : Set L)})) :
    ∃ c : Finset L → K, c ≠ 0 ∧
      (∀ S, c S ≠ 0 → S.card = d ∧ (∀ z ∈ S, x < z ∧ z < y) ∧
        IsChain (· ≤ ·) (S : Set L)) ∧
      @simplicial_boundary L _ (Classical.typeDecidableEq L)
        (LinearOrder.lift' o o.injective) K _ c = 0 := by
  have even (k : ℕ) (pos : 0 < k) (le : k ≤ d) :
      Even (Fintype.card {S : Finset L // CmParity.face x y k S}) := by
    have eq : Fintype.card {S : Finset L // CmParity.face x y k S} =
        Fintype.card {S : Finset L // S.card = k ∧ (∀ z ∈ S, x < z ∧ z < y) ∧
          IsChain (· ≤ ·) (S : Set L)} := Fintype.card_congr (Equiv.refl _)
    rw [eq]
    exact pairs k pos le
  have parity := CmParity.odd_rank cm lt d gap even
  let D := CmParity.differential K o x y d
  have ne : LinearMap.ker D ≠ ⊥ := by
    intro h
    change Odd (Module.finrank K (LinearMap.ker D)) at parity
    rw [h] at parity
    simp at parity
  obtain ⟨a,ha,nza⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨CmParity.expand a,?_,?_,?_⟩
  · exact fun e => nza (CmParity.inj (e.trans (map_zero _).symm))
  · intro S h
    by_contra bad
    exact h (CmParity.off_face a S bad)
  · change CmParity.bd K o (CmParity.expand a) = 0
    rw [← CmParity.compatibility,LinearMap.mem_ker.mp ha,map_zero]
