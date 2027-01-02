import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_affine_slot_selection

Topic: combinatorics   Node: 2a6adf231f48

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cells-3959.md

For two maps from a finite set to the same nonempty m-element alphabet, suppose that every balanced rational perturbation of prescribed marginal totals within m(3E+1) is realized by slot weights at least one. For E nonnegative, one fixed affine formula realizes all such perturbations within E with weights still at least one.
-/

set_option maxHeartbeats 1100000
namespace UAffineSlots
open Finset
open scoped BigOperators
noncomputable section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]

def load (p : X → I) (w : X → ℚ) (k : I) := ∑ z, if p z = k then w z else 0

def step (f g : I → ℚ) (i j : I) :=
  (Fintype.card I : ℚ) * (f i + g j - 𝔼 k, f k)

def blend (R x a b : ℚ) := ((R+x)*a + (R-x)*b)/(2*R)

def table (R : ℚ) (A B : I → I → X → ℚ) (f g : I → ℚ) (x : X) :=
  𝔼 i, 𝔼 j, blend R (step f g i j) (A i j x) (B i j x)

lemma pos (R x a b : ℚ) (hr : 0 < R) (bound : |x| ≤ R) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ blend R x a b := by
  rw [blend,le_div_iff₀ (by positivity)]
  obtain ⟨u,v⟩ := abs_le.mp bound
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ R+x by linarith),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr v)]

lemma bump (R x a : ℚ) (hr : 0 < R) (k i : I) :
    blend R x (a + if k=i then R else 0) (a + if k=i then -R else 0) =
      a + if k=i then x else 0 := by
  unfold blend
  split_ifs <;> field_simp <;> ring

lemma eval (p : X → I) (R : ℚ) (A B : I → I → X → ℚ) (f g : I → ℚ) (k : I) :
    load p (table R A B f g) k =
      𝔼 i, 𝔼 j, blend R (step f g i j) (load p (A i j) k) (load p (B i j) k) := by
  have each (z : X) :
      (if p z = k then table R A B f g z else 0) =
        𝔼 i, 𝔼 j, blend R (step f g i j)
          (if p z=k then A i j z else 0) (if p z=k then B i j z else 0) := by
    by_cases eq : p z = k
    · simp only [table,if_pos eq]
    simp [eq,blend]
  unfold load
  simp only [each, ← expect_sum_comm,blend, ← sum_div, sum_add_distrib, ← mul_sum]

lemma point (i : I) (h : I → ℚ) :
    (𝔼 j, if i=j then (Fintype.card I:ℚ)*h j else 0) = h i := by
  rw [Fintype.expect_eq_sum_div_card,sum_ite_eq,if_pos (mem_univ _)]
  have e : (Fintype.card I : ℚ) ≠ 0 := by positivity
  field_simp

lemma row (f g : I → ℚ) (bal : (∑ i, f i) = ∑ j, g j) (k : I) :
    (𝔼 i, 𝔼 j, if k=i then step f g i j else 0) = f k := by
  have eq : (𝔼 i, f i) = 𝔼 j, g j := by
    simp only [Fintype.expect_eq_sum_div_card, bal]
  rw [expect_comm]
  have reduce (j : I) : (𝔼 i, if k=i then step f g i j else 0) =
      f k + g j - 𝔼 l, f l := point k (fun i => f i + g j - 𝔼 l, f l)
  simp only [reduce,expect_sub_distrib,expect_add_distrib,Fintype.expect_const,eq,
    add_sub_cancel_right]

lemma col (f g : I → ℚ) (k : I) :
    (𝔼 i, 𝔼 j, if k=j then step f g i j else 0) = g k := by
  have reduce (i : I) : (𝔼 j, if k=j then step f g i j else 0) =
      f i + g k - 𝔼 l, f l := point k (fun j => f i + g j - 𝔼 l, f l)
  simp only [reduce,expect_sub_distrib,expect_add_distrib,Fintype.expect_const,
    add_sub_cancel_left]

lemma bounded {E : ℚ} (f g : I → ℚ) (lf : ∀ i, |f i| ≤ E) (rg : ∀ j, |g j| ≤ E)
    (i j : I) : |step f g i j| ≤ Fintype.card I * (3*E+1) := by
  have mf : |𝔼 l, f l| ≤ E := by
    rw [abs_le]
    constructor
    · exact (Fintype.expect_const (ι:=I) (-E)).symm.le.trans
        (expect_le_expect fun k _ => (abs_le.mp (lf k)).1)
    exact (expect_le_expect (s:=univ) fun k _ => (abs_le.mp (lf k)).2).trans_eq
      (Fintype.expect_const (ι:=I) E)
  rw [step,abs_mul,abs_of_nonneg (show 0 ≤ (Fintype.card I:ℚ) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := abs_le.mp (lf i)
  have b := abs_le.mp (rg j)
  have c := abs_le.mp mf
  rw [abs_le]
  constructor <;> linarith

end
end UAffineSlots

open Finset UAffineSlots
open scoped BigOperators

theorem ulam_affine_slot_selection {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] (p q : X → I) (u v : I → ℚ) (E : ℚ) (he : 0 ≤ E)
    (wide : ∀ f g : I → ℚ, (∑ i, f i) = ∑ j, g j →
      (∀ i, |f i| ≤ Fintype.card I * (3*E+1)) → (∀ j, |g j| ≤ Fintype.card I * (3*E+1)) →
      ∃ w : X → ℚ, (∀ z, 1 ≤ w z) ∧ (∀ i, load p w i = u i + f i) ∧
        ∀ j, load q w j = v j + g j) :
    ∃ A B : I → I → X → ℚ, ∀ f g : I → ℚ, (∑ i, f i) = ∑ j, g j →
      (∀ i, |f i| ≤ E) → (∀ j, |g j| ≤ E) →
      let w := table (Fintype.card I * (3*E+1)) A B f g
      (∀ z, 1 ≤ w z) ∧ (∀ i, load p w i = u i + f i) ∧
        ∀ j, load q w j = v j + g j := by
  let R := (Fintype.card I:ℚ) * (3*E+1)
  have hr : 0 < R := by unfold R; positivity
  have ray (x : ℚ) (hx : |x| ≤ R) (i j : I) :=
    wide (fun k => if k=i then x else 0) (fun k => if k=j then x else 0) (by simp)
      (fun k => by split <;> first | exact hx | simpa using hr.le)
      (fun k => by split <;> first | exact hx | simpa using hr.le)
  choose A a l r using ray R (by rw [abs_of_pos hr])
  choose B b l' r' using ray (-R) (by rw [abs_neg,abs_of_pos hr])
  refine ⟨A,B,?_⟩
  intro f g bal lf rg
  refine ⟨?_,?_,?_⟩
  · intro z
    have h (i j : I) := pos _ _ _ _ hr (bounded f g lf rg i j) (a i j z) (b i j z)
    exact (show (1:ℚ) = 𝔼 _ : I, 𝔼 _ : I, (1:ℚ) by simp).le.trans
      (expect_le_expect fun i _ => expect_le_expect fun j _ => h i j)
  · intro i
    change load p (table R A B f g) i = _
    rw [UAffineSlots.eval]
    simp only [l,l',bump _ _ _ hr,expect_add_distrib,Fintype.expect_const,row _ _ bal]
  intro j
  change load q (table R A B f g) j = _
  rw [UAffineSlots.eval]
  simp only [r,r',bump _ _ _ hr,expect_add_distrib,Fintype.expect_const,col]
