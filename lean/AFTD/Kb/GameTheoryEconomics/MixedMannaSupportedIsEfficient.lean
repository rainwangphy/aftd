import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_supported_is_efficient

Topic: fair_division   Node: 44452d1bde90

Provenance: helper lemma. OP-13, arXiv:1807.10684. Part of the weighted allocation argument for mixed_manna_price_alternative.

For three additive real rows and an arbitrary finite item set, an assignment giving every item to a maximizer of the value multiplied by a strictly positive agent weight is Pareto efficient.
-/

set_option maxHeartbeats 2400000
namespace MannaMesh
abbrev I := Fin 3
abbrev Point := I → ℝ
abbrev Alloc (m : ℕ) := Fin m → I
abbrev Table (m : ℕ) := I → Fin m → ℝ
abbrev Reln (m : ℕ) := Fin m → I → Prop
variable {m : ℕ}
def close (d : ℝ) (s t : Point) := ∀ i, |s i - t i| ≤ d
def near (F : Point → Alloc m) (d : ℝ) (s : Point) : Reln m :=
  fun x i => ∃ t, close d s t ∧ F t x = i
def best (v : Table m) (w : Point) (R : Reln m) :=
  ∀ x i, R x i → ∀ j, w j * v j x ≤ w i * v i x
def forest (R : Reln m) : Prop :=
  (∀ x y i j, R x i → R x j → R y i → R y j → i ≠ j → x = y) ∧
  (∀ x y z i j k, R x i → R x j → R y j → R y k → R z k → R z i →
    i ≠ j → j ≠ k → k ≠ i → x ≠ y → y ≠ z → z ≠ x → False)
def changes (R : Reln m) (x : Fin m) := ∃ i j, R x i ∧ R x j ∧ i ≠ j
def double (R : Reln m) := ∃ g c, g ≠ c ∧ changes R g ∧ changes R c
def fits (R : Reln m) (A : Alloc m) := ∀ x, R x (A x)
def apart (D : ℝ) (s : Point) (R : Reln m) :=
  ∀ x i j, R x i → R x j → s i ≤ s j + D
def regular (v : Table m) (D d : ℝ) (F : Point → Alloc m) : Prop :=
  1 ≤ D ∧ 0 < d ∧ d ≤ 1 ∧
  (∀ s, (∀ i, 0 ≤ s i ∧ s i ≤ 20*D) →
    forest (near F d s) ∧ apart D s (near F d s) ∧
    ∃ w : Point, (∀ i, 0 < w i) ∧ best v w (near F d s)) ∧
  ∀ s i j, MannaSplit.fails v (F s) i j → s i ≤ s j + D
end MannaMesh
namespace MannaMesh
open Finset MixedManna MannaSplit
variable {m : ℕ}

noncomputable def rescale (v : Table m) (w : Point) (e : Equiv.Perm I) : Table m :=
  fun i x => w (e i) * v (e i) x

def pull (e : Equiv.Perm I) (A : Alloc m) : Alloc m := e.symm ∘ A

theorem pull_set (e : Equiv.Perm I) (A : Alloc m) (i : I) :
    allocation_bundle (pull e A) i = allocation_bundle A (e i) := by
  ext x
  simp [pull,allocation_bundle,Equiv.symm_apply_eq]

theorem pull_value (v : Table m) (w : Point) (e : Equiv.Perm I) (A : Alloc m) (i j : I) :
    value (rescale v w e) (pull e A) i j = w (e i) * value v A (e i) (e j) := by
  simp only [value,pull_set,rescale,mul_sum]

theorem pull_bad (v : Table m) (w : Point) (e : Equiv.Perm I) (hw : ∀ i, 0 < w i)
    (A : Alloc m) (i j : I) (h : fails v A i j) :
    fails (rescale v w e) (pull e A) (e.symm i) (e.symm j) := by
  constructor
  · simpa only [pull_value,Equiv.apply_symm_apply] using
      (show value (rescale v w e) (pull e A) (e.symm i) (e.symm i) <
        value (rescale v w e) (pull e A) (e.symm i) (e.symm j) by
          simp only [pull_value,Equiv.apply_symm_apply]
          exact mul_lt_mul_of_pos_left h.1 (hw i))
  intro x hx
  simp only [pull_set,Equiv.apply_symm_apply] at hx
  simpa only [pull_set,rescale,Equiv.apply_symm_apply,mul_sum] using
    mul_lt_mul_of_pos_left (h.2 x hx) (hw i)

theorem pull_same (v : Table m) (w : Point) (e : Equiv.Perm I) (hw : ∀ i, 0 < w i)
    (hs : MannaCycle.same v) : MannaCycle.same (rescale v w e) := by
  obtain ⟨σ,h⟩ := hs
  refine ⟨σ, fun i x => ?_⟩
  have t := h (e i) x
  cases hap : σ x <;> simp only [hap,Bool.false_eq_true,↓reduceIte] at t ⊢
  · exact mul_nonpos_of_nonneg_of_nonpos (hw _).le t
  exact mul_nonneg (hw _).le t

theorem pull_elusive (v : Table m) (w : Point) (e : Equiv.Perm I) (hw : ∀ i, 0 < w i)
    (hn : ¬ ∃ A, fair v A ∧ efficient v A) :
    ¬ ∃ A, fair (rescale v w e) A ∧ efficient (rescale v w e) A := by
  rintro ⟨B,hf,hp⟩
  let A : Alloc m := e ∘ B
  have ep : pull e A = B := by ext x; simp [pull,A]
  rw [← ep] at hf hp
  apply hn
  refine ⟨A,?_,?_⟩
  · intro i j
    by_contra! bad
    have z := pull_bad v w e hw A i j bad
    rcases hf (e.symm i) (e.symm j) with h|⟨x,hx,h⟩
    · exact z.1.not_ge h
    exact (z.2 x hx).not_ge h
  rintro ⟨C,l,i,u⟩
  apply hp
  refine ⟨pull e C,fun j => ?_,e.symm i,?_⟩
  · rw [pull_value,pull_value]
    exact mul_le_mul_of_nonneg_left (l _) (hw _).le
  simp only [pull_value,Equiv.apply_symm_apply]
  exact mul_lt_mul_of_pos_left u (hw _)

theorem weightTotal (v : Table m) (w : Point) (A : Alloc m) :
    ∑ i, w i * value v A i i = ∑ x, w (A x) * v (A x) x := by
  simp only [value,allocation_bundle,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem supported (v : Table m) (w : Point) (R : Reln m) (A : Alloc m)
    (hw : ∀ i, 0 < w i) (opt : best v w R) (ha : fits R A) : efficient v A := by
  rintro ⟨B,l,i,u⟩
  have lt : ∑ j, w j * value v A j j < ∑ j, w j * value v B j j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (l j) (hw j).le)
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left u (hw i)⟩
  rw [weightTotal,weightTotal] at lt
  exact lt.not_ge (sum_le_sum fun x _ => opt x _ (ha x) (B x))

def supports (v : Table m) (A : Alloc m) : Prop :=
  ∃ w : Point, (∀ i, 0 < w i) ∧ ∀ x j, w j * v j x ≤ w (A x) * v (A x) x

def mixedSquare (v : Table m) : Prop :=
  ∃ (w : Point) (e : Equiv.Perm I) (g c : Fin m) (A : MannaWindow.Corners m),
    (∀ i, 0 < w i) ∧ MannaWindow.cell (rescale v w e) g c A ∧
    0 < rescale v w e 2 g ∧ rescale v w e 2 c < 0 ∧
    MannaWindow.pattern (rescale v w e) A

theorem hasWeights (v : Table m) (w : Point) (R : Reln m) (A : Alloc m)
    (hw : ∀ i, 0 < w i) (opt : best v w R) (ha : fits R A) : supports v A :=
  ⟨w,hw,fun x j => opt x _ (ha x) j⟩

theorem weightsEff (v : Table m) (A : Alloc m) (hs : supports v A) : efficient v A := by
  obtain ⟨w,hw,top⟩ := hs
  apply supported v w (fun x i => A x = i) A hw _ (fun _ => rfl)
  rintro x _ rfl j
  exact top x j

theorem labels (v : Table m) (hn : ¬ ∃ A, fair v A ∧ supports v A) :
    ∃ s t : Alloc m → I, ∀ A, supports v A → fails v A (s A) (t A) := by
  have pick : ∀ A, ∃ i j, supports v A → fails v A i j := by
    intro A
    by_cases hp : supports v A
    · have h : ¬ fair v A := fun hf => hn ⟨A,hf,hp⟩
      unfold fair at h
      push Not at h
      obtain ⟨i,j,w⟩ := h
      exact ⟨i,j,fun _ => w⟩
    exact ⟨0,1,fun h => (hp h).elim⟩
  choose s t h using pick
  exact ⟨s,t,h⟩
end MannaMesh

theorem mixed_manna_supported_is_efficient (m : ℕ) (v : MannaMesh.Table m) (A : MannaMesh.Alloc m)
    (hs : MannaMesh.supports v A) : MixedManna.efficient v A := by
  exact MannaMesh.weightsEff v A hs
