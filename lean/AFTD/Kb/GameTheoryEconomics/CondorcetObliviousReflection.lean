import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# condorcet_oblivious_reflection

Topic: social_choice   Node: 8da789d9f818

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let 0<A<B and 1−2sb≥0 for real A,B,s,b. If x(1−sx)>0 on [A,B] and a real function has derivative (b−x)/(x(1−sx)) at each point of this closed interval, equality of its endpoint values implies 2b≤A+B.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_reflection
    (A B b s : ℝ) (ha : 0 < A) (h : A < B) (hs : 0 ≤ 1-2*s*b)
    (hd : ∀ x ∈ Set.Icc A B, 0 < x*(1-s*x))
    (f : ℝ → ℝ)
    (df : ∀ x ∈ Set.Icc A B, HasDerivAt f ((b-x)/(x*(1-s*x))) x)
    (eq : f A = f B) : 2*b ≤ A+B := by
  by_contra! q
  let m := (A+B)/2
  have hm : m < B := by unfold m; linarith
  have ml : A ≤ m := by unfold m; linarith
  let g (x : ℝ) := f x - f (A+B-x)
  let D (x : ℝ) := x*(1-s*x)
  have dom (x) (hx : x ∈ Set.Icc m B) :
      x ∈ Set.Icc A B ∧ A+B-x ∈ Set.Icc A B :=
    ⟨⟨ml.trans hx.1,hx.2⟩,⟨by linarith [hx.2],by linarith [ml.trans hx.1]⟩⟩
  have dg (x) (hx : x ∈ Set.Icc m B) :
      HasDerivAt g ((b-x)/D x - (b-(A+B-x))/D (A+B-x)*(0-1)) x := by
    have p := (hasDerivAt_const x (A+B)).sub (hasDerivAt_id' x)
    exact (df x (dom x hx).1).sub ((df _ (dom x hx).2).comp x p)
  have strict : StrictMonoOn g (Set.Icc m B) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc m B)
    · exact fun x hx => (dg x hx).continuousAt.continuousWithinAt
    intro x hx
    have i : x ∈ Set.Icc m B := interior_subset hx
    rw [(dg x i).deriv]
    let y := A+B-x
    have xy : y ≤ x := by have hh := i.1; unfold m at hh; unfold y; linarith
    have sm : 0 ≤ 1-s*(x+y) := by
      have add : x+y = A+B := by unfold y; ring
      rw [add]
      rcases le_total s 0 with a|a
      · exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg a
          (add_nonneg ha.le (ha.trans h).le)) zero_le_one)
      · nlinarith
    have less : D y ≤ D x := by
      unfold D
      linarith only [mul_nonneg (sub_nonneg.mpr xy) sm]
    have dx : 0 < D x := hd x (dom x i).1
    have dy : 0 < D y := hd _ (dom x i).2
    have e : (b-y)/D x ≤ (b-y)/D y :=
      div_le_div_of_nonneg_left (by unfold y; have h0 := i.1; unfold m at h0; linarith) dy less
    have ee : 0 < (b-x)/D x + (b-y)/D x := by
      rw [← add_div]
      exact div_pos (by unfold y; linarith) dx
    change 0 < (b-x)/D x - (b-y)/D y*(0-1)
    linarith
  have bad := strict (Set.left_mem_Icc.mpr hm.le) (Set.right_mem_Icc.mpr hm.le) hm
  have e : A+B-m = m := by unfold m; ring
  simp [g,e,eq] at bad
