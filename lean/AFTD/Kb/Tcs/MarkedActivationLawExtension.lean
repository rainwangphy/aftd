import AFTD.Prelude

/-!
# marked_activation_law_extension

Topic: online_algorithms   Node: 2f9c4d86f141

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Given a background activation law matching all inclusions through order t, attach a mark of probability p while prescribing its active conditional law ν. It suffices that ν match inclusions through order t−1 and that pν be dominated by the background. The marked and unmarked masses sum to the original law.
-/

open Finset

theorem marked_activation_law_extension {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (x : V → ℝ) (p : ℝ) (hp : 0<p) (μ ν : Finset V → ℝ)
    (hν : ∀ R, 0≤ ν R) (hμ₁ : (∑ R, μ R)=1) (hν₁ : (∑ R, ν R)=1)
    (hdom : ∀ R, p*ν R≤ μ R)
    (hμ : ∀ J : Finset V, J.card≤ t →
      (∑ R ∈ univ.filter (fun R : Finset V => J⊆R), μ R)=∏ i ∈ J, x i)
    (hcond : ∀ J : Finset V, J.card<t →
      (∑ R ∈ univ.filter (fun R : Finset V => J⊆R), ν R)=∏ i ∈ J, x i) :
    let P := fun (mark : Bool) (R : Finset V) => if mark then p*ν R else μ R-p*ν R
    (∀ b R, 0≤ P b R) ∧ (∑ R, (P false R+P true R))=1 ∧
    (∑ R, P true R)=p ∧ (∀ R, P true R/p=ν R) ∧
    (∀ J : Finset V, J.card≤ t → (∑ R ∈ univ.filter (fun R : Finset V => J⊆R), (P false R+P true R))=∏ i ∈ J, x i) ∧
    (∀ J : Finset V, J.card<t → (∑ R ∈ univ.filter (fun R : Finset V => J⊆R), P true R)=p*∏ i ∈ J, x i) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro b R
    cases b
    · exact sub_nonneg.mpr (hdom R)
    · exact mul_nonneg hp.le (hν R)
  · simpa using hμ₁
  · change (∑ R,p*ν R)=p
    rw [← mul_sum, hν₁, mul_one]
  · intro R; exact mul_div_cancel_left₀ _ hp.ne'
  · intro J hj; simpa using hμ J hj
  · intro J hj
    change (∑ R ∈ univ.filter (fun R : Finset V => J⊆R),p*ν R)=_
    rw [← mul_sum,hcond J hj]
