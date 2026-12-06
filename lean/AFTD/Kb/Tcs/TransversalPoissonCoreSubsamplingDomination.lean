import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalColorSubsamplingIdentity
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.LeafResidualIgnoreInvisible
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.Supp

/-!
# transversal_poisson_core_subsampling_domination

Topic: combinatorics   Node: d86551feb12b

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Simultaneously thin ordinary and designated colors at rate p and evaluate the reduced Poisson core at width r. Its expected value is at most the original at s when both ordinary activity and compounded mark probability decrease.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem projection (p : ℝ) (D K : Finset V) (g : Finset V → ℝ) :
    avg p D (fun Q => g (Q∩K))=avg p (D∩K) g := by
  classical
  have dec : D∩K ∪ (D\K)=D := by ext x; simp; tauto
  have dj : Disjoint (D∩K) (D\K) := disjoint_sdiff_self_right.mono_left inter_subset_right
  conv_lhs => rw [←dec,factor p _ _ _ dj]
  apply congr_on; intro Q q
  calc _ = avg p (D\K) (fun _ => g Q) := by
             apply congr_on; intro R r
             congr 1; ext x; simp only [mem_inter,mem_union]; constructor
             · rintro ⟨h|h,xk⟩; exact h; exact False.elim ((mem_sdiff.mp (r h)).2 xk)
             · intro h; exact ⟨Or.inl h,(mem_inter.mp (q h)).2⟩
       _ = _ := const .. 
theorem swap {W : Type*} [Fintype W] [DecidableEq W] (p q : ℝ) (B : Finset V) (C : Finset W)
    (g : Finset V → Finset W → ℝ) :
    avg p B (fun Q => avg q C (g Q))=avg q C (fun T => avg p B (fun Q => g Q T)) := by
  unfold avg; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring
theorem poisson_all (s : ℕ) (F : Finset (Finset V)) (D : Finset V) :
    poisson_leaf_core_objective s F D = avg (1-Real.exp (-(1/(s:ℝ)))) D (TransversalLeaf.value s F D) := by
  classical
  let p := 1-Real.exp (-(1/(s:ℝ)))
  change TransversalLeaf.marking s (D∩F.biUnion id) _ = _
  have e : TransversalLeaf.marking s (D∩F.biUnion id) (TransversalLeaf.value s F D)=avg p (D∩F.biUnion id) (TransversalLeaf.value s F D) := by
    simp [TransversalLeaf.marking,avg,p]
  rw [e,←projection p D (F.biUnion id) _]
  apply congr_on; intro Q _
  exact congrArg (uniform_minimal_transversal_weight s) (leaf_residual_ignore_invisible F D Q).symm
theorem value_monotone (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V) (hF : ∀ E∈F,E.card ≤ s) :
    Monotone (TransversalLeaf.value s F D) := by
  intro Q R qr
  apply TransversalLeaf.removed_rows s hs _ (leaf_residual_card_le s F D Q hF)
  intro E e; obtain ⟨B,b,rfl⟩ := mem_image.mp e
  exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.mono_right qr⟩)
theorem sample_conditional (r : ℕ) (F : Finset (Finset V)) (D K H : Finset V) (kd : K⊆D) (hd : Disjoint H D) :
    poisson_leaf_core_objective r (cut F (K∪H)) D =
      avg (1-Real.exp (-(1/(r:ℝ)))) K (fun Q => uniform_minimal_transversal_weight r (cut (TransversalLeaf.residual F D Q) H)) := by
  classical
  let q := 1-Real.exp (-(1/(r:ℝ)))
  have proj := projection q D K (fun Q => uniform_minimal_transversal_weight r (cut (TransversalLeaf.residual F D Q) H))
  rw [inter_eq_right.mpr kd] at proj
  rw [poisson_all,←proj]
  apply congr_on; intro Q qd
  apply congrArg (uniform_minimal_transversal_weight r)
  have test (E : Finset V) : Disjoint (E∩(K∪H)) Q ↔ Disjoint E (Q∩K) := by
    simp only [disjoint_left,mem_inter,mem_union]
    constructor
    · intro d x xe h; exact d ⟨xe,Or.inl h.2⟩ h.1
    · intro d x he xq
      rcases he.2 with xk|xh
      · exact d he.1 ⟨xq,xk⟩
      · exact disjoint_left.mp hd xh (qd xq)
  have tr (E : Finset V) : (E∩(K∪H))\D=(E\D)∩H := by
    ext x; simp only [mem_sdiff,mem_inter,mem_union]; constructor
    · rintro ⟨⟨xe,xk|xh⟩,xd⟩; exact False.elim (xd (kd xk)); exact ⟨⟨xe,xd⟩,xh⟩
    · rintro ⟨⟨xe,xd⟩,xh⟩; exact ⟨⟨xe,Or.inr xh⟩,xd⟩
  ext E; simp only [TransversalLeaf.residual,cut,mem_image,mem_filter]; constructor
  · rintro ⟨R,⟨⟨B,b,rfl⟩,dis⟩,rfl⟩
    exact ⟨B\D,⟨B,⟨b,(test B).mp dis⟩,rfl⟩,(tr B).symm⟩
  · rintro ⟨R,⟨B,⟨b,dis⟩,rfl⟩,rfl⟩
    exact ⟨B∩(K∪H),⟨⟨B,b,rfl⟩,(test B).mpr dis⟩,tr B⟩
theorem mixed_sample (r s : ℕ) (hs : 0 < s) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (activity : p*(1/(r:ℝ)) ≤ 1/s)
    (marks : p*(1-Real.exp (-(1/(r:ℝ)))) ≤ 1-Real.exp (-(1/(s:ℝ))))
    (F : Finset (Finset V)) (D : Finset V) (hF : ∀ E∈F,E.card ≤ s) :
    avg p univ (fun K => poisson_leaf_core_objective r (cut F K) D) ≤ poisson_leaf_core_objective s F D := by
  classical
  let O := (univ : Finset V)\D
  let q := 1-Real.exp (-(1/(r:ℝ)))
  let v (Q : Finset V) := TransversalLeaf.residual F D Q
  let g (Q H : Finset V) := uniform_minimal_transversal_weight r (cut (v Q) H)
  have du : D∪O=univ := by ext x; simp [O]
  have od : Disjoint O D := disjoint_sdiff_self_left
  have formula : avg p univ (fun K => poisson_leaf_core_objective r (cut F K) D)=
      avg (p*q) D (fun Q => avg p O (g Q)) := by
    conv_lhs => rw [←du,factor p _ _ _ od.symm]
    rw [←compound p q]
    apply congr_on; intro K kd
    rw [swap q p K O g]
    apply congr_on; intro H ho
    exact sample_conditional r F D K H kd (od.mono_left ho)
  rw [formula,poisson_all]
  have q0 : 0≤q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have q1 := sub_le_self (1:ℝ) (Real.exp_pos (-(1/(s:ℝ)))).le
  refine (mono _ (mul_nonneg p0 q0) (marks.trans q1) D (g:=TransversalLeaf.value s F D) ?_).trans
    (parameter_mono _ _ (mul_nonneg p0 q0) marks q1 _ _ (value_monotone s hs F D hF))
  intro Q _
  have supp : ∀ E∈v Q,E⊆O := by
    intro E e; obtain ⟨B,_,rfl⟩ := mem_image.mp e
    intro x hx; exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  dsimp only [g]
  rw [subset_sample r p _ O supp,TransversalLeaf.value,weight_eq]
  exact sum_le_sum (fun T _ => pow_le_pow_left₀ (mul_nonneg p0 (by positivity)) activity _)
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_poisson_core_subsampling_domination {V : Type*} [Fintype V] [DecidableEq V] (r s : ℕ) (hs : 0 < s) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (activity : p*(1/(r:ℝ)) ≤ 1/s)
    (marks : p*(1-Real.exp (-(1/(r:ℝ)))) ≤ 1-Real.exp (-(1/(s:ℝ))))
    (F : Finset (Finset V)) (D : Finset V) (hF : ∀ E∈F,E.card ≤ s) :
    avg p univ (fun K => poisson_leaf_core_objective r (cut F K) D) ≤ poisson_leaf_core_objective s F D := by
  exact TransversalBernoulli.mixed_sample r s hs p p0 p1 activity marks F D hF
