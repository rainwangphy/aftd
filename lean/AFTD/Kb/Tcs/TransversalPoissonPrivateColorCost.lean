import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.UniformTransversalShortRowExtensionBound
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.M

/-!
# transversal_poisson_private_color_cost

Topic: combinatorics   Node: d23b77c86c8d

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Deleting a collection X of ordinary colors from a short-row marked family can lower its Poisson objective by at most |X|/s.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem deleted_weight_cost (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card ≤ s) (X : Finset V) :
    uniform_minimal_transversal_weight s F ≤ uniform_minimal_transversal_weight s (cut F (univ\X)) + X.card/(s:ℝ) := by
  classical
  let M := minima F
  let w (T : Finset V) := (1/(s:ℝ))^T.card
  let H := univ\X
  have point (T) (ht : T∈M.filter (fun T => ¬T⊆H)) : w T ≤ ∑ x∈X,if x∈T then w T else 0 := by
    obtain ⟨x,xt,xh⟩ := Finset.not_subset.mp (mem_filter.mp ht).2
    have xx : x∈X := by simpa [H] using xh
    have one := single_le_sum (s:=X) (f:=fun x => if x∈T then w T else 0) (fun _ _ => by dsimp [w]; split <;> positivity) xx
    simpa only [if_pos xt] using one
  have per (x : V) : ∑ T∈M,(if x∈T then w T else 0) ≤ 1/(s:ℝ) := by
    have a := extension_bound s hs F hF {x}
    simpa [w,M,sum_filter] using a
  have rest : ∑ T∈M.filter (fun T => ¬T⊆H),w T ≤ X.card/(s:ℝ) := by
    calc _ ≤ ∑ T∈M.filter (fun T => ¬T⊆H),∑ x∈X,if x∈T then w T else 0 := sum_le_sum point
         _ ≤ ∑ T∈M,∑ x∈X,if x∈T then w T else 0 := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset ..); intro T _ _; exact sum_nonneg (fun _ _ => by dsimp [w]; split <;> positivity)
         _ = ∑ x∈X,∑ T∈M,if x∈T then w T else 0 := sum_comm
         _ ≤ ∑ _∈X,1/(s:ℝ) := sum_le_sum (fun x _ => per x)
         _ = _ := by simp [div_eq_mul_inv]
  have all := sum_filter_add_sum_filter_not M (fun T => T⊆H) w
  rw [weight_eq,weight_eq,cut_minima]
  change (∑ T∈M,w T) ≤ (∑ T∈M.filter (fun T => T⊆H),w T) + _
  linarith
theorem residual_cut (F : Finset (Finset V)) (D Q H : Finset V) (qh : Q⊆H) :
    TransversalLeaf.residual (cut F H) D Q = cut (TransversalLeaf.residual F D Q) H := by
  classical
  have test (E : Finset V) : Disjoint (E∩H) Q ↔ Disjoint E Q := by
    simp only [disjoint_left,mem_inter]; exact ⟨fun d x xe xq => d ⟨xe,qh xq⟩ xq,fun d x xe xq => d xe.1 xq⟩
  have tr (E : Finset V) : (E∩H)\D=(E\D)∩H := by ext; simp; tauto
  ext E; simp only [TransversalLeaf.residual,cut,mem_image,mem_filter]; constructor
  · rintro ⟨R,⟨⟨B,b,rfl⟩,dis⟩,rfl⟩; exact ⟨B\D,⟨B,⟨b,(test B).mp dis⟩,rfl⟩,(tr B).symm⟩
  · rintro ⟨R,⟨B,⟨b,dis⟩,rfl⟩,rfl⟩; exact ⟨B∩H,⟨⟨B,b,rfl⟩,(test B).mpr dis⟩,tr B⟩
theorem deleted_mixed_cost (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card ≤ s)
    (D X : Finset V) (dj : Disjoint D X) :
    poisson_leaf_core_objective s F D ≤ poisson_leaf_core_objective s (cut F (univ\X)) D + X.card/(s:ℝ) := by
  classical
  let p := 1-Real.exp (-(1/(s:ℝ)))
  have p0 : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have p1 : p ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  rw [poisson_all,poisson_all]
  let H := univ\X
  have dh : D⊆H := by intro x xd; exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dj xd⟩
  have point (Q : Finset V) (qd : Q⊆D) : TransversalLeaf.value s F D Q ≤ TransversalLeaf.value s (cut F H) D Q + (X.card/(s:ℝ)) := by
    dsimp only [TransversalLeaf.value]; rw [residual_cut F D Q H (qd.trans dh)]
    exact deleted_weight_cost s hs _ (leaf_residual_card_le s F D Q hF) X
  refine (mono p p0 p1 D point).trans_eq ?_
  unfold avg; simp_rw [mul_add]; rw [sum_add_distrib]; congr 1
  exact const p D _
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_poisson_private_color_cost {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card ≤ s)
    (D X : Finset V) (dj : Disjoint D X) :
    poisson_leaf_core_objective s F D ≤ poisson_leaf_core_objective s (cut F (univ\X)) D + X.card/(s:ℝ) := by
  exact TransversalBernoulli.deleted_mixed_cost s hs F hF D X dj
