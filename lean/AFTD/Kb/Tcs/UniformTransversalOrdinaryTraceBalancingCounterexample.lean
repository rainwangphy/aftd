import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalShortRowExtensionBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_ordinary_trace_balancing_counterexample

Topic: combinatorics   Node: 598ee2171a24

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Even when both ordinary blocks have enough capacity to separate all traces, an incidence transfer from a color shared by two short rows to an unused color in the same block can increase the conditional weight. The two weights are exactly 29/256 and 1/8.
-/

open Finset
namespace TransversalTwoBlock
open TransversalBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]
def private_minima (F : Finset (Finset V)) :=
  (univ : Finset (Finset V)).filter (fun T => (∀ E∈F,(T∩E).Nonempty) ∧ ∀ x∈T,∃ E∈F,T∩E={x})
theorem private_minima_eq (F : Finset (Finset V)) : private_minima F=minima F := by
  classical
  ext T; simp only [private_minima,minima,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hit,priv⟩
    refine ⟨fun E e => by obtain ⟨x,hx⟩ := hit E e; exact not_disjoint_iff.mpr ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩,?_⟩
    intro S st hS
    obtain ⟨x,xt,xs⟩ := exists_of_ssubset st
    obtain ⟨E,e,eq⟩ := priv x xt
    obtain ⟨y,ys,ye⟩ := not_disjoint_iff.mp (hS E e)
    have yx : y=x := mem_singleton.mp (eq ▸ mem_inter.mpr ⟨st.le ys,ye⟩)
    exact xs (yx ▸ ys)
  · intro h
    have mem : T∈minima F := mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨?_,fun x xt => private_witness mem xt⟩
    intro E e; obtain ⟨x,xt,xe⟩ := not_disjoint_iff.mp (h.1 E e); exact ⟨x,mem_inter.mpr ⟨xt,xe⟩⟩
def private_weight (s : ℕ) (F : Finset (Finset V)) : ℚ :=
  ∑ T∈private_minima F,(1/(s:ℚ))^T.card
theorem private_weight_cast (s : ℕ) (F : Finset (Finset V)) : (private_weight s F:ℝ)=uniform_minimal_transversal_weight s F := by
  rw [weight_eq,←private_minima_eq]; unfold private_weight; push_cast; rfl
def before_balance : Finset (Finset (Fin 8)) := {{0,1,2,3},{4,5,6,7},{5},{2,3,6},{1,3,7}}
def after_balance : Finset (Finset (Fin 8)) := {{0,1,2,3},{4,5,6,7},{5},{2,3,6},{0,1,7}}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem balancing_counterexample :
    uniform_minimal_transversal_weight 4 before_balance = 29/256 ∧
    uniform_minimal_transversal_weight 4 after_balance = 1/8 := by
  have a : private_weight 4 before_balance=29/256 := by decide +kernel
  have b : private_weight 4 after_balance=1/8 := by decide +kernel
  rw [←private_weight_cast,←private_weight_cast,a,b]; norm_num
end TransversalTwoBlock

open TransversalTwoBlock Finset in
open scoped Classical in
theorem uniform_transversal_ordinary_trace_balancing_counterexample :
    uniform_minimal_transversal_weight 4 before_balance = 29/256 ∧
    uniform_minimal_transversal_weight 4 after_balance = 1/8 := by
  exact TransversalTwoBlock.balancing_counterexample
