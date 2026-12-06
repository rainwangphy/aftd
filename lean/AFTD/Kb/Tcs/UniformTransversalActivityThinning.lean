import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# uniform_transversal_activity_thinning

Topic: combinatorics   Node: e7d43254f9e0

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

After independently marking every color with probability p, the expected residual weight of all missed rows at activity u=1/d is bounded by the full minimal-transversal polynomial at activity p+(1−p)u.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def missed (F : Finset (Finset V)) (Q : Finset V) := F.filter (fun E => Disjoint E Q)
theorem self_residual (F : Finset (Finset V)) (Q : Finset V) : TransversalLeaf.residual F Q Q = missed F Q := by
  classical
  change (missed F Q).image (fun E => E \ Q) = _
  ext E
  constructor
  · intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    rwa [sdiff_eq_self_of_disjoint (mem_filter.mp hy).2]
  · intro he
    exact mem_image.mpr ⟨E,he,sdiff_eq_self_of_disjoint (mem_filter.mp he).2⟩
theorem absent_product (p u : ℝ) (K Z : Finset V) (zk : Z⊆K) :
    avg p K (fun Q => u^(Z\Q).card) = (p+(1-p)*u)^Z.card := by
  classical
  induction K using Finset.induction_on generalizing Z with
  | empty =>
    have eq := subset_empty.mp zk; subst Z; simp [avg]
  | @insert x K hx ih =>
    rw [add_bit p K x hx]
    by_cases xz : x∈Z
    · have sub : Z.erase x ⊆ K := by
        intro y hy
        exact (mem_insert.mp (zk (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      have s0 : avg p K (fun Q => u^(Z\Q).card) =
          avg p K (fun Q => u^(Z.erase x\Q).card)*u := by
        rw [←scalar]; apply congr_on; intro Q qk
        have xq : x∉Q := fun h => hx (qk h)
        have eq : Z\Q = insert x (Z.erase x\Q) := by
          ext y; by_cases h : y=x <;> simp [h,xz,xq]
        rw [eq,card_insert_of_notMem (by simp),pow_succ]
      have s1 : avg p K (fun Q => u^(Z\insert x Q).card) =
          avg p K (fun Q => u^(Z.erase x\Q).card) := by
        apply congr_on; intro Q _; congr 2; ext y; simp; tauto
      rw [s0,s1,ih _ sub,←card_erase_add_one xz,pow_succ]; ring
    · have sub : Z⊆K := by
        intro y hy; exact (mem_insert.mp (zk hy)).resolve_left (fun e => xz (e ▸ hy))
      have s1 : avg p K (fun Q => u^(Z\insert x Q).card) = avg p K (fun Q => u^(Z\Q).card) := by
        apply congr_on; intro Q _; congr 2; ext y; by_cases h : y=x <;> simp [h,xz]
      rw [s1,ih _ sub]; ring

theorem thinning (d : ℕ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) (F : Finset (Finset V)) :
    avg p univ (fun Q => uniform_minimal_transversal_weight d (missed F Q)) ≤
      ∑ Z∈minima F,(p+(1-p)*(1/(d:ℝ)))^Z.card := by
  classical
  have point (Q : Finset V) (_ : Q⊆univ) :
      uniform_minimal_transversal_weight d (missed F Q) ≤ ∑ Z∈minima F,(1/(d:ℝ))^(Z\Q).card := by
    simpa only [TransversalLeaf.value,self_residual,inter_subset_right,if_true] using
      marked_value_termwise d F Q Q Subset.rfl
  refine (mono p p0 p1 univ point).trans_eq ?_
  rw [add_sum]
  apply sum_congr rfl; intro Z _; exact absent_product p _ _ Z (subset_univ _)
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_activity_thinning {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1) (F : Finset (Finset V)) :
    avg p univ (fun Q => uniform_minimal_transversal_weight d (missed F Q)) ≤
      ∑ Z∈minima F,(p+(1-p)*(1/(d:ℝ)))^Z.card := by
  exact TransversalBernoulli.thinning d p p0 p1 F
