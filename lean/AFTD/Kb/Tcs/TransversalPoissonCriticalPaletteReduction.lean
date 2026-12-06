import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.LeafSequentialCoreMarking
import AFTD.Kb.Tcs.LeafMarkingMono
import AFTD.Kb.Tcs.FinsetTransversalNumberMono
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.LeafResidualCardLe
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.UniformTransversalColorSubsamplingIdentity
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound

/-!
# transversal_poisson_critical_palette_reduction

Topic: combinatorics   Node: 7c6f2f9d0408

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For any marked profile one may mark every color outside an inclusion-minimal transversal-critical subfamily of its unexposed rows. This can only lower the objective and leaves the predicted deficit unchanged.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem poisson_le_weight (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V) (sz : ∀ E∈F,E.card ≤ s) :
    poisson_leaf_core_objective s F D ≤ uniform_minimal_transversal_weight s F := by
  let p := 1-Real.exp (-(1/(s:ℝ)))
  have p0 : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have pq : p ≤ 1/(s:ℝ) := by dsimp [p]; linarith only [Real.one_sub_le_exp_neg (1/(s:ℝ))]
  have q1 : 1/(s:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  rw [poisson_all]
  exact (parameter_mono p _ p0 pq q1 D _ (value_monotone s hs F D sz)).trans (marked_value_le s hs F D)
theorem marking_antitone (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B D : Finset V)
    (sz : ∀ E∈F,E.card ≤ s) (bd : B⊆D) :
    poisson_leaf_core_objective s F D ≤ poisson_leaf_core_objective s F B := by
  classical
  let C := D\B
  have eq : B ∪ C=D := union_sdiff_of_subset bd
  unfold poisson_leaf_core_objective
  rw [←eq,leaf_sequential_core_marking s F B C disjoint_sdiff_self_right]
  apply leaf_marking_mono
  intro Q _
  exact poisson_le_weight s hs _ C (leaf_residual_card_le s F B Q sz)
theorem critical_palette (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈F,E.card=s) :
    let H := F.filter (fun E => Disjoint E D)
    ∃ B⊆H,(∀ C ⊂ B,finset_transversal_number C < finset_transversal_number H) ∧
      finset_transversal_number B=finset_transversal_number H ∧
      finset_transversal_number (F.filter (fun E => Disjoint E (univ\B.biUnion id)))=finset_transversal_number H ∧
      poisson_leaf_core_objective s F (univ\B.biUnion id) ≤ poisson_leaf_core_objective s F D := by
  classical
  let H := F.filter (fun E => Disjoint E D)
  let candidates := H.powerset.filter (fun B => finset_transversal_number B=finset_transversal_number H)
  have hi : H∈candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,rfl⟩
  obtain ⟨B,hb,opt⟩ := candidates.exists_min_image card ⟨_,hi⟩
  have bh := mem_powerset.mp (mem_filter.mp hb).1
  have eq := (mem_filter.mp hb).2
  let U := B.biUnion id
  let P := (univ : Finset V)\U
  let H' := F.filter (fun E => Disjoint E P)
  have nz (E) (e : E∈F) := card_pos.mp ((sz E e).symm ▸ hs)
  have Dsub : D⊆P := by
    intro x xd; apply mem_sdiff.mpr; refine ⟨mem_univ _,?_⟩
    intro hx; obtain ⟨R,rr,xr⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (mem_filter.mp (bh rr)).2 xr xd
  have bH' : B⊆H' := by
    intro E e; refine mem_filter.mpr ⟨(mem_filter.mp (bh e)).1,?_⟩
    apply disjoint_left.mpr; intro x xe xp
    exact (mem_sdiff.mp xp).2 (mem_biUnion.mpr ⟨E,e,xe⟩)
  have hh : H'⊆H := by intro E e; exact mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.mono_right Dsub⟩
  have mono {K L : Finset (Finset V)} (kl : K⊆L) (lf : L⊆F) : finset_transversal_number K ≤ finset_transversal_number L :=
    finset_transversal_number_mono kl (fun E e => nz E (lf e))
  have critical (C) (cb : C⊂B) : finset_transversal_number C < finset_transversal_number H := by
    have le_ := (mono cb.le (bh.trans (filter_subset ..))).trans_eq eq
    apply lt_of_le_of_ne le_; intro same
    have too := opt C (mem_filter.mpr ⟨mem_powerset.mpr (cb.le.trans bh),same⟩)
    exact (not_lt_of_ge too) (card_lt_card cb)
  refine ⟨B,bh,critical,eq,?_,marking_antitone s hs F D P (fun E e => (sz E e).le) Dsub⟩
  exact le_antisymm (mono hh (filter_subset ..)) (eq.symm.trans_le (mono bH' (filter_subset ..)))
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_poisson_critical_palette_reduction {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈F,E.card=s) :
    let H := F.filter (fun E => Disjoint E D)
    ∃ B⊆H,(∀ C ⊂ B,finset_transversal_number C < finset_transversal_number H) ∧
      finset_transversal_number B=finset_transversal_number H ∧
      finset_transversal_number (F.filter (fun E => Disjoint E (univ\B.biUnion id)))=finset_transversal_number H ∧
      poisson_leaf_core_objective s F (univ\B.biUnion id) ≤ poisson_leaf_core_objective s F D := by
  exact TransversalBernoulli.critical_palette s hs F D sz
