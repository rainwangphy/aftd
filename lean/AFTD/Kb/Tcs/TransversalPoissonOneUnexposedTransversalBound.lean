import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.TransversalDisjointPrivatePaddingDeficit
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.UniformTransversalColorSubsamplingIdentity
import AFTD.Kb.Tcs.G

/-!
# transversal_poisson_one_unexposed_transversal_bound

Topic: combinatorics   Node: b0147c2f37ed

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The sharp marked-core inequality holds whenever the pure rows have transversal number at most one, with arbitrarily many partially exposed rows.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem free_row_probability (s : ℕ) (hs : 0 < s) (G : Finset (Finset V)) (U : Finset V) (sz : U.card=s) :
    avg (1/(s:ℝ)) univ (fun T => flag (hits G T)) ≤ uniform_minimal_transversal_weight s (insert U G) := by
  classical
  let D := (univ : Finset V) \ U
  let q := 1/(s:ℝ)
  have q0 : 0≤q := by dsimp [q]; positivity
  have q1 : q≤1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  have split : D ∪ U=univ := sdiff_union_of_subset (subset_univ U)
  have dj : Disjoint D U := disjoint_sdiff_self_left
  rw [←split,factor q D U _ dj]
  refine (mono q q0 q1 D (g := TransversalLeaf.value s (insert U G) D) ?_).trans (marked_value_le s hs _ D)
  intro Q qd
  let C := TransversalLeaf.residual G D Q
  have inside (E) (e : E∈C) : E⊆U := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp e
    intro x xx; by_contra nu; exact (mem_sdiff.mp xx).2 (mem_sdiff.mpr ⟨mem_univ _,nu⟩)
  have uQ : Disjoint U Q := dj.symm.mono_right qd
  have uD : U \ D = U := sdiff_eq_self_of_disjoint dj.symm
  have eq : TransversalLeaf.residual (insert U G) D Q = insert U C := by
    simp [TransversalLeaf.residual,filter_insert,uQ,uD,C]
  rw [TransversalLeaf.value,eq,adjoin_superset s hs C U sz inside]
  refine (congr_on q U (g := fun T => flag (hits C T)) ?_).le.trans (ordinary_cover_le_weight s hs C U)
  intro T tu
  rw [(residual_hits (F := G) (Q := Q) (dj.symm.mono_left tu)).symm]

theorem mono_hit_flag (F : Finset (Finset V)) : Monotone (fun T => flag (hits F T)) := by
  intro T U h
  by_cases ht : hits F T
  · have hu : hits F U := fun E e d => ht E e (d.mono_left h)
    simp [flag,ht,hu]
  · simp [flag,ht]; split <;> norm_num
theorem broaden_marks (p q : ℝ) (p0 : 0 ≤ p) (pq : p ≤ q) (q1 : q ≤ 1)
    (F : Finset (Finset V)) (H : Finset V) :
    avg p H (fun T => flag (hits F T)) ≤ avg q univ (fun T => flag (hits F T)) := by
  have proj := projection p (univ : Finset V) H (fun T => flag (hits F T))
  rw [univ_inter] at proj
  rw [←proj]
  exact (mono p p0 (pq.trans q1) univ (fun T _ => mono_hit_flag F (inter_subset_left : T∩H⊆T))).trans
    (parameter_mono p q p0 pq q1 univ _ (mono_hit_flag F))
theorem poisson_coverage (s : ℕ) (hs : 0 < s) (F G : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈G,E.card=s)
    (cond : ∀ Q⊆D,avg (1/(s:ℝ)) univ (fun T => flag (hits (TransversalLeaf.residual G D Q) T)) ≤
      TransversalLeaf.value s F D Q) :
    (1-Real.exp (-1))^G.card ≤ poisson_leaf_core_objective s F D := by
  classical
  let p := 1-Real.exp (-(1/(s:ℝ)))
  have p0 : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have q1 : 1/(s:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  have pq : p ≤ 1/(s:ℝ) := by dsimp [p]; linarith only [Real.one_sub_le_exp_neg (1/(s:ℝ))]
  have ep : Real.exp (-(1/(s:ℝ)))^s=Real.exp (-1) := by
    rw [←Real.exp_nat_mul]; congr 1; field_simp
  have eq : ∏ E∈G,(1-(1-p)^E.card)=(1-Real.exp (-1))^G.card := by
    rw [←prod_const]; apply prod_congr rfl; intro E e; simp only [p,sub_sub_cancel,sz _ e,ep]
  have low := hits_lower (R:=G) p0 (pq.trans q1)
  rw [eq] at low
  let H := (univ : Finset V)\D
  have dec : D ∪ H=univ := union_sdiff_of_subset (subset_univ D)
  have dj : Disjoint D H := disjoint_sdiff_self_right
  rw [←dec,factor p D H _ dj] at low
  rw [poisson_all]; refine low.trans (mono p p0 (pq.trans q1) D ?_)
  intro Q qd
  let C := TransversalLeaf.residual G D Q
  calc _ = avg p H (fun T => flag (hits C T)) := by
             apply congr_on; intro T sub
             rw [residual_hits (F:=G) (Q:=Q) (dj.symm.mono_left sub)]
       _ ≤ _ := (broaden_marks p _ p0 pq q1 C H).trans (cond Q qd)
theorem pure_one (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈F,E.card=s) (ht : finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ 1) :
    (1-Real.exp (-1))^(F.card-finset_transversal_number (F.filter (fun E => Disjoint E D))) ≤ poisson_leaf_core_objective s F D := by
  classical
  let H := F.filter (fun E => Disjoint E D)
  by_cases nh : H.Nonempty
  · obtain ⟨U,u⟩ := nh
    have uf : U∈F := (mem_filter.mp u).1
    have ud : Disjoint U D := (mem_filter.mp u).2
    let G := F.erase U
    have a : insert U G=F := insert_erase uf
    have cg : G.card=F.card-1 := card_erase_of_mem uf
    have tcp : finset_transversal_number H=1 := by
      obtain ⟨T,h,t⟩ := TransversalClone.hit_card H (fun E e => card_pos.mp ((sz E (mem_filter.mp e).1).symm ▸ hs))
      have pp := card_pos.mpr ((h U u).mono inter_subset_left)
      change finset_transversal_number H ≤ 1 at ht; omega
    change _^(F.card-finset_transversal_number H) ≤ _
    rw [tcp,←cg]
    apply poisson_coverage s hs F G D (fun E e => sz E (mem_of_mem_erase e))
    intro Q qd
    have eq : TransversalLeaf.residual F D Q=insert U (TransversalLeaf.residual G D Q) := by
      conv_lhs => rw [←a]
      simp [TransversalLeaf.residual,filter_insert,ud.mono_right qd,sdiff_eq_self_of_disjoint ud]
    rw [TransversalLeaf.value,eq]
    exact free_row_probability s hs _ U (sz U uf)
  · have he := not_nonempty_iff_eq_empty.mp nh
    have tz : finset_transversal_number (∅ : Finset (Finset V))=0 := by
      have bound := TransversalPad.tau_le (F:=(∅ : Finset (Finset V))) (T:=(∅ : Finset V)) (by simp)
      simpa using bound
    change _^(F.card-finset_transversal_number H) ≤ _
    rw [he,tz,Nat.sub_zero]
    exact poisson_coverage s hs F F D sz (fun _ _ => ordinary_cover_le_weight s hs _ univ)
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_poisson_one_unexposed_transversal_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈F,E.card=s) (ht : finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ 1) :
    (1-Real.exp (-1))^(F.card-finset_transversal_number (F.filter (fun E => Disjoint E D))) ≤ poisson_leaf_core_objective s F D := by
  exact TransversalBernoulli.pure_one s hs F D sz ht
