import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.G

/-!
# uniform_transversal_distinguished_row_coverage_bound

Topic: combinatorics   Node: 868f298c3ff0

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For every nonempty indexed family of m rows of size s, its minimal-transversal weight is at least (1−(1−1/s)^s)^(m−1), including repeated rows.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem empty_weight (s : ℕ) : uniform_minimal_transversal_weight s (∅ : Finset (Finset V)) = 1 := by
  classical
  have eq : minima (∅ : Finset (Finset V)) = {∅} := by
    ext T
    simp only [minima,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro ht; by_contra ne
      exact ht.2 ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,Ne.symm ne⟩) (by simp [hits])
    · rintro rfl; refine ⟨by simp [hits],fun U h => (Finset.not_ssubset_empty _ h).elim⟩
  rw [weight_eq,eq]; simp
theorem full_row_weight (s : ℕ) (hs : 0 < s) (U : Finset V) (size : U.card=s) :
    uniform_minimal_transversal_weight s {U}=1 := by
  classical
  have eq : minima {U} = U.image (fun x => ({x} : Finset V)) := by
    ext T; simp only [minima,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      obtain ⟨x,xt,xu⟩ := not_disjoint_iff.mp (h.1 U (mem_singleton_self _))
      refine ⟨x,xu,?_⟩
      by_contra ne
      apply h.2 {x} (Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr xt,ne⟩)
      simpa [hits] using xu
    · rintro ⟨x,xu,rfl⟩; refine ⟨by simpa [hits] using xu,?_⟩
      intro T t
      have e : T=∅ := (subset_singleton_iff.mp t.1).resolve_right t.ne
      simp [e,hits]
  rw [weight_eq,eq,sum_image (by intro x _ y _ h; exact singleton_injective h)]
  simp [size,(show (s:ℝ) ≠ 0 by positivity)]

theorem ordinary_cover_le_weight (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (D : Finset V) :
    avg (1/(s:ℝ)) D (fun Q => flag (hits F Q)) ≤ uniform_minimal_transversal_weight s F := by
  classical
  have q1 : 1/(s:ℝ)≤1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  refine (mono _ (by positivity) q1 D (g := TransversalLeaf.value s F D) ?_).trans (marked_value_le s hs F D)
  intro Q _
  by_cases hh : hits F Q
  · have e : F.filter (fun E => Disjoint E Q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro E h; exact hh E (mem_filter.mp h).1 (mem_filter.mp h).2.symm
    simp [flag,hh,TransversalLeaf.value,TransversalLeaf.residual,e,empty_weight]
  · rw [flag,if_neg hh,TransversalLeaf.value,weight_eq]
    exact sum_nonneg (fun _ _ => by positivity)

theorem adjoin_superset (s : ℕ) (hs : 0 < s) (C : Finset (Finset V)) (U : Finset V)
    (sz : U.card=s) (inc : ∀ R∈C,R⊆U) :
    uniform_minimal_transversal_weight s (insert U C) = uniform_minimal_transversal_weight s C := by
  classical
  by_cases ne : C.Nonempty
  · obtain ⟨R,r⟩ := ne
    have eq (T : Finset V) : hits (insert U C) T ↔ hits C T := by
      refine ⟨fun h E he => h E (mem_insert_of_mem he),?_⟩
      intro h E he
      rcases mem_insert.mp he with hE|hE
      · subst E; exact fun d => h R r (d.mono_right (inc R r))
      · exact h _ hE
    simp [weight_eq,minima,eq]
  · rw [not_nonempty_iff_eq_empty.mp ne,insert_empty_eq,full_row_weight s hs U sz,empty_weight]

theorem free_row (s : ℕ) (hs : 0 < s) (G : Finset (Finset V)) (U : Finset V) (sz : U.card=s) :
    (∏ E∈G, (1-(1-1/(s:ℝ))^E.card)) ≤ uniform_minimal_transversal_weight s (insert U G) := by
  classical
  let D := (univ : Finset V) \ U
  let q := 1/(s:ℝ)
  have q0 : 0≤q := by dsimp [q]; positivity
  have q1 : q≤1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  have split : D ∪ U=univ := sdiff_union_of_subset (subset_univ U)
  have dj : Disjoint D U := disjoint_sdiff_self_left
  refine (hits_lower q0 q1 G).trans ?_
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

theorem finite_indexed (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s) :
    (1-(1-1/(s:ℝ))^s)^(m-1) ≤ uniform_minimal_transversal_weight s (univ.image A) := by
  classical
  let i : Fin m := ⟨0,hm⟩
  let J := (univ : Finset (Fin m)).erase i
  let G := J.image A
  have family : insert (A i) G = univ.image A := by rw [←image_insert]; simp [J]
  have n : G.card ≤ m-1 := by
    have h := card_image_le (s := J) (f := A)
    simpa [J,card_erase_of_mem (mem_univ i)] using h
  have e : (∏ E∈G, (1-(1-1/(s:ℝ))^E.card)) = (1-(1-1/(s:ℝ))^s)^G.card := by
    rw [←prod_const]; apply prod_congr rfl; intro E h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; rw [hu j]
  have hq : 0≤1-1/(s:ℝ) := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs))
  have lo : 0≤1-(1-1/(s:ℝ))^s := sub_nonneg.mpr (pow_le_one₀ hq (sub_le_self _ (by positivity)))
  have hi : 1-(1-1/(s:ℝ))^s≤1 := sub_le_self _ (pow_nonneg hq _)
  have h := free_row s hs G (A i) (hu i)
  rw [e,family] at h
  exact (pow_le_pow_of_le_one lo hi n).trans h
theorem tau_one (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s)
    (ht : finset_transversal_number (univ.image A)=1) :
    (1-Real.exp (-1))^(m-finset_transversal_number (univ.image A)) ≤ uniform_minimal_transversal_weight s (univ.image A) := by
  rw [ht]
  have a := Real.one_sub_div_pow_le_exp_neg (n:=s) (t:=1) (by exact_mod_cast hs : (1 : ℝ) ≤ s)
  have ep := Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)
  exact (pow_le_pow_left₀ (sub_nonneg.mpr ep) (by linarith : 1-Real.exp (-1) ≤ 1-(1-1/(s:ℝ))^s) _).trans (finite_indexed m s hm hs A hu)
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_distinguished_row_coverage_bound {V : Type*} [Fintype V] [DecidableEq V] (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V) (hu : ∀ i,(A i).card=s) :
    (1-(1-1/(s:ℝ))^s)^(m-1) ≤ uniform_minimal_transversal_weight s (univ.image A) := by
  exact TransversalBernoulli.finite_indexed m s hm hs A hu
