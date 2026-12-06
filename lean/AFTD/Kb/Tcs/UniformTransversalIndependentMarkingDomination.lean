import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.M

/-!
# uniform_transversal_independent_marking_domination

Topic: combinatorics   Node: 22fe280ab193

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For any finite row family and any designated set of colors, independently mark designated colors with probability 1/s. The expected minimal-transversal weight of the missed rows after all designated colors are deleted is at most the original weight. No row-size or disjointness hypothesis is needed.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def minima (F : Finset (Finset V)) :=
  univ.filter (fun T : Finset V => hits F T ∧ ∀ P ⊂ T, ¬ hits F P)
theorem weight_eq (s : ℕ) (F : Finset (Finset V)) : uniform_minimal_transversal_weight s F =
    ∑ T∈minima F,(1/(s:ℝ))^T.card := by
  classical
  simp only [uniform_minimal_transversal_weight,minima,hits,not_disjoint_iff_nonempty_inter]
theorem min_of_hits {F : Finset (Finset V)} {T : Finset V} (hh : hits F T) :
    ∃ P ∈ minima F, P ⊆ T := by
  classical
  let Z := T.powerset.filter (hits F)
  obtain ⟨P,hP,opt⟩ := Z.exists_min_image card ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hh⟩⟩
  obtain ⟨pt,ph⟩ := mem_filter.mp hP
  refine ⟨P,mem_filter.mpr ⟨mem_univ _,ph,?_⟩,mem_powerset.mp pt⟩
  intro R rp hh
  have h := opt R (mem_filter.mpr ⟨mem_powerset.mpr (rp.1.trans (mem_powerset.mp pt)),hh⟩)
  exact (not_lt_of_ge h) (card_lt_card rp)

theorem residual_hits {F : Finset (Finset V)} {D Q T : Finset V} (td : Disjoint T D) :
    hits (TransversalLeaf.residual F D Q) T ↔ hits F (Q ∪ T) := by
  classical
  constructor
  · intro ht E he d
    have eq := (d.mono_left (subset_union_left : Q ⊆ Q ∪ T)).symm
    have er : E \ D ∈ TransversalLeaf.residual F D Q :=
      mem_image_of_mem _ (mem_filter.mpr ⟨he,eq⟩)
    exact ht _ er (d.mono subset_union_right sdiff_subset)
  · intro h P hp d
    obtain ⟨E,he,rfl⟩ := mem_image.mp hp
    obtain ⟨he,eQ⟩ := mem_filter.mp he
    obtain ⟨x,xQT,xE⟩ := not_disjoint_iff.mp (h E he)
    rcases mem_union.mp xQT with xQ|xT
    · exact disjoint_left.mp eQ xE xQ
    · exact disjoint_left.mp d xT (mem_sdiff.mpr ⟨xE,fun xD => disjoint_left.mp td xT xD⟩)

theorem residual_lift (F : Finset (Finset V)) (D Q : Finset V) (qd : Q ⊆ D)
    (T : Finset V) (t : T ∈ minima (TransversalLeaf.residual F D Q)) :
    ∃ Z ∈ minima F, Z ∩ D ⊆ Q ∧ Z \ D = T := by
  classical
  obtain ⟨_,hh,small⟩ := mem_filter.mp t
  have eqmin (R) (rt : R⊆T) (h : hits (TransversalLeaf.residual F D Q) R) : R=T := by
    by_contra ne; exact small R (Finset.ssubset_iff_subset_ne.mpr ⟨rt,ne⟩) h
  have tclean : T \ D = T := by
    apply eqmin _ sdiff_subset
    intro P hp dis
    obtain ⟨E,he,rfl⟩ := mem_image.mp hp
    have er : E \ D ∈ TransversalLeaf.residual F D Q := mem_image_of_mem _ he
    obtain ⟨x,xt,xp⟩ := not_disjoint_iff.mp (hh _ er)
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨xt,(mem_sdiff.mp xp).2⟩) xp
  have td : Disjoint T D := by rw [←tclean]; exact disjoint_sdiff_self_left
  obtain ⟨Z,z,inc⟩ := min_of_hits ((residual_hits td).mp hh)
  have zin : Z ∩ D ⊆ Q := by
    intro x hx
    obtain ⟨xz,xd⟩ := mem_inter.mp hx
    exact (mem_union.mp (inc xz)).resolve_right (fun xt => disjoint_left.mp td xt xd)
  refine ⟨Z,z,zin,eqmin _ ?_ ?_⟩
  · intro x hx
    obtain ⟨xz,nd⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (inc xz)).resolve_left (fun xq => nd (qd xq))
  · apply (residual_hits disjoint_sdiff_self_left).mpr
    intro E he d
    obtain ⟨x,xz,xe⟩ := not_disjoint_iff.mp ((mem_filter.mp z).2.1 E he)
    by_cases xd : x∈D
    · exact disjoint_left.mp d (mem_union_left _ (zin (mem_inter.mpr ⟨xz,xd⟩))) xe
    · exact disjoint_left.mp d (mem_union_right _ (mem_sdiff.mpr ⟨xz,xd⟩)) xe

theorem marked_value_termwise (s : ℕ) (F : Finset (Finset V)) (D Q : Finset V) (qd : Q⊆D) :
    TransversalLeaf.value s F D Q ≤
      ∑ Z∈minima F, if Z ∩ D ⊆ Q then (1/(s:ℝ))^(Z \ D).card else 0 := by
  classical
  let M := minima (TransversalLeaf.residual F D Q)
  let f (T : Finset V) := if ht : T∈M then (residual_lift F D Q qd T ht).choose else ∅
  have spec (T) (ht : T∈M) : f T∈minima F ∧ f T ∩ D ⊆ Q ∧ f T \ D=T := by
    simpa [f,ht] using (residual_lift F D Q qd T ht).choose_spec
  have inj : Set.InjOn f (↑M) := by
    intro X x Y y e
    rw [←(spec X x).2.2,←(spec Y y).2.2,e]
  have inc : M.image f ⊆ minima F := by
    rintro Z hz; obtain ⟨T,h,rfl⟩ := mem_image.mp hz; exact (spec T h).1
  rw [TransversalLeaf.value,weight_eq]
  calc _ = ∑ Z∈M.image f, if Z ∩ D ⊆ Q then (1/(s:ℝ))^(Z \ D).card else 0 := by
            rw [sum_image inj]
            apply sum_congr rfl; intro T h; rw [if_pos (spec T h).2.1,(spec T h).2.2]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by split <;> positivity)
theorem marked_value_le (s : ℕ) (hs : 0<s) (F : Finset (Finset V)) (D : Finset V) :
    avg (1/(s:ℝ)) D (TransversalLeaf.value s F D) ≤ uniform_minimal_transversal_weight s F := by
  classical
  let q := 1/(s:ℝ)
  have q0 : 0≤q := by dsimp [q]; positivity
  have q1 : q≤1 := by dsimp [q]; apply (div_le_one (by exact_mod_cast hs)).mpr; exact_mod_cast hs
  let f (Z Q : Finset V) := (if Z ∩ D ⊆ Q then (1:ℝ) else 0)*q^(Z \ D).card
  have term (Q) (h : Q⊆D) : TransversalLeaf.value s F D Q ≤ ∑ Z∈minima F, f Z Q := by
    simpa [f,q,ite_mul] using marked_value_termwise s F D Q h
  refine (mono q q0 q1 D term).trans_eq ?_
  rw [add_sum,weight_eq]
  apply sum_congr rfl; intro Z _
  rw [show avg q D (f Z) = avg q D (fun Q => if Z∩D ⊆ Q then 1 else 0)*q^(Z\D).card from scalar ..,
      containment q D _ inter_subset_right,←pow_add]
  have e := card_sdiff_add_card_inter Z D
  rw [Nat.add_comm,e]
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_independent_marking_domination {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0<s) (F : Finset (Finset V)) (D : Finset V) :
    avg (1/(s:ℝ)) D (TransversalLeaf.value s F D) ≤ uniform_minimal_transversal_weight s F := by
  exact TransversalBernoulli.marked_value_le s hs F D
