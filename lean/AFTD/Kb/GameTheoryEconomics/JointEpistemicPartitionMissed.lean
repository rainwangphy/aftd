import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# joint_epistemic_partition_missed

Topic: fair_division   Node: 2173de17a84a

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Experiments 95824, 95828, 95829, 95837 and 95839. Strengthening the hitting argument to reverse certificates for all targets fails already with two identical observers.

For the explicit three-agent five-good valuation profile MissedPartition.v, each row is monotone and zero on the empty set. The fixed assignment MissedPartition.actual is EFX, with every observer weakly preferring her own bundle to any rival bundle after any single good is deleted. For every complete assignment σ satisfying is_reefx_allocation MissedPartition.v σ and every slot j of the particular partition MissedPartition.test, bundle_of MissedPartition.test j is not contained in bundle_of σ 0.
-/

namespace MissedPartition
open Finset
abbrev Items := Finset (Fin 5)
abbrev Alloc := Fin 5 → Fin 3
def score (i : Fin 3) (S : Items) : ℕ :=
  if i ≠ 0 ∧ 3 ∈ S then 3 else if i ≠ 0 ∧ 0 ∈ S ∧ 1 ∈ S then 2 else if 2 ∈ S then 1 else 0
noncomputable def v (i : Fin 3) (S : Items) : ℝ := score i S

lemma le {i S T} : v i S ≤ v i T ↔ score i S ≤ score i T := Nat.cast_le

lemma zero (i) : v i ∅ = 0 := by simp [v,score]

lemma mono (i) : is_monotone_valuation (v i) := by
  refine ⟨(zero i).ge,fun A B sub => le.mpr ?_⟩
  have h0 : (0 : Fin 5) ∈ A → 0 ∈ B := @sub 0
  have h1 : (1 : Fin 5) ∈ A → 1 ∈ B := @sub 1
  have h2 : (2 : Fin 5) ∈ A → 2 ∈ B := @sub 2
  have h3 : (3 : Fin 5) ∈ A → 3 ∈ B := @sub 3
  unfold score
  split_ifs <;> grind

lemma out {Y σ : Alloc} {i j : Fin 3} {g : Fin 5}
    (eq : bundle_of Y j = bundle_of σ j) (ne : i ≠ j) (hg : σ g = j) : Y g ≠ i := by
  have h : g ∈ bundle_of Y j := by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,hg⟩
  exact fun h' => ne (h'.symm.trans (mem_filter.mp h).2)

lemma safe {Y σ : Alloc} {i j : Fin 3} {x : Fin 5} {S : Items} (ne : i ≠ j)
    (ok : ∀ k : Fin 3, k ≠ j → ∀ t ∈ bundle_of σ j, v k ((bundle_of σ j).erase t) ≤ v k (bundle_of Y k))
    (hx : σ x = j) (sub : S ⊆ (bundle_of σ j).erase x) : score i S ≤ score i (bundle_of Y i) :=
  le.mp (((mono i).2 _ _ sub).trans (ok i ne x (mem_filter.mpr ⟨mem_univ _,hx⟩)))

lemma avoid {σ : Alloc} (rev : is_reefx_allocation v σ) :
    σ 0 ≠ 0 ∧ σ 1 ≠ 0 ∧ σ 3 ≠ σ 2 := by
  have d (x : Fin 5) (ne : (3 : Fin 5) ≠ x) : σ 3 ≠ σ x := by
    intro he
    obtain ⟨Y,h,ok⟩ := rev (σ 3)
    obtain ⟨i,hi,ni⟩ : ∃ i : Fin 3, i ≠ 0 ∧ i ≠ σ 3 :=
      (by decide : ∀ j : Fin 3, ∃ i : Fin 3, i ≠ 0 ∧ i ≠ j) _
    have p := safe (S:={3}) ni ok he.symm (by simp [bundle_of,ne])
    have t := out h ni (rfl : σ 3 = σ 3)
    simp [score,bundle_of,hi,t] at p
    split_ifs at p <;> omega
  have c (hc : σ 2 ≠ 0) (x : Fin 5) (ne : (2 : Fin 5) ≠ x) : σ 2 ≠ σ x := by
    intro he
    obtain ⟨Y,h,ok⟩ := rev (σ 2)
    have p := safe (S:={2}) hc.symm ok he.symm (by simp [bundle_of,ne])
    have t := out h hc.symm (rfl : σ 2 = σ 2)
    simp [score,bundle_of,t] at p
  obtain ⟨Y,h,ok⟩ := rev 0
  have notBoth (n : σ 0 = 0 ∨ σ 1 = 0) : False := by
    have p : σ 3 ≠ 0 := by
      have e := d 0 (by decide)
      have f := d 1 (by decide)
      grind
    by_cases hc : σ 2 = 0
    · obtain ⟨x,hx,ne⟩ : ∃ x : Fin 5, σ x = 0 ∧ (2 : Fin 5) ≠ x := by
        rcases n with t|t
        · exact ⟨0,t,by decide⟩
        · exact ⟨1,t,by decide⟩
      have pay (i : Fin 3) (hi : i ≠ 0) : Y 3 = i := by
        have q := safe (S:={2}) hi ok hx (by simp [bundle_of,hc,ne])
        have t := out h hi hc
        have u := n.imp (out h hi) (out h hi)
        simp [score,bundle_of,hi,t] at q
        grind
      exact (by decide : (1 : Fin 3) ≠ 2) ((pay 1 (by decide)).symm.trans (pay 2 (by decide)))
    · have all (x : Fin 5) (ne : (2 : Fin 5) ≠ x) (nx : (3 : Fin 5) ≠ x) : σ x = 0 := by
        have tri : ∀ i j k : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → i ≠ k → j ≠ k → k = 0 := by decide
        exact tri _ _ _ p hc (d 2 (by decide)) (d x nx) (c hc x ne)
      have h0 := all 0 (by decide) (by decide)
      have h1 := all 1 (by decide) (by decide)
      have h4 := all 4 (by decide) (by decide)
      have pay (i : Fin 3) (hi : i ≠ 0) : Y 3 = i := by
        have q := safe (S:={0,1}) hi ok h4 (by simp [insert_subset_iff,bundle_of,h0,h1])
        have t := out h hi h0
        simp [score,bundle_of,hi,t] at q
        grind
      exact (by decide : (1 : Fin 3) ≠ 2) ((pay 1 (by decide)).symm.trans (pay 2 (by decide)))
  exact ⟨fun h => notBoth (Or.inl h),fun h => notBoth (Or.inr h),d 2 (by decide)⟩

def test : Alloc := ![0,1,2,2,2]
def actual : Alloc := ![1,1,0,2,0]

end MissedPartition
open MissedPartition

theorem joint_epistemic_partition_missed :
    (∀ i, is_monotone_valuation (MissedPartition.v i) ∧ MissedPartition.v i ∅ = 0) ∧
    (∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of actual j,
       MissedPartition.v i ((bundle_of actual j).erase g) ≤ MissedPartition.v i (bundle_of actual i)) ∧
    ∀ σ : Alloc, is_reefx_allocation MissedPartition.v σ →
      ∀ j : Fin 3, ¬bundle_of test j ⊆ bundle_of σ 0 := by
  refine ⟨fun i => ⟨MissedPartition.mono i,MissedPartition.zero i⟩,?_,?_⟩
  · have h : ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of actual j,
        score i ((bundle_of actual j).erase g) ≤ score i (bundle_of actual i) := by decide +kernel
    exact fun i j ne g hg => MissedPartition.le.mpr (h i j ne g hg)
  intro σ rev j h
  obtain ⟨u,w,k⟩ := avoid rev
  have z (x : Fin 5) (hx : test x = j) : σ x = 0 :=
    (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))).2
  fin_cases j
  · exact u (z 0 (by decide))
  · exact w (z 1 (by decide))
  · exact k ((z 3 (by decide)).trans (z 2 (by decide)).symm)
