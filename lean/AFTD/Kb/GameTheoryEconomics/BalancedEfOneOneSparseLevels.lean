import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedCutPacking
import AFTD.Kb.GameTheoryEconomics.BalancedCutReserve
import AFTD.Kb.GameTheoryEconomics.BalancedGroupBinaryReserve
import AFTD.Kb.GameTheoryEconomics.BalancedSignalAvoidance

/-!
# balanced_ef_one_one_sparse_levels

Topic: fair_division   Node: 4e079cd94dfa

Provenance: original. Related work: OP-3985, arXiv:2612.29275 (Balanced Fair Division), Theorems 2-3, Section 7 and Appendix B. IN-3145, continuing the restriction to transversals of item groups as a way to omit some value levels. See experiment 86917. The paper gives heterogeneous existence for prime-power populations and identical existence for arbitrary populations.

Let m=(k+1)n and let s be an agent. For a common exceptional family E of sets of items with (k+1) times n to the k times the size of E strictly smaller than m choose k, suppose that on all k-subsets outside E each agent except s uses at most two real values. Then all items can be allocated in bundles of size k+1 with two fixed single-item deletions per bundle, one for the owner and one for all rivals, so each agent weakly prefers its own remainder to every rival remainder.
-/

set_option maxHeartbeats 1600000
open Finset GroupSlots
open BDel (near)
namespace GroupSlots
variable {n m k : ℕ}
def partialCell (e : Grid n m k) (z : Fin (k+1) × (Fin k → Fin n)) : Finset (Fin m) :=
  univ.image fun i => e (z.1.succAbove i,z.2 i)
lemma size_partial (e : Grid n m k) (z : Fin (k+1) × (Fin k → Fin n)) :
    (partialCell e z).card = k := by
  have inj : Function.Injective (fun i => e (z.1.succAbove i,z.2 i)) :=
    fun _ _ h => Fin.succAbove_right_injective (congrArg Prod.fst (e.injective h))
  simp [partialCell,card_image_of_injective _ inj]

lemma every_partial {e : Grid n m k} {X} (ok : allowed e X) :
    ∃ z, X = partialCell e z := by
  obtain ⟨u,sub,sz⟩ := ok
  obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < (part e u).card by rw [part_card,sz]; omega)
  obtain ⟨c,_,rfl⟩ := mem_image.mp ha
  refine ⟨(c,fun i => u (c.succAbove i)),?_⟩
  apply eq_of_subset_of_card_le _ (by rw [size_partial,sz])
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
  have ne : i ≠ c := by rintro rfl; exact out hx
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma choose_grid (n : ℕ) (size : m = (k+1)*n) (E : Finset (Finset (Fin m)))
    (bound : ((k+1)*n^k) * E.card < m.choose k) :
    ∃ e : Grid n m k, ∀ X, allowed e X → X ∉ E := by
  classical
  let b : Grid n m k := Fintype.equivOfCardEq (by simp [size])
  let W := univ.image (partialCell b)
  have small : W.card ≤ (k+1)*n^k := card_image_le.trans (by simp)
  have sz (X) (hx : X ∈ W) : X.card = k := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact size_partial b z
  obtain ⟨π,hπ⟩ := balanced_signal_avoidance W E sz
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ small) bound)
  refine ⟨b.trans π,fun X ok => ?_⟩
  obtain ⟨z,rfl⟩ := every_partial ok
  have eq : partialCell (b.trans π) z = (partialCell b z).image π := by
    unfold partialCell
    rw [image_image]
    rfl
  rw [eq]
  exact hπ _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩)
end GroupSlots

theorem balanced_ef_one_one_sparse_levels {n m k : ℕ} (size : m = (k+1)*n)
    (s : Fin n) (v : Fin n → Finset (Fin m) → ℝ)
    (E : Finset (Finset (Fin m))) (small : ((k+1)*n^k) * E.card < m.choose k)
    (two : ∀ i, i ≠ s → ∃ l u : ℝ, l ≤ u ∧
      ∀ X : Finset (Fin m), X.card = k → X ∉ E → v i X = l ∨ v i X = u) :
    ∃ (σ : Fin m → Fin n) (X Y : Fin n → Finset (Fin m)),
      (∀ i, (bundle_of σ i).card = k+1) ∧
      (∀ i, X i ⊆ bundle_of σ i ∧ Y i ⊆ bundle_of σ i ∧ (X i).card = 1 ∧ (Y i).card = 1) ∧
      ∀ i j, v i (bundle_of σ j \ Y j) ≤ v i (bundle_of σ i \ X i) := by
  classical
  obtain ⟨e,clean⟩ := choose_grid n size E small
  have use (i) (ne : i ≠ s) : ∃ l u : ℝ, l ≤ u ∧
      ∀ X, allowed e X → v i X = l ∨ v i X = u := by
    obtain ⟨l,u,le,good⟩ := two i ne
    refine ⟨l,u,le,fun X hX => good X ?_ (clean X hX)⟩
    obtain ⟨_,_,sz⟩ := hX
    exact sz
  obtain ⟨ρ,B,ok,hB,res⟩ := balanced_group_binary_reserve e s v use
  obtain ⟨a,_,mx⟩ := exists_max_image univ (fun i => v s (B i)) ⟨s,mem_univ _⟩
  obtain ⟨π,eq,rest⟩ := res a
  let σ (x : Fin m) := π.symm (ρ x)
  have cell (i) : bundle_of σ i = bundle_of ρ (π i) := bundle_of_permute_agents ρ π i
  have pick (i) : ∃ X, near (bundle_of σ i) X ∧ X.card = k ∧ ∀ j, v i (B (π j)) ≤ v i X := by
    rw [cell]
    by_cases h : i = s
    · subst i
      rw [eq]
      exact ⟨B a,(hB a).1,(hB a).2,fun j => mx _ (mem_univ _)⟩
    obtain ⟨X,hx,sz,w⟩ := rest i h
    exact ⟨X,hx,sz,fun j => w _⟩
  choose A sub sz enough using pick
  have rsub (i) : B (π i) ⊆ bundle_of σ i := by rw [cell]; exact (hB _).1.1
  have cnt (i) : (bundle_of σ i).card = k+1 := by rw [cell]; exact fixed e ok _
  refine ⟨σ,fun i => bundle_of σ i \ A i,fun i => bundle_of σ i \ B (π i),cnt,?_,?_⟩
  · intro i
    have h := card_sdiff_add_card_eq_card (sub i).1
    have g := card_sdiff_add_card_eq_card (rsub i)
    rw [cnt i,sz i] at h
    rw [cnt i,(hB (π i)).2] at g
    exact ⟨sdiff_subset,sdiff_subset,Nat.add_right_cancel (h.trans (Nat.add_comm k 1)),Nat.add_right_cancel (g.trans (Nat.add_comm k 1))⟩
  intro i j
  rw [Finset.sdiff_sdiff_eq_self (rsub j),Finset.sdiff_sdiff_eq_self (sub i).1]
  exact enough i j
