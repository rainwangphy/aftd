import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicPriorityPreservesForward
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# epistemic_priority_efx_failure

Topic: fair_division   Node: edeecef28299

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Experiments 97481, 97483, 97487 and 97490. A transformation based on the forward feasible sets can hide a reverse obstruction despite preserving forward eligibility. This says nothing against existence of a different allocation.

There exist a profile u of three real valuations on seven goods and an allocation of all seven goods to the three agents with the following five properties. First, each u i is nonnegative and monotone. Define each modified valuation by ForwardRank.lift 3 (u i), which on a bundle S equals u i S plus the value u i gives all seven goods plus one if S is an EEFX bundle for u i at factor one with three agents, and equals u i S otherwise. Second, each of these modified valuations is nonnegative and monotone. Third, the allocation is EEFX at factor one for u. Fourth, for all agents i and j including equal indices and each good in j's bundle, the modified valuation of i gives i's own bundle at least the value of j's bundle with that good erased. Fifth, this same allocation is not REEFX for u.
-/

namespace PriorityFailure
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Finset
abbrev Bag := Finset (Fin 7)
def offers : Fin 3 → Finset (Bag × ℕ) :=
  ![{({2,3},1),({1,4},2),({1,5},2),({4,5},2),({0,6},2)},
    {({2,3},1),({5,6},1)},∅]
def z (i : Fin 3) (S : Bag) : ℕ :=
  (offers i).sup fun p => if p.1 ⊆ S then p.2 else 0
noncomputable def v (i : Fin 3) (S : Bag) : ℝ := z i S
def X : Fin 7 → Fin 3 := ![0,0,2,2,2,1,1]
def witness : Fin 3 → Fin (3-1) → Bag :=
  ![![{2,4,6},{3,5}],![{0,1},{2,3,4}],![{0,1},{5,6}]]

lemma mono (i : Fin 3) : is_monotone_valuation (v i) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T h
  apply Nat.cast_le.mpr
  unfold z
  apply Finset.sup_le
  intro p hp
  by_cases w : p.1 ⊆ S
  · apply le_trans _ (Finset.le_sup (f := fun p : Bag × ℕ => if p.1 ⊆ T then p.2 else 0) hp)
    simp [w,w.trans h]
  · simp [w]
lemma front : is_alpha_eefx_allocation v 1 X := by
  have w : ∀ i, (∀ p q, p ≠ q → Disjoint (witness i p) (witness i q)) ∧
      univ.biUnion (witness i) = univ \ bundle_of X i ∧
      ∀ p, ∀ g ∈ witness i p, z i ((witness i p).erase g) ≤ z i (bundle_of X i) := by decide +kernel
  intro i
  refine ⟨witness i,(w i).1,(w i).2.1,?_⟩
  intro p g h
  rw [one_mul]
  exact Nat.cast_le.mpr ((w i).2.2 _ _ h)

lemma no_pair : ¬ is_alpha_eefx_bundle (v 0) 3 1 {2,3} := by
  rintro ⟨Y,_,cov,ok⟩
  have pick (g : Fin 7) (w : g ∉ ({2,3} : Bag)) : ∃ k, g ∈ Y k := by
    have f : g ∈ univ.biUnion Y := by rw [cov]; simp [w]
    obtain ⟨k,_,h⟩ := mem_biUnion.mp f
    exact ⟨k,h⟩
  obtain ⟨a,ha⟩ := pick 0 (by decide)
  obtain ⟨b,hb⟩ := pick 1 (by decide)
  obtain ⟨c,hc⟩ := pick 4 (by decide)
  obtain ⟨d,hd⟩ := pick 5 (by decide)
  obtain ⟨e,he⟩ := pick 6 (by decide)
  let t : Fin 7 → Fin (3-1) := ![a,b,0,0,c,d,e]
  have mem (x) (nx : x ∉ ({2,3} : Bag)) : x ∈ Y (t x) := by
    fin_cases x <;> simp [t] at nx ⊢ <;> assumption
  have unavoidable : ∀ a b c d e : Fin (3-1),
      let s : Fin 7 → Fin (3-1) := ![a,b,0,0,c,d,e]
      ∃ i j k, i ∉ ({2,3} : Bag) ∧ j ∉ ({2,3} : Bag) ∧ k ∉ ({2,3} : Bag) ∧
        k ≠ i ∧ k ≠ j ∧ s i = s k ∧ s j = s k ∧ z 0 {2,3} < z 0 {i,j} := by decide +kernel
  obtain ⟨i,j,k,ni,nj,nk,u,w,l,r,big⟩ := unavoidable a b c d e
  have hi := mem i ni
  have hj := mem j nj
  rw [show t i = t k from l] at hi
  rw [show t j = t k from r] at hj
  have sub : ({i,j} : Bag) ⊆ (Y (t k)).erase k :=
    insert_subset (mem_erase.mpr ⟨u.symm,hi⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨w.symm,hj⟩))
  have pay := ok _ _ (mem k nk)
  rw [one_mul] at pay
  exact big.not_ge (Nat.cast_le (α := ℝ) |>.mp (((mono 0).2 _ _ sub).trans pay))

lemma after : ∀ i j : Fin 3, ∀ g ∈ bundle_of X j,
    ForwardRank.lift 3 (v i) ((bundle_of X j).erase g) ≤
      ForwardRank.lift 3 (v i) (bundle_of X i) := by
  have small : ∀ i j : Fin 3, ∀ g ∈ bundle_of X j,
      z i ((bundle_of X j).erase g) ≤ z i (bundle_of X i) ∨
        i = 0 ∧ (bundle_of X j).erase g = {2,3} := by decide +kernel
  intro i j g hg
  apply ForwardRank.compare (mono _) (front i)
  intro f
  rcases small i j g hg with w|⟨rfl,e⟩
  · exact Nat.cast_le.mpr w
  · rw [e] at f
    exact (no_pair f).elim

lemma unpaid : ¬ is_reefx_allocation v X := by
  intro r
  obtain ⟨Y,y,pay⟩ := r 2
  have h (i : Fin 3) (n : i ≠ 2) : z i {2,3} ≤ z i (bundle_of Y i) := by
    have w := pay i n 4 (by decide)
    rw [show (bundle_of X 2).erase 4 = {2,3} by decide] at w
    exact (Nat.cast_le (α := ℝ)).mp w
  have dj (i : Fin 3) (ni : i ≠ 2) : Disjoint (bundle_of Y i) (bundle_of X 2) := by
    rw [← y]
    exact disjoint_left.mpr fun _ a b => ni ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have needed : ∀ g : Fin 7, g = 5 ∨ g = 6 → Y g = 1 := by
    intro g hg
    by_contra ne
    have bound : bundle_of Y 1 ⊆ ({0,1,5,6} : Bag).erase g := by
      intro t ht
      have nt := disjoint_left.mp (dj _ (by decide : (1 : Fin 3) ≠ 2)) ht
      apply mem_erase.mpr
      refine ⟨fun e => ne (by rw [← e]; exact (mem_filter.mp ht).2),?_⟩
      fin_cases t <;> first | decide | exact (nt (by decide)).elim
    have w := (h 1 (by decide)).trans ((Nat.cast_le (α := ℝ)).mp ((mono 1).2 _ _ bound))
    rcases hg with rfl|rfl
    · exact (by decide +kernel : ¬ z 1 {2,3} ≤ z 1 (({0,1,5,6} : Bag).erase 5)) w
    · exact (by decide +kernel : ¬ z 1 {2,3} ≤ z 1 (({0,1,5,6} : Bag).erase 6)) w
  have bound : bundle_of Y 0 ⊆ ({0,1} : Bag) := by
    intro t ht
    have nt := disjoint_left.mp (dj _ (by decide : (0 : Fin 3) ≠ 2)) ht
    have zero : Y t = 0 := (mem_filter.mp ht).2
    have small : ¬(t = 5 ∨ t = 6) := fun a => (by decide : (0 : Fin 3) ≠ 1) (zero.symm.trans (needed t a))
    fin_cases t <;> first | decide | exact (nt (by decide)).elim | exact (small (by decide)).elim
  have w := (h 0 (by decide)).trans ((Nat.cast_le (α := ℝ)).mp ((mono 0).2 _ _ bound))
  exact (by decide +kernel : ¬ z 0 {2,3} ≤ z 0 {0,1}) w

end PriorityFailure
open PriorityFailure

theorem epistemic_priority_efx_failure :
    ∃ (u : Fin 3 → Finset (Fin 7) → ℝ) (σ : Fin 7 → Fin 3),
      (∀ i, is_monotone_valuation (u i)) ∧
      (∀ i, is_monotone_valuation (ForwardRank.lift 3 (u i))) ∧
      is_alpha_eefx_allocation u 1 σ ∧
      (∀ i j, ∀ g ∈ bundle_of σ j, ForwardRank.lift 3 (u i) ((bundle_of σ j).erase g) ≤
        ForwardRank.lift 3 (u i) (bundle_of σ i)) ∧ ¬ is_reefx_allocation u σ := by
  exact ⟨v,X,mono,fun i => (epistemic_priority_preserves_forward (n := 3) _ (mono i)).1,front,after,unpaid⟩
