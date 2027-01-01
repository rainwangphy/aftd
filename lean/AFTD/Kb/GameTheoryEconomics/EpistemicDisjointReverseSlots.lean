import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicPackingExchange
import AFTD.Kb.GameTheoryEconomics.EpistemicFrozenDeletions
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_disjoint_reverse_slots

Topic: fair_division   Node: 6408926c8346

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. A packing version of OP-4721. The reverse certificate of each of n minus one bundles works for any prescribed owner, including any of its forward owners. The distinct-owner and completion conditions remain open.

For every number n of agents at least three and every profile of monotone valuations on m goods, there exist n indexed, pairwise disjoint bundles and an exceptional index e. Each bundle admits a forward EEFX certificate at factor one for at least one agent, who may be different for each bundle or may repeat. For every index other than e, and every prescribed owner r, there is a complete allocation assigning the bundle at that index to r in which every other agent values her own bundle at least as highly as that owner's bundle after any one deletion. The indexed bundles need not cover all goods.
-/

namespace SeatPacking
set_option maxHeartbeats 1200000
open Finset JointCut EpistemicTriple
open scoped Classical
variable {m n : ℕ} {v : ProfileM n m} {X : PartsM n m}

def Packed (v : ProfileM n m) (X : PartsM n m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ j, Eligible v (X j)

def Tight (v : ProfileM n m) (X : PartsM n m) : Prop :=
  Packed v X ∧ ∀ Y, Packed v Y → (∑ j, (X j).card) ≤ ∑ j, (Y j).card

lemma exists_tight (hn : 3 ≤ n) (hv : ∀ j, is_monotone_valuation (v j)) :
    ∃ X, Tight v X := by
  let r : Fin n := ⟨0,by omega⟩
  let P : PartsM n m := fun j => if j = r then univ else ∅
  have hp : Part P := by
    refine ⟨?_,fun g => ⟨r,by simp [P]⟩⟩
    intro i j ne
    by_cases ir : i = r
    · subst i
      simp [P,ne.symm]
    · simp [P,ir]
  obtain ⟨Y,hy,_,paid⟩ := epistemic_frozen_deletions hv univ P hp
    (by intro i hi j hj; exact (hj (mem_univ j)).elim)
  let A := univ.filter (Packed v)
  have e : Y ∈ A := mem_filter.mpr ⟨mem_univ _,hy.1,fun j => ⟨j,(paid _ (mem_univ j)).1⟩⟩
  obtain ⟨Z,hz,best⟩ := A.exists_min_image (fun W => ∑ j, (W j).card) ⟨Y,e⟩
  exact ⟨Z,(mem_filter.mp hz).2,fun W hw => best W (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

lemma no_shrink (opt : Tight v X) (i : Fin n) (g : Fin m) (h : g ∈ X i) :
    ¬ Eligible v ((X i).erase g) := by
  intro e
  let Y (j : Fin n) := if j = i then (X i).erase g else X j
  have sub (j) : Y j ⊆ X j := by
    by_cases eq : j = i
    · subst j
      simpa [Y] using (erase_subset g (X i))
    · simp [Y,eq]
  have hy : Packed v Y := by
    refine ⟨fun a b ab => (opt.1.1 a b ab).mono (sub _) (sub _),?_⟩
    intro j
    unfold Y
    split
    · exact e
    · exact opt.1.2 j
  apply (opt.2 Y hy).not_gt
  apply sum_lt_sum (fun j _ => card_le_card (sub j))
  exact ⟨i,mem_univ _,by simpa [Y] using card_erase_lt_of_mem h⟩

lemma resistant (opt : Tight v X) {i j : Fin n} (ne : i ≠ j) {g : Fin m} (hg : g ∈ X j) :
    Resistant v (X i) ((X j).erase g) := by
  refine ⟨no_shrink opt j g hg,no_shrink opt i,?_⟩
  intro H K dis eq eh ek
  let Y (t : Fin n) := if t = i then H else if t = j then K else X t
  have hu (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint (H ∪ K) (X t) := by
    rw [eq,disjoint_union_left]
    exact ⟨opt.1.1 i t ti.symm,(opt.1.1 j t tj.symm).mono_left (erase_subset _ _)⟩
  have left (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint H (X t) :=
    (disjoint_union_left.mp (hu t ti tj)).1
  have right (t) (ti : t ≠ i) (tj : t ≠ j) : Disjoint K (X t) :=
    (disjoint_union_left.mp (hu t ti tj)).2
  have hy : Packed v Y := by
    constructor
    · intro a b ab
      have old := opt.1.1 a b ab
      have la := fun h k => (left a h k).symm
      have ra := fun h k => (right a h k).symm
      have lb := left b
      have rb := right b
      have other := dis.symm
      unfold Y
      split_ifs <;> grind
    · intro t
      unfold Y
      split_ifs <;> first | exact eh | exact ek | exact opt.1.2 t
  have card : H.card + K.card < (X i).card + (X j).card := by
    rw [← card_union_of_disjoint dis,eq,card_union_of_disjoint
      ((opt.1.1 _ _ ne).mono_right (erase_subset _ _))]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hg) _
  have h := opt.2 Y hy
  let R := (univ.erase i).erase j
  have diff (Z : PartsM n m) :
      (∑ t, (Z t).card) = (Z i).card + (Z j).card + ∑ t ∈ R, (Z t).card := by
    unfold R
    rw [add_assoc, add_sum_erase _ (fun t => (Z t).card) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      add_sum_erase _ (fun t => (Z t).card) (mem_univ i)]
  have rest : ∑ t ∈ R, (Y t).card = ∑ t ∈ R, (X t).card := by
    apply sum_congr rfl
    intro t ht
    have a := (mem_erase.mp ht).1
    have b := (mem_erase.mp (mem_erase.mp ht).2).1
    simp [Y,a,b]
  rw [diff X,diff Y,rest,show Y i = H by simp [Y],show Y j = K by simp [Y,ne.symm]] at h
  omega

def Reverse (v : ProfileM n m) (r : Fin n) (S : Bag m) : Prop :=
  ∃ σ : Fin m → Fin n, bundle_of σ r = S ∧
    ∀ j, j ≠ r → ∀ g ∈ S, v j (S.erase g) ≤ v j (bundle_of σ j)

lemma pay (hn : 3 ≤ n) (hv : ∀ j, is_monotone_valuation (v j))
    (opt : Tight v X) {i j r k : Fin n} (ij : i ≠ j) (rk : r ≠ k)
    {g : Fin m} (hg : g ∈ X j) (big : Safe (v k) ((X j).erase g) (X i)) :
    Reverse v r (X i) := by
  obtain ⟨Y,p,u,w,others⟩ := epistemic_packing_exchange hn hv
    ((opt.1.1 _ _ ij).mono_right (erase_subset _ _)) (resistant opt ij hg) rk
  obtain ⟨σ,h⟩ := EpistemicBridge.realize _ p.1 p.2
  refine ⟨σ,(h r).trans u,?_⟩
  intro l lr a ha
  rw [h]
  by_cases e : l = k
  · subst l
    rw [w]
    exact big a ha
  exact (others l lr e).2.1 a ha

lemma exceptional (hn : 3 ≤ n) (hv : ∀ j, is_monotone_valuation (v j))
    (opt : Tight v X) {i j r t : Fin n} (hi : ¬ Reverse v r (X i))
    (hj : ¬ Reverse v t (X j)) : i = j := by
  by_contra ij
  have small : ({r,t} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have le := card_insert_le r ({t} : Finset (Fin n))
    rw [card_singleton] at le
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,_,out⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at out
  have nonempty : (X j).Nonempty := by
    by_contra no
    apply hj
    rw [not_nonempty_iff_eq_empty.mp no]
    exact ⟨fun _ => k,by ext; simp [bundle_of,out.2],by simp⟩
  obtain ⟨g,hg,best⟩ := (X j).exists_max_image (fun u => v k ((X j).erase u)) nonempty
  have notsafe : ¬ Safe (v k) ((X j).erase g) (X i) :=
    fun ok => hi (pay hn hv opt ij (Ne.symm out.1) hg ok)
  unfold Safe at notsafe
  push Not at notsafe
  obtain ⟨h,hh,gt⟩ := notsafe
  exact hj (pay hn hv opt (Ne.symm ij) (Ne.symm out.2) hh (fun u hu => (best u hu).trans gt.le))

end SeatPacking
open SeatPacking JointCut Finset

theorem epistemic_disjoint_reverse_slots {m n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ (X : Fin n → Finset (Fin m)) (e : Fin n),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ t, ∃ i, is_alpha_eefx_bundle (v i) n 1 (X t)) ∧
      ∀ t, t ≠ e → ∀ r, ∃ σ : Fin m → Fin n, bundle_of σ r = X t ∧
        ∀ j, j ≠ r → ∀ g ∈ X t, v j ((X t).erase g) ≤ v j (bundle_of σ j) := by
  classical
  obtain ⟨X,opt⟩ := exists_tight hn hv
  by_cases h : ∃ e r, ¬ Reverse v r (X e)
  · obtain ⟨e,r,bad⟩ := h
    refine ⟨X,e,opt.1.1,opt.1.2,?_⟩
    intro t te s
    by_contra no
    exact te (exceptional hn hv opt no bad)
  · push Not at h
    exact ⟨X,⟨0,by omega⟩,opt.1.1,opt.1.2,fun t _ => h t⟩
