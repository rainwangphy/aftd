import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# single_leaf_one_representative_weight

Topic: combinatorics   Node: f55309756cf3

Provenance: helper lemma. Proposed bounded-core reduction for the arbitrary deficits in arXiv:2612.00371v1, Conjecture 8.2, generalizing the leaf formula in the proof of Theorem 7.11.

For one additional full list B, the average over its colors c of the weight for the residual rows outside B that c misses is at most the weight after adjoining B. The base family is finite and may have arbitrary row sizes.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace TransversalLeaf
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def hit (F : Finset (Finset V)) (T : Finset V) := ∀ E ∈ F, (T∩E).Nonempty
noncomputable def mins (F : Finset (Finset V)) := univ.filter (fun T => hit F T ∧ ∀ U⊂T, ¬hit F U)

theorem weight_eq_mins (s : ℕ) (F : Finset (Finset V)) :
    uniform_minimal_transversal_weight s F = ∑ T ∈ mins F, (1/(s:ℝ))^T.card := by
  classical
  unfold uniform_minimal_transversal_weight mins hit
  dsimp only
  apply Finset.sum_congr
  · ext T
    simp only [mem_filter, mem_univ, true_and]
  · intro T hT
    rfl
theorem is_min {F : Finset (Finset V)} {T : Finset V} :
    T ∈ mins F ↔ hit F T ∧ ∀ U⊂T, ¬hit F U := by simp [mins]

theorem outside {F : Finset (Finset V)} {B Q T : Finset V} (ht : T ∈ mins (residual F B Q)) :
    Disjoint T B := by
  apply disjoint_left.mpr
  intro b hbt hb
  apply (is_min.mp ht).2 _ (erase_ssubset hbt)
  intro R hR
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hR
  obtain ⟨v,hv⟩ := (is_min.mp ht).1 _ (mem_image_of_mem _ hD)
  obtain ⟨htv,hvD⟩ := mem_inter.mp hv
  have hne : v≠b := by rintro rfl; exact (mem_sdiff.mp hvD).2 hb
  exact ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨hne,htv⟩,hvD⟩⟩

theorem chosen_minimal {F : Finset (Finset V)} {B T : Finset V} {c : V}
    (hc : c∈B) (ht : T∈mins (residual F B {c})) : insert c T ∈ mins (insert B F) := by
  have hdis := disjoint_left.mp (outside ht)
  apply is_min.mpr
  constructor
  · intro D hD
    rcases mem_insert.mp hD with rfl|hD
    · exact ⟨c,mem_inter.mpr ⟨mem_insert_self ..,hc⟩⟩
    · by_cases h : c∈D
      · exact ⟨c,mem_inter.mpr ⟨mem_insert_self ..,h⟩⟩
      · have hr : D \ B ∈ residual F B {c} := mem_image_of_mem _ (mem_filter.mpr ⟨hD,by simpa using h⟩)
        obtain ⟨v,hv⟩ := (is_min.mp ht).1 _ hr
        exact ⟨v,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hv).1,(mem_sdiff.mp (mem_inter.mp hv).2).1⟩⟩
  · intro U hU hu
    obtain ⟨v,hv⟩ := hu B (mem_insert_self ..)
    have hcu : c∈U := by
      obtain ⟨hvu,hvb⟩ := mem_inter.mp hv
      rcases mem_insert.mp (hU.le hvu) with rfl|hvt
      · exact hvu
      · exact False.elim (hdis hvt hvb)
    have hsub : U.erase c ⊆ T := by
      intro v hv
      exact (mem_insert.mp (hU.le (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    have hh : hit (residual F B {c}) (U.erase c) := by
      intro R hR
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hR
      have hmiss : c∉D := by simpa using (mem_filter.mp hD).2
      obtain ⟨v,hv⟩ := hu D (mem_insert_of_mem (mem_filter.mp hD).1)
      obtain ⟨hvu,hvd⟩ := mem_inter.mp hv
      have hne : v≠c := by rintro rfl; exact hmiss hvd
      have hvt := (mem_insert.mp (hU.le hvu)).resolve_left hne
      exact ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨hne,hvu⟩,mem_sdiff.mpr ⟨hvd,hdis hvt⟩⟩⟩
    have he : U.erase c = T := by
      by_contra hn
      exact (is_min.mp ht).2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩) hh
    exact hU.ne (by rw [←he,insert_erase hcu])

end TransversalLeaf

namespace TransversalLeaf
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem one_representative (s : ℕ) (hs : 0< s) (F : Finset (Finset V)) (B : Finset V) (hb : B.card=s) :
    (∑ c∈B, value s F B {c})/s ≤ uniform_minimal_transversal_weight s (insert B F) := by
  classical
  let W (T : Finset V) := (1/(s:ℝ))^T.card
  let H (c : V) := mins (residual F B {c})
  let G (c : V) := (H c).image (insert c)
  have out (c) (T) (ht : T∈H c) : Disjoint T B := outside ht
  have one (c) (hc : c∈B) : value s F B {c}/s = ∑ U ∈ G c, W U := by
    dsimp only [value]
    rw [weight_eq_mins]
    change (∑ T ∈ H c, W T)/s = ∑ U ∈ (H c).image (insert c), W U
    rw [sum_div,sum_image]
    · apply sum_congr rfl
      intro T ht
      have hn : c∉T := fun h => disjoint_left.mp (out c T ht) h hc
      simp only [W,card_insert_of_notMem hn,pow_succ]
      ring
    · intro T ht R hr eq
      have ht' : c∉T := fun h => disjoint_left.mp (out c T ht) h hc
      have hr' : c∉R := fun h => disjoint_left.mp (out c R hr) h hc
      simpa [ht',hr'] using congrArg (fun E : Finset V => E.erase c) eq
  have hd : (B : Set V).PairwiseDisjoint G := by
    intro a ha b hb' hn
    apply disjoint_left.mpr
    intro X hA hB
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hA
    obtain ⟨R,hr,he⟩ := mem_image.mp hB
    have hx : b ∈ insert a T := he ▸ mem_insert_self b R
    exact disjoint_left.mp (out a T ht) ((mem_insert.mp hx).resolve_left hn.symm) hb'
  have sub : B.biUnion G ⊆ mins (insert B F) := by
    intro X hX
    obtain ⟨c,hc,hg⟩ := mem_biUnion.mp hX
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hg
    exact chosen_minimal hc ht
  calc
    _ = ∑ c∈B, ∑ U∈G c, W U := by rw [sum_div]; exact sum_congr rfl one
    _ = ∑ U∈B.biUnion G, W U := (sum_biUnion hd).symm
    _ ≤ ∑ U∈mins (insert B F), W U := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by dsimp [W]; positivity)
    _ = _ := by
      symm
      simpa [W] using weight_eq_mins s (insert B F)

end TransversalLeaf
open Finset TransversalLeaf

theorem single_leaf_one_representative_weight {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0<s) (F : Finset (Finset V)) (B : Finset V) (hb : B.card=s) :
    (∑ c ∈ B, TransversalLeaf.value s F B {c}) / s ≤
      uniform_minimal_transversal_weight s (insert B F) := by exact TransversalLeaf.one_representative s hs F B hb
