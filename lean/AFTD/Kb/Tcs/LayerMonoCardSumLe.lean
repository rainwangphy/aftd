import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFreeIffLayersDisjoint
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.OrderedPatterns
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.MemLayerMono

/-!
# layer_mono_card_sum_le

Topic: combinatorics   Node: c6245cdb28ee

Provenance: helper lemma. step towards grid_box_free_max_five_seven

Layer bound (Lemma 4.1 core): for a box-free colouring of $[a]\times[b]\times[c]$, the total number of monochromatic rectangles summed over all $c$ layers is at most the number $|\mathrm{ordered\_patterns}\,a\,b| = 2\binom a2\binom b2$ of coloured rectangle slots. Hence $c\cdot\rho(a,b) \le 2\binom a2\binom b2$.
-/

/-- Total monochromatic rectangles across the layers of a box-free colouring fit into the ordered pattern slots. -/
theorem layer_mono_card_sum_le {a b c : ℕ} (f : Fin a → Fin b → Fin c → Bool) (hf : grid_box_free f) : ∑ z : Fin c, (layer_mono f z).card ≤ (ordered_patterns a b).card := by
  have hd := (grid_box_free_iff_layers_disjoint f).mp hf
  have dd : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint (layer_mono f) := by
    intro z _ v _ hzv
    exact hd z v hzv
  rw [← Finset.card_biUnion dd]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hx,hy,_⟩ := (mem_layer_mono f z p).mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy⟩
