import AFTD.Prelude
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.MemLayerMono
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# grid_box_free_iff_layers_disjoint

Topic: combinatorics   Node: aa82466803a5

Provenance: helper lemma. step towards grid_box_free_max_five_seven

A colouring $f$ of $[a]\times[b]\times[c]$ is box-free if and only if any two distinct layers have disjoint sets of monochromatic coloured rectangle patterns. This reduces the 3-D box-free condition to a 2-D packing of pattern sets.
-/

/-- Box-free ⇔ distinct layers have disjoint monochromatic-rectangle pattern sets. -/
theorem grid_box_free_iff_layers_disjoint {a b c : ℕ} (f : Fin a → Fin b → Fin c → Bool) : grid_box_free f ↔ ∀ z₁ z₂ : Fin c, z₁ ≠ z₂ → Disjoint (layer_mono f z₁) (layer_mono f z₂) := by
  constructor
  · intro hf z v hz
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have no (i k : Fin c) (hik : i < k) (hi : p ∈ layer_mono f i) (hk : p ∈ layer_mono f k) : False := by
      obtain ⟨hx,hy,h₁,h₂,h₃,h₄⟩ := (mem_layer_mono f i p).mp hi
      obtain ⟨_,_,h₅,h₆,h₇,h₈⟩ := (mem_layer_mono f k p).mp hk
      exact hf _ _ _ _ i k hx hy hik (by simp [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈])
    rcases lt_or_gt_of_ne hz with h | h
    · exact no z v h hp hq
    · exact no v z h hq hp
  · intro hh x u j k z v hx hj hz hb
    obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hb
    let p : BoxPattern a b := (x,u,j,k,f x j z)
    have hm : p ∈ layer_mono f z := (mem_layer_mono f z p).mpr ⟨hx,hj,rfl,h₂.symm,h₃.symm,h₄.symm⟩
    have hn : p ∈ layer_mono f v := (mem_layer_mono f v p).mpr ⟨hx,hj,h₅.symm,h₆.symm,h₇.symm,h₈.symm⟩
    exact Finset.disjoint_left.mp (hh z v hz.ne) hm hn
