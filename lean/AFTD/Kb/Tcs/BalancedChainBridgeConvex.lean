import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_bridge_convex

Topic: combinatorics   Node: 8b281dad5f06

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

On the 384 ordered labels let all N-sites lie between 28 inclusive and 356 exclusive. If a nested sequence through rank 50 has sizes i, discrepancy at most one relative to N, and complements each consisting of at most two intervals, then the removed sites between 28 and 355 form an interval at every such rank.
-/

open Finset in

theorem balanced_chain_bridge_convex
    (A : ℕ → Finset (Fin 384)) (N : Finset (Fin 384))
    (hn : ∀ x, x ∈ N → 28 ≤ x.val ∧ x.val < 356)
    (_hm : Monotone A)
    (hd : ∀ i, i ≤ 50 → i ≤ 2 * (A i ∩ N).card + 1 ∧ 2 * (A i ∩ N).card ≤ i + 1)
    (hc : ∀ i, i ≤ 50 → (A i).card = i)
    (hint : ∀ i, i ≤ 50 → ∃ a b c d : ℕ, ∀ x : Fin 384,
      x ∉ A i ↔ (a ≤ x.val ∧ x.val < b) ∨ (c ≤ x.val ∧ x.val < d)) :
    ∀ i, i ≤ 50 → ∀ x y z : Fin 384, 28 ≤ x.val → x.val ≤ y.val →
      y.val ≤ z.val → z.val < 356 → x ∈ A i → z ∈ A i → y ∈ A i := by
  intro i hi x y z xl xy yz zu hx hz
  have small : (A i \ N).card < 28 := by
    have hcard := card_sdiff_add_card_inter (A i) N
    have di := (hd i hi).1
    rw [hc i hi] at hcard
    omega
  -- Each end still has a site, so a third intact component cannot lie between x and z.
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card
    (show (A i \ N).card < (Iio (⟨28, by decide⟩ : Fin 384)).card by
      rw [Fin.card_Iio]
      exact small)
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (show (A i \ N).card < (Ici (⟨356, by decide⟩ : Fin 384)).card by
      rw [Fin.card_Ici]
      exact small)
  have ul := mem_Iio.mp hu
  change u.val < 28 at ul
  have vl := mem_Ici.mp hv
  change 356 ≤ v.val at vl
  have un : u ∉ A i :=
    fun h => hu' (mem_sdiff.mpr ⟨h, fun mem => ul.not_ge (hn u mem).1⟩)
  have vn : v ∉ A i :=
    fun h => hv' (mem_sdiff.mpr ⟨h, fun mem => vl.not_gt (hn v mem).2⟩)
  obtain ⟨a,b,c,d,cover⟩ := hint i hi
  by_contra hy
  have U := (cover u).mp un
  have V := (cover v).mp vn
  have Y := (cover y).mp hy
  have X := mt (cover x).mpr (not_not.mpr hx)
  have Z := mt (cover z).mpr (not_not.mpr hz)
  clear _hm hd hc hint hn hi small cover un vn hu hv hu' hv' hy hx hz
  omega
