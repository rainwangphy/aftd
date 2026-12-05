import AFTD.Prelude
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel

/-!
# terminal_pendant_layer_suffix_factorization

Topic: graphs   Node: 09b153fd342d

Provenance: helper lemma. Pendant path reduction of the two-time nearest suffix rank for arXiv:2612.02091v1, Conjecture 4.4.

For signed vertex weights and a fixed distance d on any finite core, suppose that for each supported vertex x and every terminal i at distance d from x, x lies on the path from i to every other terminal. The signed nearest-suffix histogram at every early and late size factors through the sums of supported weights at distance d from each terminal. The remaining row for i uses only spans of i and nonempty sets of other terminals, with the empty set assigned size d+1.
-/

open Finset SimpleGraph TerminalCutDeck
namespace PendantLayer

noncomputable def span {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (i : Fin q) (S : Finset (Fin q)) :=
    (S.biUnion (fun j => coreMetricInterval G (t i) (t j))).card

noncomputable def row {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (i : Fin q)
    (d k l u w : ℕ) := nestedCount (univ.erase i) (fun S =>
      if S=∅ then d+1 else span G t i S) k l u w

private theorem hull_eq {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (i : Fin q) (x : Fin v) (d : ℕ) (hx : G.dist x (t i)=d)
    (stem : ∀ j : Fin q,j≠i → G.dist (t i) x+G.dist x (t j)=G.dist (t i) (t j))
    (S : Finset (Fin q)) (hs : S⊆univ.erase i) :
    anchoredHull G t x i S=(if S=∅ then d+1 else span G t i S) := by
  classical
  have eq : anchoredHull G t x i S=(coreMetricInterval G (t i) x ∪
      S.biUnion (fun j => coreMetricInterval G (t i) (t j))).card := by
    unfold anchoredHull
    congr 1
    ext z
    simp [coreMetricInterval]
  rw [eq]
  split
  · rename_i h
    rw [h,biUnion_empty,union_empty,core_interval_card G ht,G.dist_comm (v := x),hx]
  · rename_i h
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h
    apply congrArg Finset.card
    apply union_eq_right.mpr
    intro z hz
    have h1 := (core_interval_mem ..).mp hz
    have h2 := stem j (mem_erase.mp (hs hj)).1
    have a := ht.connected.dist_triangle (u := z) (v := x) (w := t j)
    have b := ht.connected.dist_triangle (u := t i) (v := z) (w := t j)
    exact mem_biUnion.mpr ⟨j,hj,(core_interval_mem ..).mpr (by omega)⟩

private theorem nested_congr {q} (U : Finset (Fin q)) (H K : Finset (Fin q) → ℕ)
    (h : ∀ S,S⊆U → H S=K S) (k l u w : ℕ) :
    nestedCount U H k l u w=nestedCount U K k l u w := by
  classical
  unfold nestedCount
  apply sum_congr rfl
  intro T hT
  have ts := mem_powerset.mp hT
  rw [h T ts]
  split
  · apply congrArg Finset.card
    apply filter_congr
    intro S hS
    rw [h S ((mem_powerset.mp hS).trans ts)]
  · rfl

end PendantLayer

open Finset SimpleGraph TerminalCutDeck PendantLayer in
theorem terminal_pendant_layer_suffix_factorization {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a : Fin v → ℚ) (d k l u w : ℕ)
    (stem : ∀ x,a x≠0 → ∀ i,G.dist x (t i)=d → ∀ j : Fin q,j≠i →
       G.dist (t i) x+G.dist x (t j)=G.dist (t i) (t j)) :
    (∑ x,a x*(TerminalCutDeck.count G t x d k l u w : ℚ)) =
      ∑ i : Fin q,(∑ x : Fin v,if G.dist x (t i)=d then a x else 0)*
        (row G t i d k l u w : ℚ) := by
  classical
  have single (x : Fin v) : a x*(TerminalCutDeck.count G t x d k l u w : ℚ) =
      ∑ i : Fin q,(if G.dist x (t i)=d then a x else 0)*(row G t i d k l u w : ℚ) := by
    by_cases az : a x=0
    · simp [az]
    · unfold TerminalCutDeck.count
      rw [Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hd : G.dist x (t i)=d
      · simp only [if_pos hd]
        congr 2
        exact nested_congr _ _ _ (hull_eq G ht t i x d hd (stem x az i hd)) k l u w
      · simp [hd]
  rw [sum_congr rfl (fun x _ => single x),sum_comm]
  simp only [sum_mul]
