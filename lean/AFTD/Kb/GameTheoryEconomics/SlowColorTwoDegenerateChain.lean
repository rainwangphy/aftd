import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorTwelveScores
import AFTD.Kb.GameTheoryEconomics.SlowColorThirteenScores
import AFTD.Kb.GameTheoryEconomics.SlowColorChainScore

/-!
# slow_color_two_degenerate_chain

Topic: combinatorial_games   Node: 0474fbf0557d

Provenance: original. Related work: Extension of the 36-vertex refutation of OP-4562, Hexagon 2612.07336v1 Question 7.1, second part. Independent improvement of the coefficient for degeneracy two by iterating the construction in sum_color_cost_degenerate_three_block_counterexample.

For each positive integer t there exists a 2-degenerate simple graph on 25t+11 vertices with slow-color cost at least twice its order plus t.
-/

set_option maxHeartbeats 1000000

namespace SCTrail

open Finset

abbrev edge (x y : Fin 12) : Prop :=
  ((![1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66] :
    Fin 12 → ℕ) x).testBit y.val = true

-- The two later neighbors, duplicating an entry when there is only one.
-- 26 and 31 are positions 1 and 6 in the following segment.
private def targets : Fin 25 → ℕ × ℕ :=
  ![(8,10),(6,11),(8,10),(7,9),(7,10),(0,8),(11,11),(2,10),
    (9,10),(1,6),(1,6),(23,24),
    (20,22),(18,23),(20,22),(19,21),(19,22),(12,20),(23,23),(14,22),
    (21,22),(13,18),(13,18),(24,24),(26,31)]

private def pos : Fin 25 → ℕ :=
  ![3,9,5,0,1,2,10,4,6,7,8,11,15,21,17,12,13,14,22,16,18,19,20,23,24]

private def slot (x : ℕ) : Fin 25 := ⟨x % 25, Nat.mod_lt _ (by decide)⟩

private def rank (x : ℕ) : ℕ := 25 * (x / 25) + pos (slot x)

private abbrev arc (x y : ℕ) : Prop :=
  y = 25 * (x / 25) + (targets (slot x)).1 ∨
  y = 25 * (x / 25) + (targets (slot x)).2

private lemma slot_add (i x : ℕ) : slot (25*i+x) = slot x := by
  apply Fin.ext
  change (25*i+x) % 25 = x % 25
  omega

private lemma rank_add (i x : ℕ) : rank (25*i+x) = 25*i + rank x := by
  unfold rank
  rw [slot_add]
  omega

private lemma arc_add (i x y : ℕ) (h : arc x y) : arc (25*i+x) (25*i+y) := by
  unfold arc at *
  rw [slot_add]
  omega

set_option maxHeartbeats 1000000 in
private lemma rise : ∀ j : Fin 25,
    pos j < rank (targets j).1 ∧ pos j < rank (targets j).2 := by
  decide +kernel

private lemma arc_lt (x y : ℕ) (h : arc x y) : rank x < rank y := by
  rcases h with h|h
  · rw [h, rank_add]
    exact Nat.add_lt_add_left (rise (slot x)).1 _
  · rw [h, rank_add]
    exact Nat.add_lt_add_left (rise (slot x)).2 _

-- Restriction to this interval leaves only the first eleven positions of
-- the final segment. Its missing root and all later targets disappear.
def graph (t : ℕ) : SimpleGraph (Fin (25*t+11)) where
  Adj x y := arc x.val y.val ∨ arc y.val x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (lt_irrefl (rank x.val)) (arc_lt _ _ (h.elim id id))⟩

private lemma translated (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ x, x < 25*t+11 → (f x).val = x)
    (i a b : ℕ) (ha : 25*i+a < 25*t+11) (hb : 25*i+b < 25*t+11)
    (h : arc a b ∨ arc b a) :
    (graph t).Adj (f (25*i+a)) (f (25*i+b)) := by
  change arc (f (25*i+a)).val (f (25*i+b)).val ∨
    arc (f (25*i+b)).val (f (25*i+a)).val
  rw [hf _ ha,hf _ hb]
  exact h.imp (arc_add i a b) (arc_add i b a)

set_option maxHeartbeats 1500000 in
private lemma copies : ∀ x y : Fin 12, edge x y →
    (arc x.val y.val ∨ arc y.val x.val) ∧
    (arc (12+x.val) (12+y.val) ∨ arc (12+y.val) (12+x.val)) := by
  decide +kernel

lemma inside (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ x, x < 25*t+11 → (f x).val = x)
    (i a : ℕ) (ha : a = 0 ∨ a = 12) (x y : Fin 12)
    (hx : 25*i+a+x.val < 25*t+11) (hy : 25*i+a+y.val < 25*t+11)
    (e : edge x y) :
    (graph t).Adj (f (25*i+a+x.val)) (f (25*i+a+y.val)) := by
  rw [Nat.add_assoc (25*i) a x.val, Nat.add_assoc (25*i) a y.val]
  refine translated t f hf i (a+x.val) (a+y.val) (by omega) (by omega) ?_
  rcases ha with rfl | rfl
  · simpa only [Nat.zero_add] using (copies x y e).1
  · exact (copies x y e).2

lemma triangle (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ x, x < 25*t+11 → (f x).val = x)
    (i : ℕ) (hi : i < t) (x y : ℕ)
    (hx : x = 11 ∨ x = 23 ∨ x = 24) (hy : y = 11 ∨ y = 23 ∨ y = 24)
    (ne : x ≠ y) :
    (graph t).Adj (f (25*i+x)) (f (25*i+y)) := by
  refine translated t f hf i x y (by omega) (by omega) ?_
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | decide +kernel

lemma next_edge (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ x, x < 25*t+11 → (f x).val = x)
    (i : ℕ) (hi : i < t) (j : ℕ) (hj : j = 1 ∨ j = 6) :
    (graph t).Adj (f (25*i+24)) (f (25*(i+1)+j)) := by
  rw [show 25*(i+1)+j = 25*i+(25+j) by omega]
  refine translated t f hf i 24 (25+j) (by omega) (by omega) ?_
  rcases hj with rfl | rfl <;> decide +kernel

lemma deg (t : ℕ) : simple_graph_is_degenerate (graph t) 2 := by
  intro S hs
  obtain ⟨x,hx,first⟩ :=
    Set.exists_min_image S (fun y => rank y.val) (Set.toFinite S) hs
  refine ⟨x,hx,?_⟩
  let wrap := fun a : ℕ => (⟨a % (25*t+11),Nat.mod_lt _ (by omega)⟩ : Fin (25*t+11))
  have ok (y : Fin (25*t+11)) : wrap y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
  let u := wrap (25*(x.val/25) + (targets (slot x.val)).1)
  let v := wrap (25*(x.val/25) + (targets (slot x.val)).2)
  let R : Finset (Fin (25*t+11)) := {u,v}
  have sub : S ∩ (graph t).neighborSet x ⊆ (R : Set (Fin (25*t+11))) := by
    rintro y ⟨hy,adj⟩
    have h : arc x.val y.val ∨ arc y.val x.val := adj
    rcases h with (h | h) | rev
    · exact mem_insert.mpr (.inl ((ok y).symm.trans (congrArg wrap h)))
    · exact mem_insert.mpr (.inr (mem_singleton.mpr ((ok y).symm.trans (congrArg wrap h))))
    · exact (not_lt_of_ge (first _ hy) (arc_lt _ _ rev)).elim
  have b : R.card ≤ 2 := (card_insert_le u {v}).trans (by simp)
  exact (Set.encard_le_encard sub).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast b)

end SCTrail

namespace SCTrail
open Finset

variable {U : Type} [Fintype U] [DecidableEq U]

lemma in_interval {m a l u : ℕ} (G : SimpleGraph U) (f : ℕ → U)
    (g : Fin m → ℕ) (S : Finset (Fin m))
    (low : ∀ i ∈ S, l ≤ g i) (high : ∀ i ∈ S, g i < u)
    (b : a ≤ sumColorCost.aux G (S.image (fun i => f (g i))).card
      (S.image (fun i => f (g i))) le_rfl) :
    a ≤ slow_chain_cost G f l u := by
  have sub : S.image (fun i => f (g i)) ⊆ (Ico l u).image f := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨g j,mem_Ico.mpr ⟨low _ hj, high _ hj⟩,rfl⟩
  exact b.trans (slow_color_aux_mono G _ _ _ _ sub le_rfl le_rfl)

lemma ranges (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ i, i < 25*t+11 → (f i).val = i) :
    Set.InjOn f (Set.Iio (25*t+11)) := by
  intro i hi j hj eq
  exact (hf i hi).symm.trans ((congrArg Fin.val eq).trans (hf j hj))

lemma regular (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ i, i < 25*t+11 → (f i).val = i)
    (i : ℕ) (hi : i < t) (a : ℕ) (ha : a = 0 ∨ a = 12) :
    22 ≤ slow_chain_cost (graph t) f (25*i+a) (25*i+a+11) ∧
    24 ≤ slow_chain_cost (graph t) f (25*i+a) (25*i+a+12) := by
  let g (j : Fin 12) := 25*i+a+j.val
  have ht (j : Fin 12) : 25*i+a+j.val < 25*t+11 := by omega
  have inj : Function.Injective (fun j => f (g j)) := by
    intro x y eq
    have s : 25*i+a+x.val = 25*i+a+y.val := ranges t f hf (ht x) (ht y) eq
    exact Fin.ext (Nat.add_left_cancel s)
  have h := slow_color_twelve_scores (graph t) (fun j => f (g j)) inj
    (fun x y e => inside t f hf i a ha x y (ht x) (ht y) e)
  constructor
  · apply in_interval _ f g (univ.erase (11 : Fin 12)) _ _ h.1
    · intros; unfold g; omega
    · intro j hj
      have ne := (mem_erase.mp hj).1
      unfold g
      omega
  · apply in_interval _ f g univ _ _ h.2 <;> intros <;> unfold g <;> omega


lemma incoming (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ i, i < 25*t+11 → (f i).val = i) (i : ℕ) (hi : i < t) :
    22 ≤ slow_chain_cost (graph t) f (25*(i+1)) (25*(i+1)+11) ∧
    24 ≤ slow_chain_cost (graph t) f (25*i+24) (25*i+36) := by
  let g (j : Fin 12) := if j = 11 then 25*i+24 else 25*(i+1)+j.val
  have ht (j : Fin 12) : g j < 25*t+11 := by unfold g; split <;> omega
  have inj : Function.Injective (fun j => f (g j)) := by
    intro x y eq
    have s : g x = g y := ranges t f hf (ht x) (ht y) eq
    unfold g at s
    split at s <;> split at s <;> omega
  have spec : ∀ x y : Fin 12, edge x y →
      (x = 11 → y.val = 1 ∨ y.val = 6) ∧ (y = 11 → x.val = 1 ∨ x.val = 6) := by
    unfold edge
    decide +kernel
  have h := slow_color_twelve_scores (graph t) (fun j => f (g j)) inj (by
    intro x y e
    have a := spec x y e
    by_cases hx : x = 11
    · have sep := a.1 hx
      have hy : y ≠ 11 := by omega
      simp only [g,if_pos hx,if_neg hy]
      exact next_edge t f hf i hi y.val sep
    by_cases hy : y = 11
    · simp only [g,if_pos hy,if_neg hx]
      exact (SimpleGraph.Adj.symm (next_edge t f hf i hi x.val (a.2 hy)))
    simp only [g,if_neg hx,if_neg hy]
    have z := inside t f hf (i+1) 0 (Or.inl rfl) x y (by omega) (by omega) e
    exact z)
  constructor
  · apply in_interval _ f g (univ.erase (11 : Fin 12)) _ _ h.1
    · intro j hj
      simp only [g,if_neg (mem_erase.mp hj).1]
      omega
    · intro j hj
      have ne := (mem_erase.mp hj).1
      simp only [g,if_neg ne]
      omega
  · apply in_interval _ f g univ _ _ h.2
    · intro j _; unfold g; split <;> omega
    · intro j _; unfold g; split <;> omega

private def lift12 (x : Fin 13) : Fin 12 := ⟨x.val % 12,Nat.mod_lt _ (by decide)⟩

lemma double (t : ℕ) (f : ℕ → Fin (25*t+11))
    (hf : ∀ i, i < 25*t+11 → (f i).val = i) (i : ℕ) (hi : i+1 < t) :
    26 ≤ slow_chain_cost (graph t) f (25*i+24) (25*i+37) := by
  let g (j : Fin 13) := if j = 12 then 25*i+24 else 25*(i+1)+j.val
  have ht (j : Fin 13) : g j < 25*t+11 := by unfold g; split <;> omega
  have inj : Function.Injective (fun j => f (g j)) := by
    intro x y eq
    have s : g x = g y := ranges t f hf (ht x) (ht y) eq
    unfold g at s
    split at s <;> split at s <;> omega
  have spec : ∀ x y : Fin 13,
      ((![1312,7744,1408,640,1152,257,7682,1052,1573,330,471,66,66] : Fin 13 → ℕ) x).testBit y.val = true →
      (x = 12 → y.val = 1 ∨ y.val = 6) ∧ (y = 12 → x.val = 1 ∨ x.val = 6) ∧
      (x ≠ 12 → y ≠ 12 → edge (lift12 x) (lift12 y)) := by
    unfold lift12 edge
    decide +kernel
  have h := slow_color_thirteen_scores (graph t) (fun j => f (g j)) inj (by
    intro x y e
    have a := spec x y e
    by_cases hx : x = 12
    · have sep := a.1 hx
      have hy : y ≠ 12 := by omega
      simp only [g,if_pos hx,if_neg hy]
      exact next_edge t f hf i (by omega) y.val sep
    by_cases hy : y = 12
    · simp only [g,if_pos hy,if_neg hx]
      exact SimpleGraph.Adj.symm (next_edge t f hf i (by omega) x.val (a.2.1 hy))
    have z := inside t f hf (i+1) 0 (.inl rfl) (lift12 x) (lift12 y)
      (by omega) (by omega) (a.2.2 hx hy)
    have xx : (lift12 x).val = x.val := Nat.mod_eq_of_lt (by omega)
    have yy : (lift12 y).val = y.val := Nat.mod_eq_of_lt (by omega)
    rw [xx,yy] at z
    simp only [g,if_neg hx,if_neg hy]
    exact z)
  apply in_interval _ f g univ _ _ h
  · intro j _; unfold g; split <;> omega
  · intro j _; unfold g; split <;> omega

lemma lower (t : ℕ) (ht : 1 ≤ t) : 2*(25*t+11)+t ≤ sumColorCost (graph t) := by
  let f (i : ℕ) := (⟨i % (25*t+11),Nat.mod_lt _ (by omega)⟩ : Fin (25*t+11))
  have hf : ∀ i, i < 25*t+11 → (f i).val = i := fun i h => Nat.mod_eq_of_lt h
  refine slow_color_chain_score _ t f (ranges t f hf) (triangle t f hf)
    ?_ ?_ ?_ ?_ ?_ (double t f hf)
  · intro i hi
    cases i with
    | zero => exact (regular t f hf 0 ht 0 (.inl rfl)).1
    | succ i => exact (incoming t f hf i (by omega)).1
  · intro i hi; exact (regular t f hf i hi 0 (.inl rfl)).2
  · intro i hi; exact (regular t f hf i hi 12 (.inr rfl)).1
  · intro i hi; exact (regular t f hf i hi 12 (.inr rfl)).2
  · intro i hi; exact (incoming t f hf i hi).2

end SCTrail

theorem slow_color_two_degenerate_chain (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin (25*t+11)), simple_graph_is_degenerate G 2 ∧
      2*(25*t+11)+t ≤ sumColorCost G := by
  exact ⟨SCTrail.graph t,SCTrail.deg t,SCTrail.lower t ht⟩
