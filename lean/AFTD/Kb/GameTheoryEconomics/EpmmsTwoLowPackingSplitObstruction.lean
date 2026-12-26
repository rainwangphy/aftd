import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_two_low_packing_split_obstruction

Topic: fair_division   Node: 9698f828687e

Provenance: helper lemma. OP-3130, IN-2836. Helper for the simultaneous packing step of the attempted split-choice route. Experiments 73364 and 73366. Compare arXiv:2612.28336, Section 3.

On six goods two ordered valuations and a partition into two original bundles satisfy both screen hypotheses of epmms_two_low_packing at threshold 100 and have a common packing into three bundles each strictly below 100 for both valuations. Neither original bundle splits into two parts each of which can itself be one entire bin in some such packing, even allowing different packings for the two parts.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
open E3130 E3130.SortedBins Finset
namespace E3130.SixBins

abbrev Lot := Goods 6
def p : Fin 6 → ℕ := ![2,21,38,42,47,61]
def q : Fin 6 → ℕ := ![13,20,22,22,54,85]
def A : Lot := {0,1,2,4}
def B : Lot := {3,5}
def total (v : Fin 6 → ℕ) (D : Lot) := ∑ i ∈ D, v i
noncomputable def price (v : Fin 6 → ℕ) (g : Fin 6) : ℝ := v g

lemma price_eq (v : Fin 6 → ℕ) (D : Lot) :
    worth (price v) D = (total v D : ℝ) := by
  simp [worth,additive_valuation,total,price]

abbrev lowTest (v : Fin 6 → ℕ) (U : Lot) : Prop :=
  total v U < 100 ∧ ∀ D ∈ (univ \ U).powerset,
    total v D < 100 ∨ total v univ < total v D + 100

lemma toLow {v : Fin 6 → ℕ} {U : Lot} (h : lowTest v U) :
    lowGap (price v) 100 univ U := by
  constructor
  · rw [price_eq]
    exact_mod_cast h.1
  intro D s dj
  have a : D ⊆ univ \ U := fun _ x => mem_sdiff.mpr ⟨s x,disjoint_left.mp dj x⟩
  rw [price_eq,price_eq,sub_lt_iff_lt_add]
  exact_mod_cast h.2 D (mem_powerset.mpr a)

lemma toScreen (v : Fin 6 → ℕ) (U V : Lot)
    (h : (∀ i j, i ≤ j → v i ≤ v j) ∧ 100 < total v A ∧ 100 < total v B ∧
      Disjoint U V ∧ lowTest v U ∧ lowTest v V) :
    screen (price v) 100 univ A B := by
  refine ⟨fun _ => Nat.cast_nonneg _,?_,?_,?_,
    U,V,h.2.2.2.1,toLow h.2.2.2.2.1,toLow h.2.2.2.2.2⟩
  · intro i _ j _ ij
    exact Nat.cast_le.mpr (h.1 i j ij)
  · rw [price_eq]
    exact_mod_cast h.2.1
  rw [price_eq]
  exact_mod_cast h.2.2.1

lemma screenP : screen (price p) 100 univ A B := by
  apply toScreen p {1,5} {0,3,4}
  decide +kernel

lemma screenQ : screen (price q) 100 univ A B := by
  apply toScreen q {0,5} {1,2,3}
  decide +kernel

abbrev fits (D : Lot) : Prop := total p D < 100 ∧ total q D < 100
abbrev usable (D : Lot) : Prop := fits D ∧
  ∃ E ∈ (univ \ D).powerset, fits E ∧ fits (univ \ (D ∪ E))

def extendsBin (v w : Fin 6 → ℝ) (D : Lot) : Prop :=
  ∃ E F, D ∪ E ∪ F = univ ∧ Disjoint D E ∧ Disjoint D F ∧ Disjoint E F ∧
    worth v D < 100 ∧ worth v E < 100 ∧ worth v F < 100 ∧
    worth w D < 100 ∧ worth w E < 100 ∧ worth w F < 100

lemma toUsable {D : Lot} (h : extendsBin (price p) (price q) D) : usable D := by
  obtain ⟨E,F,c,de,df,ef,dp,ep,fp,dq,eq,fq⟩ := h
  have e : E ⊆ univ \ D := fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp de.symm i⟩
  have f : univ \ (D ∪ E) = F := by
    rw [← c]
    exact union_sdiff_cancel_left (disjoint_union_left.mpr ⟨df,ef⟩)
  refine ⟨?_,E,mem_powerset.mpr e,?_,?_⟩
  · rw [price_eq] at dp dq
    exact_mod_cast And.intro dp dq
  · rw [price_eq] at ep eq
    exact_mod_cast And.intro ep eq
  rw [f]
  rw [price_eq] at fp fq
  exact_mod_cast And.intro fp fq

lemma noSplit (Z : Lot) (z : Z = A ∨ Z = B) :
    ∀ D ∈ Z.powerset, usable D → ¬ usable (Z \ D) := by
  rcases z with rfl|rfl <;> decide +kernel

end E3130.SixBins
open E3130.SixBins

theorem epmms_two_low_packing_split_obstruction :
    ∃ (v w : Fin 6 → ℝ) (U V : E3130.Goods 6), Disjoint U V ∧ U ∪ V = univ ∧
      screen v 100 univ U V ∧ screen w 100 univ U V ∧ bins v w 100 100 univ ∧
      ¬ ∃ D E, Disjoint D E ∧ (D ∪ E = U ∨ D ∪ E = V) ∧
        extendsBin v w D ∧ extendsBin v w E := by
  have d : Disjoint A B := by decide +kernel
  have h : A ∪ B = univ := by decide +kernel
  refine ⟨price p,price q,A,B,d,h,screenP,screenQ,
    epmms_two_low_packing _ _ _ _ _ _ _ d h screenP screenQ,?_⟩
  rintro ⟨D,E,dj,z,f,g⟩
  have r := noSplit _ z D (mem_powerset.mpr subset_union_left) (toUsable f)
  rw [union_sdiff_cancel_left dj] at r
  exact r (toUsable g)
