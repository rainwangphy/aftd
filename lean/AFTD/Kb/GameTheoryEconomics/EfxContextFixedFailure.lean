import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparisonExists
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxReleaseContextIff

/-!
# efx_context_fixed_failure

Topic: fair_division   Node: 2a00dfb18447

Provenance: helper lemma. OP-7, IN-4063. Counterexample to the fixed-omission proposal for efx_release_context_iff. Experiments 104335 and 104340, using efx_row_cover. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

On three agents and five goods, take EfxSmall.u with rows (6,5,1,7,3), (5,1,1,3,3) and (5,3,1,3,1). These valuations are strictly positive. For every occupied table X omitting row 0 such that row 0 covers each occupied single deletion with the free pile, there is no score system f with EfxRelease.supports u 0 X f. Here occupied requires partitioning all goods with nonempty mutually EFX regular seats. Support means monotone scores depending only on the seats outside the comparison pair, at least one regular scoring the free pile at least as highly as her seat, and Pareto optimality of regular payments among occupied tables passing that score test.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
open Finset EfxTwin EfxRelease
namespace EfxSmall

def w : Fin 3 → Fin 5 → ℕ :=
  ![![6,5,1,7,3],![5,1,1,3,3],![5,3,1,3,1]]
noncomputable def u (i : Fin 3) (g : Fin 5) : ℝ := w i g

lemma pos (i : Fin 3) (g : Fin 5) : 0 < u i g := by
  unfold u
  exact_mod_cast (show ∀ a b, 0 < w a b by decide +kernel) i g

def tally (f : Fin 5 → Fin 3) (i j : Fin 3) : ℕ :=
  (if f 0 = j then w i 0 else 0) +
  ((if f 1 = j then w i 1 else 0) +
  ((if f 2 = j then w i 2 else 0) +
  ((if f 3 = j then w i 3 else 0) +
   (if f 4 = j then w i 4 else 0))))

def smallCheck (f : Fin 5 → Fin 3) : Prop :=
  (∀ (i : Fin 3) (g : Fin 5), i ≠ f g → tally f i (f g) ≤ tally f i i + w i g) →
    (tally f 1 1 ≤ 5 ∧ tally f 2 2 ≤ 4) ∨ (tally f 1 1 ≤ 4 ∧ tally f 2 2 ≤ 5)

instance (f : Fin 5 → Fin 3) : Decidable (smallCheck f) := by
  unfold smallCheck
  infer_instance

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
lemma checked (f : Fin 5 → Fin 3) : smallCheck f := by
  have all : ∀ a b c d e : Fin 3, smallCheck ![a,b,c,d,e] := by decide +kernel
  have eq : ![f 0,f 1,f 2,f 3,f 4] = f := by
    funext g
    fin_cases g <;> rfl
  simpa only [eq] using all (f 0) (f 1) (f 2) (f 3) (f 4)

lemma tally_eq (f : Fin 5 → Fin 3) (i j : Fin 3) :
    tally f i j = ∑ g ∈ univ.filter (fun g => f g = j), w i g := by
  rw [sum_filter,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl

lemma bounds (X : Table 3 5) (oc : occupied u 0 X) (cl : clear u 0 X (X 0))
    (cap0 : cap u 0 X 0 (X 0)) :
    (EfxRelease.val u 1 (X 1) ≤ 5 ∧ EfxRelease.val u 2 (X 2) ≤ 4) ∨
    (EfxRelease.val u 1 (X 1) ≤ 4 ∧ EfxRelease.val u 2 (X 2) ≤ 5) := by
  choose f hf using oc.1.2
  have bundle (j : Fin 3) : univ.filter (fun g => f g = j) = X j := by
    ext g
    rw [mem_filter]
    constructor
    · rintro ⟨_,eq⟩
      exact eq ▸ hf g
    · intro gj
      refine ⟨mem_univ _,?_⟩
      by_contra ne
      exact disjoint_left.mp (oc.1.1 _ _ ne) (hf g) gj
  have value (i j : Fin 3) : EfxRelease.val u i (X j) = (tally f i j : ℝ) := by
    rw [tally_eq,bundle,Nat.cast_sum]
    rfl
  have fair (i j : Fin 3) (ij : i ≠ j) : EfxTwin.Pass (u i) (X i) (X j) := by
    by_cases hi : i = 0
    · subst i
      exact cap0 j ij.symm
    by_cases hj : j = 0
    · subst j
      exact cl i hi
    exact oc.2.2 i hi j hj
  have tests (i : Fin 3) (g : Fin 5) (ne : i ≠ f g) :
      tally f i (f g) ≤ tally f i i + w i g := by
    have le : EfxRelease.val u i (X (f g)) ≤ EfxRelease.val u i (X i) + u i g := by
      have add : EfxTwin.V (u i) ((X (f g)).erase g) + u i g =
          EfxRelease.val u i (X (f g)) := sum_erase_add _ _ (hf g)
      rw [← add]
      exact add_le_add (fair i (f g) ne g (hf g)) le_rfl
    rw [value,value] at le
    unfold u at le
    exact_mod_cast le
  have result := checked f tests
  simp only [value]
  exact_mod_cast result


def priceN (i : Fin 3) (A : Bag 5) : ℕ := ∑ g ∈ A, w i g

lemma price_cast (i : Fin 3) (A : Bag 5) : EfxRelease.val u i A = (priceN i A : ℝ) := by
  unfold priceN
  rw [Nat.cast_sum]
  rfl

def validN (Y : Table 3 5) : Prop :=
  (∀ i j, i ≠ j → ∀ g ∈ Y i, g ∉ Y j) ∧
  (∀ g, ∃ i, g ∈ Y i) ∧
  (∀ i, i ≠ 0 → ∃ g, g ∈ Y i) ∧
  (∀ i, i ≠ 0 → ∀ j, j ≠ 0 → ∀ g ∈ Y j,
    priceN i ((Y j).erase g) ≤ priceN i (Y i)) ∧
  ∃ i, i ≠ 0 ∧ priceN i (Y i) ≤ priceN i (Y 0)

instance (Y : Table 3 5) : Decidable (validN Y) := by
  unfold validN
  infer_instance

lemma valid_real (Y : Table 3 5) (h : validN Y) :
    occupied u 0 Y ∧ scopeTest (EfxRelease.val u) 0 Y := by
  obtain ⟨dis,cover,nonempty,fair,a,ha,will⟩ := h
  refine ⟨⟨⟨?_,cover⟩,nonempty,?_⟩,a,ha,?_⟩
  · intro i j ij
    apply disjoint_left.mpr
    intro g gi gj
    exact dis i j ij g gi gj
  · intro i hi j hj g gj
    change EfxRelease.val u i ((Y j).erase g) ≤ EfxRelease.val u i (Y i)
    rw [price_cast,price_cast]
    exact_mod_cast fair i hi j hj g gj
  · rw [price_cast,price_cast]
    exact_mod_cast will

def leftTable : Table 3 5 := ![{0},{3,4},{1,2}]
def rightTable : Table 3 5 := ![{0},{2,4},{1,3}]

lemma dom (X : Table 3 5) (oc : occupied u 0 X) (cl : clear u 0 X (X 0))
    (cap0 : cap u 0 X 0 (X 0)) :
    ∃ Y, occupied u 0 Y ∧ scopeTest (EfxRelease.val u) 0 Y ∧ gains u 0 X Y := by
  have both (Y : Table 3 5)
      (one : EfxRelease.val u 1 (X 1) ≤ EfxRelease.val u 1 (Y 1))
      (two : EfxRelease.val u 2 (X 2) ≤ EfxRelease.val u 2 (Y 2)) :
      ∀ i, i ≠ 0 → EfxRelease.val u i (X i) ≤ EfxRelease.val u i (Y i) := by
    intro i hi
    have cases12 : i = 1 ∨ i = 2 := by omega
    rcases cases12 with rfl | rfl
    · exact one
    · exact two
  rcases bounds X oc cl cap0 with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨oy,sy⟩ := valid_real leftTable (by decide +kernel)
    have one : EfxRelease.val u 1 (X 1) < EfxRelease.val u 1 (leftTable 1) := by
      rw [price_cast 1 (leftTable 1),show priceN 1 (leftTable 1) = 6 by decide +kernel]
      exact a.trans_lt (by norm_num)
    have two : EfxRelease.val u 2 (X 2) ≤ EfxRelease.val u 2 (leftTable 2) := by
      rw [price_cast 2 (leftTable 2),show priceN 2 (leftTable 2) = 4 by decide +kernel]
      exact b.trans (by norm_num)
    exact ⟨leftTable,oy,sy,both leftTable one.le two,1,by decide,one⟩
  · obtain ⟨oy,sy⟩ := valid_real rightTable (by decide +kernel)
    have one : EfxRelease.val u 1 (X 1) ≤ EfxRelease.val u 1 (rightTable 1) := by
      rw [price_cast 1 (rightTable 1),show priceN 1 (rightTable 1) = 4 by decide +kernel]
      exact a.trans (by norm_num)
    have two : EfxRelease.val u 2 (X 2) < EfxRelease.val u 2 (rightTable 2) := by
      rw [price_cast 2 (rightTable 2),show priceN 2 (rightTable 2) = 6 by decide +kernel]
      exact b.trans_lt (by norm_num)
    exact ⟨rightTable,oy,sy,both rightTable one two.le,2,by decide,two⟩

end EfxSmall

open Finset EfxTwin EfxRelease

theorem efx_context_fixed_failure :
    let u := EfxSmall.u
    (∀ i g, 0 < u i g) ∧
    ∀ X, occupied u 0 X → cap u 0 X 0 (X 0) → ¬ ∃ f, supports u 0 X f := by
  intro u
  refine ⟨EfxSmall.pos,?_⟩
  intro X oc price supp
  have h := efx_release_context_iff (by decide : 2 ≤ 3) EfxSmall.pos oc
  obtain ⟨Y,oy,sy,g⟩ := EfxSmall.dom X oc (h.2 supp) price
  obtain ⟨Z,op,inc⟩ := EfxRelease.above oy sy
  exact h.1.mp supp Z op (EfxRelease.chain_gain g inc)
