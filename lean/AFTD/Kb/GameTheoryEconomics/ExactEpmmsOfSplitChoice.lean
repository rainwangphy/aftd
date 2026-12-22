import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.G

/-!
# exact_epmms_of_split_choice

Topic: fair_division   Node: a2154c52c2c2

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515 Section 6. Proposed approach via the split condition, motivated by arXiv:2612.28336 Lemmas 2.2 and 3.2.

For any positive number of voters with nonnegative additive utilities, splitChoice implies an exact EPMMS allocation. Fix any proper set S of voters and an outside voter i who gets the remainder, with all other outsiders getting empty bundles. Suppose S each receive an accepted bundle. For every j in S split the union of the remainder and j's bundle arbitrarily. The condition is that one piece can be the entire new remainder for i after reassigning acceptable bundles to S.
-/

set_option maxHeartbeats 2500000
open E3130 Finset
namespace E3130.Remain
variable {n m : ℕ}

def pack (u : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (x : Fin n → Goods m) :=
  part x ∧ (∀ j ∈ S, takes u j (x j)) ∧ ∀ j, j ≠ i → j ∉ S → x j = ∅

def free (u : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (i : Fin n) (B : Goods m) :=
  ∃ y, pack u S i y ∧ y i = B

def splitChoice (u : Fin n → Fin m → ℝ) :=
  ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
    ∀ x, pack u S i x → ∀ j ∈ S, ∀ B ⊆ x i ∪ x j,
      free u S i B ∨ free u S i ((x i ∪ x j) \ B)

lemma maximum (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (h : splitChoice u) (S : Finset (Fin n)) (i : Fin n) (ni : i ∉ S)
    (init : ∃ x, pack u S i x) :
    ∃ y, pack u S i y ∧ ∀ j, ok (u i) (y i) (y j) := by
  classical
  let A := univ.filter (pack u S i)
  have ne : A.Nonempty := by
    obtain ⟨x,hx⟩ := init
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image A (fun x => worth (u i) (x i)) ne
  have xp := (mem_filter.mp hx).2
  have le (B) (hb : free u S i B) : worth (u i) B ≤ worth (u i) (x i) := by
    obtain ⟨y,hy,rfl⟩ := hb
    exact mx y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  refine ⟨x,xp,fun j => ?_⟩
  by_cases ji : j = i
  · subst j
    exact own _ (hu i) _
  by_cases js : j ∈ S
  · unfold ok pairwise_maximin_share
    have : Nonempty {B : Goods m // B ⊆ x i ∪ x j} := ⟨⟨∅,empty_subset _⟩⟩
    apply ciSup_le
    intro B
    rcases h S i ni x xp j js B.val B.property with left|right
    · exact (min_le_left _ _).trans (le _ left)
    exact (min_le_right _ _).trans (le _ right)
  apply epmms_ok_of_value _ _ _ _ (xp.1.1 i j (Ne.symm ji))
  rw [xp.2.2 _ ji js]
  change (∑ g ∈ (∅ : Goods m), u i g) ≤ ∑ g ∈ x i, u i g
  rw [sum_empty]
  exact sum_nonneg (fun _ _ => hu i _)

lemma assign (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (h : splitChoice u) (S : Finset (Fin n)) (ne : S.Nonempty) :
    ∃ y : Fin n → Goods m, part y ∧ (∀ j ∈ S, takes u j (y j)) ∧
      ∀ j, j ∉ S → y j = ∅ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert i S ni ih =>
    have init : ∃ x, pack u S i x := by
      rcases S.eq_empty_or_nonempty with rfl|sn
      · let x : Fin n → Goods m := fun j => if j = i then univ else ∅
        refine ⟨x,⟨?_,?_⟩,by simp,fun j ji _ => by simp [x,ji]⟩
        · intro a b ab
          by_cases ai : a = i
          · subst a
            simp [x,ab.symm]
          simp [x,ai]
        · apply eq_univ_of_forall
          intro g
          exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [x]⟩
      obtain ⟨x,hx,sx,zero⟩ := ih sn
      exact ⟨x,hx,sx,fun j _ => zero j⟩
    obtain ⟨y,⟨hy,sy,zero⟩,oky⟩ := maximum u hu h S i ni init
    refine ⟨y,hy,?_,fun j n => zero j (fun e => n (by simp [e]))
      (fun js => n (mem_insert_of_mem js))⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|sj
    · exact ⟨y,hy,_,rfl,oky⟩
    exact sy _ sj
end E3130.Remain
open E3130.Remain

theorem exact_epmms_of_split_choice {n m : ℕ} (hn : 0 < n) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (h : splitChoice u) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  obtain ⟨x,hx,sx,_⟩ := E3130.Remain.assign u hu h univ ⟨⟨0,hn⟩,mem_univ _⟩
  exact epmms_equiv_of_takes u x hx (Equiv.refl _) (fun j => sx j (mem_univ _))
