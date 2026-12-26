import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsEssentialMixed
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnEssential
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison

/-!
# epmms_essential_single_bid

Topic: fair_division   Node: 49104fd0f29d

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

At an ordered extremal missing turn, let A inside H be approved by either voter and consider any D inside the remaining H goods leaving one good g. For a strictly cheaper j in Y, if two bare companions cannot attack D after adding j, the remaining companion including j must cost more than D plus twice j. A sufficient test for each bare companion compares subsets of its union with D to the price of D.
-/

set_option maxHeartbeats 2600000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint E3130.Sieve
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b : Fin 4} {v : Fin m → ℝ}
  {A B D E P Q R X Y : Goods m} {g j : Fin m}

def protects (v : Fin m → ℝ) (D E : Goods m) (j : Fin m) : Prop :=
  ∀ K ⊆ D ∪ E, worth v D < worth v K → worth v E ≤ worth v K + v j

lemma protects.okay (h : protects v D E j) (jd : j ∉ D) (je : j ∉ E) (dj : Disjoint D E) :
    ok v (insert j D) E := by
  have price : worth v (insert j D) = v j + worth v D := sum_insert jd
  by_contra bad
  obtain ⟨U,s,l,k⟩ := break_ok bad
  let V := (insert j D ∪ E) \ U
  change worth v (insert j D) < worth v V at k
  have find {T : Goods m} (sub : T ⊆ insert j D ∪ E) (jt : j ∈ T)
      (exp : worth v (insert j D) < worth v T) : worth v E ≤ worth v T := by
    have t : T.erase j ⊆ D ∪ E := by
      intro i hi
      obtain ⟨ij,it⟩ := mem_erase.mp hi
      have m0 := sub it
      simp only [mem_union,mem_insert,ij,false_or] at m0 ⊢
      exact m0
    have fee : v j + worth v (T.erase j) = worth v T := add_sum_erase T v jt
    have m0 := h _ t (by linarith only [price,fee,exp])
    linarith only [fee,m0]
  have tot := worth_diff v s
  rw [worth_add _ (disjoint_insert_left.mpr ⟨je,dj⟩)] at tot
  change worth v V + worth v U = _ at tot
  by_cases ju : j ∈ U
  · linarith only [find s ju l,tot,k]
  have jv : j ∈ V := mem_sdiff.mpr ⟨mem_union_left _ (mem_insert_self _ _),ju⟩
  linarith only [find sdiff_subset jv k,tot,l]

lemma singlePrice (nn : ∀ i, 0 ≤ v i) (h : four P Q D R) (jr : j ∈ R)
    (p : protects v D P j) (q : protects v D Q j)
    (cost : worth v R ≤ worth v D + 2 * v j) :
    ∃ z : Fin 4 → Goods m, part z ∧ ∃ k, z k = insert j D ∧ ∀ i, ok v (insert j D) (z i) := by
  have jd := disjoint_right.mp h.bc.ab.cd.bc.dj jr
  have part' : four P Q (insert j D) (R.erase j) := by
    intro i
    have f := h i
    by_cases ij : i = j
    · subst i
      simp only [if_pos jr,if_neg jd] at f
      simp only [mem_insert_self,notMem_erase,if_true,if_false]
      omega
    simp only [mem_insert,mem_erase,ij,ne_eq,not_false_eq_true,false_or,true_and]
    exact f
  have term : worth v (R.erase j) ≤ worth v (insert j D) := by
    have fee : v j + worth v (R.erase j) = worth v R := add_sum_erase _ v jr
    have price : worth v (insert j D) = v j + worth v D := sum_insert jd
    linarith only [fee,price,cost]
  exact bid nn part' term
    (p.okay jd (disjoint_right.mp h.cd.bc.dj jr) h.bc.ab.dj)
    (q.okay jd (disjoint_right.mp h.ab.cd.bc.dj jr) h.ab.bc.ab.dj)

end E3130.Joint

theorem epmms_essential_single_bid {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (r : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X)
    (orda : togetherOrder u a b X Y) (sa : essential u a b X Y) (sb : essential u b a X Y)
    (A B : Goods m) (p : four A B X Y) (aa : takes u a A ∨ takes u b A)
    (g j : Fin m) (gb : g ∈ B) (jy : j ∈ Y) (cheap : u a j < u a g ∨ u b j < u b g)
    (D P Q R : Goods m) (ds : D ⊆ B.erase g) (h : four P Q D R) (jr : j ∈ R)
    (pr : protects (u b) D P j) (qr : protects (u b) D Q j) :
    worth (u b) D + 2 * u b j < worth (u b) R := by
  by_contra! z
  have t : takes u b (insert j D) := singlePrice (hu b) h jr pr qr z
  have sub : insert j D ⊆ Relabel (Equiv.swap g j) B := by
    intro l hl
    rw [upMem]
    rcases mem_insert.mp hl with rfl|k
    · simpa using gb
    obtain ⟨lg,lb⟩ := mem_erase.mp (ds k)
    have lj : l ≠ j := by rintro rfl; exact disjoint_left.mp p.ab.cd.bc.dj lb jy
    rw [Equiv.swap_apply_of_ne_of_ne lg lj]
    exact lb
  have take := epmms_takes_of_subset u hu b _ _ sub t
  rcases aa with first|second
  · exact (epmms_essential_mixed u hu a b c i e X Y r ma mb orda sa sb A B p first g gb).2
      j (mem_union_right _ jy) cheap take
  have gx := disjoint_left.mp p.ab.bc.dj gb
  have gy := disjoint_left.mp p.ab.cd.bc.dj gb
  have jx := disjoint_right.mp p.bc.ab.cd.bc.dj jy
  have f := fourSwap (g:=g) (h:=j) (by simp [gx,jx]) p.cd
  rw [sameSet (g:=g) (h:=j) (A:=A)
    (by simp [disjoint_right.mp p.dj gb,disjoint_right.mp p.cd.bc.dj jy])] at f
  exact ((sb g (by simp [gx,gy])).2.2.1 j jy cheap.symm).2 ⟨_,_,f.cd,second,take⟩
