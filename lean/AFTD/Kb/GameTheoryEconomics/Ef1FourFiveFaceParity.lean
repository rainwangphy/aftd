import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights

/-!
# ef1_four_five_face_parity

Topic: fair_division   Node: 996dfa288365

Provenance: helper lemma. IN-3257 for OP-4560, Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves existence for three agents. Step toward ef1_four_vacancy_second_round and ef1_arbitrary_valuations_four_agents. Uses ef1_four_six_axis_parity and the boundary identity for the weights from ef1_four_two_erasure_flags.

Let n be natural. Use full and partial words on n+7 positions with four letters and simultaneous translations as in ef1_four_six_axis_parity. Take equivariant slot colors L and U on live partial words. Assign a bit h(F,S) to any full word F and any set S of positions, invariant when translating F. There is a partial word p with exactly six holes T and a position labeled zero, such that for every choice G of a second letter at each position there is a completion F of p of nonzero EfCycle coefficient on T with F and G differing at every hole. Over the 64 independent choices between F and G at the six holes, sum modulo two the number of erasure orders of T with both rainbow tests (L on steps zero through three and U on steps three through six), plus the six bits h(Q,T minus i) for each resulting word Q, one for each i in T. This corrected sum is odd. In particular no consistent assignment on all five-position faces can cancel the parity on every such product.
-/

namespace EfSixFace
open EfTests EfParent EfBox EfCycle Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {n : ℕ}

abbrev Rule (n : ℕ) := Pos n → Finset (Item n) → Bit
def facet (h : Rule n) (F : Pos n) (T : Finset (Item n)) : Bit :=
  ∑ i ∈ T, h F (T.erase i)

def correction (h : Rule n) (p : B n) (F : Pos n) : Bit :=
  if mark F (holes p) = p then facet h F (holes p) else 0

lemma by_item (h : Rule n) (F : Pos n) (i : Item n) :
    (∑ T : Finset (Item n), if i ∈ T then
      EfTests.weight F T * h F (T.erase i) else 0) =
    ∑ S : Finset (Item n), if i ∉ S then EfTests.weight F (insert i S) * h F S else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun T _ => T.erase i)
  · intro T _
    simp
  · intro T ht S hs eq
    rw [← insert_erase (mem_filter.mp ht).2,eq,insert_erase (mem_filter.mp hs).2]
  · intro S hs
    exact ⟨insert i S, by simp, erase_insert (mem_filter.mp hs).2⟩
  · intro T ht
    rw [insert_erase (mem_filter.mp ht).2]

lemma vanish (h : Rule n) (F : Pos n) :
    (∑ T, EfTests.weight F T * facet h F T) = 0 := by
  have exp (T : Finset (Item n)) : EfTests.weight F T * facet h F T =
      ∑ i, if i ∈ T then EfTests.weight F T * h F (T.erase i) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,facet,mul_sum]
  simp_rw [exp]
  rw [sum_comm]
  simp_rw [by_item h F]
  rw [sum_comm]
  refine sum_eq_zero fun T _ => ?_
  by_cases hs : T.card ≤ 5
  · have h0 (i : Item n) :
        (if i ∉ T then EfTests.weight F (insert i T) * h F T else 0) =
        EfTests.weight F (insert i T) * h F T := by
      by_cases hi : i ∈ T
      · simp [hi,insert_eq_of_mem hi,EfTests.weight,show T.card ≠ 6 by omega]
      simp [hi]
    simp_rw [h0]
    rw [← sum_mul, weight_tail F T hs,zero_mul]
  · apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ T
    · simp [hi]
    have hc : (insert i T).card ≠ 6 := by rw [card_insert_of_notMem hi]; omega
    simp [EfTests.weight,hc]

lemma slice (h : Rule n) (F : Pos n) :
    (∑ p, gate p * (coeff F (holes p) * correction h p F)) =
    ∑ T, if F (anchor T) = 0 then EfTests.weight F T * facet h F T else 0 := by
  have step (T : Finset (Item n)) :
      (∑ p, if holes p = T then gate p * (coeff F (holes p) * correction h p F) else 0) =
      if F (anchor T) = 0 then EfTests.weight F T * facet h F T else 0 := by
    rw [sum_eq_single (mark F T)]
    · simp only [gate,correction,holes_mark,↓reduceIte]
      by_cases hs : T.card = 6
      · have atT : mark F T (anchor T) = some (F (anchor T)) := if_neg (anchor_out T hs)
        simp [hs,atT,EfTests.weight]
      simp [hs,EfTests.weight]
    · intro p _ ne
      by_cases hp : holes p = T
      · simp [correction,hp,Ne.symm ne]
      simp [hp]
    simp
  simp_rw [← step]
  rw [sum_comm]
  simp

lemma zero (h : Rule n) (hs : ∀ g F T, h (move g ∘ F) T = h F T) :
    (∑ p, gate p * ∑ F, coeff F (holes p) * correction h p F) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [slice]
  rw [sum_comm]
  have changePin (T : Finset (Item n)) :
      (∑ F, if F (anchor T) = 0 then EfTests.weight F T * facet h F T else 0) =
      ∑ F, if F 0 = 0 then EfTests.weight F T * facet h F T else 0 := by
    apply repin (anchor T) 0 (fun F => EfTests.weight F T * facet h F T)
    intro g F
    simp only [facet,weight_shift,hs]
  simp_rw [changePin]
  rw [sum_comm]
  simp only [sum_ite_irrel,vanish,sum_const_zero,ite_self]

end EfSixFace

open EfTests EfBox EfCycle EfParent Finset in
theorem ef1_four_five_face_parity {n : ℕ} (L U : B n → Col)
    (l : Paints L) (u : Paints U)
    (h : Pos n → Finset (Item n) → Bit) (hs : ∀ g F T, h (move g ∘ F) T = h F T) :
    ∃ p : B n, (holes p).card = 6 ∧ (∃ j, p j = some 0) ∧
      ∀ G : Pos n, ∃ F : Pos n, mark F (holes p) = p ∧ coeff F (holes p) ≠ 0 ∧
        (∀ i ∈ holes p, F i ≠ G i) ∧
        cube (holes p) (fun Q => sumSteps L U p Q +
          ∑ i ∈ holes p, h Q ((holes p).erase i)) F G ≠ 0 := by
  let A (p : B n) (Q : Pos n) := sumSteps L U p Q + EfSixFace.correction h p Q
  have eq : (∑ p, gate p * ∑ Q, coeff Q (holes p) * A p Q) = 1 := by
    simp only [A,mul_add,sum_add_distrib,parent_sum l u,EfSixFace.zero h hs,add_zero]
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne eq one_ne_zero)
  obtain ⟨hg,hf⟩ := mul_ne_zero_iff.mp hp
  have good : (holes p).card = 6 ∧ p (anchor (holes p)) = some 0 := by
    by_contra bad
    exact hg (if_neg bad)
  refine ⟨p,good.1,⟨anchor (holes p),good.2⟩,fun G => ?_⟩
  rw [← anchored (holes p) (A p) G] at hf
  obtain ⟨F,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨cf,odd⟩ := mul_ne_zero_iff.mp nz
  have outside (R : Finset (Item n)) (hr : R ∈ (holes p).powerset) :
      mark (patch F G R) (holes p) = mark F (holes p) := by
    funext i
    by_cases hi : i ∈ holes p
    · simp [mark,hi]
    have out : i ∉ R := fun v => hi (mem_powerset.mp hr v)
    simp [mark,hi,patch,out]
  have parent : mark F (holes p) = p := by
    by_contra bad
    have plain : cube (holes p) (A p) F G = cube (holes p) (sumSteps L U p) F G := by
      apply sum_congr rfl
      intro R hr
      simp only [A,EfSixFace.correction,outside R hr,if_neg bad,add_zero]
    rw [plain] at odd
    exact bad (cube_parent odd)
  refine ⟨F,parent,cf,changed odd,?_⟩
  intro contra
  apply odd
  refine Eq.trans ?_ contra
  unfold cube
  apply sum_congr rfl
  intro R hr
  simp only [A,EfSixFace.correction,EfSixFace.facet,outside R hr,parent,if_true]
