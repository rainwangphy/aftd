import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_six_axis_parity

Topic: fair_division   Node: 077ed5d2b0dd

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. A localization of the two-block parity method from ef1_four_two_erasure_flags. The corresponding finite test is ef1_six_parity. Experiments 87214, 87222, 87274, 87275 and 87276.

For any natural n, let L and U be equivariant slot colorings of partial assignments of n+7 items to four slots. Equivariance means that translating every filled slot by the same element of the four-element group translates the color whenever at least one entry is filled. There exists one partial assignment p with exactly six holes and at least one item assigned slot zero, with the following property. For every assignment G of a desired center slot to each item there is a full assignment F extending p with nonzero EfCycle coefficient on the six holes and with F i different from G i at each hole i. Consider all 64 independent choices between F i and G i at these six holes, keeping the other entries of F unchanged. Count all pairs of a resulting assignment and an erasure ordering of the six holes such that the L colors at zero through three erasures are all different and the U colors at three through six erasures are all different. This number is odd. Equivalently the EfParent cube of sumSteps at F,G is nonzero modulo two.
-/

namespace EfParent
open EfTests EfBox EfCycle Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {n : ℕ}

def holes (p : B n) : Finset (Item n) := univ.filter fun i => p i = none

lemma holes_mark (F : Pos n) (T : Finset (Item n)) : holes (mark F T) = T := by
  ext i
  by_cases h : i ∈ T <;> simp [holes,mark,h]

def kernel (L U : B n → Col) (p : B n) (F : Pos n) (a b c d e f : Item n) : Bit :=
  if mark F {f,e,d,c,b,a} = p then lowerStep L F a b c * upper U F a b c d e f else 0

def sumSteps (L U : B n → Col) (p : B n) (F : Pos n) : Bit :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, kernel L U p F a b c d e f

/-- Every ordering of the same six items uses the same pin. -/
noncomputable def anchor (T : Finset (Item n)) : Item n :=
  if h : T.card = 6 then Classical.choose (fresh T h.le) else 0

lemma anchor_out (T : Finset (Item n)) (h : T.card = 6) : anchor T ∉ T := by
  rw [anchor,dif_pos h]
  exact Classical.choose_spec (fresh T h.le)

noncomputable def gate (p : B n) : Bit :=
  if (holes p).card = 6 ∧ p (anchor (holes p)) = some 0 then 1 else 0

lemma slot_shift {L U : B n → Col} (l : Paints L) (u : Paints U)
    (a b c d e f : Item n) (g : Col) (F : Pos n) :
    slot (both L U) a b c d e f (move g ∘ F) = slot (both L U) a b c d e f F := by
  change lowerStep L (move g ∘ F) a b c * upper U (move g ∘ F) a b c d e f *
      EfTests.weight (move g ∘ F) {f,e,d,c,b,a} =
    lowerStep L F a b c * upper U F a b c d e f * EfTests.weight F {f,e,d,c,b,a}
  rw [step_shift l,upper_shift u,weight_shift]

/-- Only the parent obtained by erasing this tuple contributes.
Its anchor survives all six erasures when the weight is live. -/
lemma slice_sum (L U : B n → Col) (F : Pos n) (a b c d e f : Item n) :
    (∑ p, gate p * (coeff F (holes p) * kernel L U p F a b c d e f)) =
      if F (anchor {f,e,d,c,b,a}) = 0 then slot (both L U) a b c d e f F else 0 := by
  let T : Finset (Item n) := {f,e,d,c,b,a}
  rw [sum_eq_single (mark F T)]
  · rw [kernel,if_pos (show mark F {f,e,d,c,b,a} = mark F T from rfl),gate,holes_mark]
    change (if T.card = 6 ∧ mark F T (anchor T) = some 0 then (1 : Bit) else 0) *
        (coeff F T * (lowerStep L F a b c * upper U F a b c d e f)) =
      if F (anchor T) = 0 then
        lowerStep L F a b c * upper U F a b c d e f * EfTests.weight F T else 0
    by_cases h : T.card = 6
    · have he : mark F T (anchor T) = some (F (anchor T)) := if_neg (anchor_out T h)
      rw [he]
      by_cases hz : F (anchor T) = 0 <;> simp [h,hz,EfTests.weight,mul_comm]
    simp [h,EfTests.weight]
  · intro p _ hp
    rw [kernel,if_neg (Ne.symm hp),mul_zero,mul_zero]
  simp

lemma tuple_sum {L U : B n → Col} (l : Paints L) (u : Paints U)
    (a b c d e f : Item n) :
    (∑ F, ∑ p, gate p * (coeff F (holes p) * kernel L U p F a b c d e f)) =
      mass (both L U) a b c d e f := by
  rw [mass,repin 0 (anchor {f,e,d,c,b,a}) (slot (both L U) a b c d e f)
    (slot_shift l u a b c d e f),pin]
  exact sum_congr rfl fun F _ => slice_sum L U F a b c d e f

lemma sum_six_comm {α : Type} [Fintype α] (h : α → Six (Item n)) :
    (∑ x, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, h x a b c d e f) =
     ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ x, h x a b c d e f := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]

/-- Group the global degree by the terminal partial board. Its gate
and the weight of a completion no longer depend on the erasure order. -/
theorem parent_sum {L U : B n → Col} (l : Paints L) (u : Paints U) :
    (∑ p, gate p * ∑ F, coeff F (holes p) * sumSteps L U p F) = 1 := by
  let h (F : Pos n) (p : B n) (a b c d e f : Item n) :=
    gate p * (coeff F (holes p) * kernel L U p F a b c d e f)
  calc
    _ = ∑ F, ∑ p, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, h F p a b c d e f := by
      simp only [sumSteps,mul_sum,h]
      rw [sum_comm]
    _ = ∑ F, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ p, h F p a b c d e f :=
      sum_congr rfl fun F _ => sum_six_comm (n := n) (h F)
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ F, ∑ p, h F p a b c d e f :=
      sum_six_comm (n := n) (α := Pos n) (fun F a b c d e f => ∑ p, h F p a b c d e f)
    _ = total (both L U) := by
      unfold total
      refine sum_congr rfl fun a _ => ?_
      refine sum_congr rfl fun b _ => ?_
      refine sum_congr rfl fun c _ => ?_
      refine sum_congr rfl fun d _ => ?_
      refine sum_congr rfl fun e _ => ?_
      exact sum_congr rfl fun f _ => tuple_sum l u a b c d e f
    _ = 1 := evaluate l u

end EfParent

open EfTests EfBox EfCycle EfParent Finset in
theorem ef1_four_local_parent_degree {n : ℕ} (L U : B n → Col)
    (l : Paints L) (u : Paints U) :
    ∃ p : B n, (holes p).card = 6 ∧ (∃ j, p j = some 0) ∧
      (∑ F, coeff F (holes p) * sumSteps L U p F) ≠ 0 := by
  have nz : (∑ p, gate p * ∑ F, coeff F (holes p) * sumSteps L U p F) ≠ 0 := by
    rw [parent_sum l u]
    exact one_ne_zero
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨hg,hf⟩ := mul_ne_zero_iff.mp hp
  have good : (holes p).card = 6 ∧ p (anchor (holes p)) = some 0 := by
    by_contra bad
    exact hg (if_neg bad)
  exact ⟨p,good.1,⟨anchor (holes p),good.2⟩,hf⟩


namespace EfParent
open EfTests EfBox EfCycle Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {n : ℕ}

/-- Independently replace the colors at the positions in R by the centers of their stars. -/
def patch (F G : Pos n) (R : Finset (Item n)) : Pos n :=
  fun j => if j ∈ R then G j else F j

def cube (T : Finset (Item n)) (h : Pos n → Bit) (F G : Pos n) :=
  ∑ R ∈ T.powerset, h (patch F G R)

lemma patched (F G : Pos n) {R : Finset (Item n)} {i : Item n}
    (hi : i ∈ R) (x : Col) : patch (Function.update F i x) G R = patch F G R := by
  funext j
  by_cases e : j = i
  · subst j
    simp [patch,hi]
  simp [patch,e]

lemma anchored (T : Finset (Item n)) (h : Pos n → Bit) (G : Pos n) :
    (∑ F, coeff F T * cube T h F G) = ∑ F, coeff F T * h F := by
  simp only [cube,Finset.mul_sum]
  rw [sum_comm]
  rw [sum_eq_single (∅ : Finset (Item n))]
  · have e (F : Pos n) : patch F G ∅ = F := by ext j; simp [patch]
    simp only [e]
  · intro R hR ne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    apply lineCancel i
    intro F
    simp only [patched _ G hi, ← Finset.sum_mul,
      lineSum F T i (mem_powerset.mp hR hi),zero_mul]
  · intro no
    exact absurd (mem_powerset.mpr (empty_subset T)) no

lemma changed {T : Finset (Item n)} {h : Pos n → Bit} {F G : Pos n}
    (nz : cube T h F G ≠ 0) (i : Item n) (hi : i ∈ T) : F i ≠ G i := by
  intro eq
  have same (R : Finset (Item n)) : patch F G (insert i R) = patch F G R := by
    funext j
    by_cases e : j = i
    · subst j
      simp [patch,eq]
    simp [patch,e]
  apply nz
  unfold cube
  conv_lhs => rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i T)]
  simp only [same,twice]

lemma cube_parent {p : B n} {F G : Pos n} {L U : B n → Col}
    (nz : cube (holes p) (sumSteps L U p) F G ≠ 0) : mark F (holes p) = p := by
  unfold cube at nz
  obtain ⟨R,hR,hr⟩ := exists_ne_zero_of_sum_ne_zero nz
  unfold sumSteps at hr
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero he
  have eq : mark (patch F G R) {f,e,d,c,b,a} = p := by
    by_contra no
    exact hf (if_neg no)
  have ht : holes p = {f,e,d,c,b,a} :=
    (congrArg holes eq.symm).trans (holes_mark _ _)
  have outside : mark F (holes p) = mark (patch F G R) (holes p) := by
    funext i
    by_cases hi : i ∈ holes p
    · simp only [mark,if_pos hi]
    have out : i ∉ R := fun u => hi (mem_powerset.mp hR u)
    simp only [mark,if_neg hi,patch,if_neg out]
  rw [outside,ht]
  exact eq

end EfParent

open EfTests EfBox EfCycle EfParent in
theorem ef1_four_six_axis_parity {n : ℕ} (L U : B n → Col)
    (l : Paints L) (u : Paints U) :
    ∃ p : B n, (holes p).card = 6 ∧ (∃ j, p j = some 0) ∧
      ∀ G : Pos n, ∃ F : Pos n, mark F (holes p) = p ∧ coeff F (holes p) ≠ 0 ∧
        (∀ i ∈ holes p, F i ≠ G i) ∧ cube (holes p) (sumSteps L U p) F G ≠ 0 := by
  obtain ⟨p,size,zero,nz⟩ := ef1_four_local_parent_degree L U l u
  refine ⟨p,size,zero,fun G => ?_⟩
  rw [← anchored (holes p) (sumSteps L U p) G] at nz
  obtain ⟨F,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨weight,nonzero⟩ := mul_ne_zero_iff.mp h
  exact ⟨F,cube_parent nonzero,weight,changed nonzero,nonzero⟩
