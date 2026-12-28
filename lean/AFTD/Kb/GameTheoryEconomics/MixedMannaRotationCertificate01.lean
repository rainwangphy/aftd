import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_rotation_certificate_01

Topic: fair_division   Node: 0a02bc7a9bc7

Provenance: helper lemma. OP-13, arXiv:1807.10684. IN-3215. Finite certificate for mixed_manna_rotation_loss_family after the single-module timeout. Experiments 86596, 86603.

Use the eight-item affine instance of mixed_manna_rotation_loss_family, with constant welfare and slope calculated at parameter 5. Fix the pivot good at agent 0 and the last two goods at agent 2. For agent 1 as the chore holder and all assignments of the other four items, MannaCost.block holds. Either the constant and slope are bounded by 272 and 50, or the assignment cannot dominate the proposed optimum and has an EF1 failure or admits one of the four displayed improvements.
-/

namespace MannaCost
open Finset MannaCycle MannaSplit MixedManna
abbrev I := Fin 3
abbrev G := Fin 8
abbrev Alloc := G → I


def u : Bool → I → G → ℤ
  | false => ![![330,-116,-1,-1,1,-329,1,1],![300,-58,-20,-20,13,-329,144,144],![330,-58,-16,-16,2,-329,174,174]]
  | true => ![![60,-20,0,0,0,-60,0,0],![54,-10,-4,-4,2,-60,26,26],![60,-10,-3,-3,0,-60,32,32]]
def f : Alloc := ![0,2,0,0,2,0,2,2]
def e : Alloc := ![2,2,0,1,2,2,2,2]
def a : MannaWindow.Corners 8 := fun r s =>
  ![if r then 0 else 2, if s then 1 else 2, 0, 0, 1, 2, 2, 2]
noncomputable def v (s : ℝ) (i : I) (x : G) : ℝ :=
  (u false i x : ℝ) + s * (u true i x : ℝ)
def z (b : Bool) (i : I) (S : Finset G) : ℤ := ∑ x ∈ S, u b i x
def w (b : Bool) (X : Alloc) (i : I) := z b i (allocation_bundle X i)

theorem cv (s : ℝ) (i : I) (S : Finset G) :
    (∑ x ∈ S, v s i x) = (z false i S : ℝ) + s * (z true i S : ℝ) := by
  simp only [v,z,Int.cast_sum,mul_sum,sum_add_distrib]

theorem cw (s : ℝ) (X : Alloc) (i : I) :
    value (v s) X i i = (w false X i : ℝ) + s * (w true X i : ℝ) := cv _ _ _

def bad (X : Alloc) (i j : I) : Prop :=
  (w false X i < z false i (allocation_bundle X j) ∧
   w true X i ≤ z true i (allocation_bundle X j)) ∧
  ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
    z false i ((allocation_bundle X i).erase x) < z false i ((allocation_bundle X j).erase x) ∧
    z true i ((allocation_bundle X i).erase x) ≤ z true i ((allocation_bundle X j).erase x)

def weaker (X : Alloc) : Prop :=
  (∃ i, w false X i < w false e i ∧ w true X i ≤ w true e i) ∨
  (∀ b i, w b X i ≤ w b e i)



def total (b : Bool) (X : Alloc) := w b X 0 + w b X 1 + w b X 2
def improves (X Y : Alloc) : Prop :=
  (∀ b i, w b X i ≤ w b Y i) ∧
  (∃ i, w false X i < w false Y i ∧ w true X i ≤ w true Y i)

def escapes (X : Alloc) : Prop :=
  bad X 1 2 ∨ bad X 0 1 ∨ bad X 2 0 ∨ bad X 1 0 ∨ bad X 0 2 ∨ bad X 2 1 ∨
  improves X f ∨ improves X ![0,1,0,0,0,0,2,2] ∨
  improves X ![0,1,0,0,1,0,2,2] ∨ improves X ![0,2,0,0,0,0,2,2]

def block (X : Alloc) : Prop :=
  (total false X ≤ 272 ∧ total true X ≤ 50) ∨ (weaker X ∧ escapes X)

def ok (x : G) (i : I) : Bool := decide (u false (a false false x) x < u false i x + 30)
end MannaCost

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem mixed_manna_rotation_certificate_01 : ∀ i j y d : Fin 3, MannaCost.block ![0,1,i,j,y,d,2,2] := by
  unfold MannaCost.block MannaCost.weaker MannaCost.escapes MannaCost.improves MannaCost.bad
  decide +kernel
