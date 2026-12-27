import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_two_unsupported_items

Topic: fair_division   Node: 694da918f8a8

Provenance: original. Related work: OP-13, arXiv:1807.10684. Strengthens the failure of weighted support for EF1 from arXiv:2607.17811, Theorem 4.3 in the presence of integral efficiency. Search 83225, exact checks 83229, 83231 and 83232, short certificate 83234.

There exists a table v of real additive values for three agents on seven items, indexed starting at zero, satisfying all three properties simultaneously. Each item has strictly positive value for every agent or strictly negative value for every agent. There exists a complete EF1 Pareto-optimal allocation assigning each item other than 2 and 5 to a maximizer of its value. For every complete EF1 Pareto-optimal allocation A, for every vector of strictly positive agent weights w, and for every item t, there are an item x different from t and an agent i whose value for x times its own weight strictly exceeds the value for x of its assigned owner in A times that owner’s weight. Pareto optimality uses all seven items in complete integral assignments. EF1 permits deleting one item from either compared bundle.
-/

set_option maxHeartbeats 2400000
namespace MannaUnsupported
open Finset MixedManna MannaSplit
abbrev I := Fin 3
abbrev G := Fin 7
abbrev Alloc := G → I
def u : I → G → ℤ :=
  ![![149,-319,87,-18,17,15,-206],![111,-88,87,-23,23,23,-91],![149,-88,88,-19,21,21,-88]]
noncomputable def v (i : I) (x : G) : ℝ := u i x
def e : Alloc := ![2,2,0,0,1,2,2]
def z (A : Alloc) (i : I) : ℤ := ∑ x ∈ allocation_bundle A i, u i x
def bad (A : Alloc) (i j : I) : Prop :=
  z A i < ∑ x ∈ allocation_bundle A j, u i x ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, u i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, u i y
def better (A B : Alloc) := (∀ i, z A i ≤ z B i) ∧ ∃ i, z A i < z B i

theorem castZ (A : Alloc) (i : I) : value v A i i = (z A i : ℝ) := by
  simp only [v,value,z,Int.cast_sum]
theorem vf (X : Alloc) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

def pair (A : Alloc) (t x : G) (i : I) (y : G) (j : I) :=
  A x = i ∧ A y = j ∧ x ≠ t ∧ y ≠ t

def clash (A : Alloc) (t : G) :=
  pair A t 0 1 1 1 ∨ pair A t 0 2 2 0 ∨ pair A t 0 2 4 0 ∨
  pair A t 0 2 5 0 ∨ pair A t 0 1 6 1 ∨ pair A t 1 1 2 1 ∨
  pair A t 1 2 3 1 ∨ pair A t 1 2 5 2 ∨ pair A t 2 2 3 2 ∨
  pair A t 2 2 5 0 ∨ pair A t 2 1 6 1 ∨ pair A t 3 1 6 2 ∨
  pair A t 4 2 6 2

def block (A : Alloc) := ¬ better e A ∧
  (bad A 0 1 ∨ bad A 0 2 ∨ bad A 1 0 ∨ bad A 1 2 ∨ bad A 2 0 ∨ bad A 2 1 ∨
   better A ![2,2,1,0,2,2,2] ∨ better A ![2,2,2,0,1,1,2] ∨
   better A ![2,2,2,2,1,1,2] ∨ better A ![2,2,2,2,1,2,2] ∨
   better A ![2,2,0,0,2,2,2] ∨ better A ![2,2,2,0,1,2,2] ∨
   better A ![2,2,1,2,0,1,0] ∨ ∀ t, clash A t)

set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem check00 : ∀ j k l m n : I, block ![0,0,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check01 : ∀ j k l m n : I, block ![0,1,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check02 : ∀ j k l m n : I, block ![0,2,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check10 : ∀ j k l m n : I, block ![1,0,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check11 : ∀ j k l m n : I, block ![1,1,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check12 : ∀ j k l m n : I, block ![1,2,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check20 : ∀ j k l m n : I, block ![2,0,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check21 : ∀ j k l m n : I, block ![2,1,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check22 : ∀ j k l m n : I, block ![2,2,j,k,l,m,n] := by
  unfold block bad better clash pair
  decide +kernel

theorem check (A : Alloc) : block A := by
  have eq : ![A 0,A 1,A 2,A 3,A 4,A 5,A 6] = A := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  generalize A 0 = i
  generalize A 1 = j
  fin_cases i <;> fin_cases j
  · exact check00 _ _ _ _ _
  · exact check01 _ _ _ _ _
  · exact check02 _ _ _ _ _
  · exact check10 _ _ _ _ _
  · exact check11 _ _ _ _ _
  · exact check12 _ _ _ _ _
  · exact check20 _ _ _ _ _
  · exact check21 _ _ _ _ _
  exact check22 _ _ _ _ _

theorem necessary (A : Alloc) (hf : fair v A) (hp : efficient v A) : ∀ t, clash A t := by
  have no (i j : I) (f : bad A i j) : False := by
    have p := (vf A i j).mp f
    rcases hf i j with h|⟨x,hx,h⟩
    · exact p.1.not_ge h
    exact (p.2 x hx).not_ge h
  have safe (B : Alloc) (h : better A B) : False := by
    apply hp
    refine ⟨B,?_⟩
    simpa only [better,castZ,Int.cast_le,Int.cast_lt] using h
  rcases (check A).2 with f|f|f|f|f|f|f|f|f|f|f|f|f|f
  all_goals first | exact f | exact (no _ _ f).elim | exact (safe _ f).elim

theorem obstruction (A : Alloc) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (t : G) (hc : clash A t) :
    ∃ x, x ≠ t ∧ ∃ i, w (A x) * v (A x) x < w i * v i x := by
  by_contra! h
  have both {x y : G} {i j : I} (k : pair A t x i y j) (r s : I) :
      w r * v r x ≤ w i * v i x ∧ w s * v s y ≤ w j * v j y := by
    obtain ⟨ex,ey,hx,hy⟩ := k
    constructor
    · simpa only [ex] using h x hx r
    simpa only [ey] using h y hy s
  have a00 : v 0 0 = (149 : ℝ) := by change ((149 : ℤ) : ℝ) = _; norm_num
  have a02 : v 0 2 = (87 : ℝ) := by change ((87 : ℤ) : ℝ) = _; norm_num
  have a03 : v 0 3 = (-18 : ℝ) := by change ((-18 : ℤ) : ℝ) = _; norm_num
  have a04 : v 0 4 = (17 : ℝ) := by change ((17 : ℤ) : ℝ) = _; norm_num
  have a05 : v 0 5 = (15 : ℝ) := by change ((15 : ℤ) : ℝ) = _; norm_num
  have a10 : v 1 0 = (111 : ℝ) := by change ((111 : ℤ) : ℝ) = _; norm_num
  have a11 : v 1 1 = (-88 : ℝ) := by change ((-88 : ℤ) : ℝ) = _; norm_num
  have a12 : v 1 2 = (87 : ℝ) := by change ((87 : ℤ) : ℝ) = _; norm_num
  have a13 : v 1 3 = (-23 : ℝ) := by change ((-23 : ℤ) : ℝ) = _; norm_num
  have a14 : v 1 4 = (23 : ℝ) := by change ((23 : ℤ) : ℝ) = _; norm_num
  have a15 : v 1 5 = (23 : ℝ) := by change ((23 : ℤ) : ℝ) = _; norm_num
  have a16 : v 1 6 = (-91 : ℝ) := by change ((-91 : ℤ) : ℝ) = _; norm_num
  have a20 : v 2 0 = (149 : ℝ) := by change ((149 : ℤ) : ℝ) = _; norm_num
  have a21 : v 2 1 = (-88 : ℝ) := by change ((-88 : ℤ) : ℝ) = _; norm_num
  have a22 : v 2 2 = (88 : ℝ) := by change ((88 : ℤ) : ℝ) = _; norm_num
  have a23 : v 2 3 = (-19 : ℝ) := by change ((-19 : ℤ) : ℝ) = _; norm_num
  have a24 : v 2 4 = (21 : ℝ) := by change ((21 : ℤ) : ℝ) = _; norm_num
  have a25 : v 2 5 = (21 : ℝ) := by change ((21 : ℤ) : ℝ) = _; norm_num
  have a26 : v 2 6 = (-88 : ℝ) := by change ((-88 : ℤ) : ℝ) = _; norm_num
  rcases hc with k|k|k|k|k|k|k|k|k|k|k|k|k
  · have q := both k 2 2
    simp only [a20,a10,a21,a11] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 0 2
    simp only [a00,a20,a22,a02] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 0 2
    simp only [a00,a20,a24,a04] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 0 2
    simp only [a00,a20,a25,a05] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 2 2
    simp only [a20,a10,a26,a16] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 2 2
    simp only [a21,a11,a22,a12] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 1 2
    simp only [a11,a21,a23,a13] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 1 1
    simp only [a11,a21,a15,a25] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 0 0
    simp only [a02,a22,a03,a23] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 0 2
    simp only [a02,a22,a25,a05] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 2 2
    simp only [a22,a12,a26,a16] at q
    linarith only [q.1,q.2,hw 2]
  · have q := both k 2 1
    simp only [a23,a13,a16,a26] at q
    linarith only [q.1,q.2,hw 2]
  have q := both k 1 1
  simp only [a14,a24,a16,a26] at q
  linarith only [q.1,q.2,hw 2]

theorem signs : ∀ x, (∀ i, 0 < v i x) ∨ (∀ i, v i x < 0) := by
  have hs : ∀ x, (∀ i, 0 < u i x) ∨ (∀ i, u i x < 0) := by decide +kernel
  intro x
  unfold v
  rcases hs x with h|h
  · left
    intro i
    exact_mod_cast h i
  right
  intro i
  exact_mod_cast h i

theorem witness : fair v e ∧ efficient v e ∧
    ∀ x, x ≠ 2 → x ≠ 5 → ∀ i, v i x ≤ v (e x) x := by
  have ok : ∀ i j, ¬ bad e i j := by
    unfold bad
    decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_contra! h
    exact ok i j ((vf e i j).mpr h)
  · rintro ⟨B,h⟩
    apply (check B).1
    simpa only [better,castZ,Int.cast_le,Int.cast_lt] using h
  simp only [v,Int.cast_le]
  decide +kernel

end MannaUnsupported
open MannaUnsupported

theorem mixed_manna_two_unsupported_items :
    ∃ v : Fin 3 → Fin 7 → ℝ,
      (∀ x, (∀ i, 0 < v i x) ∨ (∀ i, v i x < 0)) ∧
      (∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A ∧
        ∀ x, x ≠ 2 → x ≠ 5 → ∀ i, v i x ≤ v (A x) x) ∧
      ∀ A, MixedManna.fair v A → MixedManna.efficient v A →
        ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → ∀ t : Fin 7,
          ∃ x, x ≠ t ∧ ∃ i, w (A x) * v (A x) x < w i * v i x := by
  refine ⟨v,signs,⟨e,witness⟩,?_⟩
  intro A hf hp w hw t
  exact obstruction A w hw t (necessary A hf hp t)
