import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# mixed_manna_unrestricted_gain_obstruction

Topic: fair_division   Node: de1907b51907

Provenance: original. Related work: IN-3546, OP-13. Experiments 95328 and 95332. A limit of the common priority order in mixed_manna_gain_order_iff on the mixed additive question of arXiv:1807.10684 §4. The nonnegative branch has an EF1 Pareto optimum by ef1_po_mixed_manna_nonnegative. The claim concerns simultaneous repair at all unfair efficient starts and does not contradict mixed_manna_gain_selection, which excludes this branch.

For the agent type Fin 3 and the item type Fin 27, there exists an additive valuation profile w : Fin 3 → Fin 27 → ℝ satisfying the following four conditions together, using the predicates of mixed_manna_gain_order_iff. First, w has weakly common signs (MannaCycle.same w). Second, some complete assignment A : Fin 27 → Fin 3 gives each agent i own utility MannaGain.Utility w A i at least 4. Third, there is a complete assignment E that is EF1 (MixedManna.fair w E) and Pareto efficient (MixedManna.efficient w E). Fourth, MannaGain.selectable w is false. Here MannaGain.selectable means one can choose an efficient successor at each unfair efficient assignment, strictly improving the source of a failed EF1 comparison and weakly preserving the third agent, in such a way that every nonempty subfamily has an individual utility threshold crossed upward and never downward.
-/

namespace MannaBands
open MixedManna MannaSplit MannaGain Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
abbrev I := Fin 3
abbrev G := Fin 27
abbrev Q := Fin 20
abbrev Alloc := G → I
def side (g : G) : I := ⟨g.val / 8 % 3, Nat.mod_lt _ (by decide)⟩
def u (i : I) (g : G) : ℤ :=
  if g.val < 24 then
    if i = side g then 1 else if i = side g + 1 then 2 else 0
  else if g.val = 24 + i.val then -30 else 0
noncomputable def v (i : I) (g : G) : ℝ := u i g
def start (i : I) (q : Q) (g : G) : I :=
  let x := if q.val < 18 then 3 - q.val%2 else 19 - q.val
  let y := if q.val < 18 then 0 else 2 * (q.val - 17)
  let z := min 8 (q.val/2)
  if g.val < 24 then
    if side g = i then (if g.val%8 < x then i+1 else i)
    else if side g = i+1 then (if g.val%8 < y then i+1 else i+2)
    else if g.val%8 < z then i else i+2
  else if g.val = 24 + (i+2).val then i+1 else i+2
def weight (i : I) (q : Q) (j : I) : ℤ :=
  if q.val < 18 then (if j = i then 2 else if j = i+1 then 1 else 4)
  else if j = i then 4 else if j = i+1 then 2 else 1
def total (a : Alloc) (i j : I) : ℤ := ∑ g ∈ allocation_bundle a j, u i g
theorem cast (a : Alloc) (i j : I) : value v a i j = (total a i j : ℝ) := by
  simp [value,total,v]

theorem bounds (a : Alloc) (i : I) : total a i i ≤ 24 := by
  have m : ∀ i : I, (∑ g, max (u i g) 0) = 24 := by decide +kernel
  rw [← m i]
  exact (sum_le_sum fun g _ => le_max_left (u i g) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => le_max_right _ _)

theorem entries : ∀ i q, total (start i q) i i = 5 + (q.val : ℤ) ∧
    (∀ j, 4 ≤ total (start i q) j j) ∧
    total (start i q) (i+1) (i+1) + 3 ≤ total (start i q) (i+1) i ∧
    ∀ j k, total (start i q) j j < total (start i q) j k → j = i+1 ∧ k = i := by
  decide +kernel

theorem optimal (i : I) (q : Q) : efficient v (start i q) := by
  have pos : ∀ i q j, 0 < weight i q j := by decide +kernel
  have win : ∀ i q g j,
      weight i q j * u j g ≤ weight i q (start i q g) * u (start i q g) g := by
    decide +kernel
  refine mixed_manna_supported_is_efficient _ _ _
    ⟨fun j => (weight i q j : ℝ),fun j => ?_,fun g j => ?_⟩
  · dsimp only; exact_mod_cast pos i q j
  · dsimp only [v]
    exact_mod_cast win i q g j
theorem only (i : I) (q : Q) (j k : I) :
    fails v (start i q) j k ↔ j = i+1 ∧ k = i := by
  constructor
  · intro h
    apply (entries i q).2.2.2
    have e := h.1
    rw [cast,cast] at e
    exact_mod_cast e
  rintro ⟨hj,hk⟩
  subst j k
  have gap : value v (start i q) (i+1) (i+1) + 3 ≤ value v (start i q) (i+1) i := by
    rw [cast,cast]
    exact_mod_cast (entries i q).2.2.1
  have assigned : ∀ i q g, 0 ≤ u (start i q g) g := by decide +kernel
  have hi : ∀ j g, u j g ≤ 2 := by decide +kernel
  refine ⟨by linarith,fun g hg => ?_⟩
  have top : v (i+1) g ≤ 2 := by unfold v; exact_mod_cast hi (i+1) g
  unfold value at gap
  by_cases h : g ∈ allocation_bundle (start i q) (i+1)
  · have low : 0 ≤ v (i+1) g := by
      have hu := assigned i q g
      rw [(mem_filter.mp h).2] at hu
      unfold v
      exact_mod_cast hu
    rw [← add_sum_erase _ _ h] at gap
    by_cases e : g ∈ allocation_bundle (start i q) i
    · rw [← add_sum_erase _ _ e] at gap
      linarith
    rw [erase_eq_of_notMem e]
    linarith
  · have e := (mem_union.mp hg).resolve_left h
    rw [← add_sum_erase _ _ e] at gap
    rw [erase_eq_of_notMem h]
    linarith

theorem wrong (i : I) (q : Q) : bad v (start i q) := by
  refine ⟨optimal i q,fun h => ?_⟩
  have w := (only i q (i+1) i).mpr ⟨rfl,rfl⟩
  rcases h (i+1) i with z|⟨g,hg,z⟩
  · exact w.1.not_ge z
  exact (w.2 g hg).not_ge z

theorem drop {i : I} {q : Q} {B : Alloc} (m : move v (start i q) B) :
    total B i i < 5 + (q.val : ℤ) := by
  obtain ⟨_,j,k,f,s,w⟩ := m
  obtain ⟨hj,hk⟩ := (only i q j k).mp f
  subst j k
  by_contra! h
  rw [← (entries i q).1] at h
  apply optimal i q
  refine ⟨B,fun l => ?_,i+1,s⟩
  by_cases t : l = i
  · subst l
    rw [cast,cast]
    exact_mod_cast h
  by_cases e : l = i+1
  · subst l; exact s.le
  exact w l e t
end MannaBands
open MannaBands MannaGain MixedManna MannaSplit Finset

theorem mixed_manna_unrestricted_gain_obstruction :
    ∃ w : Fin 3 → Fin 27 → ℝ, MannaCycle.same w ∧
      (∃ A, ∀ i, 4 ≤ Utility w A i) ∧
      (∃ E, fair w E ∧ efficient w E) ∧ ¬ selectable w := by
  classical
  have enough : ∀ j, 4 ≤ Utility v (start 0 0) j := by
    intro j
    rw [Utility,MannaBands.cast]
    exact_mod_cast (entries 0 0).2.1 j
  refine ⟨v,?_,⟨start 0 0,enough⟩,?_,?_⟩
  · refine ⟨fun g => decide (g.val < 24),?_⟩
    have s : ∀ i g, if decide (g.val < 24) then 0 ≤ u i g else u i g ≤ 0 := by
      decide +kernel
    intro i g
    have h := s i g
    unfold v
    split at h <;> rename_i e <;> simp only [e, ↓reduceIte, Bool.false_eq_true] <;>
      exact_mod_cast h
  · obtain ⟨a,_,f,p⟩ := ef1_po_mixed_manna_nonnegative v
      ⟨start 0 0,fun i => le_trans (by norm_num) (enough i)⟩
    refine ⟨a,?_,p⟩
    intro i j
    by_cases hij : i = j
    · subst j; exact Or.inl le_rfl
    rcases f i j with g|⟨x,hx,he⟩
    · exact Or.inl g
    have hx' : x ∉ allocation_bundle a i :=
      fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem hx']⟩
  rintro ⟨F,H,h⟩
  let S := univ.image (fun p : I × Q => start p.1 p.2)
  have mem (i : I) (q : Q) : start i q ∈ S :=
    mem_image.mpr ⟨(i,q),mem_univ _,rfl⟩
  have allbad : ∀ A ∈ S, bad v A := by
    intro A ha
    obtain ⟨⟨i,q⟩,_,rfl⟩ := mem_image.mp ha
    exact wrong i q
  obtain ⟨i,t,⟨A,ha,lo,hi⟩,keep⟩ := h S ⟨_,mem 0 0⟩ allbad
  have low : (4:ℝ) < t := by
    apply lt_of_le_of_lt _ lo
    obtain ⟨⟨j,q⟩,_,rfl⟩ := mem_image.mp ha
    rw [Utility,MannaBands.cast]
    exact_mod_cast (entries j q).2.1 i
  have high : t ≤ (24:ℝ) := by
    apply hi.trans
    rw [Utility,MannaBands.cast]
    exact_mod_cast bounds (F A) i
  have aa : (4:ℤ) < ⌈t⌉ := Int.lt_ceil.mpr (by simpa using low)
  have bb : ⌈t⌉ ≤ (24:ℤ) := Int.ceil_le.mpr (by simpa using high)
  let q : Q := ⟨(⌈t⌉-5).toNat,by omega⟩
  have eq : 5 + (q.val : ℤ) = ⌈t⌉ := by dsimp [q]; omega
  have enough' : t ≤ Utility v (start i q) i := by
    rw [Utility,MannaBands.cast,(entries i q).1,eq]
    exact Int.le_ceil t
  have rem := keep _ (mem i q) enough'
  rw [Utility,MannaBands.cast] at rem
  have d := MannaBands.drop (H _ (wrong i q))
  rw [eq] at d
  exact d.not_ge (Int.ceil_le.mpr rem)
