import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_price_three_pairs

Topic: fair_division   Node: 486f1a985b34

Provenance: helper lemma. OP-13, arXiv:1807.10684. Price window argument, experiments 84414, 84415, 84421.

For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The floors for agents 0, 1 and 2 are their own utilities at 00, 11 and 10 respectively. Assume agent 2 values g positively and c negatively. For each of the three unordered pairs i,j separately there is a Pareto-efficient assignment B meeting the floors such that in every assignment X where the third agent meets its floor, a failure i to j implies that i strictly prefers its own bundle in B to its own bundle in X and a failure j to i implies the corresponding strict preference for j.
-/

set_option maxHeartbeats 2200000
namespace MannaGuards
open MixedManna Finset MannaBoundary MannaCycle MannaSplit MannaWindow
variable {m : ℕ}

def safe (v : Profile m) (q : Levels) (i j k : Agent) (B : Assignment m) :=
  ∀ X, q k ≤ own v k X → fails v X i j → own v i X < own v i B

def region (v : Profile m) (q : Levels) (i j k : Agent) : Prop :=
  ∃ B, efficient v B ∧ (∀ r, q r ≤ own v r B) ∧ safe v q i j k B ∧ safe v q j i k B

def high (v : Profile m) (q : Levels) (i j k : Agent) : Prop :=
  ∃ B, (∀ r, q r ≤ own v r B) ∧ safe v q i j k B

theorem lift (v : Profile m) (q : Levels) (i j k : Agent) (B : Assignment m)
    (hq : ∀ r, q r ≤ own v r B) (hi : safe v q i j k B) (hj : safe v q j i k B) :
    region v q i j k := by
  obtain ⟨C,hc,h⟩ := improve v B
  exact ⟨C,hc,fun r => (hq r).trans (h r),fun X a b => (hi X a b).trans_le (h i),
    fun X a b => (hj X a b).trans_le (h j)⟩

theorem clear (v : Profile m) (q : Levels) (i j k : Agent) (he : ¬ edge v q i j k)
    (B : Assignment m) (h : q i ≤ own v i B) : safe v q i j k B := by
  intro X hk f
  exact lt_of_not_ge fun c => he ⟨X,f,h.trans c,hk⟩

theorem cover : ∀ i j k t : Fin 3, i ≠ j → j ≠ k → k ≠ i →
    t = i ∨ t = j ∨ t = k := by decide

theorem protect (v : Profile m) (hs : same v) (q : Levels) (i j k : Agent)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (left : high v q i j k)
    (right : edge v q i j k ∨ high v q j i k) :
    region v q i j k := by
  by_cases hr : edge v q j i k
  · by_cases hl : edge v q i j k
    · obtain ⟨A,⟨f,a,h⟩,ma⟩ := chooseMax (active v q i j k) (own v i) hl
      obtain ⟨D,⟨g,d,l⟩,md⟩ := chooseMax (active v q j i k) (own v j) hr
      obtain ⟨B,x,y,z⟩ := crossing v hs i j k ij jk ki A D f g
      apply lift v q i j k B
      · intro t
        rcases (cover i j k t ij jk ki) with rfl|rfl|rfl
        · exact a.trans x.le
        · exact d.trans y.le
        exact (le_min h l).trans z
      · intro X hx fx
        by_cases p : q i ≤ own v i X
        · exact (ma X ⟨fx,p,hx⟩).trans_lt x
        exact (lt_of_not_ge p).trans (a.trans_lt x)
      · intro X hx fx
        by_cases p : q j ≤ own v j X
        · exact (md X ⟨fx,p,hx⟩).trans_lt y
        exact (lt_of_not_ge p).trans (d.trans_lt y)
    obtain ⟨B,b,hb⟩ := right.resolve_left hl
    exact lift v q i j k B b (clear v q i j k hl B (b i)) hb
  obtain ⟨B,b,hb⟩ := left
  exact lift v q i j k B b hb (clear v q j i k hr B (b j))

noncomputable def floors (v : Profile m) (A : Corners m) : Levels :=
  ![own v 0 (A false false), own v 1 (A true true), own v 2 (A true false)]

theorem twice (v : Profile m) (C X : Assignment m) (top : ∀ t i, v i t ≤ v (C t) t)
    (i j k : Agent) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (h : fails v X i j) :
    2 * own v i X + own v k X < own v 0 C + own v 1 C + own v 2 C := by
  let w : Profile m := fun r => if r = j then v i else v r
  have cap : (∑ r, own w r X) ≤ ∑ r, own v r C := by
    have eq (u : Profile m) (D : Assignment m) :
        (∑ r, own u r D) = ∑ t, u (D t) t := by
      simpa only [one_mul] using MannaMesh.weightTotal u (fun _ => 1) D
    rw [eq,eq]
    apply sum_le_sum
    intro t _
    unfold w
    split <;> apply top
  have all : (univ : Finset Agent) = {i,j,k} := by
    ext r
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact cover i j k r ij jk ki
  conv_lhs at cap => rw [all,sum_insert (by simp [ij,ki.symm]),sum_insert (by simp [jk]),sum_singleton]
  change own w i X + (own w j X + own w k X) ≤ ∑ r, own v r C at cap
  have ei : own w i X = own v i X := by simp [own,value,w]
  have ej : own w j X = value v X i j := by simp [own,value,w]
  have ek : own w k X = own v k X := by simp [own,value,w,jk.symm]
  rw [ei,ej,ek,Fin.sum_univ_three] at cap
  have lt : own v i X < value v X i j := h.1
  linarith

theorem peak (v : Profile m) (C B : Assignment m) (top : ∀ t i, v i t ≤ v (C t) t)
    (q : Levels) (i j k : Agent) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (b : ∀ r, q r ≤ own v r B)
    (hi : own v 0 C + own v 1 C + own v 2 C ≤ 2 * own v i B + q k) :
    high v q i j k := by
  refine ⟨B,b,?_⟩
  intro X h f
  have lt := twice v C X top i j k ij jk ki f
  linarith only [lt,h,hi]

theorem towardOne (v : Profile m) (g c : Fin m) (A : Corners m)
    (hc : cell v g c A) (pg : 0 < v 2 g) (pat : pattern v A) : edge v (floors v A) 2 1 0 := by
  have move : allocation_bundle (A true false) 1 = allocation_bundle (A false false) 1 := by
    ext t
    by_cases p : t = g
    · simp [p,allocation_bundle,hc.2.1]
    by_cases q : t = c
    · simp [q,allocation_bundle,hc.2.2.1]
    simp [allocation_bundle,hc.2.2.2.1 true false t p q]
  have x : own v 0 (A false false) < value v (A true false) 0 1 := by
    unfold value
    rw [move]
    exact pat.1.1
  rcases pat.2.2.1 with h|h
  · let B := Equiv.swap (0 : Agent) 1 ∘ A true false
    have a : allocation_bundle B 0 = allocation_bundle (A true false) 1 := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap (0 : Agent) 1) (A true false) 1
    have b : allocation_bundle B 1 = allocation_bundle (A true false) 0 := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap (0 : Agent) 1) (A true false) 0
    have d : allocation_bundle B 2 = allocation_bundle (A true false) 2 := by
      simpa only [Equiv.swap_apply_of_ne_of_ne (by decide : (2:Agent) ≠ 0) (by decide : (2:Agent) ≠ 1)]
        using bundle_relabel (Equiv.swap (0 : Agent) 1) (A true false) 2
    refine ⟨B,?_,?_,?_⟩
    · simpa only [fails,value,b,d] using h
    · change own v 2 (A true false) ≤ own v 2 B
      simp only [own,value,d,le_refl]
    change own v 0 (A false false) ≤ own v 0 B
    simpa only [own,value,a] using x.le
  refine ⟨A true false,h,le_rfl,?_⟩
  have comp : value v (A false false) 0 0 ≤ value v (A true false) 0 0 := by
    obtain ⟨x,y,z,eq⟩ := price v g c A hc
    rw [eq,eq]
    simp [MannaPrice.load]
    linarith
  exact comp

theorem bounds (v : Profile m) (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (pat : pattern v A) (x y z : ℝ) (eq : ∀ a b i, value v (A a b) i i =
      MannaPrice.load x y (v 2 g) (v 2 c) a b i + z) :
    x < y ∧ y < x + v 2 g ∧ 0 < x + v 2 g ∧ y < v 2 g := by
  have eg (a b : Bool) : v (A a b g) g = v 2 g := by
    refine le_antisymm ?_ (hc.2.2.2.2 a b g 2)
    simpa [hc.2.1] using hc.2.2.2.2 false false g (A a b g)
  have ec (a b : Bool) : v (A a b c) c = v 2 c := by
    refine le_antisymm ?_ (hc.2.2.2.2 a b c 2)
    simpa [hc.2.2.1] using hc.2.2.2.2 false false c (A a b c)
  have cuts {a b i j} (h : fails v (A a b) i j) :=
    And.intro (cut v _ i j h g (hc.2.2.2.2 a b)) (cut v _ i j h c (hc.2.2.2.2 a b))
  have c00 := cuts pat.1
  have b01 : x < 0 ∨ y < v 2 g := by
    rcases pat.2.1 with h|h <;> have d := cuts h <;>
      simp only [eq,eg,ec] at d <;> simp [hc.2.1,hc.2.2.1,MannaPrice.load] at d
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  have b10 : 0 < x + v 2 g ∨ 0 < y := by
    rcases pat.2.2.1 with h|h <;> have d := cuts h <;>
      simp only [eq,eg,ec] at d <;> simp [hc.2.1,hc.2.2.1,MannaPrice.load] at d
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  have b11 : y < x + v 2 g := by
    rcases pat.2.2.2 with h|⟨h,k⟩|⟨h,k⟩
    · have d := cuts h
      simp only [eq,eg,ec] at d <;> simp [hc.2.1,hc.2.2.1,MannaPrice.load] at d
      linarith
    all_goals
      have d := cuts h
      have e := cuts k
      simp only [eq,eg,ec] at d e <;> simp [hc.2.1,hc.2.2.1,MannaPrice.load] at d e
      linarith
  simp only [eq,eg,ec] at c00 <;> simp [hc.2.1,hc.2.2.1,MannaPrice.load] at c00
  exact ⟨by linarith,b11,by rcases b10 with h|h <;> linarith,by rcases b01 with h|h <;> linarith⟩

end MannaGuards
open MannaGuards MannaWindow MannaCycle MannaBoundary MixedManna MannaSplit

theorem mixed_manna_price_three_pairs (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : MannaWindow.Corners m) (hs : MannaCycle.same v)
    (hc : MannaWindow.cell v g c A) (pg : 0 < v 2 g) (nc : v 2 c < 0)
    (pat : MannaWindow.pattern v A) :
    MannaGuards.region v (MannaGuards.floors v A) 0 1 2 ∧
    MannaGuards.region v (MannaGuards.floors v A) 0 2 1 ∧
    MannaGuards.region v (MannaGuards.floors v A) 2 1 0 := by
  obtain ⟨x,y,z,eq⟩ := price v g c A hc
  obtain ⟨xy,p0,p1,p2⟩ := MannaGuards.bounds v g c A hc pat x y z eq
  have good (a b : Bool) (r : Fin 3) : floors v A r ≤ own v r (A a b) := by
    fin_cases r <;> cases a <;> cases b <;>
      simp [floors,own,eq,MannaPrice.load] <;> linarith
  have top := hc.2.2.2.2 false false
  have p01 : high v (floors v A) 0 1 2 := by
    refine peak v _ _ top _ _ _ _ (by decide) (by decide) (by decide) (good true false) ?_
    simp [floors,own,eq,MannaPrice.load]
    linarith
  have p02 : high v (floors v A) 0 2 1 := by
    refine peak v _ _ top _ _ _ _ (by decide) (by decide) (by decide) (good true false) ?_
    simp [floors,own,eq,MannaPrice.load]
    linarith
  have p20 : high v (floors v A) 2 0 1 := by
    refine peak v _ _ top _ _ _ _ (by decide) (by decide) (by decide) (good false true) ?_
    simp [floors,own,eq,MannaPrice.load]
    linarith
  have p21 : high v (floors v A) 2 1 0 := by
    refine peak v _ _ top _ _ _ _ (by decide) (by decide) (by decide) (good false true) ?_
    simp [floors,own,eq,MannaPrice.load]
    linarith
  exact ⟨protect v hs _ 0 1 2 (by decide) (by decide) (by decide) p01
      (Or.inl ⟨A false false,pat.1,good false false 0,good false false 2⟩),
    protect v hs _ 0 2 1 (by decide) (by decide) (by decide) p02 (Or.inr p20),
    protect v hs _ 2 1 0 (by decide) (by decide) (by decide) p21
      (Or.inl (towardOne v g c A hc pg pat))⟩
