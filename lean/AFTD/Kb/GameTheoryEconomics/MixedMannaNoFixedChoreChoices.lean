import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mixed_manna_no_fixed_chore_choices

Topic: fair_division   Node: f2fd89485173

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 80554 and 80555 on restoring a universal chore at a recipient who envies nobody in the residual instance.

There exist signed real additive values for three agents and four old items such that every complete old assignment leaves some agent with negative own utility. For every selection of one old assignment A(h) for each of the three possible recipients h, there are strictly positive costs c(i) of a new chore such that, for every h, if A(h) is EF1 on the old items and h envies nobody there, extending A(h) by giving the new chore to h is Pareto dominated. That is, some other complete old assignment with some recipient of the new chore has weakly larger adjusted own utility for everyone and strictly larger for someone. Adjusted utility subtracts the cost from the new chore recipient only.
-/

namespace MannaChoice
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def row : Fin 3 → Fin 4 → ℤ :=
  ![![6,4,-6,-12],![2,4,-4,-14],![2,4,-6,-18]]
def cost : Fin 3 → Fin 3 → ℤ := ![![2,5,6],![2,4,7],![7,10,14]]
abbrev Alloc := Fin 4 → Fin 3
def val (a : Alloc) (i j : Fin 3) : ℤ := ∑ x ∈ bundle_of a j, row i x
def eligible (a : Alloc) (h : Fin 3) : Prop :=
  (∀ j, val a h j ≤ val a h h) ∧
  ∀ i j, val a i j ≤ val a i i ∨
    ∃ g ∈ bundle_of a i ∪ bundle_of a j,
      (∑ x ∈ (bundle_of a j).erase g, row i x) ≤ ∑ x ∈ (bundle_of a i).erase g, row i x
def pay (t : Fin 3) (a : Alloc) (h i : Fin 3) : ℤ :=
  val a i i - if h = i then cost t i else 0
def improve (t : Fin 3) (a : Alloc) (h : Fin 3) (p : Alloc × Fin 3) : Prop :=
  (∀ i, pay t a h i ≤ pay t p.1 p.2 i) ∧ ∃ i, pay t a h i < pay t p.1 p.2 i
def coverList : List (Alloc × Fin 3) :=
  [(![0,0,1,0],1),(![0,0,2,0],2),(![0,0,1,0],0),(![0,0,1,0],2),
   (![0,2,1,2],0),(![0,0,2,0],0),(![0,1,2,1],0),(![0,1,1,2],0),
   (![0,0,2,0],1),(![0,1,1,0],1),(![0,1,1,0],2),(![0,1,2,0],1),
   (![0,2,1,0],2),(![0,1,0,1],2),(![0,0,1,2],0),(![0,0,0,2],0)]
def blocked (t : Fin 3) (a : Alloc) (h : Fin 3) : Prop :=
  ∃ p ∈ coverList, improve t a h p
def casesOK (a : Alloc) : Prop :=
  (∃ i, val a i i < 0) ∧ ∀ h, eligible a h →
    ((h = 2 ∧ a 1 = 0) ∨ blocked 0 a h) ∧
    ((h = 1 ∧ a 1 = 0) ∨ blocked 1 a h) ∧
    ((h ≠ 0 ∧ a 1 ≠ 0) ∨ blocked 2 a h)
theorem finite_check : ∀ i j k l : Fin 3, casesOK ![i,j,k,l] := by
  unfold casesOK eligible blocked improve
  decide +kernel
theorem check (a : Alloc) : casesOK a := by
  have he : ![a 0,a 1,a 2,a 3] = a := by funext i; fin_cases i <;> rfl
  exact he ▸ finite_check (a 0) (a 1) (a 2) (a 3)

theorem conflict (A : Fin 3 → Alloc) :
    ∃ t, ∀ h, eligible (A h) h → blocked t (A h) h := by
  by_contra! bad
  obtain ⟨i,ei,bi⟩ := bad 0
  obtain ⟨j,ej,bj⟩ := bad 1
  obtain ⟨k,ek,bk⟩ := bad 2
  obtain ⟨rfl,hi⟩ := ((check _).2 i ei).1.resolve_right bi
  obtain ⟨rfl,hj⟩ := ((check _).2 j ej).2.1.resolve_right bj
  obtain ⟨hk,hne⟩ := ((check _).2 k ek).2.2.resolve_right bk
  fin_cases k
  · exact hk rfl
  · exact hne hj
  · exact hne hi

end MannaChoice
open MannaChoice

theorem mixed_manna_no_fixed_chore_choices :
    ∃ v : Fin 3 → Fin 4 → ℝ,
      let U := fun (a : Fin 4 → Fin 3) i j => additive_valuation (v i) (bundle_of a j)
      (∀ a, ∃ i, U a i i < 0) ∧
      ∀ A : Fin 3 → Fin 4 → Fin 3, ∃ c : Fin 3 → ℝ, (∀ i, 0 < c i) ∧
        let P := fun (a : Fin 4 → Fin 3) (h i : Fin 3) =>
          U a i i - if h = i then c i else 0
        ∀ h, ef1_po_mixed_manna_is_ef1 v (A h) →
          (∀ j, U (A h) h j ≤ U (A h) h h) →
          ∃ (b : Fin 4 → Fin 3) (k : Fin 3), (∀ i, P (A h) h i ≤ P b k i) ∧
            ∃ i, P (A h) h i < P b k i := by
  let v (i : Fin 3) (x : Fin 4) := (row i x : ℝ)
  have V (i) (s) : additive_valuation (v i) s = ((∑ x ∈ s, row i x : ℤ) : ℝ) := by
    simp [v,additive_valuation]
  have valEq (a i j) : additive_valuation (v i) (bundle_of a j) = (val a i j : ℝ) := V _ _
  refine ⟨v,?_,?_⟩
  · intro a
    simpa only [valEq,Int.cast_lt_zero] using (check a).1
  intro A
  obtain ⟨t,ht⟩ := conflict A
  have hc : ∀ r i, 0 < cost r i := by decide +kernel
  refine ⟨fun i => (cost t i : ℝ),fun i => by simpa using hc t i,?_⟩
  dsimp only
  intro h hf hs
  have he : eligible (A h) h := by
    refine ⟨?_,?_⟩
    · simpa only [valEq,Int.cast_le] using hs
    simpa only [ef1_po_mixed_manna_is_ef1,V,Int.cast_le,val] using hf
  obtain ⟨⟨b,k⟩,_,hb,hi⟩ := ht h he
  have P (a : Alloc) (r i : Fin 3) :
      additive_valuation (v i) (bundle_of a i) - (if r = i then (cost t i : ℝ) else 0) =
        (pay t a r i : ℝ) := by
    rw [valEq,pay,Int.cast_sub]
    split <;> simp
  refine ⟨b,k,?_,?_⟩
  · simpa only [P,Int.cast_le] using hb
  · simpa only [P,Int.cast_lt] using hi
