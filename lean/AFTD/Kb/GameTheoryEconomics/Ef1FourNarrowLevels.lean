import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1SparseDissent
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonThreeBinary
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_narrow_levels

Topic: fair_division   Node: 2d42a5e4a3f7

Provenance: original. Related work: For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For any implicit natural number m of items, take three natural-valued set functions v and a given natural-valued level function l on bundles of those items. Assume Narrow v l. This means every score on x is l(x) or l(x)+1, and no three pairwise disjoint bundles of the same level, allowing repetitions of empty, each have a disagreement among the three scores. Then EfVacant.second holds for the profile obtained by casting the scores v to the reals. That predicate says that some full four-slot allocation with one spare seats the three observers with EF1 against every slot, and for each occupied slot a shortening of it is a shortening of a possible spare under the same real profile. A shortening can leave the bundle unchanged or remove one item. Each possible spare may be witnessed on its own allocation.
-/

namespace EfDissent
open EfVacant
variable {m : ℕ}

def Disputed (v : Fin 3 → Bag m → ℕ) (x : Bag m) := ∃ i j, v i x ≠ v j x

def Narrow (v : Fin 3 → Bag m → ℕ) (l : Bag m → ℕ) :=
  (∀ i x, l x ≤ v i x ∧ v i x ≤ l x + 1) ∧
   ∀ x y z, Disjoint x y → Disjoint x z → Disjoint y z →
    l x = l y → l x = l z → Disputed v x → Disputed v y → Disputed v z → False

lemma sumSparse (v : Fin 3 → Bag m → ℕ) (l : Bag m → ℕ) (h : Narrow v l) :
    ∃ w, Sparse (fun i x => (v i x : ℝ)) w := by
  let t := fun x => v 0 x + v 1 x + v 2 x
  let w := fun x => (t x : ℝ)
  have facts (x y) (s : w y ≤ w x) (i : Fin 3) (r : (v i x : ℝ) < v i y) :
      l x = l y ∧ Disputed v x ∧ Disputed v y ∧
      ∀ j, (v j x : ℝ) < v j y → i = j := by
    have q : v i x < v i y := Nat.cast_lt.mp r
    have p : t y ≤ t x := Nat.cast_le.mp s
    unfold t at p
    have ax := h.1 0 x
    have bx := h.1 1 x
    have cx := h.1 2 x
    have ay := h.1 0 y
    have by' := h.1 1 y
    have cy := h.1 2 y
    have xi := h.1 i x
    have yi := h.1 i y
    have eq : l x = l y := by fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at q <;> omega
    refine ⟨eq,?_,?_,?_⟩
    · by_contra r
      unfold Disputed at r
      push Not at r
      rw [r 0 i,r 1 i,r 2 i] at p
      fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at q p <;> omega
    · by_contra r
      unfold Disputed at r
      push Not at r
      rw [r 0 i,r 1 i,r 2 i] at p
      fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at q p <;> omega
    intro j hj
    have q' : v j x < v j y := Nat.cast_lt.mp hj
    fin_cases i <;> fin_cases j <;> first | rfl | (simp only [Fin.zero_eta,Fin.reduceFinMk] at q q'; omega)
  refine ⟨w,?_,?_,?_⟩
  · exact fun x y _ s i j r => (facts x y s i r).2.2.2 j
  · rintro x y z ⟨d,e,i,a⟩ ⟨f,g,j,b⟩ k
    obtain ⟨xy,dx,dy,_⟩ := facts x y e i a
    obtain ⟨xz,_,dz,_⟩ := facts x z g j b
    exact h.2 _ _ _ d f k xy xz dx dy dz
  rintro x y z ⟨d,e,i,a⟩ ⟨f,g,j,b⟩ k
  obtain ⟨yx,dy,dx,_⟩ := facts y x e i a
  obtain ⟨zx,dz,_,_⟩ := facts z x g j b
  exact h.2 _ _ _ d.symm f.symm k yx.symm zx.symm dx dy dz

end EfDissent

open EfDissent EfVacant Finset in
theorem ef1_four_narrow_levels {m : ℕ} (v : Fin 3 → Bag m → ℕ) (l : Bag m → ℕ)
    (h : Narrow v l) : second (fun i x => (v i x : ℝ)) := by
  classical
  obtain ⟨w,sp⟩ := sumSparse v l h
  apply (ef1_four_vacancy_layers _).2.mp
  intro u
  let V := fun (i : Fin 4) (X : Bag m) => if i = 3 then ((u X).val : ℝ) else w X
  have two (X : Bag m) : V 3 X = 0 ∨ V 3 X = 1 := by
    have e : (u X).val = 0 ∨ (u X).val = 1 := by omega
    rcases e with e|e <;> simp [V,e]
  obtain ⟨a,h⟩ := ef1_four_common_three_binary m V w
    (fun i hi X Y h => by simpa [V,hi]) 0 1 two
  let B := fun j => univ.filter (fun x : Fin m => a x = j)
  have full (x) : ∃! i, x ∈ B i := by
    refine ⟨a x, by simp [B], fun i hi => ?_⟩
    exact (mem_filter.mp hi).2.symm
  have dis (i j) (ne : i ≠ j) : Disjoint (B i) (B j) :=
    disjoint_left.mpr fun x hi hj => ne ((full x).unique hi hj)
  have ok (i j) : Test (V i) (B i) (B j) := h i j
  have good (i : Fin 4) (hi : i ≠ 3) : Pass w B i := by
    have eq : V i = w := by funext X; simp [V,hi]
    rw [← eq]
    exact ok i
  obtain ⟨p,inj,win⟩ := ef1_sparse_dissent (n := 3) le_rfl B dis _ w 3 good sp
  refine ⟨B 3,B ∘ p,⟨⟨B,full,p,inj,3,fun i => (win i).1,rfl,fun i => rfl⟩,
    fun i => (win i).2 3,fun i j => (win i).2 (p j)⟩,?_⟩
  intro i
  change Test u (B 3) (B (p i))
  have down (X Y) (le : V 3 X ≤ V 3 Y) : u X ≤ u Y := by
    simp only [V, if_true] at le
    exact Fin.le_def.mpr (by exact_mod_cast le)
  rcases ok 3 (p i) with h0|⟨x,hx,e⟩
  · exact .inl (down _ _ h0)
  exact .inr ⟨x,hx,down _ _ e⟩
