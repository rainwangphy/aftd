import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeWinMaximalOctahedron
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_matching_complex_obstruction

Topic: fair_division   Node: 5a3513f32bf5

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Obstruction to the sufficient homological criterion for rainbow matchings applied to the union of minimal winners in mms_block_selection. Experiments 75797 and 75799. Compare arXiv:2502.05141 and the discussion at https://www.maths.ox.ac.uk/node/6772.

Let r be at least three. There are r+1 partitions into r+1 classes of a ground set of three rows of r items, three tips and r extra goods, with monotone self-dual winning rules on the classes, such that the matching complex of globally minimal winners has a mod-two 2-cocycle that is not a coboundary. More precisely there is a mod-two function on finite sets of bundles whose sum on the four triples in each disjoint quadruple of minimal winners is zero, but no function on finite sets of bundles has pair sum equal to this function on every disjoint triple of minimal winners.
-/

theorem mms_matching_complex_obstruction (r : ℕ) (hr : 3 ≤ r) :
    ∃ (C : Fin (r+1) → Fin (r+1) → Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r)))
      (W : Fin (r+1) → Fin (r+1) → Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r)) → Prop),
      (∀ i z, ∃! a, z ∈ C i a) ∧ (∀ i a, mms_self_dual (C i a) (W i a)) ∧
      let P := fun S => (∃ i a, W i a S) ∧ ∀ i a T, T ⊆ S → W i a T → S ⊆ T
      ∃ g : Finset (Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r))) → ZMod 2,
        (∀ A B C D, P A → P B → P C → P D →
          Disjoint A B → Disjoint A C → Disjoint A D → Disjoint B C → Disjoint B D →
          Disjoint C D → g {B,C,D} + g {A,C,D} + g {A,B,D} + g {A,B,C} = 0) ∧
        ¬ ∃ f : Finset (Finset ((Fin 3 × Fin r) ⊕ (Fin 3 ⊕ Fin r))) → ZMod 2,
          ∀ A B C, P A → P B → P C → Disjoint A B → Disjoint A C → Disjoint B C →
            g {A,B,C} = f {A,B} + f {A,C} + f {B,C} := by
  classical
  obtain ⟨C,W,V,part,dual,win,minimal,diff,dis,hit⟩ := mms_three_win_maximal_octahedron r hr
  refine ⟨C,W,part,dual,?_⟩
  let P (S : MmsOct.Box r) := (∃ i a, W i a S) ∧ ∀ i a T, T ⊆ S → W i a T → S ⊆ T
  let base := ({V 0 false,V 1 false,V 2 false} : Finset (MmsOct.Box r))
  let g (T : Finset (MmsOct.Box r)) : ZMod 2 := if T = base then 1 else 0
  have cert (A B C D : MmsOct.Box r) (d : P D)
      (ad : Disjoint A D) (bd : Disjoint B D) (cd : Disjoint C D) : g {A,B,C} = 0 := by
    apply if_neg
    intro e
    obtain ⟨i,a,w⟩ := d.1
    obtain ⟨k,h⟩ := hit _ _ _ w
    have m : V k false ∈ ({A,B,C} : Finset (MmsOct.Box r)) := by
      rw [e]
      fin_cases k <;> simp [base]
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact h ad.symm
    · exact h bd.symm
    exact h cd.symm
  refine ⟨g,?_,?_⟩
  · intro A B C D ha hb hc hd ab ac ad bc bd cd
    rw [cert B C D A ha ab.symm ac.symm ad.symm,cert A C D B hb ab bc.symm bd.symm,
      cert A B D C hc ac bc cd.symm,cert A B C D hd ad bd cd]
    simp
  rintro ⟨f,hf⟩
  have ok (i b) : P (V i b) := ⟨win i b,minimal i b⟩
  have eq (i j : Fin 3) (b c : Bool) (h : V i b = V j c) : i = j := by
    by_contra ne
    have d := dis i j ne b c
    rw [h] at d
    have z := disjoint_self.mp d
    apply (diff j).2
    cases c
    · rw [z]; simp
    rw [z]; simp
  have unique (i : Fin 3) (b : Bool) (m : V i b ∈ base) : b = false := by
    obtain ⟨j,e⟩ : ∃ j, V i b = V j false := by
      simp only [base,Finset.mem_insert,Finset.mem_singleton] at m
      exact m.elim (fun w => ⟨_,w⟩) (fun w => w.elim (fun u => ⟨_,u⟩) (fun u => ⟨_,u⟩))
    have a := eq _ _ _ _ e
    subst j
    cases b
    · rfl
    exact ((diff i).1 e).elim
  have eval (a b c : Bool) :
      (if a = false ∧ b = false ∧ c = false then (1 : ZMod 2) else 0) =
        f {V 0 a,V 1 b} + f {V 0 a,V 2 c} + f {V 1 b,V 2 c} := by
    rw [← hf _ _ _ (ok 0 a) (ok 1 b) (ok 2 c) (dis _ _ (by decide) _ _)
      (dis _ _ (by decide) _ _) (dis _ _ (by decide) _ _)]
    have e : ({V 0 a,V 1 b,V 2 c} : Finset (MmsOct.Box r)) = base ↔
        a = false ∧ b = false ∧ c = false := by
      constructor
      · intro u
        exact ⟨unique 0 a (by rw [← u]; simp),unique 1 b (by rw [← u]; simp),
          unique 2 c (by rw [← u]; simp)⟩
      rintro ⟨rfl,rfl,rfl⟩
      rfl
    simp only [g,e]
  have e : (1:ZMod 2) = 0 := by
    have e0 := eval false false false
    have e1 := eval false false true
    have e2 := eval false true false
    have e3 := eval false true true
    have e4 := eval true false false
    have e5 := eval true false true
    have e6 := eval true true false
    have e7 := eval true true true
    simp at e0 e1 e2 e3 e4 e5 e6 e7
    linear_combination e0 - e1 - e2 + e3 - e4 + e5 + e6 - e7
  exact one_ne_zero e
