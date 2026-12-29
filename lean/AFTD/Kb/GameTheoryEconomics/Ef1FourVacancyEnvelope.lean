import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonThreeBinary
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_four_vacancy_envelope

Topic: fair_division   Node: c75ff76d226c

Provenance: helper lemma. For ef1_four_vacancy_second_round. OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

For three observers with a common upper bound w, suppose each observer scores strictly below w on shortenings of at most d slots out of any three disjoint slots. At each bundle suppose at least d observers match w on its raw score and its maximum after at most one deletion. Then there is a seating with all three occupied slots covered by possible spare shortenings. Equivalently every binary fourth valuation admits EF1.
-/

open Finset EfVacant EfEnvelope in
/-- A sufficient condition on three arbitrary scores for surviving the second round. -/
theorem ef1_four_vacancy_envelope {m d : ℕ} (v : TripleProfile m) (w : Bag m → ℝ)
    (ceil : ∀ i X, v i X ≤ w X) (small : budget v w d) (many : support v w d) :
    second v := by
  classical
  apply (ef1_four_vacancy_layers v).2.mp
  intro u
  let V := fun (i : Fin 4) (X : Bag m) => if i = 3 then ((u X).val : ℝ) else w X
  have two (X : Bag m) : V 3 X = 0 ∨ V 3 X = 1 := by
    have e : (u X).val = 0 ∨ (u X).val = 1 := by omega
    rcases e with e|e <;> simp [V,e]
  obtain ⟨a,h⟩ := ef1_four_common_three_binary m V w
    (fun i hi X Y h => by simpa [V,hi]) 0 1 two
  let B := fun j => univ.filter (fun x : Fin m => a x = j)
  let f := fun i : Fin 3 => i.castSucc
  have inj : Function.Injective f := Fin.castSucc_injective _
  have away (i) : f i ≠ 3 := by exact Fin.castSucc_ne_last i
  let A := fun i => B (f i)
  have full (x) : ∃! i, x ∈ B i := by
    refine ⟨a x, by simp [B], fun i hi => ?_⟩
    exact (mem_filter.mp hi).2.symm
  have dis (i j) (ne : i ≠ j) : Disjoint (B i) (B j) :=
    disjoint_left.mpr fun x hi hj => ne ((full x).unique hi hj)
  have sep (i j) (ne : i ≠ j) : Disjoint (A i) (A j) :=
    dis _ _ (fun h => ne (inj h))
  have ok (i j) : Test (V i) (B i) (B j) := h i j
  have good (i j) : Test w (A i) (B j) := by
    change Test w (B (f i)) _
    have eq : V (f i) = w := by funext X; simp [V,away i]
    rw [← eq]
    exact ok _ _
  obtain ⟨p,perm⟩ := ef1_envelope_transfer v w ceil small many A sep
  refine ⟨B 3,A ∘ p,⟨⟨B,full,f ∘ p,inj.comp p.injective,3,fun i => away (p i),
      rfl,fun i => rfl⟩,?_,?_⟩,?_⟩
  · intro i
    exact perm i _ (dis _ _ (away _)) (good _ _)
  · intro i j
    by_cases e : i = j
    · subst j
      exact Or.inl le_rfl
    exact perm i _ (sep _ _ (p.injective.ne e)) (good _ _)
  intro i
  change Test u (B 3) (B (f (p i)))
  have down (X Y) (le : V 3 X ≤ V 3 Y) : u X ≤ u Y := by
    simp only [V, if_true] at le
    exact Fin.le_def.mpr (by exact_mod_cast le)
  rcases ok 3 (f (p i)) with h0|⟨x,hx,e⟩
  · exact .inl (down _ _ h0)
  exact .inr ⟨x,hx,down _ _ e⟩
