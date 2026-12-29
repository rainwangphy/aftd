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
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfPriceWindow
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary

/-!
# ef1_po_mixed_manna_three_of_two_steps

Topic: fair_division   Node: f6499f4c865b

Provenance: helper lemma. OP-13, arXiv:1807.10684. IN-3265, experiments 87919, 87930, 87933, 87958 and 88036. The second step can fail at an arbitrary first point. Test leaf-minimal first points instead.

Assume two universal statements about residual squares. For every natural number m, every additive profile v of type Fin 3 → Fin m → ℝ, every g c of type Fin m and every corner family A of type MannaWindow.Corners m, assume MannaBuyer.residual v g c A with all four exclusions. Write Uᵢ(D) for MixedManna.value v D i i. An assignment has type Fin m → Fin 3. First B means MixedManna.efficient v B and U₀(A false false) < U₀(B), U₁(A true true) ≤ U₁(B), U₂(A false false) ≤ U₂(B), and for every i j in Fin 3, MannaSplit.fails v B i j implies j = 2. Minimal B means that for every assignment D with First D, if U₀(D) ≤ U₀(B) and U₁(D) ≤ U₁(B), then U₀(B) ≤ U₀(D) and U₁(B) ≤ U₁(D). The first hypothesis asserts that such a square always admits an assignment B with First B. The second asserts the following extension property for every such square. For every assignment B satisfying First B and Minimal B, either MixedManna.fair v B holds or there exist an assignment C and an i in Fin 3 satisfying MannaSplit.fails v B i 2, MixedManna.efficient v C, MixedManna.fair v C, U₀(B) ≤ U₀(C), U₁(B) ≤ U₁(C), Uᵢ(B) < Uᵢ(C) and U₂(A true false) ≤ U₂(C). Here fair means EF1, fails means failure of the ordered EF1 comparison, and efficiency is integral Pareto efficiency. Then for every natural n and every profile w of type Fin 3 → Fin n → ℝ there exists an assignment D satisfying MixedManna.fair w D and MixedManna.efficient w D.
-/

theorem ef1_po_mixed_manna_three_of_two_steps
    (existsFirst : ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaBuyer.residual v g c A →
      ∃ B, MixedManna.efficient v B ∧
        MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
        MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1 ∧
        MixedManna.value v (A false false) 2 2 ≤ MixedManna.value v B 2 2 ∧
        ∀ i j, MannaSplit.fails v B i j → j = 2)
    (extend : ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaBuyer.residual v g c A →
      let First : (Fin m → Fin 3) → Prop := fun B =>
        MixedManna.efficient v B ∧
        MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
        MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1 ∧
        MixedManna.value v (A false false) 2 2 ≤ MixedManna.value v B 2 2 ∧
        ∀ i j, MannaSplit.fails v B i j → j = 2
      let Minimal : (Fin m → Fin 3) → Prop := fun B =>
        ∀ D, First D → MixedManna.value v D 0 0 ≤ MixedManna.value v B 0 0 →
          MixedManna.value v D 1 1 ≤ MixedManna.value v B 1 1 →
          MixedManna.value v B 0 0 ≤ MixedManna.value v D 0 0 ∧
          MixedManna.value v B 1 1 ≤ MixedManna.value v D 1 1
      ∀ B, First B → Minimal B → MixedManna.fair v B ∨
        ∃ (C : Fin m → Fin 3) (i : Fin 3), MannaSplit.fails v B i 2 ∧
          MixedManna.efficient v C ∧ MixedManna.fair v C ∧
          MixedManna.value v B 0 0 ≤ MixedManna.value v C 0 0 ∧
          MixedManna.value v B 1 1 ≤ MixedManna.value v C 1 1 ∧
          MixedManna.value v B i i < MixedManna.value v C i i ∧
          MixedManna.value v (A true false) 2 2 ≤ MixedManna.value v C 2 2)
    (n : ℕ) (w : Fin 3 → Fin n → ℝ) :
    ∃ D, MixedManna.fair w D ∧ MixedManna.efficient w D := by
  have rem : MannaCases.remaining := by
    intro m v g c A hsame hcell hg hc hpat hgood hchore hagg hthresh
    have hres : MannaBuyer.residual v g c A :=
      ⟨hsame, hcell, hg, hc, hpat, hgood, hchore, hagg, hthresh⟩
    let First : (Fin m → Fin 3) → Prop := fun B =>
      MixedManna.efficient v B ∧
      MixedManna.value v (A false false) 0 0 < MixedManna.value v B 0 0 ∧
      MixedManna.value v (A true true) 1 1 ≤ MixedManna.value v B 1 1 ∧
      MixedManna.value v (A false false) 2 2 ≤ MixedManna.value v B 2 2 ∧
      ∀ i j, MannaSplit.fails v B i j → j = 2
    have h_ex : ∃ B, First B := existsFirst m v g c A hres
    let f : (Fin m → Fin 3) → ℝ := fun B => - (MixedManna.value v B 0 0 + MixedManna.value v B 1 1)
    obtain ⟨B, hB_first, hB_max⟩ := MannaBoundary.chooseMax First f h_ex
    have hB_min : ∀ D, First D → MixedManna.value v D 0 0 ≤ MixedManna.value v B 0 0 →
        MixedManna.value v D 1 1 ≤ MixedManna.value v B 1 1 →
        MixedManna.value v B 0 0 ≤ MixedManna.value v D 0 0 ∧
        MixedManna.value v B 1 1 ≤ MixedManna.value v D 1 1 := by
      intro D hD h0 h1
      have hfD := hB_max D hD
      dsimp [f] at hfD
      constructor <;> linarith
    have h_restore : MixedManna.value v (A true false) 2 2 ≤ MixedManna.value v (A false false) 2 2 := by
      have h1 := MannaPayer.restore v g c A hcell true false 2 2
      have h2 := MannaPayer.restore v g c A hcell false false 2 2
      simp at h1 h2
      linarith
    have hext := extend m v g c A hres B hB_first hB_min
    rcases hext with hfair | ⟨C, i, hfails, heffC, hfairC, h0C, h1C, hiC, h2C⟩
    · exact ⟨B, hfair, hB_first.1, hB_first.2.1.le, hB_first.2.2.1,
        le_trans h_restore hB_first.2.2.2.1⟩
    · exact ⟨C, hfairC, heffC,
        le_trans hB_first.2.1.le h0C,
        le_trans hB_first.2.2.1 h1C,
        h2C⟩
  exact ef1_po_mixed_manna_three_of_price_window n (mixed_manna_price_window_of_remaining rem n) w
