import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_mms_seventh_bid_response

Topic: fair_division   Node: 7487d8ae3623

Provenance: helper lemma. OP-4106, IN-2833. Counterexample to the first draft mms_seventh_bid_response. This concerns only the auxiliary lemma. Local bid responses for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/response.md and arXiv:2612.31277 §3.

The proposed auxiliary lemma mms_seventh_bid_response fails if a singleton can win. No independent response with the required miss probability need exist even when no seven losers cover.
-/

open scoped Classical in
theorem not_mms_seventh_bid_response :
    ¬ ∀ {α : Type} [Fintype α] [DecidableEq α],
    ∀ (W : Finset α → Prop) (_mono : Monotone W)
    (_rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j)
    (p : Finset α → ℝ) (_hp : ∀ S, 0 ≤ p S) (_total : ∑ S, p S = 1)
    (_bad : ∀ S, p S ≠ 0 → ¬ ∃ T ⊆ S, MmsPicking.play T W false)
    (δ : ℝ) (_hd : ∀ e, (∑ S : Finset α, if e ∈ S then 0 else p S) ≤ δ)
    (L : ℕ) (b : ℝ) (_hb : 0 ≤ b)
    (Y : (α → Fin (L+1)) → ℝ) (_hy : ∀ y, 0 ≤ Y y) (_ty : ∑ y, Y y = 1)
    (_cy : ∀ e : α, (∑ y, Y y * ((y e).val : ℝ)) ≤ b),
    ∃ (d : ℕ) (X : Fin d → α → Fin (L+1)) (u : Fin d → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧
      (∀ e : α, (∑ i, u i * ((X i e).val : ℝ)) ≤ b) ∧
      (∑ i, ∑ y : α → Fin (L+1), u i * Y y *
        (if ∃ T ⊆ Finset.univ.filter (fun e => y e ≤ X i e), MmsPicking.play T W false
          then (0 : ℝ) else 1)) ≤ δ := by
  classical
  intro h
  let W : Finset Unit → Prop := fun S => () ∈ S
  have never (T : Finset Unit) : ¬ MmsPicking.play T W false := by
    intro win
    by_cases ne : T.Nonempty
    · obtain ⟨e,he⟩ := ne
      have r := (MmsPicking.second ⟨e,he⟩).mp win e he
      have em : ¬(T.erase e).Nonempty := by
        rintro ⟨a,ha⟩
        exact (Finset.mem_erase.mp ha).1 (Subsingleton.elim a e)
      simpa [W] using (MmsPicking.finish em true).mp r
    simpa [W] using (MmsPicking.finish ne false).mp win
  let p := fun S : Finset Unit => if S = Finset.univ then (1 : ℝ) else 0
  let Y := fun _ : Unit → Fin (0+1) => (1 : ℝ)
  have miss (S : Finset Unit) : ¬ ∃ T ⊆ S, MmsPicking.play T W false := by
    rintro ⟨T,_,a⟩
    exact never T a
  have hd (e : Unit) : (∑ S : Finset Unit, if e ∈ S then (0 : ℝ) else p S) ≤ 0 := by
    apply Finset.sum_nonpos
    intro S _
    by_cases eq : S = Finset.univ
    · simp [eq]
    simp only [p,if_neg eq,ite_self,le_refl]
  obtain ⟨d,X,u,_,su,_,bad⟩ := h W (fun _ _ s a => s a) (fun f l => ⟨(),l⟩) p
    (fun _ => by unfold p; split <;> norm_num) (by simp [p]) (fun S _ => miss S)
    0 hd 0 0 le_rfl Y (fun _ => zero_le_one) (by simp [Y])
    (by intro e; simp [Y])
  simp only [if_neg (miss _), Y, mul_one] at bad
  norm_num [su] at bad
