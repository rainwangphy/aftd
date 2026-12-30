import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyEndpointComparison
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subsidy_residual_of_endpoint_reply

Topic: fair_division   Node: 75c58a1127b5

Provenance: helper lemma. OP-4525, IN-2974 and IN-3508. Endpoint substitution step in the two-short deletion approach, state/campaigns/subsidy2974/resume/RESULTS.md. Tests 83976 and 83928.

Let n≥1 rows have real scores on subsets of m goods, with any two distinct goods together scoring at most either singleton in each row. Suppose a complete assignment to n+1 labels gives singletons at labels 0,1 and pairs at all others. Omit any singleton label d and inject rows into labels avoiding d. For each slot a assigned the remaining singleton and slot b assigned a pair, suppose one can select a good e from their two bundles and a bundle Z equal to either singleton. Keeping all other columns, any permutation matching rows to slots with Z in slot a and the pair in slot b is matched or improved by some permutation with Z in slot a and e added to the omitted singleton in slot b. Then for any omitted singleton label d and pair label c, every injection avoiding d is matched or improved in sum by an injection avoiding c.
-/

set_option maxHeartbeats 1200000
open Finset

theorem subsidy_residual_of_endpoint_reply {m n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Finset (Fin m) → ℝ)
    (hw : ∀ i x y, x ≠ y → w i {x,y} ≤ w i {x})
    (σ : Fin m → Fin (n+1))
    (hs : ∀ j, (bundle_of σ j).card = if j.val < 2 then 1 else 2)
    (reply : ∀ (d : Fin (n+1)), d.val < 2 →
      ∀ π : Fin n → Fin (n+1), Function.Injective π → (∀ i, π i ≠ d) →
      ∀ a b : Fin n, (π a).val < 2 → 2 ≤ (π b).val →
        let W := fun (S T : Finset (Fin m)) (τ : Equiv.Perm (Fin n)) =>
          (∑ j, if j = a ∨ j = b then 0 else w (τ j) (bundle_of σ (π j))) +
            w (τ a) S + w (τ b) T
        ∃ e ∈ bundle_of σ (π b) ∪ bundle_of σ (π a),
        ∃ Z : Finset (Fin m), (Z = bundle_of σ (π a) ∨ Z = bundle_of σ d) ∧
          ∀ τ, ∃ ψ, W Z (bundle_of σ (π b)) τ ≤ W Z (insert e (bundle_of σ d)) ψ) :
    ∀ (d c : Fin (n+1)), d.val < 2 → 2 ≤ c.val →
      ∀ π : Fin n → Fin (n+1), Function.Injective π → (∀ i, π i ≠ d) →
      ∃ ρ : Fin n → Fin (n+1), Function.Injective ρ ∧ (∀ i, ρ i ≠ c) ∧
        (∑ i, w i (bundle_of σ (π i))) ≤ ∑ i, w i (bundle_of σ (ρ i)) := by
  classical
  intro d c hd hc π hi avoid
  have hit (u : Fin (n+1)) (ne : u ≠ d) : ∃ i, π i = u := by
    have sub : univ.image π ⊆ univ.erase d := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_erase.mpr ⟨avoid _,mem_univ _⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ hi,card_erase_of_mem (mem_univ _),card_univ,card_univ,
        Fintype.card_fin,Fintype.card_fin]
      omega)
    have h : u ∈ univ.image π := eq.symm ▸ (mem_erase.mpr ⟨ne,mem_univ _⟩ : u ∈ univ.erase d)
    obtain ⟨i,_,hπ⟩ := mem_image.mp h
    exact ⟨i,hπ⟩
  let s : Fin (n+1) := ⟨1-d.val,by omega⟩
  obtain ⟨a,ha⟩ := hit s (by unfold s; intro h; have := congrArg Fin.val h; simp at this; omega)
  obtain ⟨b,hb⟩ := hit c (by intro h; subst c; omega)
  have ha' : (π a).val < 2 := by rw [ha]; dsimp [s]; omega
  have hb' : 2 ≤ (π b).val := by rwa [hb]
  have hab : a ≠ b := by intro h; subst b; omega
  obtain ⟨e,he,Z,hz,rep⟩ := reply d hd π hi avoid a b ha' hb'
  let col := fun (S : Finset (Fin m)) (i : Fin n) => w i S
  let v := fun j => col (bundle_of σ (π j))
  have le (i : Fin n) : col (insert e (bundle_of σ d)) i ≤ col (bundle_of σ d) i := by
    obtain ⟨x,hx⟩ := card_eq_one.mp ((hs d).trans (if_pos hd))
    unfold col
    rw [hx]
    by_cases eq : e = x
    · subst e
      simp
    rw [pair_comm]
    exact hw i _ _ (Ne.symm eq)
  have hz' : col Z = v a ∨ col Z = col (bundle_of σ d) :=
    hz.imp (fun h => congrArg col h) (fun h => congrArg col h)
  obtain ⟨τ,ht⟩ := subsidy_endpoint_comparison a b hab v (v a) (col (bundle_of σ d))
    (v b) (col (insert e (bundle_of σ d))) le (col Z) hz' rep (Equiv.refl _)
  let q := fun j => if j = b then d else π j
  refine ⟨q ∘ τ.symm,?_,?_,?_⟩
  · have iq : Function.Injective q := by
      intro i j h
      unfold q at h
      split_ifs at h with h₁ h₂ h₃
      · exact h₁.trans h₂.symm
      · exact (avoid j h.symm).elim
      · exact (avoid i h).elim
      · exact hi h
    exact iq.comp τ.symm.injective
  · intro i
    simp only [Function.comp_apply,q]
    split
    · intro h
      subst c
      omega
    · intro h
      exact ‹τ.symm i ≠ b› (hi (h.trans hb.symm))
  · have splitSum (f : Fin n → ℝ) :
        (∑ j, f j) = (∑ j, if j = a ∨ j = b then 0 else f j) + f a + f b := by
      calc
        _ = ∑ j, ((if j = a ∨ j = b then 0 else f j) +
            (if j = a then f j else 0) + (if j = b then f j else 0)) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases h : j = a
          · subst j
            simp [hab]
          by_cases k : j = b
          · subst j
            simp [hab.symm]
          simp [h,k]
        _ = _ := by simp [sum_add_distrib]
    rw [← Equiv.sum_comp τ (fun i => w i (bundle_of σ ((q ∘ τ.symm) i)))]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rw [splitSum (fun i => w i (bundle_of σ (π i))),
      splitSum (fun j => w (τ j) (bundle_of σ (q j)))]
    have other :
        (∑ j, if j = a ∨ j = b then 0 else w (τ j) (bundle_of σ (q j))) =
        ∑ j, if j = a ∨ j = b then 0 else w (τ j) (bundle_of σ (π j)) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j = b
      · simp [h]
      simp [q,h]
    rw [other, show q a = π a from if_neg hab, show q b = d from if_pos rfl]
    exact ht
