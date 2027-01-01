import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# finite_holder_menu_iff

Topic: fair_division   Node: 7b53f7e1c90a

Provenance: helper lemma. Helper for efx_holder_menu_iff. IN-3724, OP-7. Eliminate the unknown strictly increasing row by a finite covering test.

Fix a good g in a bundle H, a family R of bundles omitting g, and finitely many options a with sets S(a) and tests D(a). If g belongs to S(a), every d in D(a) must omit g. Every strictly increasing real set function w with w(r) at most w(H) on R admits an option for which all tests are worth at most S(a), strictly less if S(a) contains g, exactly when there is a nonempty subfamily C as follows. For every a in C and d in D(a), some b in C has S(b) containing d, or S(b) containing H with d contained in some r in R and at least one of S(a), S(b), d different from H, H, r respectively.
-/

theorem finite_holder_menu_iff {m : ℕ} {α : Type} (g : Fin m) (H : Finset (Fin m)) (hgH : g ∈ H)
    (L : Finset α) (S : α → Finset (Fin m)) (D : α → Finset (Finset (Fin m)))
    (R : Finset (Finset (Fin m))) (hr : ∀ r ∈ R, g ∉ r)
    (hd : ∀ a ∈ L, ∀ d ∈ D a, g ∈ S a → g ∉ d) :
    (∀ w : Finset (Fin m) → ℝ, StrictMono w → (∀ r ∈ R, w r ≤ w H) →
       ∃ a ∈ L, ∀ d ∈ D a, w d ≤ w (S a) ∧ (g ∈ S a → w d < w (S a))) ↔
    (∃ C ⊆ L, C.Nonempty ∧ ∀ a ∈ C, ∀ d ∈ D a, ∃ b ∈ C,
      d ⊆ S b ∨ (H ⊆ S b ∧ ∃ r ∈ R, d ⊆ r ∧
        (S a ≠ H ∨ S b ≠ H ∨ d ≠ r))) := by
  classical
  let cover (a : α) (d : Finset (Fin m)) (b : α) :=
    d ⊆ S b ∨ (H ⊆ S b ∧ ∃ r ∈ R, d ⊆ r ∧
      (S a ≠ H ∨ S b ≠ H ∨ d ≠ r))
  let bad (w : Finset (Fin m) → ℝ) (a : α) :=
    ∃ d ∈ D a, w (S a) < w d ∨ (g ∈ S a ∧ w (S a) ≤ w d)
  constructor
  · intro hall
    by_contra hno
    have build (F : Finset α) (hF : F ⊆ L) :
        ∃ w : Finset (Fin m) → ℝ, StrictMono w ∧ (∀ r ∈ R, w r ≤ w H) ∧
          ∀ a ∈ F, bad w a := by
      induction F using Finset.strongInductionOn with
      | _ F ih =>
        rcases F.eq_empty_or_nonempty with h | h
        · subst F
          refine ⟨fun T => (T.card : ℝ) + if g ∈ T then (m : ℝ) else 0, ?_, ?_, by simp⟩
          · intro T U htu
            have hc : (T.card : ℝ) < U.card := by exact_mod_cast Finset.card_lt_card htu
            apply add_lt_add_of_lt_of_le hc
            by_cases ht : g ∈ T
            · simp [ht, (show T ⊆ U from htu.le) ht]
            · simp [ht]; split <;> positivity
          · intro r hr'
            have hc : (r.card : ℝ) ≤ m := by exact_mod_cast
              (show r.card ≤ m by simpa using Finset.card_le_univ r)
            simp [hr _ hr', hgH]
            linarith
        have pick : ∃ a ∈ F, ∃ d ∈ D a, ∀ b ∈ F, ¬ cover a d b := by
          by_contra! hj
          exact hno ⟨F, hF, h, hj⟩
        obtain ⟨a, ha, d, hda, miss⟩ := pick
        obtain ⟨w, hw, hwR, hwF⟩ := ih (F.erase a) (Finset.erase_ssubset ha)
          ((Finset.erase_subset _ _).trans hF)
        have extend (P : Finset (Fin m) → Prop) [DecidablePred P]
            (hp : Monotone P) (δ : ℝ) (hδ : 0 ≤ δ)
            (hs : ∀ b ∈ F, ¬ P (S b))
            (hr' : ∀ r ∈ R, w r + (if P r then δ else 0) ≤ w H + (if P H then δ else 0))
            (ha' : w (S a) < w d + (if P d then δ else 0) ∨
              (g ∈ S a ∧ w (S a) ≤ w d + (if P d then δ else 0))) :
            ∃ v : Finset (Fin m) → ℝ, StrictMono v ∧ (∀ r ∈ R, v r ≤ v H) ∧
              ∀ b ∈ F, bad v b := by
          let v := fun T => w T + (if P T then δ else 0)
          have ge (T) : w T ≤ v T := by
            simp only [v, le_add_iff_nonneg_right]
            split <;> first | exact hδ | exact le_rfl
          have eq (b) (hb : b ∈ F) : v (S b) = w (S b) := by simp [v, hs b hb]
          refine ⟨v, ?_, hr', ?_⟩
          · intro T U htu
            apply add_lt_add_of_lt_of_le (hw htu)
            by_cases ht : P T
            · simp [ht, hp htu.le ht]
            · simp only [if_neg ht]
              split <;> first | exact hδ | exact le_rfl
          · intro b hb
            by_cases he : b = a
            · subst b
              refine ⟨d, hda, ?_⟩
              rw [eq _ ha]
              exact ha'
            obtain ⟨e, he', h1 | ⟨h2, h3⟩⟩ := hwF b (Finset.mem_erase.mpr ⟨he, hb⟩)
            · exact ⟨e, he', .inl ((eq _ hb).trans_lt (h1.trans_le (ge e)))⟩
            · exact ⟨e, he', .inr ⟨h2, (eq _ hb).trans_le (h3.trans (ge e))⟩⟩
        have hmiss (b) (hb : b ∈ F) : ¬ d ⊆ S b := fun e => miss b hb (.inl e)
        let Q := ∃ r ∈ R, d ⊆ r
        by_cases both : Q ∧ ∃ b ∈ F, H ⊆ S b
        · obtain ⟨⟨r, hrr, hdr⟩, b, hb, hgb⟩ := both
          have hsa : S a = H := by
            by_contra hne
            exact miss b hb (.inr ⟨hgb, r, hrr, hdr, .inl hne⟩)
          have forced (e) (he : e ∈ R) (hde : d ⊆ e) : d = e := by
            by_contra hne
            exact miss b hb (.inr ⟨hgb, e, he, hde, .inr (.inr hne)⟩)
          have hle := (hw.monotone (show d ≤ r from hdr)).trans (hwR r hrr)
          refine extend (fun T => d ⊆ T) (fun _ _ htu he => he.trans htu)
            (w H - w d) (sub_nonneg.mpr hle) hmiss ?_ ?_
          · intro e he
            have hn : ¬d ⊆ H := hsa ▸ hmiss a ha
            simp only [if_neg hn, add_zero]
            split
            · rename_i hh
              rw [← forced e he hh]
              linarith
            · simpa using hwR e he
          · right
            simp [hsa, hgH]
        · let P := fun T : Finset (Fin m) => d ⊆ T ∨ (Q ∧ H ⊆ T)
          have hp : Monotone P := by
            intro T U htu
            exact fun h => h.imp (fun h => h.trans htu) (fun h => ⟨h.1, h.2.trans htu⟩)
          let δ := max 0 (w (S a) - w d + 1)
          have hδ : 0 ≤ δ := le_max_left _ _
          refine extend P hp δ hδ ?_ ?_ ?_
          · intro b hb h'
            exact h'.elim (hmiss b hb) (fun h => both ⟨h.1, b, hb, h.2⟩)
          · intro e he
            apply add_le_add (hwR e he)
            by_cases hpe : P e
            · have hpg : P H := .inr ⟨hpe.elim (fun h => ⟨e, he, h⟩) And.left, Finset.Subset.refl H⟩
              simp [hpe, hpg]
            · simp only [if_neg hpe]
              split <;> first | exact hδ | exact le_rfl
          · left
            rw [if_pos (show P d from .inl (Finset.Subset.refl d))]
            linarith [show w (S a) - w d + 1 ≤ δ from le_max_right _ _]
    obtain ⟨w, hw, hr', hb⟩ := build L (Finset.Subset.refl L)
    obtain ⟨a, ha, hgood⟩ := hall w hw hr'
    obtain ⟨d, hd', hlt | ⟨hg, hle⟩⟩ := hb a ha
    · exact hlt.not_ge (hgood d hd').1
    · exact hle.not_gt ((hgood d hd').2 hg)
  · rintro ⟨C, hCL, hn, hc⟩ w hw hwR
    have preferred : ∃ a ∈ C, (∀ b ∈ C, w (S b) ≤ w (S a)) ∧
        (∀ b ∈ C, S b = H → w (S a) ≤ w H → S a = H) := by
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image C (fun a => w (S a)) hn
      by_cases h : ∃ b ∈ C, S b = H ∧ w (S a) ≤ w H
      · obtain ⟨b, hb, he, hle⟩ := h
        refine ⟨b, hb, fun c hc => ?_, fun _ _ _ _ => he⟩
        rw [he]
        exact (hmax c hc).trans hle
      · exact ⟨a, ha, hmax, fun b hb he hle => (h ⟨b, hb, he, hle⟩).elim⟩
    obtain ⟨a, ha, hmax, pref⟩ := preferred
    have le (i) (hi : i ∈ C) (d) (hid : d ∈ D i) : w d ≤ w (S a) := by
      obtain ⟨b, hb, h | ⟨hg, r, hr', hdr, -⟩⟩ := hc i hi d hid
      · exact (hw.monotone h).trans (hmax b hb)
      · exact (hw.monotone hdr).trans ((hwR r hr').trans
          ((hw.monotone (show H ≤ S b from hg)).trans (hmax b hb)))
    by_cases ok : ∀ d ∈ D a, g ∈ S a → w d < w (S a)
    · exact ⟨a, hCL ha, fun d h => ⟨le a ha d h, ok d h⟩⟩
    push Not at ok
    obtain ⟨d, hd', hg, hge⟩ := ok
    obtain ⟨b, hb, h | ⟨hgb, r, hr', hdr, hne⟩⟩ := hc a ha d hd'
    · have hbe : w (S a) ≤ w (S b) := hge.trans (hw.monotone h)
      have hnot : g ∉ S b := by
        intro hgb
        have hlt := hw (lt_of_le_of_ne (show d ≤ S b from h)
          (fun he => hd a (hCL ha) d hd' hg (he.symm ▸ hgb)))
        exact (hge.trans_lt (hlt.trans_le (hmax b hb))).false
      exact ⟨b, hCL hb, fun e he =>
        ⟨(le b hb e he).trans hbe, fun h => (hnot h).elim⟩⟩
    · have hdg := (hw.monotone (show d ≤ r from hdr)).trans (hwR r hr')
      have hgb' : H ≤ S b := hgb
      have he : S b = H := by
        by_contra h
        exact (hw (lt_of_le_of_ne hgb' (Ne.symm h))).not_ge
          ((hmax b hb).trans (hge.trans hdg))
      have hea := pref b hb he (hge.trans hdg)
      rcases hne with h | h | h
      · exact (h hea).elim
      · exact (h he).elim
      · apply False.elim
        apply (hw (lt_of_le_of_ne (show d ≤ r from hdr) h)).not_ge
        rw [hea] at hge
        exact (hwR r hr').trans hge
