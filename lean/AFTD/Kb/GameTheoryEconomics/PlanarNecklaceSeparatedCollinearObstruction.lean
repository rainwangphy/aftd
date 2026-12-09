import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CutSignOfMemClosure
import AFTD.Kb.GameTheoryEconomics.StraightCutOpenCell
import AFTD.Kb.GameTheoryEconomics.StraightLine

/-!
# planar_necklace_separated_collinear_obstruction

Topic: fair_division   Node: 0fe8153d3617

Provenance: helper lemma. Geometric obstruction for the incident-open-cell formulation of OP-436, arXiv:2610.27956, §1.1 and Conjecture 3.

With at most two lines, three points on the x-axis strictly to the left of three further points cannot each be assigned incident open cells so that the three left labels are distinct and the three right labels are distinct. The left and right triples may use different sets of cells.
-/

private theorem necklace_affine_coordinates (l : StraightLine) (x y : ℝ) :
    l.cut (x,y) = x * l.cut.linear (1,0) + y * l.cut.linear (0,1) + l.cut 0 := by
  have he : (x, y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
  calc
    _ = l.cut.linear (x,y) + l.cut 0 := congrFun l.cut.decomp _
    _ = _ := by rw [he, map_add, map_smul, map_smul]; rfl

private theorem necklace_both_bits {m : ℕ} (hm : m < 3) (s : Fin 3 → Fin m → Bool)
    (hi : Function.Injective s) (j : Fin m) (b : Bool) : ∃ i, s i j = b := by
  interval_cases m <;> revert s <;> decide +revert

theorem planar_necklace_separated_collinear_obstruction
    {m : ℕ} (hm : m < 3) (L : Fin m → StraightLine)
    (s t : Fin 3 → Fin m → Bool) (hs : Function.Injective s) (ht : Function.Injective t)
    (r b : Fin 3 → ℝ) (hsep : ∀ i j, r i < b j)
    (hr : ∀ i, (r i, 0) ∈ closure (straight_cut_open_cell L (s i)))
    (hb : ∀ i, (b i, 0) ∈ closure (straight_cut_open_cell L (t i))) : False := by
  classical
  have haxis (j : Fin m) : (L j).cut.linear (1,0) = 0 ∧ (L j).cut 0 = 0 := by
    obtain ⟨rp, hrp⟩ := necklace_both_bits hm s hs j true
    obtain ⟨rn, hrn⟩ := necklace_both_bits hm s hs j false
    obtain ⟨bp, hbp⟩ := necklace_both_bits hm t ht j true
    obtain ⟨bn, hbn⟩ := necklace_both_bits hm t ht j false
    have hp := (cut_sign_of_mem_closure _ _ _ (hr rp) j).1 hrp
    have hn := (cut_sign_of_mem_closure _ _ _ (hr rn) j).2 hrn
    have hq := (cut_sign_of_mem_closure _ _ _ (hb bp) j).1 hbp
    have hk := (cut_sign_of_mem_closure _ _ _ (hb bn) j).2 hbn
    simp only [necklace_affine_coordinates, zero_mul, add_zero] at hp hn hq hk
    have ha : (L j).cut.linear (1,0) = 0 := by
      rcases lt_trichotomy ((L j).cut.linear (1,0)) 0 with ha | ha | ha
      · linarith [mul_lt_mul_of_neg_right (hsep rn bp) ha]
      · exact ha
      · linarith [mul_lt_mul_of_pos_right (hsep rp bn) ha]
    exact ⟨ha, le_antisymm (by simpa [ha] using hn) (by simpa [ha] using hp)⟩
  have hnon (i : Fin 3) : (straight_cut_open_cell L (s i)).Nonempty :=
    Set.Nonempty.of_closure ⟨_, hr i⟩
  choose p hcell using hnon
  let side (i : Fin 3) : Bool := decide (0 < (p i).2)
  have hi : Function.Injective side := by
    intro i k hik
    apply hs
    funext j
    have h1 := hcell i j
    have h2 := hcell k j
    change (if s i j then 0 < (L j).cut (p i) else (L j).cut (p i) < 0) at h1
    change (if s k j then 0 < (L j).cut (p k) else (L j).cut (p k) < 0) at h2
    rw [necklace_affine_coordinates (L j) (p i).1 (p i).2, (haxis j).1, (haxis j).2] at h1
    rw [necklace_affine_coordinates (L j) (p k).1 (p k).2, (haxis j).1, (haxis j).2] at h2
    have hside : (0 < (p i).2) ↔ (0 < (p k).2) := by simpa only [side, decide_eq_decide] using hik
    cases e1 : s i j <;> cases e2 : s k j <;> simp_all only [mul_zero, zero_add, add_zero, Bool.false_eq_true, if_false, if_true, Bool.true_eq_false]
    all_goals rcases lt_trichotomy ((L j).cut.linear (0,1)) 0 with h | h | h <;>
      simp_all [mul_pos_iff, mul_neg_iff, not_lt_of_ge, le_of_lt]
  have hcard := Fintype.card_le_of_injective _ hi
  simp at hcard
