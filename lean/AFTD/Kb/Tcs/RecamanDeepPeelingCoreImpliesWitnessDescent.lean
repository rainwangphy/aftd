import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepPeelingRound
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanDeepPeelingStep
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.G

/-!
# recaman_deep_peeling_core_implies_witness_descent

Topic: combinatorics   Node: 14f5a5cf2671

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, sections 3 and 7. Iterated assignments and their invariant are internal reductions.

If first-descents did not collide in the first k rounds, and the remaining free descents cover the number of remaining targets, then the original witness–descent inequality holds on this walk.
-/

private lemma recaman_deep_peeling_core_implies_witness_descent_step_card {N : ℕ} (W : Fin N → Finset (Fin N))
    (q : Finset (Fin N) × Finset (Fin N))
    (hinj : ∀ t ∈ Finset.filter (fun t => (W t \ q.2).card = 2) q.1,
            ∀ v ∈ Finset.filter (fun t => (W t \ q.2).card = 2) q.1,
              ∀ d ∈ W t \ q.2, d ∈ W v \ q.2 →
              (∀ e ∈ W t \ q.2, d ≤ e) → (∀ e ∈ W v \ q.2, d ≤ e) → t = v) :
    (recaman_deep_peeling_step W q).1.card + (recaman_deep_peeling_step W q).2.card
      = q.1.card + q.2.card := by
  classical
  let R : Fin N → Finset (Fin N) := fun t => W t \ q.2
  let small : Finset (Fin N) := Finset.filter (fun t => (R t).card = 2) q.1
  let pay : Finset (Fin N) := Finset.filter (fun d => ∃ t ∈ small, d ∈ R t ∧ ∀ e ∈ R t, d ≤ e) Finset.univ
  have hstep1 : (recaman_deep_peeling_step W q).1 = q.1 \ small := rfl
  have hstep2 : (recaman_deep_peeling_step W q).2 = q.2 ∪ pay := rfl
  have mem_small : ∀ t, t ∈ small ↔ t ∈ q.1 ∧ (R t).card = 2 := by
    intro t; exact Finset.mem_filter
  have mem_pay : ∀ d, d ∈ pay ↔ ∃ t ∈ small, d ∈ R t ∧ ∀ e ∈ R t, d ≤ e := by
    intro d
    change d ∈ Finset.filter (fun d => ∃ t ∈ small, d ∈ R t ∧ ∀ e ∈ R t, d ≤ e) Finset.univ ↔ _
    rw [Finset.mem_filter]
    simp
  have hsmall_sub : small ⊆ q.1 := fun t ht => (mem_small t).mp ht |>.1
  have hpay_disj : Disjoint q.2 pay := by
    rw [Finset.disjoint_left]
    intro d hd2 hdp
    obtain ⟨t, ht, hdR, -⟩ := (mem_pay d).mp hdp
    exact (Finset.mem_sdiff.mp hdR).2 hd2
  have hcard_pay : pay.card = small.card := by
    let g : Fin N → Fin N := fun t => if h : (R t).Nonempty then (R t).min' h else t
    have hpay_img : pay = small.image g := by
      ext d
      rw [mem_pay, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, hdR, hdle⟩
        have hne : (R t).Nonempty := ⟨d, hdR⟩
        refine ⟨t, ht, ?_⟩
        have hg : g t = (R t).min' hne := dif_pos hne
        have hmin : (R t).min' hne = d := by
          rw [Finset.min'_eq_iff]; exact ⟨hdR, hdle⟩
        rw [hg, hmin]
      · rintro ⟨t, ht, rfl⟩
        have ht2 : (R t).card = 2 := (mem_small t).mp ht |>.2
        have hne : (R t).Nonempty := Finset.card_pos.mp (by rw [ht2]; norm_num)
        have hg : g t = (R t).min' hne := dif_pos hne
        rw [hg]
        exact ⟨t, ht, Finset.min'_mem _ _, fun e he => Finset.min'_le _ _ he⟩
    have hinj_g : Set.InjOn g (small : Set (Fin N)) := by
      intro t ht v hv hgtv
      have ht2 : (R t).card = 2 := (mem_small t).mp ht |>.2
      have hv2 : (R v).card = 2 := (mem_small v).mp hv |>.2
      have hnet : (R t).Nonempty := Finset.card_pos.mp (by rw [ht2]; norm_num)
      have hnev : (R v).Nonempty := Finset.card_pos.mp (by rw [hv2]; norm_num)
      have hgt : g t = (R t).min' hnet := dif_pos hnet
      have hgv : g v = (R v).min' hnev := dif_pos hnev
      have hd_eq : (R t).min' hnet = (R v).min' hnev := by rw [← hgt, ← hgv]; exact hgtv
      exact hinj t ht v hv ((R t).min' hnet) (Finset.min'_mem _ _)
        (by rw [hd_eq]; exact Finset.min'_mem _ _)
        (fun e he => Finset.min'_le (R t) e he)
        (fun e he => by rw [hd_eq]; exact Finset.min'_le (R v) e he)
    rw [hpay_img, Finset.card_image_of_injOn hinj_g]
  have h1 : (q.1 \ small).card + small.card = q.1.card := Finset.card_sdiff_add_card_eq_card hsmall_sub
  have h2 : (q.2 ∪ pay).card = q.2.card + pay.card := Finset.card_union_of_disjoint hpay_disj
  rw [hstep1, hstep2, h2, hcard_pay]
  omega

private lemma recaman_deep_peeling_core_implies_witness_descent_step_mem_second {N : ℕ}
    (W : Fin N → Finset (Fin N)) (q : Finset (Fin N) × Finset (Fin N)) (d : Fin N) :
    d ∈ (recaman_deep_peeling_step W q).2 ↔
      d ∈ q.2 ∨ ∃ t ∈ Finset.filter (fun t => (W t \ q.2).card = 2) q.1,
        d ∈ W t \ q.2 ∧ ∀ e ∈ W t \ q.2, d ≤ e := by
  rw [show (recaman_deep_peeling_step W q).2 = q.2 ∪ Finset.filter (fun d => ∃ t ∈ Finset.filter (fun t => (W t \ q.2).card = 2) q.1, d ∈ W t \ q.2 ∧ ∀ e ∈ W t \ q.2, d ≤ e) Finset.univ from rfl]
  rw [Finset.mem_union, Finset.mem_filter]
  simp

theorem recaman_deep_peeling_core_implies_witness_descent {N : ℕ} (u : Fin (N+1) → ℤ)
    (k : ℕ) (hu : finite_walk N u)
    (safe : ∀ j<k, let q := recaman_deep_peeling_round u j
      let R := fun t => recaman_deep_free_window_descents u t \ q.2
      ∀ t∈q.1, ∀ v∈q.1, (R t).card=2 → (R v).card=2 →
        ∀ d∈R t, d∈R v → (∀ e∈R t,d≤e) → (∀ e∈R v,d≤e) → t=v)
    (core : (recaman_deep_peeling_round u k).1.card ≤
      ((finite_walk_down_steps u \ (recaman_shallow_witness_targets u).image
        (recaman_shallow_area_assignment u)) \ (recaman_deep_peeling_round u k).2).card) :
    (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  classical
  let W : Fin N → Finset (Fin N) := recaman_deep_free_window_descents u
  let D : Finset (Fin N) := finite_walk_down_steps u
  let S : Finset (Fin N) := recaman_shallow_witness_targets u
  let A : Fin N → Fin N := recaman_shallow_area_assignment u
  let img : Finset (Fin N) := S.image A
  let deep : Finset (Fin N) := finite_walk_witnessed_up_steps u \ S
  let T : ℕ → Finset (Fin N) := fun j => (recaman_deep_peeling_round u j).1
  let P : ℕ → Finset (Fin N) := fun j => (recaman_deep_peeling_round u j).2
  obtain ⟨hinjA, hcharge⟩ := recaman_shallow_area_partial_matching u hu
  have himg_sub : img ⊆ D := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    exact (hcharge t ht).1
  have hcard_img : S.card = img.card := (Finset.card_image_of_injOn hinjA).symm
  have hW : ∀ t, W t ⊆ D \ img := by
    intro t e he
    exact (Finset.mem_filter.mp he).1
  have invariant : ∀ j, j ≤ k → (T j).card + (P j).card = deep.card := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : T 0 = deep := rfl
      have h0' : P 0 = ∅ := rfl
      rw [h0, h0']
      simp
    | succ j ih =>
      intro hj
      have hlt : j < k := Nat.lt_of_succ_le hj
      have ihj := ih (Nat.le_of_lt hlt)
      have hsafe' := safe j hlt
      have hstep : (recaman_deep_peeling_step W (recaman_deep_peeling_round u j)).1.card
          + (recaman_deep_peeling_step W (recaman_deep_peeling_round u j)).2.card
          = (recaman_deep_peeling_round u j).1.card + (recaman_deep_peeling_round u j).2.card := by
        refine recaman_deep_peeling_core_implies_witness_descent_step_card W (recaman_deep_peeling_round u j) ?_
        intro t ht v hv
        exact hsafe' t (Finset.mem_filter.mp ht).1 v (Finset.mem_filter.mp hv).1
          (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hv).2
      have hTsucc : T (j+1) = (recaman_deep_peeling_step W (recaman_deep_peeling_round u j)).1 := rfl
      have hPsucc : P (j+1) = (recaman_deep_peeling_step W (recaman_deep_peeling_round u j)).2 := rfl
      rw [hTsucc, hPsucc, hstep]
      exact ihj
  have hP_sub : ∀ j, j ≤ k → P j ⊆ D \ img := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : P 0 = ∅ := rfl
      rw [h0]; exact Finset.empty_subset _
    | succ j ih =>
      intro hj
      have hlt : j < k := Nat.lt_of_succ_le hj
      have ihj := ih (Nat.le_of_lt hlt)
      have hPsucc : P (j+1) = (recaman_deep_peeling_step W (recaman_deep_peeling_round u j)).2 := rfl
      rw [hPsucc]
      intro d hd
      rw [recaman_deep_peeling_core_implies_witness_descent_step_mem_second] at hd
      rcases hd with hd | ⟨t, ht, hdW, -⟩
      · exact ihj hd
      · exact hW t (Finset.mem_sdiff.mp hdW).1
  have hPk_sub : P k ⊆ D \ img := hP_sub k (le_refl k)
  have hinv := invariant k (le_refl k)
  have hcard_sdiff : ((D \ img) \ P k).card + (P k).card = (D \ img).card :=
    Finset.card_sdiff_add_card_eq_card hPk_sub
  have hcore : (T k).card ≤ ((D \ img) \ P k).card := core
  have hdeep_le : deep.card ≤ (D \ img).card := by
    calc deep.card = (T k).card + (P k).card := hinv.symm
      _ ≤ ((D \ img) \ P k).card + (P k).card := Nat.add_le_add_right hcore _
      _ = (D \ img).card := hcard_sdiff
  have hSsub : S ⊆ finite_walk_witnessed_up_steps u := by
    intro t ht; exact (Finset.mem_filter.mp ht).1
  have hcard_sdiff2 : deep.card + S.card = (finite_walk_witnessed_up_steps u).card :=
    Finset.card_sdiff_add_card_eq_card hSsub
  have hDcard : (D \ img).card + img.card = D.card :=
    Finset.card_sdiff_add_card_eq_card himg_sub
  rw [← hcard_sdiff2, hcard_img]
  calc deep.card + img.card ≤ (D \ img).card + img.card := Nat.add_le_add_right hdeep_le _
    _ = D.card := hDcard
