import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# matroid_hidden_balanced_fixed_splits_obstruction

Topic: algorithms   Node: a09e365e9bcd

Provenance: helper lemma. Balanced supplied-anchor hidden-class restriction of OP-1998 (arXiv:2611.23624).

For k colors each appearing d≥2 times among kd rows, and any fixed list of m partitions of the rows into d bins, there exists a balanced coloring for which every one of those partitions has at most (d−1)d^m singleton-colored rows. A singleton-colored row is the unique occurrence of its color in its bin. Thus no bounded number of predetermined partitions can certify a constant fraction of all balanced inputs uniformly as k grows with d fixed.
-/

private lemma matroid_hidden_balanced_fixed_splits_obstruction_card_fin_div_eq
    (n d i : ℕ) (hd : 0 < d) (hi : i < n / d) :
    (Finset.univ.filter (fun j : Fin n => j.val / d = i)).card = d := by
  have h_le : i * d + d ≤ n := by
    have h1 : i + 1 ≤ n / d := Nat.succ_le_of_lt hi
    have h2 : (i + 1) * d ≤ n := by
      calc (i + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d h1
        _ ≤ n := Nat.div_mul_le_self n d
    simpa [Nat.add_mul] using h2
  have hbij : (Finset.univ.filter (fun j : Fin n => j.val / d = i)).card = (Finset.univ : Finset (Fin d)).card := by
    apply Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n => j.val / d = i)) =>
      (⟨j.val % d, Nat.mod_lt _ hd⟩ : Fin d))
    · intro j hj
      exact Finset.mem_univ _
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      have hmod : j1.val % d = j2.val % d := by simpa using heq
      have hdiv : j1.val / d = j2.val / d := by rw [hj1, hj2]
      have h : j1.val = j2.val := by
        calc j1.val = d * (j1.val / d) + j1.val % d := (Nat.div_add_mod j1.val d).symm
          _ = d * (j2.val / d) + j2.val % d := by rw [hdiv, hmod]
          _ = j2.val := Nat.div_add_mod j2.val d
      exact Fin.ext h
    · intro r hr
      refine ⟨⟨i * d + r.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_comm i d, Nat.mul_add_div hd]
        simp [Nat.div_eq_of_lt r.isLt]
      · simp [Nat.mod_eq_of_lt r.isLt]
  simpa using hbij

private lemma matroid_hidden_balanced_fixed_splits_obstruction_exists_balanced_coloring_with_few_mixed
    {β : Type*} [Fintype β] [DecidableEq β]
    (d : ℕ) (hd : 2 ≤ d) :
    ∀ (k : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (f : α → β),
      Fintype.card α = k * d →
      ∃ g : α → Fin k,
        (∀ c, (Finset.univ.filter (fun x => g x = c)).card = d) ∧
        (Finset.univ.filter (fun x => ∃ y, g y = g x ∧ f y ≠ f x)).card ≤ (d - 1) * Fintype.card β := by
  intro k
  induction k with
  | zero =>
      intro α _ _ f hcard
      haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      refine ⟨fun x => isEmptyElim x, ?_, ?_⟩
      · intro c
        exact Fin.elim0 c
      · simp
  | succ k ih =>
      intro α _ _ f hcard
      let fiber : β → Finset α := fun b => Finset.univ.filter (fun x => f x = b)
      by_cases h : ∃ b : β, d ≤ (fiber b).card
      · obtain ⟨b, hb⟩ := h
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hb
        let α' := ↥(Finset.univ \ S)
        let f' : α' → β := fun x => f x.val
        have hcard' : Fintype.card α' = k * d := by
          dsimp [α']
          rw [Fintype.card_coe, Finset.card_univ_sdiff]
          rw [hS_card, hcard]
          have : (k + 1) * d - d = k * d := by
            rw [Nat.add_mul, one_mul]
            omega
          rw [this]
        obtain ⟨g', hg'_fiber, hg'_mixed⟩ := ih f' hcard'
        let g : α → Fin (k + 1) := fun x =>
          if hx : x ∈ S then 0
          else Fin.succ (g' ⟨x, by simp [hx]⟩)
        refine ⟨g, ?_, ?_⟩
        · intro c
          refine Fin.cases ?_ ?_ c
          · have hS_eq : (Finset.univ.filter (fun x => g x = (0 : Fin (k+1)))) = S := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
              constructor
              · intro hx
                by_contra hxS
                simp [hxS] at hx
              · intro hxS
                simp [hxS]
            rw [hS_eq, hS_card]
          · intro c'
            have hbij : (Finset.univ.filter (fun x => g x = Fin.succ c')).card =
                (Finset.univ.filter (fun x' : α' => g' x' = c')).card := by
              refine Finset.card_bij (fun (x : α) (hx : x ∈ Finset.univ.filter (fun x => g x = Fin.succ c')) =>
                (⟨x, by
                  have hxS : x ∉ S := by
                    intro hxS
                    have hx0 : g x = 0 := by simp [g, hxS]
                    have hxsucc : g x = Fin.succ c' := (Finset.mem_filter.mp hx).2
                    rw [hx0] at hxsucc
                    exact (Fin.succ_ne_zero c') hxsucc.symm
                  simp [hxS]⟩ : α')) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                have hxS : x ∉ S := by
                  intro hxS
                  have hx0 : g x = 0 := by simp [g, hxS]
                  rw [hx0] at hx
                  exact (Fin.succ_ne_zero c') hx.symm
                have hx' : g x = Fin.succ (g' ⟨x, by simp [hxS]⟩) := by simp [g, hxS]
                rw [hx'] at hx
                exact (Fin.succ_inj).mp hx
              · intro x1 hx1 x2 hx2 heq
                exact congrArg Subtype.val heq
              · intro x' hx'
                refine ⟨x'.val, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hx'S : x'.val ∉ S := (Finset.mem_sdiff.mp x'.2).2
                  have hx'g : g' x' = c' := by simpa using hx'
                  have hx'eq : (⟨x'.val, by simp [hx'S]⟩ : α') = x' := Subtype.ext rfl
                  simp [g, hx'eq, hx'g]
                  exact fun hxS => (hx'S hxS).elim
                · exact Subtype.ext rfl
            rw [hbij, hg'_fiber c']
        · have hmixed_eq : (Finset.univ.filter (fun x : α => ∃ y : α, g y = g x ∧ f y ≠ f x)) =
              (Finset.univ.filter (fun x' : α' => ∃ y' : α', g' y' = g' x' ∧ f' y' ≠ f' x')).image (fun x' => x'.val) := by
            ext x
            constructor
            · intro hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              obtain ⟨y, hgy, hfy⟩ := hx
              have hxS : x ∉ S := by
                intro hxS
                have hx0 : g x = 0 := by simp [g, hxS]
                have hy0 : g y = 0 := by rw [hgy, hx0]
                have hyS : y ∈ S := by
                  by_contra hyS
                  have hy_succ : g y = Fin.succ (g' ⟨y, by simp [hyS]⟩) := by simp [g, hyS]
                  rw [hy_succ] at hy0
                  exact (Fin.succ_ne_zero _) hy0
                have hfy_eq : f y = f x := by
                  have hyF : y ∈ fiber b := hS_sub hyS
                  have hxF : x ∈ fiber b := hS_sub hxS
                  simp [fiber] at hyF hxF
                  rw [hyF, hxF]
                exact hfy hfy_eq
              refine Finset.mem_image.mpr ⟨⟨x, by simp [hxS]⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hx_succ : g x = Fin.succ (g' ⟨x, by simp [hxS]⟩) := by simp [g, hxS]
              have hy0 : g y ≠ 0 := by
                rw [hgy, hx_succ]
                exact Fin.succ_ne_zero _
              have hyS : y ∉ S := by
                intro hyS
                have hy0' : g y = 0 := by simp [g, hyS]
                exact hy0 hy0'
              refine ⟨⟨y, by simp [hyS]⟩, ?_, ?_⟩
              · have hy_succ : g y = Fin.succ (g' ⟨y, by simp [hyS]⟩) := by simp [g, hyS]
                rw [hy_succ, hx_succ] at hgy
                exact (Fin.succ_inj).mp hgy
              · simpa [f'] using hfy
            · intro hx
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              obtain ⟨x', hx'mem, rfl⟩ := hx
              obtain ⟨y', hgy', hfy'⟩ := hx'mem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hx'S : x'.val ∉ S := (Finset.mem_sdiff.mp x'.2).2
              have hy'S : y'.val ∉ S := (Finset.mem_sdiff.mp y'.2).2
              refine ⟨y'.val, ?_, ?_⟩
              · have hx_succ : g x'.val = Fin.succ (g' ⟨x'.val, by simp [hx'S]⟩) := by simp [g, hx'S]
                have hy_succ : g y'.val = Fin.succ (g' ⟨y'.val, by simp [hy'S]⟩) := by simp [g, hy'S]
                have hx'eq : (⟨x'.val, by simp [hx'S]⟩ : α') = x' := Subtype.ext rfl
                have hy'eq : (⟨y'.val, by simp [hy'S]⟩ : α') = y' := Subtype.ext rfl
                rw [hx_succ, hy_succ, hx'eq, hy'eq]
                rw [hgy']
              · simpa [f'] using hfy'
          calc (Finset.univ.filter (fun x => ∃ y, g y = g x ∧ f y ≠ f x)).card
              = ((Finset.univ.filter (fun x' : α' => ∃ y' : α', g' y' = g' x' ∧ f' y' ≠ f' x')).image (fun x' => x'.val)).card := by rw [hmixed_eq]
            _ = (Finset.univ.filter (fun x' : α' => ∃ y' : α', g' y' = g' x' ∧ f' y' ≠ f' x')).card := Finset.card_image_of_injective _ (fun x1 x2 h => Subtype.ext h)
            _ ≤ (d - 1) * Fintype.card β := hg'_mixed
      · -- Case 2: no fiber has size ≥ d
        have hlt : ∀ b : β, (fiber b).card < d := by
          intro b
          have hb : ¬ d ≤ (fiber b).card := by
            intro hb
            exact h ⟨b, hb⟩
          omega
        have hcard_le : Fintype.card α ≤ (d - 1) * Fintype.card β := by
          have hsum : Fintype.card α = ∑ b : β, (fiber b).card := by
            rw [← Finset.card_univ (α := α)]
            rw [Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β)) (f := f)]
            · intro x hx
              exact Finset.mem_univ _
          calc Fintype.card α = ∑ b : β, (fiber b).card := hsum
            _ ≤ ∑ b : β, (d - 1) := by
              apply Finset.sum_le_sum
              intro b hb
              exact Nat.le_pred_of_lt (hlt b)
            _ = (d - 1) * Fintype.card β := by
              simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm]
        let e' : α ≃ Fin ((k+1)*d) := Fintype.equivFinOfCardEq hcard
        let g : α → Fin (k+1) := fun x =>
          ⟨(e' x).val / d, by
            have hlt : (e' x).val < (k+1)*d := (e' x).isLt
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
            exact hlt
          ⟩
        refine ⟨g, ?_, ?_⟩
        · intro c
          have hbij : (Finset.univ.filter (fun x => g x = c)).card =
              (Finset.univ.filter (fun i : Fin ((k+1)*d) => i.val / d = c.val)).card := by
            apply Finset.card_bij (fun (x : α) (hx : x ∈ Finset.univ.filter (fun x => g x = c)) => e' x)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              simpa [g] using congrArg Fin.val hx
            · intro x1 hx1 x2 hx2 heq
              exact e'.injective heq
            · intro i hi
              refine ⟨e'.symm i, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hi' : i.val / d = c.val := by simpa using hi
                ext
                simp [g, hi']
              · simp
          rw [hbij]
          apply matroid_hidden_balanced_fixed_splits_obstruction_card_fin_div_eq
          · omega
          · have hdiv : ((k+1)*d) / d = k+1 := by
              rw [Nat.mul_div_cancel _ (by omega : 0 < d)]
            rw [hdiv]
            exact c.isLt
        · calc (Finset.univ.filter (fun x => ∃ y, g y = g x ∧ f y ≠ f x)).card
              ≤ Fintype.card α := Finset.card_le_univ _
            _ = (k+1)*d := hcard
            _ ≤ (d - 1) * Fintype.card β := by simpa [← hcard] using hcard_le

theorem matroid_hidden_balanced_fixed_splits_obstruction
    (k d m : ℕ) (hd : 2 ≤ d) (h : Fin m → Fin (k*d) → Fin d) :
    ∃ g : Fin (k*d) → Fin k,
      (∀ c, (Finset.univ.filter fun x => g x=c).card=d) ∧
      ∀ j : Fin m,
        (Finset.univ.filter fun x : Fin (k*d) =>
          ∀ y : Fin (k*d), h j y=h j x → g y=g x → y=x).card ≤ (d-1)*d^m := by
  let f : Fin (k*d) → (Fin m → Fin d) := fun x j => h j x
  obtain ⟨g, hg_fiber, hg_mixed⟩ :=
    matroid_hidden_balanced_fixed_splits_obstruction_exists_balanced_coloring_with_few_mixed
      (β := Fin m → Fin d) (d := d) hd k (α := Fin (k*d)) (f := f) (by simp)
  refine ⟨g, hg_fiber, ?_⟩
  intro j
  calc (Finset.univ.filter fun x : Fin (k*d) =>
          ∀ y : Fin (k*d), h j y=h j x → g y=g x → y=x).card
      ≤ (Finset.univ.filter fun x : Fin (k*d) => ∃ y : Fin (k*d), g y = g x ∧ f y ≠ f x).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_contra hx_mixed
        have hfiber_card : (Finset.univ.filter (fun y : Fin (k*d) => g y = g x)).card = d := hg_fiber (g x)
        have hgt : 1 < (Finset.univ.filter (fun y : Fin (k*d) => g y = g x)).card := by
          rw [hfiber_card]
          omega
        obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_mem_ne hgt x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
        have hf_eq : f y = f x := by
          by_contra hf_ne
          exact hx_mixed ⟨y, hy_mem, hf_ne⟩
        have hh_eq : h j y = h j x := congrFun hf_eq j
        exact hy_ne (hx y hh_eq hy_mem)
    _ ≤ (d - 1) * Fintype.card (Fin m → Fin d) := by simpa using hg_mixed
    _ = (d - 1) * d^m := by simp
