import AFTD.Prelude

/-!
# condorcet_label_sum_escape

Topic: social_choice   Node: c52e9dbee720

Provenance: helper lemma. OP-4157, IN-2563, finite response via labels. Independent coordinate construction for the directed graph existence result quoted in Theorem 2 of https://korandi.org/docs/domination-3tournaments.pdf . This is a helper for the election, with no claim to a new graph existence theorem.

Given k and positive h smaller than a prime p, some finite vector space over the field of p elements admits a function f of k vectors such that for every list of h input tuples with a selected entry in each, the sum of the h output vectors differs from the sum of the selected entries in at least one coordinate.
-/

open Finset
set_option maxHeartbeats 2500000

theorem condorcet_label_sum_escape
    (k h p : ℕ) [Fact p.Prime] (hh : 0 < h) (hp : h < p) :
    ∃ d : ℕ, ∃ f : (Fin k → Fin d → ZMod p) → Fin d → ZMod p,
      ∀ (x : Fin h → Fin k → Fin d → ZMod p) (j : Fin h → Fin k),
        ∃ c, ∑ i, (f (x i) c - x i (j i) c) ≠ 0 := by
  classical
  have small (n : ℕ) (hn : 0 < n) (hn' : n ≤ h) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn (lt_of_le_of_lt hn' hp)
  have step (r : ℕ) :
      ∃ d : ℕ, ∃ f : (Fin k → Fin d → ZMod p) → Fin d → ZMod p,
        ∀ (x : Fin h → Fin k → Fin d → ZMod p) (j : Fin h → Fin k),
          (univ.image x).card ≤ r → ∃ c, ∑ i, (f (x i) c - x i (j i) c) ≠ 0 := by
    induction r with
    | zero =>
      refine ⟨0, fun _ => 0, fun x j hx => ?_⟩
      have : 0 < (univ.image x).card :=
        card_pos.mpr ⟨x ⟨0,hh⟩, mem_image_of_mem _ (mem_univ _)⟩
      omega
    | succ r ih =>
      obtain ⟨d,f,hf⟩ := ih
      let Row := Fin k → Fin d → ZMod p
      let Pat := (Fin h → Row) × (Fin h → Fin k)
      let I := Fin d ⊕ Pat
      let e := Fintype.equivFin I
      let D := Fintype.card I
      let proj : (Fin k → Fin D → ZMod p) → Row :=
        fun y a c => y a (e (.inl c))
      let blocks (u : Fin h → Row) (a : Row) := univ.filter fun i => u i = a
      let mean (y : Fin k → Fin D → ZMod p) (w : Pat) : ZMod p :=
        (∑ i ∈ blocks w.1 (proj y), y (w.2 i) (e (.inr w))) /
        ((blocks w.1 (proj y)).card : ZMod p)
      let F (y : Fin k → Fin D → ZMod p) (c : Fin D) :=
        Sum.elim (f (proj y)) (fun w : Pat => 1 + mean y w) (e.symm c)
      refine ⟨D,F,fun x j hx => ?_⟩
      let u := proj ∘ x
      by_cases hsmall : (univ.image u).card ≤ r
      · obtain ⟨c,hc⟩ := hf u j hsmall
        refine ⟨e (.inl c), ?_⟩
        simpa only [F, Equiv.symm_apply_apply, Sum.elim_inl, u, Function.comp_apply, proj] using hc
      have hinj : Set.InjOn proj ↑(univ.image x) := by
        apply card_image_iff.mp
        have le : ((univ.image x).image proj).card ≤ (univ.image x).card := card_image_le
        rw [image_image] at le ⊢
        change (univ.image u).card ≤ _ at le
        change (univ.image u).card = _
        omega
      let w : Pat := (u,j)
      let c := e (.inr w)
      let v (i : Fin h) := x i (j i) c
      have same (i l : Fin h) (he : u l = u i) : x l = x i :=
        hinj (mem_image_of_mem _ (mem_univ l)) (mem_image_of_mem _ (mem_univ i)) he
      have block (a : Row) (ha : a ∈ univ.image u) :
          ∑ i ∈ blocks u a, mean (x i) w = ∑ i ∈ blocks u a, v i := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        let S := blocks u (u i)
        have nz : (S.card : ZMod p) ≠ 0 := by
          apply small
          · exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
          · simpa using card_le_univ S
        have row (l : Fin h) (hl : l ∈ S) : x l = x i :=
          same i l (mem_filter.mp hl).2
        have av : mean (x i) w = (∑ l ∈ S, v l) / (S.card : ZMod p) := by
          change (∑ l ∈ S, x i (j l) c) / (S.card : ZMod p) = _
          congr 1
          exact sum_congr rfl fun l hl => by rw [show v l = x l (j l) c from rfl, row l hl]
        calc
          _ = ∑ _l ∈ S, mean (x i) w := sum_congr rfl fun l hl => by rw [row l hl]
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, av, mul_div_cancel₀ _ nz]
      have total : ∑ i, mean (x i) w = ∑ i, v i := by
        have maps : ∀ i ∈ univ, u i ∈ univ.image u := fun _ hi => mem_image_of_mem _ hi
        rw [← sum_fiberwise_of_maps_to maps (fun i => mean (x i) w),
            ← sum_fiberwise_of_maps_to maps v]
        exact sum_congr rfl block
      refine ⟨c, ?_⟩
      have eval (i : Fin h) : F (x i) c = 1 + mean (x i) w := by simp [F,c]
      simp only [eval, sum_sub_distrib, sum_add_distrib, total]
      change (∑ _ : Fin h, (1 : ZMod p)) + (∑ i, v i) - (∑ i, v i) ≠ 0
      simpa using small h hh le_rfl
  obtain ⟨d,f,hf⟩ := step h
  exact ⟨d,f,fun x j => hf x j (card_image_le.trans (by simp))⟩
