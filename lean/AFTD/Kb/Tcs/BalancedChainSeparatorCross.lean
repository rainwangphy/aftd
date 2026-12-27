import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainSeparatorSpan

/-!
# balanced_chain_separator_cross

Topic: combinatorics   Node: 9273838fd9a7

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Let f be a strictly increasing map on natural numbers, with at least R sites between some consecutive images over every span of L indices, where L is positive. If membership in V minus U is constant between cuts from T, and more than (|T|+1)L of the first d images of f lie in V minus U, then that difference contains an entire gap of length at least R between consecutive members of the first d images, disjoint from those images.
-/

open Finset
set_option maxHeartbeats 700000 in

theorem balanced_chain_separator_cross
    (f : ℕ → ℕ) (hf : StrictMono f) (d L R : ℕ) (hL : 0 < L)
    (hgap : ∀ x y : ℕ, x + L ≤ y → ∃ z, x < z ∧ z ≤ y ∧ f (z-1)+1+R ≤ f z)
    (U V T : Finset ℕ)
    (hconst : ∀ x y : ℕ, x ≤ y → (∀ c ∈ T, c < x ∨ y ≤ c) →
      (x ∈ V \ U ↔ y ∈ V \ U))
    (hbig : (T.card+1)*L < ((V \ U) ∩ (range d).image f).card) :
    ∃ z : ℕ, 0 < z ∧ z < d ∧ R ≤ (Ioo (f (z-1)) (f z)).card ∧
      Ioo (f (z-1)) (f z) ⊆ V \ U ∧ Disjoint (Ioo (f (z-1)) (f z)) ((range d).image f) := by
  let S := (range d).filter (fun x => f x ∈ V \ U)
  have he : S.image f = (V \ U) ∩ (range d).image f := by
    ext t
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨b,mem_image.mpr ⟨x,a,rfl⟩⟩
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,a⟩,rfl⟩
  rw [← he, card_image_of_injective _ hf.injective] at hbig
  obtain ⟨x,hx,y,hy,hxy,ht⟩ := balanced_chain_separator_span S T f hf L hL hbig
  obtain ⟨z,hxz,hzy,hz⟩ := hgap x y hxy
  refine ⟨z, by omega, lt_of_le_of_lt hzy (mem_range.mp (mem_filter.mp hy).1), ?_, ?_, ?_⟩
  · rw [Nat.card_Ioo]
    omega
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_Ioo.mp hb
    have l := hf.monotone (show x ≤ z-1 by omega)
    have r := hf.monotone hzy
    exact (hconst (f x) b (by omega) (by
      intro c hc
      have := ht c hc
      omega)).mp (mem_filter.mp hx).2
  · refine disjoint_left.mpr ?_
    intro b hb h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_Ioo.mp hb
    have := hf.lt_iff_lt.mp a
    have := hf.lt_iff_lt.mp b
    omega
