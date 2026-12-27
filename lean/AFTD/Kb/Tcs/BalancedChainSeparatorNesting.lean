import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainSeparatorCross
import AFTD.Kb.Tcs.BalancedChainSeparatorTime

/-!
# balanced_chain_separator_nesting

Topic: combinatorics   Node: a7274cc95164

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Take a strictly increasing sequence f of natural positions satisfying the separator condition of balanced_chain_separator_grid with Q+1 levels numbered from zero through Q, positive s and positive base K. Let d exceed (2Q+1)sK^(Q+1). No nested sequence A of finite subsets of the naturals of sizes i up to 2d can contain the first d positions at its endpoint, keep twice their count within s of each size, and have membership at each rank constant between at most Q cuts.
-/

open Finset
set_option maxHeartbeats 1800000 in

theorem balanced_chain_separator_nesting
    (Q K s d : ℕ) (hk : 0 < K) (hs : 0 < s)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (hg : ∀ j x y : ℕ, j ≤ Q → x + s*K^(j+1) ≤ y →
      ∃ z, x < z ∧ z ≤ y ∧ f (z-1)+1+(2*Q+6)*(s*K^j) ≤ f z)
    (A C : ℕ → Finset ℕ) (hm : Monotone A)
    (hc : ∀ i, i ≤ 2*d → (A i).card = i)
    (hd : ∀ i, i ≤ 2*d → i ≤ 2 * (A i ∩ (range d).image f).card + s ∧
      2 * (A i ∩ (range d).image f).card ≤ i + s)
    (hcut : ∀ i, i ≤ 2*d → (C i).card ≤ Q ∧
      ∀ x y : ℕ, x ≤ y → (∀ c ∈ C i, c < x ∨ y ≤ c) → (x ∈ A i ↔ y ∈ A i))
    (hbig : (2*Q+1)*(s*K^(Q+1)) < d)
    (hfend : (range d).image f ⊆ A (2*d)) : False := by
  classical
  let N := (range d).image f
  let B := fun z : ℕ => Ioo (f (z-1)) (f z)
  have mix (i z : ℕ) (hi : i ≤ 2*d) (h : (A i ∩ B z).Nonempty ∧ ¬ B z ⊆ A i) :
      ∃ c ∈ C i, c ∈ B z := by
    obtain ⟨⟨x,hx⟩,hsub⟩ := h
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨y,yb,ya⟩ := not_subset.mp hsub
    by_contra! bad
    have xx := mem_Ioo.mp xb
    have yy := mem_Ioo.mp yb
    have gap (c : ℕ) (hcm : c ∈ C i) : c ≤ f (z-1) ∨ f z ≤ c := by
      have hh := bad c hcm
      simp only [B, mem_Ioo] at hh
      omega
    rcases le_total x y with le | le
    · exact ya (((hcut i hi).2 x y le (fun c hcm => by have := gap c hcm; omega)).mp xa)
    · exact ya (((hcut i hi).2 y x le (fun c hcm => by have := gap c hcm; omega)).mpr xa)
  have main (j : ℕ) (hj : j ≤ Q) (u v : ℕ) (huv : u ≤ v) (hv : v ≤ 2*d)
      (large : (2*Q+1)*(s*K^(j+1)) < ((A v \ A u) ∩ N).card) :
      ∃ i, u ≤ i ∧ i ≤ v ∧ ∃ E ⊆ C i, j+1 ≤ E.card ∧
        ∀ c ∈ E, ∃ z, c ∈ B z ∧ B z ⊆ A v \ A u := by
    induction j using Nat.strong_induction_on generalizing u v with
    | h j ih =>
      let T := C u ∪ C v
      have tc : T.card ≤ 2*Q := by
        have := card_union_le (C u) (C v)
        have := (hcut u (huv.trans hv)).1
        have := (hcut v hv).1
        unfold T
        omega
      have constS (x y : ℕ) (le : x ≤ y) (ht : ∀ c ∈ T, c < x ∨ y ≤ c) :
          x ∈ A v \ A u ↔ y ∈ A v \ A u := by
        rw [mem_sdiff, mem_sdiff, (hcut v hv).2 x y le (fun c h => ht c (mem_union_right _ h)),
          (hcut u (huv.trans hv)).2 x y le (fun c h => ht c (mem_union_left _ h))]
      obtain ⟨z,_,_,wide,sub,disj⟩ := balanced_chain_separator_cross f hf d
        (s*K^(j+1)) ((2*Q+6)*(s*K^j)) (by positivity) (fun x y => hg j x y hj)
        (A u) (A v) T constS (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_succ tc)) large)
      have sl : s ≤ s*K^j := Nat.le_mul_of_pos_right _ (by positivity)
      have ar : (2*Q+6)*(s*K^j) = (2*Q+1)*(s*K^j) + 5*(s*K^j) := by ring
      obtain ⟨a,b,ua,ab,bv,big,part⟩ := balanced_chain_separator_time A N (B z) u v s huv hm
        (fun i _ hi => hd i (hi.trans hv)) (fun i _ hi => hc i (hi.trans hv))
        (by unfold B; omega) disj
        (disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sub h)).2))
        (fun _ h => (mem_sdiff.mp (sub h)).1)
      change (2*Q+6)*(s*K^j) ≤ (B z).card at wide
      cases j with
      | zero =>
        obtain ⟨c,hc₁,hc₂⟩ := mix a z (by omega) (part a le_rfl ab)
        refine ⟨a,ua,by omega,{c}, singleton_subset_iff.mpr hc₁, by simp, ?_⟩
        intro w hw
        rw [mem_singleton.mp hw]
        exact ⟨z,hc₂,sub⟩
      | succ l =>
        obtain ⟨i,ai,ib,E,he,ce,good⟩ := ih l (by omega) (by omega) a b ab (by omega) (by omega)
        obtain ⟨c,hc₁,hc₂⟩ := mix i z (by omega) (part i ai ib)
        have fresh : c ∉ E := by
          intro hc'
          obtain ⟨w,hw,hwa⟩ := good c hc'
          have wz : w = z := by
            have u₁ := mem_Ioo.mp hw
            have u₂ := mem_Ioo.mp hc₂
            rcases lt_trichotomy w z with t | t | t
            · have := hf.monotone (show w ≤ z-1 by omega)
              omega
            · exact t
            · have := hf.monotone (show z ≤ w-1 by omega)
              omega
          subst w
          obtain ⟨x,hx⟩ := (part a le_rfl ab).1
          exact (mem_sdiff.mp (hwa (mem_inter.mp hx).2)).2 (mem_inter.mp hx).1
        refine ⟨i, by omega, by omega, insert c E, insert_subset hc₁ he, ?_, ?_⟩
        · rw [card_insert_of_notMem fresh]; omega
        · intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact ⟨z,hc₂,sub⟩
          obtain ⟨r,hr,hr'⟩ := good w hw
          refine ⟨r,hr,?_⟩
          intro x hx
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hr' hx)
          exact mem_sdiff.mpr ⟨hm bv h₁,fun h => h₂ (hm ua h)⟩
  have zero : A 0 = ∅ := card_eq_zero.mp (hc 0 (by omega))
  have full : (A (2*d) \ A 0) ∩ N = N := by
    rw [zero, sdiff_empty, inter_eq_right.mpr hfend]
  obtain ⟨i,_,hi,E,e,he,_⟩ := main Q le_rfl 0 (2*d) (by omega) le_rfl (by
    rw [full, show N.card = d by unfold N; rw [card_image_of_injective _ hf.injective, card_range]]
    exact hbig)
  have := (card_le_card e).trans (hcut i hi).1
  omega
