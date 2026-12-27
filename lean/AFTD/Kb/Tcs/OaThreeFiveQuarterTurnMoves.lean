import AFTD.Prelude

/-!
# oa_three_five_quarter_turn_moves

Topic: combinatorics   Node: 388991feb8a1

Provenance: helper lemma. OP-4505, experiments 79677 and 79680. Uses the necessary congruence in Section 6 of The spectra for the conjugate invariant subgroups of n² × 4 orthogonal arrays, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ADC1FAEA14759F96E83700EC6AA22193/S0008414X00016965a.pdf#page=6, here proved with symbol relabelings.

In an index-one orthogonal array of strength three and degree five of order congruent to two modulo four, suppose a row permutation whose fourth power is the identity cycles four columns with symbol relabelings and preserves the remaining column up to a permutation of its symbols. That permutation has no fixed point.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
theorem oa_singly_even_no_quarter_turn {v : ℕ} (hv : v % 4 = 2)
    {D : Type} [Fintype D] (R : D → Fin 4 → Fin v)
    (hR : ∀ i j, i ≠ j → Function.Bijective (fun d => (R d i, R d j)))
    (τ : Equiv.Perm D) (ht : τ ^ 4 = 1)
    (u : Fin 4 → Equiv.Perm (Fin v))
    (eq : ∀ d i, R (τ d) (i+1) = u i (R d i)) : False := by
  classical
  have pair := hR 0 2 (by decide)
  have card : Fintype.card D = v * v := by
    simpa using Fintype.card_congr (Equiv.ofBijective _ pair)
  let σ := τ ^ 2
  let w := u 1 * u 0
  have hs : σ ^ 2 = 1 := by
    unfold σ
    rw [← pow_mul]
    exact ht
  have twice (d : D) : σ (σ d) = d := by
    have hss : σ * σ = 1 := by rw [← sq, hs]
    exact congrArg (fun t : Equiv.Perm D => t d) hss
  have step (d : D) : R (σ d) 2 = w (R d 0) := by
    rw [show σ = τ * τ from sq τ]
    exact (eq (τ d) 1).trans (congrArg (u 1) (eq d 0))
  -- In the two opposite columns the fixed rows form the graph of w.
  have graph (d : D) : σ d = d ↔ R d 2 = w (R d 0) := by
    constructor
    · intro hd
      simpa only [hd] using step d
    · intro hd
      have h := step (σ d)
      rw [twice, hd] at h
      exact pair.1 (Prod.ext (w.injective h.symm) ((step d).trans hd.symm))
  let proj (a : Function.fixedPoints σ) := R a.val 0
  have bij : Function.Bijective proj := by
    constructor
    · intro a b he
      change R a.val 0 = R b.val 0 at he
      apply Subtype.ext
      apply pair.1
      refine Prod.ext he ?_
      change R a.val 2 = R b.val 2
      rw [(graph a.val).mp a.property, (graph b.val).mp b.property, he]
    · intro i
      obtain ⟨d, hd⟩ := pair.2 (i, w i)
      change (R d 0, R d 2) = (i, w i) at hd
      obtain ⟨ha, hb⟩ := Prod.mk.inj hd
      have hfix : σ d = d := (graph d).mpr (by rw [ha, hb])
      exact ⟨⟨d, hfix⟩, ha⟩
  have fixed : Fintype.card (Function.fixedPoints σ) = v :=
    (Fintype.card_congr (Equiv.ofBijective _ bij)).trans (Fintype.card_fin _)
  -- The half-turn has an odd number of transpositions, but is a square.
  have odd : Odd ((v * v - v) / 2) := by
    have h0 : v * v % 4 = 0 := by rw [Nat.mul_mod, hv]
    have hle : v ≤ v * v := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.odd_iff]
    omega
  have even_sign : Equiv.Perm.sign σ = 1 := by
    unfold σ
    rw [map_pow, Int.units_sq]
  have hsign := Equiv.Perm.sign_of_pow_two_eq_one hs
  rw [even_sign, card, fixed, odd.neg_one_pow] at hsign
  exact (by decide : (1 : ℤˣ) ≠ -1) hsign

-- qfive

theorem oa_three_five_quarter_turn_moves {v : ℕ} (hv : v % 4 = 2)
    {D : Type} [Fintype D] (R : D → Fin 5 → Fin v)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (τ : Equiv.Perm D) (ht : τ ^ 4 = 1)
    (w : Equiv.Perm (Fin v)) (u : Fin 4 → Equiv.Perm (Fin v))
    (fixed : ∀ d, R (τ d) 0 = w (R d 0))
    (turn : ∀ d i, R (τ d) (i+1 : Fin 4).succ = u i (R d i.succ)) :
    ∀ x, w x ≠ x := by
  classical
  intro a ha
  let X := {d : D // R d 0 = a}
  let C (d : X) (j : Fin 4) := R d.val j.succ
  have pair (j k : Fin 4) (hjk : j ≠ k) :
      Function.Bijective (fun d => (C d j,C d k)) := by
    have proj := hR 0 j.succ k.succ (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm ((Fin.succ_injective 4).ne hjk)
    constructor
    · intro d e hde
      exact Subtype.ext (proj.1 (Prod.ext (d.property.trans e.property.symm) hde))
    · rintro ⟨b,c⟩
      obtain ⟨d,hd⟩ := proj.2 (a,b,c)
      exact ⟨⟨d,congrArg Prod.fst hd⟩,congrArg Prod.snd hd⟩
  let T : Equiv.Perm X :=
    { toFun := fun d => ⟨τ d.val,by rw [fixed,d.property,ha]⟩
      invFun := fun d => ⟨τ.symm d.val,by
        apply w.injective
        rw [← fixed,τ.apply_symm_apply,d.property,ha]⟩
      left_inv := fun d => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun d => Subtype.ext (τ.apply_symm_apply _) }
  have T4 : T ^ 4 = 1 := by
    ext d : 1
    apply Subtype.ext
    change (τ ^ 4 : Equiv.Perm D) d.val = d.val
    rw [ht]
    rfl
  exact oa_singly_even_no_quarter_turn hv C pair T T4 u (fun d i => turn d.val i)
