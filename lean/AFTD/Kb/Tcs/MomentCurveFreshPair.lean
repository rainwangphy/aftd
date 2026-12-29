import AFTD.Prelude
import AFTD.Kb.Tcs.WengerRowEmbedding

/-!
# moment_curve_fresh_pair

Topic: graphs   Node: e341251b2c78

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Two consecutive undisturbed rows for the single deletion.

For a field of prime order p at least five and d+2=p, let a set of centers B contain all those with first coordinate zero and satisfy |B|(p−1)+1=p^d+(p−1). For the positive-power moment curve there exists a center r with initial coordinate zero such that the two rows at parameters zero and one lie only in that translate among those selected.
-/

theorem moment_curve_fresh_pair (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d : ℕ) (hd : d + 2 = p) (B : Finset (Fin d → F))
    (hB : B.card * (p - 1) + 1 = p ^ d + (p - 1))
    (hbase : ∀ b : Fin d → F, b ⟨0, by omega⟩ = 0 → b ∈ B) :
    ∃ r : Fin d → F, r ⟨0, by omega⟩ = 0 ∧ ∀ t : F,
      (r + WGEmbed.moment t ∈ B ↔ t = 0) ∧
      (r - WGEmbed.moment (1 : F) + WGEmbed.moment t ∈ B ↔ t = 1) := by
  let z : Fin d := ⟨0, by omega⟩
  let Z := Finset.univ.filter (fun r : Fin d → F => r z = 0)
  let E := B \ Z
  have hsub : Z ⊆ B := fun r hr => hbase r (Finset.mem_filter.mp hr).2
  have he : E.card + Z.card = B.card := Finset.card_sdiff_add_card_eq_card hsub
  let e : (Fin d → F) ≃ (↥Z × F) :=
    { toFun := fun r => (⟨fun i => r i - r z, by simp [Z]⟩, r z)
      invFun := fun y i => y.1.val i + y.2
      left_inv := by
        intro r
        funext i
        exact sub_add_cancel (r i) (r z)
      right_inv := by
        rintro ⟨⟨r, hr⟩, t⟩
        have hr0 : r z = 0 := (Finset.mem_filter.mp hr).2
        apply Prod.ext
        · apply Subtype.ext
          funext i
          change r i + t - (r z + t) = r i
          rw [hr0, zero_add, add_sub_cancel_right]
        · change r z + t = t
          rw [hr0, zero_add] }
  have hc : Z.card * p = p ^ d := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, hf] using (Fintype.card_congr e).symm
  have hz : p ≤ Z.card := by
    by_contra! h
    have hl := Nat.mul_lt_mul_of_pos_right h hp.pos
    rw [hc, ← pow_two] at hl
    exact (not_le_of_gt hl) (Nat.pow_le_pow_right hp.pos (by omega))
  have bound : E.card + E.card < Z.card := by
    have hu : Z.card * (p - 1) + Z.card = p ^ d := by
      rw [← Nat.mul_succ, show (p - 1).succ = p by omega, hc]
    rw [← he, Nat.add_mul] at hB
    have hm := Nat.mul_le_mul_left E.card (show 4 ≤ p - 1 by omega)
    omega
  let M : F → Fin d → F := WGEmbed.moment
  have hm (t : F) : M t z = t := by simp [M, WGEmbed.moment, z]
  let f (b : Fin d → F) := b - M (b z)
  let g (b : Fin d → F) := b - M (b z + 1) + M 1
  let bad := E.image f ∪ E.image g
  have hb : bad.card < Z.card := calc
    bad.card ≤ (E.image f).card + (E.image g).card := Finset.card_union_le _ _
    _ ≤ E.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ < Z.card := bound
  obtain ⟨r, hr, hgood⟩ : ∃ r ∈ Z, r ∉ bad := by
    by_contra! h
    exact (not_le_of_gt hb) (Finset.card_le_card (show Z ⊆ bad from fun r hr => h r hr))
  have hr0 : r z = 0 := (Finset.mem_filter.mp hr).2
  refine ⟨r, hr0, fun t => ⟨?_, ?_⟩⟩
  · have ht : (r + M t) z = t := by rw [Pi.add_apply, hr0, hm, zero_add]
    constructor
    · intro h
      by_contra hn
      have he' : r + M t ∈ E := Finset.mem_sdiff.mpr
        ⟨h, fun h' => hn (ht.symm.trans (Finset.mem_filter.mp h').2)⟩
      apply hgood
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨r + M t, he', ?_⟩))
      change r + M t - M ((r + M t) z) = r
      rw [ht, add_sub_cancel_right]
    · intro h
      exact hbase _ (ht.trans h)
  · have ht : (r - M 1 + M t) z + 1 = t := by
      rw [Pi.add_apply, Pi.sub_apply, hr0, hm, hm]
      ring
    constructor
    · intro h
      by_contra hn
      have he' : r - M 1 + M t ∈ E := by
        refine Finset.mem_sdiff.mpr ⟨h, ?_⟩
        intro h'
        have hz' : (r - M 1 + M t) z = 0 := (Finset.mem_filter.mp h').2
        rw [hz', zero_add] at ht
        exact hn ht.symm
      apply hgood
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r - M 1 + M t, he', ?_⟩))
      change r - M 1 + M t - M ((r - M 1 + M t) z + 1) + M 1 = r
      rw [ht, add_sub_cancel_right, sub_add_cancel]
    · intro h
      subst t
      change r - M 1 + M 1 ∈ B
      rw [sub_add_cancel]
      exact hsub hr
