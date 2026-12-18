import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingCriticalSyndromeSizeLeSeven
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation

/-!
# no_clash_teaching_hamming_complement_excluded

Topic: learning   Node: a514f9c83b68

Provenance: original. Related work: Related work: arXiv:2612.23478 (stable sample compression, condition (23)) and arXiv:2205.02792 (no-clash teaching). Excludes the Hamming codes of length at least 15 from the equality cases of no_clash_teaching_omitted_code_bound; nonlinear perfect codes stay open.

Let r and p be natural numbers with r ≥ 4, let V be the type of nonzero vectors, the subtype {v : Fin r → ZMod 2 // v ≠ 0}, and suppose Fintype.card V = 2p + 1. For a word h : V → Bool let its syndrome be the sum over x in V of x.val if h x = true and of 0 otherwise, a vector of Fin r → ZMod 2; the words of syndrome 0 form the Hamming code. Then there is no map T : (V → Bool) → Finset V with both of these properties: (T h).card ≤ p for every word h of nonzero syndrome; and for all words g, h of nonzero syndrome with g ≠ h there is x in T g or in T h with g x ≠ h x.
-/

theorem no_clash_teaching_hamming_complement_excluded
    (r : ℕ) (hr : 4 ≤ r) (p : ℕ)
    (hp : Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 * p + 1) :
    ¬ ∃ T : ({v : Fin r → ZMod 2 // v ≠ 0} → Bool) → Finset {v : Fin r → ZMod 2 // v ≠ 0},
      (∀ h : {v : Fin r → ZMod 2 // v ≠ 0} → Bool,
        (∑ x, if h x = true then x.val else 0) ≠ 0 → (T h).card ≤ p) ∧
      ∀ g h : {v : Fin r → ZMod 2 // v ≠ 0} → Bool,
        (∑ x, if g x = true then x.val else 0) ≠ 0 →
        (∑ x, if h x = true then x.val else 0) ≠ 0 → g ≠ h →
          ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x := by
  classical
  rintro ⟨T,ht,hc⟩
  let X := {v : Fin r → ZMod 2 // v ≠ 0}
  let σ : (X → Bool) → Fin r → ZMod 2 :=
    fun w => ∑ i : X, if w i = true then i.val else 0
  let H : Set (X → Bool) := {w | σ w ≠ 0}
  have two (v : Fin r → ZMod 2) : v + v = 0 := by
    have ne : -v = v := funext fun i => ZMod.neg_eq_self_mod_two (v i)
    simpa only [ne] using neg_add_cancel v
  have shift (i : X) (w : X → Bool) :
      σ (StablePuncture.flip i w) = σ w + i.val := by
    unfold σ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j : X => if w j = true then j.val else 0)
        (Finset.mem_univ i),add_right_comm _ _ i.val]
    congr 1
    · rw [StablePuncture.same]
      cases w i <;> simp [two]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [StablePuncture.other (Finset.mem_erase.mp hj).1]
  have big : 7 < Fintype.card X := by
    have num : Fintype.card X = 2^r - 1 := by
      change Fintype.card {v : Fin r → ZMod 2 // ¬ v = 0} = _
      rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp
    have lb : (2:ℕ)^4 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
    omega
  change Fintype.card X = 2*p+1 at hp
  have zero (w : ↥(Hᶜ)) : σ w.val = 0 := by
    exact not_ne_iff.mp (show ¬ σ w.val ≠ 0 from w.property)
  have lab (i : X) (w : ↥(Hᶜ)) : σ (StablePuncture.flip i w.val) = i.val := by
    rw [shift,zero,zero_add]
  let f : X × ↥(Hᶜ) → ↥H := fun z =>
    ⟨StablePuncture.flip z.1 z.2.val, show σ (StablePuncture.flip z.1 z.2.val) ≠ 0 by rw [lab]; exact z.1.property⟩
  have inj : Function.Injective f := by
    rintro ⟨i,w⟩ ⟨j,v⟩ e
    have eq : StablePuncture.flip i w.val = StablePuncture.flip j v.val :=
      congrArg Subtype.val e
    have ie : i = j := Subtype.ext ((lab i w).symm.trans ((congrArg σ eq).trans (lab j v)))
    subst j
    have we : w = v := Subtype.ext (by simpa using congrArg (StablePuncture.flip i) eq)
    rw [we]
  have hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard := by
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at bound
    have total : H.ncard + Hᶜ.ncard = 2^Fintype.card X := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
    rw [← total, mul_add, add_mul, one_mul]
    exact Nat.add_le_add_left bound _
  exact big.not_ge (no_clash_teaching_critical_syndrome_size_le_seven two p (by omega) hp H hd
    T ht (fun g hg h hh => hc g h hg hh) σ (fun i : X => i.val)
    Subtype.val_injective (fun i => i.property) (fun z hz => ⟨⟨z,hz⟩,rfl⟩) shift (fun _ => Iff.rfl))
