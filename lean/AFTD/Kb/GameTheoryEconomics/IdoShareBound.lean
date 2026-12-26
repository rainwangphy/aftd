import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# ido_share_bound

Topic: fair_division   Node: 0a60660edd23

Provenance: helper lemma. Helper for the 4/5 endpoint of OP-3131, arXiv:2612.06515, Theorem 4.1 at β = 1. Uses the ordered insertion argument and the exchange in Lemma 4.3 for two goods.

For a nonnegative additive valuation and disjoint bundles A and B, suppose A dominates every single deletion of B. If B has two goods, require also that A contains a good as valuable as the larger one or has value at least twice the smaller one. Then A is worth at least four fifths of the maximin share of their union.
-/

namespace IDOBnd

variable {m : ℕ} (v : Fin m → ℝ) {A B : Finset (Fin m)}

lemma many (hv : ∀ x, 0 ≤ v x)
    (he : ∀ g ∈ B, ∑ x ∈ B.erase g, v x ≤ ∑ x ∈ A, v x) (hc : 3 ≤ B.card) :
    2 * (∑ x ∈ B, v x) ≤ 3 * ∑ x ∈ A, v x := by
  obtain ⟨g, hg, hmin⟩ := B.exists_min_image v (Finset.card_pos.mp (by omega))
  have small : (B.card : ℝ) * v g ≤ ∑ x ∈ B, v x := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hmin : (∑ _x ∈ B, v g) ≤ ∑ x ∈ B, v x)
  have size : (3 : ℝ) ≤ B.card := by exact_mod_cast hc
  linarith only [small, mul_le_mul_of_nonneg_right size (hv g), he g hg,
    Finset.sum_erase_add B v hg]

lemma share_of_total (hd : Disjoint A B)
    (ht : 2 * (∑ x ∈ B, v x) ≤ 3 * ∑ x ∈ A, v x) :
    (4 / 5) * pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
      additive_valuation v A := by
  have : Nonempty {T : Finset (Fin m) // T ⊆ A ∪ B} :=
    ⟨⟨∅, Finset.empty_subset _⟩⟩
  have upper : pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
      (5 / 4) * (∑ x ∈ A, v x) := by
    unfold pairwise_maximin_share additive_valuation
    apply ciSup_le
    rintro ⟨T, hT⟩
    change min (∑ x ∈ T, v x) (∑ x ∈ (A ∪ B) \ T, v x) ≤ (5 / 4) * ∑ x ∈ A, v x
    have eq := Finset.sum_sdiff (f := v) hT
    rw [Finset.sum_union hd] at eq
    have h₁ := min_le_left (∑ x ∈ T, v x) (∑ x ∈ (A ∪ B) \ T, v x)
    have h₂ := min_le_right (∑ x ∈ T, v x) (∑ x ∈ (A ∪ B) \ T, v x)
    linarith only [ht, eq, h₁, h₂]
  change (4 / 5) * pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
    ∑ x ∈ A, v x
  linarith only [upper]

lemma share_of_exchange (hv : ∀ x, 0 ≤ v x) (hd : Disjoint A B)
    (hc : B.card ≤ 1 ∨ ∃ h ∈ A, ∀ g ∈ B, (∑ x ∈ B.erase g, v x) ≤ v h) :
    pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
      additive_valuation v A := by
  have : Nonempty {T : Finset (Fin m) // T ⊆ A ∪ B} :=
    ⟨⟨∅, Finset.empty_subset _⟩⟩
  have mono : Monotone (additive_valuation v) :=
    fun _ _ sub => Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => hv x)
  unfold pairwise_maximin_share
  apply ciSup_le
  rintro ⟨T, hT⟩
  let W := (A ∪ B) \ T
  change min (additive_valuation v T) (additive_valuation v W) ≤ additive_valuation v A
  by_cases ht : T ⊆ A
  · exact (min_le_left _ _).trans (mono ht)
  by_cases hw : W ⊆ A
  · exact (min_le_right _ _).trans (mono hw)
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp ht
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp hw
  have hW : W ⊆ A ∪ B := Finset.sdiff_subset
  have aB := (Finset.mem_union.mp (hT ha)).resolve_left ha'
  have bB := (Finset.mem_union.mp (hW hb)).resolve_left hb'
  have bT : b ∉ T := (Finset.mem_sdiff.mp hb).2
  rcases hc with hc | ⟨h, hh, cover⟩
  · have e := Finset.card_le_one.mp hc a aB b bB
    exact (bT (e ▸ ha)).elim
  have side (S : Finset (Fin m)) (hs : S ⊆ A ∪ B) (sh : h ∉ S)
      (g : Fin m) (hg : g ∈ B) (sg : g ∉ S) :
      additive_valuation v S ≤ additive_valuation v A := by
    have incl : S ⊆ A.erase h ∪ B.erase g := by
      intro x hx
      rcases Finset.mem_union.mp (hs hx) with xa | xb
      · exact Finset.mem_union.mpr (.inl (Finset.mem_erase.mpr
          ⟨fun e => sh (e ▸ hx), xa⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr
          ⟨fun e => sg (e ▸ hx), xb⟩))
    have disj : Disjoint (A.erase h) (B.erase g) :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd)
    refine (mono incl).trans ?_
    unfold additive_valuation
    rw [Finset.sum_union disj, ← Finset.sum_erase_add A v hh]
    exact add_le_add le_rfl (cover g hg)
  by_cases hT' : h ∈ T
  · exact (min_le_right _ _).trans (side W hW (fun hW' => (Finset.mem_sdiff.mp hW').2 hT')
      a aB (fun hW' => (Finset.mem_sdiff.mp hW').2 ha))
  · exact (min_le_left _ _).trans (side T hT hT' b bB bT)

end IDOBnd

theorem ido_share_bound {m : ℕ} (v : Fin m → ℝ) (hv : ∀ x, 0 ≤ v x)
    (A B : Finset (Fin m)) (hd : Disjoint A B)
    (he : ∀ g ∈ B, ∑ x ∈ B.erase g, v x ≤ ∑ x ∈ A, v x)
    (hp : ∀ a b : Fin m, a ≠ b → B = {a,b} → v b ≤ v a →
      (∃ h ∈ A, v a ≤ v h) ∨ 2 * v b ≤ ∑ x ∈ A, v x) :
    (4 / 5) * pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
      additive_valuation v A := by
  by_cases large : 3 ≤ B.card
  · exact IDOBnd.share_of_total v hd (IDOBnd.many v hv he large)
  have exactCase (hc : B.card ≤ 1 ∨ ∃ h ∈ A, ∀ g ∈ B, (∑ x ∈ B.erase g, v x) ≤ v h) :
      (4 / 5) * pairwise_maximin_share (additive_valuation v) (A ∪ B) ≤
        additive_valuation v A := by
    have nn : 0 ≤ additive_valuation v A := Finset.sum_nonneg (fun x _ => hv x)
    linarith only [nn, IDOBnd.share_of_exchange v hv hd hc]
  by_cases small : B.card ≤ 1
  · exact exactCase (.inl small)
  obtain ⟨a, b, hab, hB, hba⟩ :
      ∃ a b : Fin m, a ≠ b ∧ B = {a,b} ∧ v b ≤ v a := by
    obtain ⟨a, b, hab, hB⟩ := Finset.card_eq_two.mp (show B.card = 2 by omega)
    rcases le_total (v b) (v a) with le | le
    · exact ⟨a, b, hab, hB, le⟩
    · exact ⟨b, a, hab.symm, hB.trans (Finset.pair_comm _ _), le⟩
  have pairSum : (∑ x ∈ B, v x) = v a + v b := by simp [hB, hab]
  rcases hp a b hab hB hba with ⟨h, hh, hah⟩ | half
  · apply exactCase
    refine .inr ⟨h, hh, ?_⟩
    intro g hg
    have erase := Finset.sum_erase_add B v hg
    have alt : g = a ∨ g = b := by simpa [hB] using hg
    rcases alt with rfl | rfl <;> linarith only [erase, pairSum, hah, hba]
  · have hb : b ∈ B := by simp [hB]
    apply IDOBnd.share_of_total v hd
    linarith only [he b hb, Finset.sum_erase_add B v hb, pairSum, half]
