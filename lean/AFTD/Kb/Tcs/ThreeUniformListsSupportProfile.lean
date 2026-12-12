import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.Bit

/-!
# three_uniform_lists_support_profile

Topic: combinatorics   Node: 670e114f1e5f

Provenance: helper lemma. Support decomposition for a three-row case of arXiv:2612.00371v1, Conjecture 8.2.

The weight of any three positive-uniform finite lists equals the seven-class minimal-cover polynomial in nonnegative normalized singleton, pair and universal incidence masses; the three row sums are one. Repeated indexed lists are allowed.
-/

namespace ThreeListsProfile
open Finset

def sup : Fin 8 → Finset (Fin 3) := ![∅, {0}, {1}, {0,1}, {2}, {0,2}, {1,2}, {0,1,2}]

def Cov (T : Finset (Fin 8)) : Prop := ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∃ i ∈ T, j ∈ sup i

instance : DecidablePred Cov := fun T => by unfold Cov; infer_instance

def covers : Finset (Finset (Fin 8)) := {{7},{6,1},{5,2},{3,4},{6,5},{6,3},{5,3},{1,2,4}}

lemma erase_form : ∀ T : Finset (Fin 8), (Cov T ∧ ∀ i ∈ T, ¬ Cov (T.erase i)) ↔ T ∈ covers := by
  decide +kernel

lemma min_iff (T : Finset (Fin 8)) : (Cov T ∧ ∀ U ⊂ T, ¬ Cov U) ↔ T ∈ covers := by
  rw [← erase_form]
  constructor
  · rintro ⟨hc, hm⟩; exact ⟨hc, fun i hi => hm _ (Finset.erase_ssubset hi)⟩
  · rintro ⟨hc, hm⟩
    refine ⟨hc, fun U hU hcov => ?_⟩
    obtain ⟨i, hiT, hiU⟩ := Finset.exists_of_ssubset hU
    apply hm i hiT
    intro j hj
    obtain ⟨k, hkU, hks⟩ := hcov j hj
    exact ⟨k, Finset.mem_erase.mpr ⟨fun he => hiU (he ▸ hkU), hU.subset hkU⟩, hks⟩

lemma sum_covers (g : Fin 8 → ℝ) : ∑ T ∈ covers, ∏ i ∈ T, g i =
    g 7 + g 6 * g 1 + g 5 * g 2 + g 3 * g 4 + g 6 * g 5 + g 6 * g 3 + g 5 * g 3 + g 1 * g 2 * g 4 := by
  simp (disch := decide) only [covers, Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert,
    Finset.prod_singleton]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

def mask (R : Fin 3 → Finset V) (v : V) : Fin 8 :=
  if v ∈ R 0 then (if v ∈ R 1 then (if v ∈ R 2 then 7 else 3) else (if v ∈ R 2 then 5 else 1))
  else (if v ∈ R 1 then (if v ∈ R 2 then 6 else 2) else (if v ∈ R 2 then 4 else 0))

lemma bit (R : Fin 3 → Finset V) (v : V) (j : Fin 3) : v ∈ R j ↔ j ∈ sup (mask R v) := by
  have h0 : v ∈ R 0 ↔ (0 : Fin 3) ∈ sup (mask R v) := by
    unfold mask; split_ifs <;> simp_all [sup]
  have h1 : v ∈ R 1 ↔ (1 : Fin 3) ∈ sup (mask R v) := by
    unfold mask; split_ifs <;> simp_all [sup]
  have h2 : v ∈ R 2 ↔ (2 : Fin 3) ∈ sup (mask R v) := by
    unfold mask; split_ifs <;> simp_all [sup]
  fin_cases j
  exacts [h0, h1, h2]

def cnt (R : Fin 3 → Finset V) (i : Fin 8) : ℕ := (univ.filter fun v => mask R v = i).card

lemma cnt_le (R : Fin 3 → Finset V) (i : Fin 8) : cnt R i ≤ Fintype.card V := Finset.card_le_univ _

lemma row (R : Fin 3 → Finset V) (j : Fin 3) :
    (R j).card = ∑ i, if j ∈ sup i then cnt R i else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := mask R) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))]
  apply sum_congr rfl
  intro i _
  split_ifs with h
  · apply congrArg card
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro hv; exact ⟨(bit R v j).2 (hv ▸ h), hv⟩
  · rw [card_eq_zero]
    ext v
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hv, rfl⟩
    exact h ((bit R v j).1 hv)

lemma exists_f (R : Fin 3 → Finset V) :
    ∃ f : V → Fin 8 × Fin (Fintype.card V), Function.Injective f ∧
      (∀ c : Fin 8 × Fin (Fintype.card V), c.2.val < cnt R c.1 ↔ ∃ v, f v = c) ∧
      (∀ v, (f v).1 = mask R v) := by
  have hc : ∀ i, Fintype.card {v // mask R v = i} = cnt R i := fun i => Fintype.card_subtype _
  let e : ∀ i, {v // mask R v = i} ≃ Fin (cnt R i) := fun i => Fintype.equivFinOfCardEq (hc i)
  let g : ∀ i, {v // mask R v = i} → Fin (Fintype.card V) :=
    fun i w => Fin.castLE (cnt_le R i) (e i w)
  have key : ∀ v i (h : mask R v = i), g (mask R v) ⟨v, rfl⟩ = g i ⟨v, h⟩ := by
    intro v i h; subst h; rfl
  refine ⟨fun v => (mask R v, g (mask R v) ⟨v, rfl⟩), ?_, ?_, fun v => rfl⟩
  · intro v v' h
    have h1 : mask R v = mask R v' := congrArg Prod.fst h
    have h2 : g (mask R v) ⟨v, rfl⟩ = g (mask R v') ⟨v', rfl⟩ := congrArg Prod.snd h
    rw [key v _ h1] at h2
    have h3 := (e _).injective (Fin.castLE_injective _ h2)
    exact congrArg Subtype.val h3
  · rintro ⟨i, r⟩
    constructor
    · intro hr
      let w := (e i).symm ⟨r.val, hr⟩
      refine ⟨w.1, ?_⟩
      show (mask R w.1, g (mask R w.1) ⟨w.1, rfl⟩) = (i, r)
      rw [key w.1 i w.2]
      refine Prod.ext w.2 ?_
      show g i ⟨w.1, w.2⟩ = r
      apply Fin.ext
      simp [g, w]
    · rintro ⟨v, hv⟩
      have h1 : mask R v = i := congrArg Prod.fst hv
      have h2 : g (mask R v) ⟨v, rfl⟩ = r := congrArg Prod.snd hv
      rw [key v i h1] at h2
      rw [← h2]
      exact (e i ⟨v, h1⟩).2

lemma weight_eq (s : ℕ) (R : Fin 3 → Finset V) :
    uniform_minimal_transversal_weight s (Finset.univ.image R) =
      ∑ T ∈ covers, ∏ i ∈ T, (cnt R i : ℝ) / s := by
  obtain ⟨f, hf, hsurj, hmask⟩ := exists_f R
  have himg : (univ.image R).image (fun E => E.image f) =
      (univ : Finset (Fin 3)).image (fun j =>
        (univ : Finset (Fin 8 × Fin (Fintype.card V))).filter
          (fun c => c.2.val < cnt R c.1 ∧ j ∈ sup c.1)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    show (R j).image f = _
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hsurj _).2 ⟨v, rfl⟩, by rw [hmask]; exact (bit R v j).1 hv⟩
    · rintro ⟨hc, hj⟩
      obtain ⟨v, rfl⟩ := (hsurj c).1 hc
      rw [hmask] at hj
      exact ⟨v, (bit R v j).2 hj, rfl⟩
  rw [← uniform_transversal_weight_injective_relabel s (univ.image R) f hf, himg,
    uniform_transversal_weight_support_formula 3 8 (Fintype.card V) sup (cnt R) (cnt_le R) univ s]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  constructor
  · intro h; exact (min_iff T).1 (mem_filter.1 h).2
  · intro h; exact mem_filter.2 ⟨mem_univ _, (min_iff T).2 h⟩

end ThreeListsProfile

theorem three_uniform_lists_support_profile {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0 < s) (R : Fin 3 → Finset V) (hR : ∀ i, (R i).card = s) :
    ∃ a b c t x y z : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ t ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      x + b + c + t = 1 ∧ y + a + c + t = 1 ∧ z + a + b + t = 1 ∧
      uniform_minimal_transversal_weight s (Finset.univ.image R) =
        t + a*x + b*y + c*z + a*b + a*c + b*c + x*y*z := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have nn : ∀ i, (0 : ℝ) ≤ (ThreeListsProfile.cnt R i : ℝ) / s :=
    fun i => div_nonneg (Nat.cast_nonneg _) hs'.le
  have r0 := ThreeListsProfile.row R 0
  have r1 := ThreeListsProfile.row R 1
  have r2 := ThreeListsProfile.row R 2
  rw [hR] at r0 r1 r2
  simp [Fin.sum_univ_eight, ThreeListsProfile.sup] at r0 r1 r2
  have q0 : ((ThreeListsProfile.cnt R 1 + ThreeListsProfile.cnt R 3 + ThreeListsProfile.cnt R 5 +
      ThreeListsProfile.cnt R 7 : ℕ) : ℝ) = s := by exact_mod_cast (by omega)
  have q1 : ((ThreeListsProfile.cnt R 2 + ThreeListsProfile.cnt R 3 + ThreeListsProfile.cnt R 6 +
      ThreeListsProfile.cnt R 7 : ℕ) : ℝ) = s := by exact_mod_cast (by omega)
  have q2 : ((ThreeListsProfile.cnt R 4 + ThreeListsProfile.cnt R 5 + ThreeListsProfile.cnt R 6 +
      ThreeListsProfile.cnt R 7 : ℕ) : ℝ) = s := by exact_mod_cast (by omega)
  push_cast at q0 q1 q2
  refine ⟨(ThreeListsProfile.cnt R 6 : ℝ) / s, (ThreeListsProfile.cnt R 5 : ℝ) / s,
    (ThreeListsProfile.cnt R 3 : ℝ) / s, (ThreeListsProfile.cnt R 7 : ℝ) / s,
    (ThreeListsProfile.cnt R 1 : ℝ) / s, (ThreeListsProfile.cnt R 2 : ℝ) / s,
    (ThreeListsProfile.cnt R 4 : ℝ) / s, nn _, nn _, nn _, nn _, nn _, nn _, nn _, ?_, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · rw [ThreeListsProfile.weight_eq, ThreeListsProfile.sum_covers]
