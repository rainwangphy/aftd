import AFTD.Prelude
import AFTD.Kb.Tcs.IsLeftShifted
import AFTD.Kb.Tcs.FinsetDominates
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# valid_pair_inequality_of_left_shifted_matching_free

Topic: combinatorics   Node: 0aee51596824

Provenance: helper lemma. arXiv:2612.17085 Lemma 4.1

Let F be an r-uniform left-shifted family on Fin n containing no three pairwise disjoint members. If e and c are r-element subsets of Fin n such that there exist r-element subsets a and b with a, b, c pairwise disjoint and finset_dominates r e a and finset_dominates r e b, then (if e ∈ F then 1 else 0) + (if c ∈ F then 1 else 0) ≤ 1 in ℝ.
-/

open Finset

def valid_pair_inequality_of_left_shifted_matching_free_step_f
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r) (i : Fin r) (j : Fin r) : Fin n :=
  if j = i then v.orderEmbOfFin hv i else u.orderEmbOfFin hu j

lemma valid_pair_inequality_of_left_shifted_matching_free_step_f_strictMono
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r)
    (i : Fin r) (hlt : v.orderEmbOfFin hv i < u.orderEmbOfFin hu i)
    (hmin : ∀ j : Fin r, j < i → u.orderEmbOfFin hu j = v.orderEmbOfFin hv j) :
    StrictMono (valid_pair_inequality_of_left_shifted_matching_free_step_f u v hu hv i) := by
  intro j1 j2 hj
  dsimp [valid_pair_inequality_of_left_shifted_matching_free_step_f]
  split_ifs with h1 h2 h2
  · rw [h1, h2] at hj
    exact False.elim (lt_irrefl _ hj)
  · rw [h1] at hj
    have : u.orderEmbOfFin hu i < u.orderEmbOfFin hu j2 := (u.orderEmbOfFin hu).strictMono hj
    exact lt_trans hlt this
  · rw [h2] at hj
    have heq : u.orderEmbOfFin hu j1 = v.orderEmbOfFin hv j1 := hmin j1 hj
    rw [heq]
    exact (v.orderEmbOfFin hv).strictMono hj
  · exact (u.orderEmbOfFin hu).strictMono hj

lemma valid_pair_inequality_of_left_shifted_matching_free_step_f_range
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r) (i : Fin r) :
    Finset.univ.image (valid_pair_inequality_of_left_shifted_matching_free_step_f u v hu hv i) =
      insert (v.orderEmbOfFin hv i) (u.erase (u.orderEmbOfFin hu i)) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase,
    valid_pair_inequality_of_left_shifted_matching_free_step_f]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [if_neg hj]
      right
      refine ⟨?_, Finset.orderEmbOfFin_mem u hu j⟩
      intro heq
      have : j = i := (u.orderEmbOfFin hu).injective heq
      exact hj this
  · rintro (rfl | ⟨hne, hx⟩)
    · exact ⟨i, if_pos rfl⟩
    · rw [← Finset.image_orderEmbOfFin_univ u hu] at hx
      simp only [mem_image, mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      have hj : j ≠ i := by
        rintro rfl
        exact hne rfl
      refine ⟨j, ?_⟩
      rw [if_neg hj]

lemma valid_pair_inequality_of_left_shifted_matching_free_step_f_card
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r)
    (i : Fin r) (hlt : v.orderEmbOfFin hv i < u.orderEmbOfFin hu i)
    (hmin : ∀ j : Fin r, j < i → u.orderEmbOfFin hu j = v.orderEmbOfFin hv j) :
    (insert (v.orderEmbOfFin hv i) (u.erase (u.orderEmbOfFin hu i))).card = r := by
  rw [← valid_pair_inequality_of_left_shifted_matching_free_step_f_range u v hu hv i]
  rw [card_image_of_injective _ (valid_pair_inequality_of_left_shifted_matching_free_step_f_strictMono u v hu hv i hlt hmin).injective]
  exact card_fin r

lemma valid_pair_inequality_of_left_shifted_matching_free_step_f_orderEmbOfFin_eq
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r)
    (i : Fin r) (hlt : v.orderEmbOfFin hv i < u.orderEmbOfFin hu i)
    (hmin : ∀ j : Fin r, j < i → u.orderEmbOfFin hu j = v.orderEmbOfFin hv j) :
    let u' := insert (v.orderEmbOfFin hv i) (u.erase (u.orderEmbOfFin hu i))
    ∀ (hu' : u'.card = r) (j : Fin r),
      u'.orderEmbOfFin hu' j = valid_pair_inequality_of_left_shifted_matching_free_step_f u v hu hv i j := by
  intro u' hu'
  have hmono := valid_pair_inequality_of_left_shifted_matching_free_step_f_strictMono u v hu hv i hlt hmin
  have hmem : ∀ j, valid_pair_inequality_of_left_shifted_matching_free_step_f u v hu hv i j ∈ u' := by
    intro j
    change valid_pair_inequality_of_left_shifted_matching_free_step_f u v hu hv i j ∈
      insert (v.orderEmbOfFin hv i) (u.erase (u.orderEmbOfFin hu i))
    rw [← valid_pair_inequality_of_left_shifted_matching_free_step_f_range u v hu hv i]
    exact mem_image_of_mem _ (mem_univ j)
  have heq := (orderEmbOfFin_unique hu' hmem hmono).symm
  intro j
  exact congr_fun heq j

lemma valid_pair_inequality_of_left_shifted_matching_free_step_f_not_mem
    {n r : ℕ} (u v : Finset (Fin n)) (hu : u.card = r) (hv : v.card = r)
    (i : Fin r) (hlt : v.orderEmbOfFin hv i < u.orderEmbOfFin hu i)
    (hmin : ∀ j : Fin r, j < i → u.orderEmbOfFin hu j = v.orderEmbOfFin hv j) :
    v.orderEmbOfFin hv i ∉ u := by
  intro hmem
  rw [← Finset.image_orderEmbOfFin_univ u hu] at hmem
  simp only [mem_image, mem_univ, true_and] at hmem
  rcases hmem with ⟨j, hj⟩
  rcases lt_trichotomy j i with hj_lt | rfl | hj_gt
  · have heq : u.orderEmbOfFin hu j = v.orderEmbOfFin hv j := hmin j hj_lt
    rw [heq] at hj
    have : j = i := (v.orderEmbOfFin hv).injective hj
    omega
  · rw [hj] at hlt
    exact lt_irrefl _ hlt
  · have hj_le : u.orderEmbOfFin hu i < u.orderEmbOfFin hu j := (u.orderEmbOfFin hu).strictMono hj_gt
    rw [hj] at hj_le
    have := lt_trans hlt hj_le
    exact lt_irrefl _ this

lemma valid_pair_inequality_of_left_shifted_matching_free_sum_val_shift_lt
    {n : ℕ} (u : Finset (Fin n)) (y z : Fin n)
    (hz : z ∈ u) (hy : y ∉ u) (hlt : y < z) :
    ∑ x ∈ insert y (u.erase z), (x : ℕ) < ∑ x ∈ u, (x : ℕ) := by
  have hy_notin : y ∉ u.erase z := by
    intro hy'
    exact hy (mem_of_mem_erase hy')
  rw [sum_insert hy_notin]
  have hz_sum := sum_erase_add u (fun (x : Fin n) => (x : ℕ)) hz
  have hlt_val : (y : ℕ) < (z : ℕ) := hlt
  omega

lemma valid_pair_inequality_of_left_shifted_matching_free_exists_min_lt
    {α : Type*} [LinearOrder α] {r : ℕ} (f g : Fin r → α)
    (hdom : ∀ i, f i ≤ g i) (hne : ∃ i, f i < g i) :
    ∃ i : Fin r, f i < g i ∧ ∀ j : Fin r, j < i → g j = f j := by
  let S := (Finset.univ : Finset (Fin r)).filter (fun i => f i < g i)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let i := S.min' hSne
  refine ⟨i, ?_, ?_⟩
  · have hi_mem := Finset.min'_mem S hSne
    rw [mem_filter] at hi_mem
    exact hi_mem.2
  · intro j hj
    have hj_not : j ∉ S := by
      intro hj_mem
      have := Finset.min'_le S j hj_mem
      exact not_le_of_gt hj this
    have hj_not' : ¬ (f j < g j) := fun h => hj_not (mem_filter.mpr ⟨mem_univ j, h⟩)
    have : g j ≤ f j := not_lt.mp hj_not'
    exact le_antisymm this (hdom j)

lemma valid_pair_inequality_of_left_shifted_matching_free_finset_eq_of_orderEmbOfFin_eq
    {α : Type*} [LinearOrder α] {r : ℕ}
    {u v : Finset α} (hu : u.card = r) (hv : v.card = r)
    (h : ∀ i : Fin r, u.orderEmbOfFin hu i = v.orderEmbOfFin hv i) :
    u = v := by
  have hu_img := Finset.image_orderEmbOfFin_univ u hu
  have hv_img := Finset.image_orderEmbOfFin_univ v hv
  rw [← hu_img, ← hv_img]
  apply Finset.image_congr
  intro i _
  exact h i

lemma valid_pair_inequality_of_left_shifted_matching_free_not_forall_imp_exists_lt
    {r : ℕ} {α : Type*} [LinearOrder α]
    (f g : Fin r → α) (hle : ∀ i, f i ≤ g i) (h_not : ¬ ∀ i, g i = f i) :
    ∃ i : Fin r, f i < g i := by
  contrapose! h_not
  intro i
  exact le_antisymm (h_not i) (hle i)

lemma valid_pair_inequality_of_left_shifted_matching_free_dominates_step_down
    {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF_shift : is_left_shifted F)
    (u v : Finset (Fin n)) (hu_in : u ∈ F)
    (hu : u.card = r) (hv : v.card = r)
    (hle : ∀ i : Fin r, v.orderEmbOfFin hv i ≤ u.orderEmbOfFin hu i)
    (hne : ∃ i : Fin r, v.orderEmbOfFin hv i < u.orderEmbOfFin hu i) :
    ∃ (u' : Finset (Fin n)), u' ∈ F ∧ finset_dominates r u' v ∧
      ∑ x ∈ u', (x : ℕ) < ∑ x ∈ u, (x : ℕ) := by
  rcases valid_pair_inequality_of_left_shifted_matching_free_exists_min_lt
    (v.orderEmbOfFin hv) (u.orderEmbOfFin hu) hle hne with ⟨i, hlt, hmin⟩
  let y := v.orderEmbOfFin hv i
  let z := u.orderEmbOfFin hu i
  let u' := insert y (u.erase z)
  have hz : z ∈ u := Finset.orderEmbOfFin_mem u hu i
  have hy : y ∉ u := valid_pair_inequality_of_left_shifted_matching_free_step_f_not_mem u v hu hv i hlt hmin
  have hlt_yz : y < z := hlt
  have hu' : u'.card = r := valid_pair_inequality_of_left_shifted_matching_free_step_f_card u v hu hv i hlt hmin
  have hu'_in : u' ∈ F := hF_shift u hu_in y z hz hy hlt_yz
  have hdom' : finset_dominates r u' v := by
    refine ⟨hu', hv, ?_⟩
    intro j
    have heq := valid_pair_inequality_of_left_shifted_matching_free_step_f_orderEmbOfFin_eq u v hu hv i hlt hmin hu' j
    rw [heq]
    dsimp [valid_pair_inequality_of_left_shifted_matching_free_step_f]
    split_ifs with hj
    · subst hj; exact le_rfl
    · exact hle j
  have hsum : ∑ x ∈ u', (x : ℕ) < ∑ x ∈ u, (x : ℕ) := by
    exact valid_pair_inequality_of_left_shifted_matching_free_sum_val_shift_lt u y z hz hy hlt_yz
  exact ⟨u', hu'_in, hdom', hsum⟩

lemma valid_pair_inequality_of_left_shifted_matching_free_mem_of_finset_dominates_aux
    {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF_shift : is_left_shifted F) (N : ℕ) :
    ∀ (u v : Finset (Fin n)), (∑ x ∈ u, (x : ℕ)) ≤ N → u ∈ F → finset_dominates r u v → v ∈ F := by
  induction' N using Nat.strong_induction_on with N ih
  intro u v hsum hu_in hdom
  rcases hdom with ⟨hu, hv, hle⟩
  by_cases h_all : ∀ i : Fin r, u.orderEmbOfFin hu i = v.orderEmbOfFin hv i
  · have heq : u = v := valid_pair_inequality_of_left_shifted_matching_free_finset_eq_of_orderEmbOfFin_eq hu hv h_all
    rwa [← heq]
  · have hne : ∃ i : Fin r, v.orderEmbOfFin hv i < u.orderEmbOfFin hu i :=
      valid_pair_inequality_of_left_shifted_matching_free_not_forall_imp_exists_lt
        (v.orderEmbOfFin hv) (u.orderEmbOfFin hu) hle h_all
    rcases valid_pair_inequality_of_left_shifted_matching_free_dominates_step_down
      hF_shift u v hu_in hu hv hle hne with ⟨u', hu'_in, hdom', hsum'⟩
    have hsum_lt : ∑ x ∈ u', (x : ℕ) < N := lt_of_lt_of_le hsum' hsum
    exact ih (∑ x ∈ u', (x : ℕ)) hsum_lt u' v le_rfl hu'_in hdom'

lemma valid_pair_inequality_of_left_shifted_matching_free_mem_of_finset_dominates
    {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hF_shift : is_left_shifted F)
    (u v : Finset (Fin n)) (hu_in : u ∈ F) (hdom : finset_dominates r u v) :
    v ∈ F :=
  valid_pair_inequality_of_left_shifted_matching_free_mem_of_finset_dominates_aux
    hF_shift (∑ x ∈ u, (x : ℕ)) u v le_rfl hu_in hdom

/-- Pair inequality (P): x_e + x_c ≤ 1 whenever e dominates disjoint sets a, b disjoint from c. -/
theorem valid_pair_inequality_of_left_shifted_matching_free
    (n r : ℕ) (F : Finset (Finset (Fin n)))
    (hF_unif : ∀ e ∈ F, e.card = r)
    (hF_shift : is_left_shifted F)
    (hF_match : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)
    (e c : Finset (Fin n)) (he : e.card = r) (hc : c.card = r)
    (hex : ∃ a b : Finset (Fin n), a.card = r ∧ b.card = r ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧
      finset_dominates r e a ∧ finset_dominates r e b) :
    (if e ∈ F then (1 : ℝ) else 0) + (if c ∈ F then (1 : ℝ) else 0) ≤ 1 := by
  by_cases heF : e ∈ F
  · by_cases hcF : c ∈ F
    · rcases hex with ⟨a, b, _ha_card, _hb_card, hab, hac, hbc, hdom_a, hdom_b⟩
      have haF : a ∈ F := valid_pair_inequality_of_left_shifted_matching_free_mem_of_finset_dominates hF_shift e a heF hdom_a
      have hbF : b ∈ F := valid_pair_inequality_of_left_shifted_matching_free_mem_of_finset_dominates hF_shift e b heF hdom_b
      exfalso
      exact hF_match ⟨a, haF, b, hbF, c, hcF, hab, hac, hbc⟩
    · simp [heF, hcF]
  · by_cases hcF : c ∈ F
    · simp [heF, hcF]
    · simp [heF, hcF]
