import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.FiveListAdmissibleSupportDeficitTwo
import AFTD.Kb.Tcs.FiveRowSupportWeight
import AFTD.Kb.Tcs.AdmissibleFiveRowSupportProfile
import AFTD.Kb.Tcs.UniformTransversalWeightDisjointUnion
import AFTD.Kb.Tcs.FinsetTransversalNumberDisjointUnion
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.SupportColorCoverIffFamilyTransversal
import AFTD.Kb.Tcs.Supp

/-!
# uniform_transversal_weight_five_lists_over_isolated

Topic: combinatorics   Node: 71697b72da0d

Provenance: helper lemma. arXiv:2612.00371v1, proof of Theorem 7.11, type S (at most five lists, padding by isolated singleton supports), combined with the proved bound five_list_admissible_support_deficit_two.

Let s be a positive natural number and H a finite family of s-element subsets of a finite type V whose deficit, the number of lists minus the transversal number, is at most two. Suppose K is a subfamily of at most five lists such that the lists of H outside K are pairwise disjoint and disjoint from every list of K. Then the minimal-transversal weight of H at normalization s is at least (1−exp(−1))².
-/

namespace FiveListsOverIsolated
open Finset Classical

set_option maxHeartbeats 1000000 in
theorem bridge {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (s : ℕ)
    (row : ι → Finset W) :
    uniform_minimal_transversal_weight s (univ.image row) =
      TransversalMoments.psi (univ : Finset ι) (fun S =>
        ((univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s) := by
  classical
  let supp : W → Finset ι := fun c => univ.filter (fun i => c ∈ row i)
  let valid : Finset ι → Finset W := fun S => univ.filter (fun c : W => supp c = S)
  let f : W → Finset ι × W := fun c => (supp c, c)
  have hf : Function.Injective f := fun a b h => congrArg Prod.snd h
  let A := (univ : Finset ι).image (fun j => (univ : Finset (Finset ι × W)).filter
    (fun c => c.2 ∈ valid c.1 ∧ j ∈ id c.1))
  have hA : (univ.image row).image (fun E => E.image f) = A := by
    dsimp only [A]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    ext ⟨S, c⟩
    simp only [Function.comp, mem_image, mem_filter, mem_univ, true_and, f, valid, supp, id,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      subst h2
      refine ⟨h1, ?_⟩
      rw [← h1]
      simp [ha]
    · rintro ⟨h1, h2⟩
      refine ⟨c, ?_, h1, rfl⟩
      rw [← h1] at h2
      simpa using h2
  rw [← uniform_transversal_weight_injective_relabel s _ f hf, hA]
  have hhit (X : Finset (Finset ι × W)) :
      (∀ E ∈ A, (X ∩ E).Nonempty) ↔ ts1521_color_cover (univ : Finset ι) id valid X :=
    (support_color_cover_iff_family_transversal (univ : Finset ι) id valid X).symm
  unfold uniform_minimal_transversal_weight
  dsimp only
  simp_rw [hhit]
  rw [support_minimal_cover_weight_sum]
  unfold TransversalMoments.psi
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.prod_congr rfl
  intro i hi
  simp only [valid, supp]
  ring

theorem single_weight {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (B : Finset V) (hB : B.card = s) : uniform_minimal_transversal_weight s {B} = 1 := by
  classical
  unfold uniform_minimal_transversal_weight
  dsimp only
  have hfil : (univ : Finset (Finset V)).filter (fun T => (∀ B' ∈ ({B} : Finset (Finset V)),
      (T ∩ B').Nonempty) ∧ ∀ U ⊂ T, ¬ ∀ B' ∈ ({B} : Finset (Finset V)), (U ∩ B').Nonempty) =
      B.image (fun v => ({v} : Finset V)) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq, mem_image]
    constructor
    · rintro ⟨⟨v, hv⟩, hmin⟩
      rw [mem_inter] at hv
      refine ⟨v, hv.2, ?_⟩
      by_contra hne
      have hss : ({v} : Finset V) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hv.1, hne⟩
      exact hmin _ hss ⟨v, mem_inter.2 ⟨mem_singleton_self v, hv.2⟩⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, mem_inter.2 ⟨mem_singleton_self v, hv⟩⟩, ?_⟩
      intro U hU ⟨w, hw⟩
      have hUe : U = ∅ := by
        rcases Finset.subset_singleton_iff.1 hU.1 with h | h
        · exact h
        · exact absurd h hU.ne
      rw [hUe] at hw
      simp at hw
  rw [hfil, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp only [card_singleton, pow_one, sum_const, hB, nsmul_eq_mul]
  have : (s : ℝ) ≠ 0 := by positivity
  field_simp

theorem disjoint_family_weight {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (L : Finset (Finset V)) (hL : ∀ B ∈ L, B.card = s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id) :
    uniform_minimal_transversal_weight s L = 1 := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    unfold uniform_minimal_transversal_weight
    dsimp only
    have : (univ : Finset (Finset V)).filter (fun T => (∀ B' ∈ (∅ : Finset (Finset V)),
        (T ∩ B').Nonempty) ∧ ∀ U ⊂ T, ¬ ∀ B' ∈ (∅ : Finset (Finset V)), (U ∩ B').Nonempty) = {∅} := by
      ext T
      simp only [mem_filter, mem_univ, true_and, notMem_empty, false_imp_iff, implies_true,
        not_true_eq_false, imp_false, mem_singleton]
      constructor
      · intro h
        by_contra hne
        exact h ∅ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset _, Ne.symm hne⟩)
      · rintro rfl U hU
        exact absurd (Finset.subset_empty.1 hU.1) hU.ne
    rw [this]
    simp
  | insert B L hBL ih =>
    have hne : ∀ E ∈ ({B} : Finset (Finset V)) ∪ L, E.Nonempty := by
      intro E hE
      apply Finset.card_pos.1
      rw [hL E (by simpa using hE)]
      exact hs
    have hcross : ∀ A ∈ ({B} : Finset (Finset V)), ∀ C ∈ L, Disjoint A C := by
      intro A hA C hC
      rw [mem_singleton] at hA
      subst hA
      exact hdis (by simp) (by simp [hC]) (fun h => hBL (h ▸ hC))
    have hins : insert B L = {B} ∪ L := by
      ext E; simp
    rw [hins, uniform_transversal_weight_disjoint_union _ _ hne hcross s,
      single_weight s hs B (hL B (by simp)),
      ih (fun E hE => hL E (by simp [hE])) (hdis.subset (by simp)), one_mul]

theorem hit_bound {V : Type*} [Fintype V] [DecidableEq V] (H G : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (T : Finset V) (hT : ∀ E ∈ G, (T ∩ E).Nonempty) :
    finset_transversal_number H ≤ T.card + (H \ G).card := by
  classical
  choose f hf using hne
  have hT' : ∀ S ∈ H, ((T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)) ∩ S).Nonempty := by
    intro S hS
    by_cases hSG : S ∈ G
    · obtain ⟨v, hv⟩ := hT S hSG
      rw [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hv.1, hv.2⟩⟩
    · refine ⟨f S hS, Finset.mem_inter.2 ⟨Finset.mem_union_right _ ?_, hf S hS⟩⟩
      exact Finset.mem_image.2 ⟨⟨S, Finset.mem_sdiff.2 ⟨hS, hSG⟩⟩, Finset.mem_attach _ _, rfl⟩
  have h1 : finset_transversal_number H ≤ (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card :=
    Nat.sInf_le ⟨_, hT', rfl⟩
  have h2 : (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card ≤ T.card + (H \ G).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (by rw [Finset.card_attach])
  exact h1.trans h2

theorem pair_bound {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (hne : ∀ E ∈ F, E.Nonempty) (p q : Finset V) (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q)
    (hnd : ¬ Disjoint p q) : finset_transversal_number F + 1 ≤ F.card := by
  classical
  obtain ⟨v, hvp, hvq⟩ := Finset.not_disjoint_iff.1 hnd
  have hsub : ({p, q} : Finset (Finset V)) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h <;> rw [h] <;> assumption
  have h := hit_bound F {p, q} hne {v} (by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with h | h <;> rw [h]
    · exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvp⟩⟩
    · exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvq⟩⟩)
  have h2 : ({p, q} : Finset (Finset V)).card = 2 := Finset.card_pair hpq
  have h3 := Finset.card_sdiff_of_subset hsub
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h
  omega

theorem key_bound {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (hδ : H.card - finset_transversal_number H ≤ 2)
    (G : Finset (Finset V)) (hGH : G ⊆ H) (T : Finset V) (hT : ∀ E ∈ G, (T ∩ E).Nonempty) :
    G.card ≤ T.card + 2 := by
  have h := hit_bound H G hne T hT
  have h3 := Finset.card_sdiff_of_subset hGH
  have h4 := Finset.card_le_card hGH
  omega


theorem profile_bound {W : Type*} [Fintype W] [DecidableEq W] (s : ℕ) (hs : 0 < s)
    (row : Fin 5 → Finset W) (hcard : ∀ i, (row i).card = s)
    (F4 : ∀ c, (univ.filter (fun i => c ∈ row i)).card ≤ 3)
    (F2 : ∀ c1 c2, ¬ ∀ i, c1 ∈ row i ∨ c2 ∈ row i) :
    (2:ℝ)/5 ≤ TransversalMoments.psi (univ : Finset (Fin 5)) (fun S =>
        ((univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s) := by
  classical
  set x : Finset (Fin 5) → ℝ := fun S =>
    ((univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s with hx
  set x'' : Finset (Fin 5) → ℝ :=
    fun S => if S ∈ FiveListSymmetricCertificate.classes then x S else 0 with hx''
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hcl : ∀ S : Finset (Fin 5), S ∈ FiveListSymmetricCertificate.classes ↔
      0 < S.card ∧ S.card ≤ 3 := by
    intro S; simp [FiveListSymmetricCertificate.classes]
  have hadm : admissible_five_row_support_profile x'' := by
    refine ⟨?_, ?_, ?_⟩
    · intro S
      by_cases hS : S ∈ FiveListSymmetricCertificate.classes
      · simp only [hx'', if_pos hS]
        refine ⟨by simp only [hx]; positivity, ?_⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.1 ((hcl S).1 hS).1
        have hsub : univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S) ⊆ row i := by
          intro c hc
          have h1 := (mem_filter.1 hc).2
          rw [← h1] at hi
          exact (mem_filter.1 hi).2
        have h2 := Finset.card_le_card hsub
        rw [hcard i] at h2
        simp only [hx]
        rw [div_le_one hs0]
        exact_mod_cast h2
      · simp only [hx'', if_neg hS]
        exact ⟨le_refl _, zero_le_one⟩
    · intro i
      have h1 : ∑ S ∈ FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S), x'' S =
          ∑ S ∈ FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S), x S := by
        apply Finset.sum_congr rfl
        intro S hS
        simp only [hx'', if_pos (mem_filter.1 hS).1]
      rw [h1]
      simp only [hx]
      rw [← Finset.sum_div, div_eq_one_iff_eq hs0.ne']
      have h2 := Finset.card_eq_sum_card_fiberwise (s := row i)
        (t := FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S))
        (f := fun c => univ.filter (fun i => c ∈ row i)) (by
          intro c hc
          have hic : i ∈ univ.filter (fun i => c ∈ row i) := mem_filter.2 ⟨mem_univ _, hc⟩
          exact mem_filter.2 ⟨(hcl _).2 ⟨Finset.card_pos.2 ⟨i, hic⟩, F4 c⟩, hic⟩)
      rw [hcard i] at h2
      have h3 : ∑ S ∈ FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S),
          ((row i).filter (fun c => univ.filter (fun i => c ∈ row i) = S)).card =
          ∑ S ∈ FiveListSymmetricCertificate.classes.filter (fun S => i ∈ S),
          (univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card := by
        apply Finset.sum_congr rfl
        intro S hS
        congr 1
        ext c
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h
        have hi := (mem_filter.1 hS).2
        rw [← h] at hi
        exact (mem_filter.1 hi).2
      rw [h3] at h2
      exact_mod_cast h2.symm
    · intro S hS T hT hST
      simp only [hx'', if_pos hS, if_pos hT]
      by_contra hne
      have hne' := mul_ne_zero_iff.1 hne
      have nonempty_of : ∀ U : Finset (Fin 5), x U ≠ 0 →
          ∃ c : W, univ.filter (fun i => c ∈ row i) = U := by
        intro U hU
        have : (univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = U)).card ≠ 0 := by
          intro h0
          apply hU
          simp only [hx, h0, Nat.cast_zero, zero_div]
        obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero this)
        exact ⟨c, (mem_filter.1 hc).2⟩
      obtain ⟨c1, h1⟩ := nonempty_of S hne'.1
      obtain ⟨c2, h2⟩ := nonempty_of T hne'.2
      apply F2 c1 c2
      intro i
      have hi : i ∈ S ∪ T := hST ▸ mem_univ i
      rcases mem_union.1 hi with h | h
      · rw [← h1] at h; exact Or.inl (mem_filter.1 h).2
      · rw [← h2] at h; exact Or.inr (mem_filter.1 h).2
  have h5 := five_list_admissible_support_deficit_two x'' hadm
  have hid : (fun S => if S ∈ FiveListSymmetricCertificate.classes then x'' S else 0) = x'' := by
    funext S
    simp only [hx'']
    split_ifs <;> rfl
  unfold five_row_support_weight at h5
  rw [hid] at h5
  have hpsi : TransversalMoments.psi (univ : Finset (Fin 5)) x'' =
      TransversalMoments.psi (univ : Finset (Fin 5)) x := by
    unfold TransversalMoments.psi
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.prod_congr rfl
    intro S hS
    by_cases hSc : S ∈ FiveListSymmetricCertificate.classes
    · simp only [hx'', if_pos hSc]
    · simp only [hx'', if_neg hSc]
      rw [hcl] at hSc
      by_cases h0 : S.card = 0
      · exfalso
        have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
        have hT' := (mem_filter.1 hT).2
        apply hT'.2 (T.erase S) (Finset.erase_ssubset hS)
        intro j hj
        obtain ⟨i, hi, hji⟩ := hT'.1 j hj
        refine ⟨i, mem_erase.2 ⟨?_, hi⟩, hji⟩
        intro hiS
        rw [hiS, hS0] at hji
        simp at hji
      · have hbig : 3 < S.card := by omega
        have hemp : univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro c _ hc
          have := F4 c
          rw [hc] at this
          omega
        simp only [hx, hemp, card_empty, Nat.cast_zero, zero_div]
  rw [hpsi] at h5
  exact h5



def pad (V : Type*) [DecidableEq V] (n s : ℕ) (j : Fin n) : Finset (V ⊕ (Fin n × Fin s)) :=
  univ.image (fun t : Fin s => Sum.inr (j, t))

theorem mem_pad_inr {V : Type*} [DecidableEq V] (n s : ℕ) (j j' : Fin n) (t : Fin s) :
    (Sum.inr (j', t) : V ⊕ (Fin n × Fin s)) ∈ pad V n s j ↔ j' = j := by
  unfold pad
  simp only [mem_image, mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact h1.symm
  · intro h; exact ⟨t, h.symm, rfl⟩

theorem not_mem_pad_inl {V : Type*} [DecidableEq V] (n s : ℕ) (j : Fin n) (v : V) :
    (Sum.inl v : V ⊕ (Fin n × Fin s)) ∉ pad V n s j := by
  unfold pad
  simp

theorem five_main {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (H : Finset (Finset V))
    (hu : ∀ E ∈ H, E.card = s) (K : Finset (Finset V)) (hK : K ⊆ H) (hcard : K.card ≤ 5)
    (hdis : ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hiso : ∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E)
    (hδ : H.card - finset_transversal_number H ≤ 2) :
    (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H := by
  classical
  have hne : ∀ E ∈ H, E.Nonempty := fun E hE => Finset.card_pos.1 (by rw [hu E hE]; exact hs)
  have keyb := key_bound H hne hδ
  have hW1 : uniform_minimal_transversal_weight s H = uniform_minimal_transversal_weight s K := by
    have h1 := uniform_transversal_weight_disjoint_union K (H \ K)
      (by rw [Finset.union_sdiff_of_subset hK]; exact hne)
      (fun A hA B hB => (hiso B hB A hA).symm) s
    rw [Finset.union_sdiff_of_subset hK, disjoint_family_weight s hs (H \ K)
      (fun B hB => hu B (mem_sdiff.1 hB).1) hdis, mul_one] at h1
    exact h1
  -- padding
  obtain ⟨n, hn⟩ : ∃ n, n = 5 - K.card := ⟨_, rfl⟩
  have hinl : Function.Injective (Sum.inl : V → V ⊕ (Fin n × Fin s)) := Sum.inl_injective
  set K' : Finset (Finset (V ⊕ (Fin n × Fin s))) := K.image (fun E => E.image Sum.inl) with hK'
  set Pads : Finset (Finset (V ⊕ (Fin n × Fin s))) := (univ : Finset (Fin n)).image (pad V n s)
    with hPads
  have t0 : Fin s := ⟨0, hs⟩
  have hK'W : uniform_minimal_transversal_weight s K' = uniform_minimal_transversal_weight s K :=
    uniform_transversal_weight_injective_relabel s K Sum.inl hinl
  have hpadcard : ∀ j, (pad V n s j).card = s := by
    intro j
    unfold pad
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hpadinj : Function.Injective (pad V n s) := by
    intro j j' h
    have h1 : (Sum.inr (j, t0) : V ⊕ (Fin n × Fin s)) ∈ pad V n s j := (mem_pad_inr n s j j t0).2 rfl
    rw [h] at h1
    exact (mem_pad_inr n s j' j t0).1 h1
  have hPadsW : uniform_minimal_transversal_weight s Pads = 1 := by
    apply disjoint_family_weight s hs
    · intro B hB
      obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      exact hpadcard j
    · intro B hB C hC hBC
      rw [Finset.mem_coe] at hB hC
      obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      obtain ⟨j', -, rfl⟩ := mem_image.1 hC
      show Disjoint (pad V n s j) (pad V n s j')
      rw [Finset.disjoint_left]
      intro c hc hc'
      rcases c with v | ⟨j'', t⟩
      · exact not_mem_pad_inl n s j v hc
      · have e1 := (mem_pad_inr n s j j'' t).1 hc
        have e2 := (mem_pad_inr n s j' j'' t).1 hc'
        exact hBC (by rw [← e1, ← e2])
  have hK'mem : ∀ E ∈ K', ∃ E0 ∈ K, E = E0.image Sum.inl := by
    intro E hE
    obtain ⟨E0, hE0, rfl⟩ := mem_image.1 hE
    exact ⟨E0, hE0, rfl⟩
  have hcross : ∀ A ∈ K', ∀ B ∈ Pads, Disjoint A B := by
    intro A hA B hB
    obtain ⟨E0, hE0, rfl⟩ := hK'mem A hA
    obtain ⟨j, -, rfl⟩ := mem_image.1 hB
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc
    exact not_mem_pad_inl n s j v hc'
  have hneKP : ∀ E ∈ K' ∪ Pads, E.Nonempty := by
    intro E hE
    rcases mem_union.1 hE with h | h
    · obtain ⟨E0, hE0, rfl⟩ := hK'mem E h
      exact (hne E0 (hK hE0)).image _
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exact Finset.card_pos.1 (by rw [hpadcard j]; exact hs)
  have hWpad : uniform_minimal_transversal_weight s (K' ∪ Pads) =
      uniform_minimal_transversal_weight s K := by
    rw [uniform_transversal_weight_disjoint_union K' Pads hneKP hcross s, hK'W, hPadsW, mul_one]
  have hdisjKP : Disjoint K' Pads := by
    rw [Finset.disjoint_left]
    intro E hE hE'
    have h1 := hcross E hE E hE'
    have h2 := hneKP E (mem_union_left _ hE)
    rw [disjoint_self] at h1
    rw [h1] at h2
    simp at h2
  have hcard5 : (K' ∪ Pads).card = 5 := by
    rw [Finset.card_union_of_disjoint hdisjKP, hK', hPads,
      Finset.card_image_of_injective _ (Finset.image_injective hinl),
      Finset.card_image_of_injective _ hpadinj, Finset.card_univ, Fintype.card_fin]
    omega
  -- rows
  let e : Fin 5 ≃ {E // E ∈ K' ∪ Pads} := (Finset.equivFinOfCardEq hcard5).symm
  set row : Fin 5 → Finset (V ⊕ (Fin n × Fin s)) := fun i => (e i).1 with hrowdef
  have hrowmem : ∀ i, row i ∈ K' ∪ Pads := fun i => (e i).2
  have hrow : univ.image row = K' ∪ Pads := by
    ext E
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hrowmem i
    · intro hE
      exact ⟨e.symm ⟨E, hE⟩, by simp [hrowdef]⟩
  have hrowinj : Function.Injective row := fun i j h => e.injective (Subtype.ext h)
  have hrowcard : ∀ i, (row i).card = s := by
    intro i
    rcases mem_union.1 (hrowmem i) with h | h
    · obtain ⟨E0, hE0, hE⟩ := hK'mem _ h
      rw [hE, Finset.card_image_of_injective _ hinl]
      exact hu E0 (hK hE0)
    · obtain ⟨j, -, hj⟩ := mem_image.1 h
      rw [← hj]; exact hpadcard j
  -- counting lists through a colour
  have Finl : ∀ v : V, ((K' ∪ Pads).filter (fun E => (Sum.inl v : V ⊕ (Fin n × Fin s)) ∈ E)).card ≤ 3 := by
    intro v
    have hsub : (K' ∪ Pads).filter (fun E => (Sum.inl v : V ⊕ (Fin n × Fin s)) ∈ E) ⊆
        (K.filter (fun E => v ∈ E)).image (fun E => E.image Sum.inl) := by
      intro E hE
      rw [mem_filter] at hE
      rcases mem_union.1 hE.1 with h | h
      · obtain ⟨E0, hE0, rfl⟩ := hK'mem E h
        refine mem_image.2 ⟨E0, mem_filter.2 ⟨hE0, ?_⟩, rfl⟩
        obtain ⟨w, hw, hw'⟩ := mem_image.1 hE.2
        rw [← hinl hw']; exact hw
      · obtain ⟨j, -, rfl⟩ := mem_image.1 h
        exact absurd hE.2 (not_mem_pad_inl n s j v)
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := keyb (K.filter (fun E => v ∈ E)) ((Finset.filter_subset _ _).trans hK) {v}
      (fun E hE => ⟨v, mem_inter.2 ⟨mem_singleton_self v, (mem_filter.1 hE).2⟩⟩)
    rw [Finset.card_singleton] at h2
    omega
  have Finr : ∀ (j : Fin n) (t : Fin s),
      ((K' ∪ Pads).filter (fun E => (Sum.inr (j, t) : V ⊕ (Fin n × Fin s)) ∈ E)).card ≤ 1 := by
    intro j t
    have hsub : (K' ∪ Pads).filter (fun E => (Sum.inr (j, t) : V ⊕ (Fin n × Fin s)) ∈ E) ⊆
        {pad V n s j} := by
      intro E hE
      rw [mem_filter] at hE
      rcases mem_union.1 hE.1 with h | h
      · obtain ⟨E0, hE0, rfl⟩ := hK'mem E h
        obtain ⟨w, hw, hw'⟩ := mem_image.1 hE.2
        simp at hw'
      · obtain ⟨j', -, rfl⟩ := mem_image.1 h
        rw [(mem_pad_inr n s j' j t).1 hE.2]
        exact mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  have Fall : ∀ c : V ⊕ (Fin n × Fin s), ((K' ∪ Pads).filter (fun E => c ∈ E)).card ≤ 3 := by
    intro c
    rcases c with v | ⟨j, t⟩
    · exact Finl v
    · exact (Finr j t).trans (by norm_num)
  have F4 : ∀ c, (univ.filter (fun i => c ∈ row i)).card ≤ 3 := by
    intro c
    refine le_trans ?_ (Fall c)
    apply Finset.card_le_card_of_injOn row
    · intro i hi
      exact mem_filter.2 ⟨hrowmem i, (mem_filter.1 hi).2⟩
    · exact fun a _ b _ h => hrowinj h
  have F2 : ∀ c1 c2, ¬ ∀ i, c1 ∈ row i ∨ c2 ∈ row i := by
    intro c1 c2 hall
    have hall' : ∀ E ∈ K' ∪ Pads, c1 ∈ E ∨ c2 ∈ E := by
      intro E hE
      rw [← hrow] at hE
      obtain ⟨i, -, rfl⟩ := mem_image.1 hE
      exact hall i
    have hcount : 5 ≤ ((K' ∪ Pads).filter (fun E => c1 ∈ E)).card +
        ((K' ∪ Pads).filter (fun E => c2 ∈ E)).card := by
      rw [← hcard5]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro E hE
      rcases hall' E hE with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hE, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hE, h⟩)
    rcases c1 with v1 | ⟨j1, t1⟩
    · rcases c2 with v2 | ⟨j2, t2⟩
      · by_cases hr : K.card = 5
        · have h2 := keyb K hK {v1, v2} (by
            intro E0 hE0
            have hmem : E0.image Sum.inl ∈ K' ∪ Pads :=
              mem_union_left _ (mem_image.2 ⟨E0, hE0, rfl⟩)
            rcases hall' _ hmem with h | h
            · obtain ⟨w, hw, hw'⟩ := mem_image.1 h
              exact ⟨v1, mem_inter.2 ⟨by simp, by rw [← hinl hw']; exact hw⟩⟩
            · obtain ⟨w, hw, hw'⟩ := mem_image.1 h
              exact ⟨v2, mem_inter.2 ⟨by simp, by rw [← hinl hw']; exact hw⟩⟩)
          have h3 : ({v1, v2} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        · have hn0 : 0 < n := by omega
          have hmem : pad V n s ⟨0, hn0⟩ ∈ K' ∪ Pads :=
            mem_union_right _ (mem_image.2 ⟨⟨0, hn0⟩, mem_univ _, rfl⟩)
          rcases hall' _ hmem with h | h
          · exact not_mem_pad_inl n s _ v1 h
          · exact not_mem_pad_inl n s _ v2 h
      · have h1 := Finl v1
        have h2 := Finr j2 t2
        omega
    · have h1 := Finr j1 t1
      have h2 := Fall c2
      omega
  have hprof := profile_bound s hs row hrowcard F4 F2
  rw [← bridge s row, hrow, hWpad, ← hW1] at hprof
  have hbase := TransversalMoments.deficit_two_base_lt
  linarith


end FiveListsOverIsolated

theorem uniform_transversal_weight_five_lists_over_isolated
    {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (H : Finset (Finset V))
    (hu : ∀ E ∈ H, E.card = s) (K : Finset (Finset V)) (hK : K ⊆ H) (hcard : K.card ≤ 5)
    (hdis : ((H \ K : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hiso : ∀ B ∈ H \ K, ∀ E ∈ K, Disjoint B E)
    (hδ : H.card - finset_transversal_number H ≤ 2) :
    (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H := by
  exact FiveListsOverIsolated.five_main s hs H hu K hK hcard hdis hiso hδ
