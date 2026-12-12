import AFTD.Prelude
import AFTD.Kb.Tcs.IsLeftShifted
import AFTD.Kb.Tcs.FinsetDominates
import AFTD.Kb.Tcs.MatchingThresholdTau
import AFTD.Kb.Tcs.C

/-!
# valid_linear_inequalities_left_shifted_matching_free

Topic: combinatorics   Node: 5c9e4b9e2254

Provenance: formalization of a published result. Source: arXiv:2612.17085 Lemma 4.1

Let F be an r-uniform left-shifted hypergraph family on Fin n containing no three pairwise disjoint members, where 1 ≤ r and 3 * r ≤ n. Let x : Finset (Fin n) → ℝ be defined by fun e => if e ∈ F then 1 else 0, and let tau = matching_threshold_tau n r hn. Then x satisfies the four families of valid inequalities: (S) x u - x v ≤ 0 whenever u.card = r, v.card = r, and finset_dominates r u v; (T) x e = 0 whenever e.card = r and finset_dominates r e tau; (M) x a + x b + x c ≤ 2 whenever a, b, c are pairwise disjoint with a.card = r, b.card = r, and c.card = r; and (P) x e + x c ≤ 1 whenever e.card = r, c.card = r, and there exist a, b with a.card = r, b.card = r, a, b, c pairwise disjoint, finset_dominates r e a, and finset_dominates r e b.
-/

private theorem vli_filter_card_disjoint_union {n : ℕ} (s t : Finset (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] :
    (s.filter p).card = ((s \ t).filter p).card + ((s ∩ t).filter p).card := by
  classical
  have h1 : s.filter p = (s \ t).filter p ∪ (s ∩ t).filter p := by
    rw [← Finset.filter_union, Finset.sdiff_union_inter]
  have h2 : Disjoint ((s \ t).filter p) ((s ∩ t).filter p) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at ha hb
    exact ha.1.2 hb.1.2
  rw [h1, Finset.card_union_of_disjoint h2]

private theorem vli_ordEmb_lt_iff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (hs : s.card = k)
    (i : Fin k) (m : ℕ) :
    ((s.orderEmbOfFin hs i : Fin n) : ℕ) < m ↔
      i.val < (s.filter (fun a : Fin n => (a : ℕ) < m)).card := by
  set φ := s.orderEmbOfFin hs with hφ
  set T := s.filter (fun a : Fin n => (a : ℕ) < m) with hT
  constructor
  · intro hi
    have hsub : (Finset.univ.filter (fun j : Fin k => j.val ≤ i.val)).image φ ⊆ T := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨-, hjle⟩ := hj
      refine ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
      have hji : j ≤ i := by rw [Fin.le_def]; exact hjle
      have hle : φ j ≤ φ i := φ.le_iff_le.mpr hji
      have hle' : ((φ j : Fin n) : ℕ) ≤ ((φ i : Fin n) : ℕ) := hle
      omega
    have hc1 : ((Finset.univ.filter (fun j : Fin k => j.val ≤ i.val)).image φ).card
        = i.val + 1 := by
      rw [Finset.card_image_of_injective _ φ.injective]
      rw [show Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) = Finset.Iic i from by
        apply Finset.ext; intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]]
      simp
    have hle := Finset.card_le_card hsub
    rw [hc1] at hle
    omega
  · intro hi
    by_contra hlt
    have hcon : m ≤ ((φ i : Fin n) : ℕ) := not_lt.mp hlt
    have hsub : T ⊆ (Finset.univ.filter (fun j : Fin k => j.val < i.val)).image φ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨has, ham⟩ := ha
      have hmem : a ∈ Finset.image φ Finset.univ := by
        rw [hφ, Finset.image_orderEmbOfFin_univ]; exact has
      rw [Finset.mem_image] at hmem ⊢
      obtain ⟨j, -, rfl⟩ := hmem
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt2 : φ j < φ i := by
        rw [Fin.lt_def]; exact lt_of_lt_of_le ham hcon
      have hji : j < i := φ.lt_iff_lt.mp hlt2
      rw [Fin.lt_def] at hji
      exact hji
    have hc1 : ((Finset.univ.filter (fun j : Fin k => j.val < i.val)).image φ).card = i.val := by
      rw [Finset.card_image_of_injective _ φ.injective]
      rw [show Finset.univ.filter (fun j : Fin k => j.val < i.val) = Finset.Iio i from by
        apply Finset.ext; intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]]
      simp
    have hle : T.card ≤ i.val := by rw [← hc1]; exact Finset.card_le_card hsub
    omega

private theorem vli_dominates_count {n r : ℕ} {u v : Finset (Fin n)}
    (h : finset_dominates r u v) (m : ℕ) :
    (u.filter (fun a : Fin n => (a : ℕ) < m)).card ≤
      (v.filter (fun a : Fin n => (a : ℕ) < m)).card := by
  obtain ⟨hu, hv, hle⟩ := h
  by_contra hcon
  push_neg at hcon
  set c := (v.filter (fun a : Fin n => (a : ℕ) < m)).card with hcdef
  have hle1 : (u.filter (fun a : Fin n => (a : ℕ) < m)).card ≤ r := by
    rw [← hu]; exact Finset.card_filter_le _ _
  have hc : c < r := lt_of_lt_of_le hcon hle1
  have huc : ((u.orderEmbOfFin hu ⟨c, hc⟩ : Fin n) : ℕ) < m := by
    rw [vli_ordEmb_lt_iff u r hu ⟨c, hc⟩ m]; exact hcon
  have hvc : m ≤ ((v.orderEmbOfFin hv ⟨c, hc⟩ : Fin n) : ℕ) := by
    rw [← not_lt, vli_ordEmb_lt_iff v r hv ⟨c, hc⟩ m]; exact lt_irrefl c
  have hle' : ((v.orderEmbOfFin hv ⟨c, hc⟩ : Fin n) : ℕ) ≤
      ((u.orderEmbOfFin hu ⟨c, hc⟩ : Fin n) : ℕ) := hle ⟨c, hc⟩
  omega

private theorem vli_exists_shift {n : ℕ} {u v : Finset (Fin n)}
    (hcard : u.card = v.card)
    (hP : ∀ m, (u.filter (fun a : Fin n => (a : ℕ) < m)).card ≤
              (v.filter (fun a : Fin n => (a : ℕ) < m)).card)
    (hne : u ≠ v) :
    ∃ y z : Fin n, z ∈ u ∧ y ∉ u ∧ (y : ℕ) < (z : ℕ) ∧
      (insert y (u.erase z)).card = u.card ∧
      (∀ m, ((insert y (u.erase z)).filter (fun a : Fin n => (a : ℕ) < m)).card ≤
              (v.filter (fun a : Fin n => (a : ℕ) < m)).card) := by
  classical
  have hD : (u \ v).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
  have hE : (v \ u).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
  set z := (u \ v).max' hD with hzdef
  set y := (v \ u).max' hE with hydef
  have hz_mem : z ∈ u \ v := Finset.max'_mem _ hD
  have hy_mem : y ∈ v \ u := Finset.max'_mem _ hE
  have hz_u : z ∈ u := (Finset.mem_sdiff.mp hz_mem).1
  have hy_nu : y ∉ u := (Finset.mem_sdiff.mp hy_mem).2
  have hz_max : ∀ a ∈ u \ v, a ≤ z := fun a ha => Finset.le_max' _ a ha
  have hy_max : ∀ a ∈ v \ u, a ≤ y := fun a ha => Finset.le_max' _ a ha
  have hDE : (u \ v).card = (v \ u).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hcard, Finset.inter_comm v u]
  have hstrict : ∀ m, (y : ℕ) < m → m ≤ (z : ℕ) →
      (u.filter (fun a : Fin n => (a : ℕ) < m)).card <
      (v.filter (fun a : Fin n => (a : ℕ) < m)).card := by
    intro m hym hmz
    have hDu : (u.filter (fun a : Fin n => (a : ℕ) < m)).card
        = ((u \ v).filter (fun a : Fin n => (a : ℕ) < m)).card
          + ((u ∩ v).filter (fun a : Fin n => (a : ℕ) < m)).card :=
      vli_filter_card_disjoint_union u v _
    have hVv : (v.filter (fun a : Fin n => (a : ℕ) < m)).card
        = ((v \ u).filter (fun a : Fin n => (a : ℕ) < m)).card
          + ((u ∩ v).filter (fun a : Fin n => (a : ℕ) < m)).card := by
      have hh := vli_filter_card_disjoint_union v u (fun a : Fin n => (a : ℕ) < m)
      rwa [Finset.inter_comm v u] at hh
    have hDlt : ((u \ v).filter (fun a : Fin n => (a : ℕ) < m)).card < (u \ v).card := by
      apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hz1 : z ∈ (u \ v).filter (fun a : Fin n => (a : ℕ) < m) := by rw [h]; exact hz_mem
      rw [Finset.mem_filter] at hz1; omega
    have hEeq : ((v \ u).filter (fun a : Fin n => (a : ℕ) < m)).card = (v \ u).card := by
      rw [Finset.filter_true_of_mem]
      intro a ha
      have h1 : (a : ℕ) ≤ (y : ℕ) := hy_max a ha
      omega
    rw [hDE] at hDlt
    rw [hDu, hVv, hEeq]; omega
  have hyz : (y : ℕ) < (z : ℕ) := by
    have hyne : y ≠ z := by intro h; rw [h] at hy_nu; exact hy_nu hz_u
    have hyne' : (y : ℕ) ≠ (z : ℕ) := fun h => hyne (Fin.ext h)
    by_contra hcon
    push_neg at hcon
    have hzy : (z : ℕ) < (y : ℕ) := lt_of_le_of_ne hcon (Ne.symm hyne')
    have hDu : (u.filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card
        = ((u \ v).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card
          + ((u ∩ v).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card :=
      vli_filter_card_disjoint_union u v _
    have hVv : (v.filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card
        = ((v \ u).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card
          + ((u ∩ v).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card := by
      have hh := vli_filter_card_disjoint_union v u (fun a : Fin n => (a : ℕ) < (y:ℕ))
      rwa [Finset.inter_comm v u] at hh
    have hDeq : ((u \ v).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card = (u \ v).card := by
      rw [Finset.filter_true_of_mem]
      intro a ha
      have h1 : (a : ℕ) ≤ (z : ℕ) := hz_max a ha
      omega
    have hElt : ((v \ u).filter (fun a : Fin n => (a : ℕ) < (y:ℕ))).card < (v \ u).card := by
      apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hy1 : y ∈ (v \ u).filter (fun a : Fin n => (a : ℕ) < (y:ℕ)) := by rw [h]; exact hy_mem
      rw [Finset.mem_filter] at hy1; omega
    have hlt := hP (y : ℕ)
    rw [hDu, hVv, hDeq, hDE] at hlt
    omega
  refine ⟨y, z, hz_u, hy_nu, hyz, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem]
    · have hz : (u.erase z).card = u.card - 1 := Finset.card_erase_of_mem hz_u
      have hpos : 1 ≤ u.card := Finset.card_pos.mpr ⟨z, hz_u⟩
      omega
    · rw [Finset.mem_erase]; intro hh; exact hy_nu hh.2
  · intro m
    by_cases hpy : ((y : ℕ) < m)
    · by_cases hpz : ((z : ℕ) < m)
      · have hw : (insert y (u.erase z)).filter (fun a : Fin n => (a : ℕ) < m)
            = insert y ((u.erase z).filter (fun a : Fin n => (a : ℕ) < m)) := by
          rw [Finset.filter_insert]; simp [hpy]
        rw [hw, Finset.card_insert_of_notMem]
        · rw [Finset.filter_erase]
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hz_u, hpz⟩)]
          have h1 : 1 ≤ (u.filter (fun a : Fin n => (a : ℕ) < m)).card :=
            Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_u, hpz⟩⟩
          have h2 := hP m
          omega
        · rw [Finset.mem_filter]; intro hh; exact hy_nu (Finset.mem_of_mem_erase hh.1)
      · have hmz : m ≤ (z : ℕ) := by omega
        have hst := hstrict m hpy hmz
        have hsub : (insert y (u.erase z)).filter (fun a : Fin n => (a : ℕ) < m)
            ⊆ insert y (u.filter (fun a : Fin n => (a : ℕ) < m)) := by
          intro a ha
          rw [Finset.mem_filter] at ha
          obtain ⟨haw, hap⟩ := ha
          rw [Finset.mem_insert] at haw ⊢
          rcases haw with rfl | haerase
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase haerase, hap⟩)
        have h1 : ((insert y (u.erase z)).filter (fun a : Fin n => (a : ℕ) < m)).card
            ≤ (insert y (u.filter (fun a : Fin n => (a : ℕ) < m))).card := Finset.card_le_card hsub
        have h2 : (insert y (u.filter (fun a : Fin n => (a : ℕ) < m))).card
            ≤ (u.filter (fun a : Fin n => (a : ℕ) < m)).card + 1 := Finset.card_insert_le _ _
        have h3 := hP m
        omega
    · have hw : (insert y (u.erase z)).filter (fun a : Fin n => (a : ℕ) < m)
          = (u.erase z).filter (fun a : Fin n => (a : ℕ) < m) := by
        rw [Finset.filter_insert]; simp [hpy]
      rw [hw]
      have hsub : (u.erase z).filter (fun a : Fin n => (a : ℕ) < m)
          ⊆ u.filter (fun a : Fin n => (a : ℕ) < m) := by
        intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_of_mem_erase ha.1, ha.2⟩
      exact le_trans (Finset.card_le_card hsub) (hP m)

private theorem vli_closure_aux {n : ℕ} (F : Finset (Finset (Fin n))) (hF : is_left_shifted F) :
    ∀ (N : ℕ) (u v : Finset (Fin n)), (∑ a ∈ u, (a:ℕ)) = N →
      u.card = v.card →
      (∀ m, (u.filter (fun a : Fin n => (a : ℕ) < m)).card ≤
              (v.filter (fun a : Fin n => (a : ℕ) < m)).card) →
      u ∈ F → v ∈ F := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v hsum hcard hP hu
    by_cases hne : u = v
    · rw [← hne]; exact hu
    · obtain ⟨y, z, hz_u, hy_nu, hyz, hwcard, hP'⟩ := vli_exists_shift hcard hP hne
      have hyz_fin : y < z := Fin.lt_def.mpr hyz
      have hwF : insert y (u.erase z) ∈ F := hF u hu y z hz_u hy_nu hyz_fin
      have hyerase : y ∉ u.erase z := by rw [Finset.mem_erase]; intro hh; exact hy_nu hh.2
      have hS : (z:ℕ) + (∑ a ∈ u.erase z, (a:ℕ)) = N := by
        rw [← hsum]; exact Finset.add_sum_erase u (fun a => (a:ℕ)) hz_u
      have hsum' : (∑ a ∈ insert y (u.erase z), (a:ℕ)) < N := by
        rw [Finset.sum_insert hyerase, ← hS]
        exact Nat.add_lt_add_right hyz _
      exact ih _ hsum' (insert y (u.erase z)) v rfl (hwcard.trans hcard) hP' hwF

private theorem vli_closure_dominates {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hF : is_left_shifted F) {u v : Finset (Fin n)}
    (h : finset_dominates r u v) (hu : u ∈ F) : v ∈ F := by
  obtain ⟨huc, hvc, hle⟩ := h
  exact vli_closure_aux F hF _ u v rfl (huc.trans hvc.symm)
    (vli_dominates_count ⟨huc, hvc, hle⟩) hu

private def vli_f0 (n r : ℕ) (hn : 3 * r ≤ n) : Fin r → Fin n := fun i => ⟨3 * i.val, by omega⟩
private def vli_f1 (n r : ℕ) (hn : 3 * r ≤ n) : Fin r → Fin n := fun i => ⟨3 * i.val + 1, by omega⟩
private def vli_f2 (n r : ℕ) (hn : 3 * r ≤ n) : Fin r → Fin n := fun i => ⟨3 * i.val + 2, by omega⟩

private theorem vli_orderEmbOfImage {n r : ℕ} (f : Fin r → Fin n) (hmono : StrictMono f)
    (hcard : (Finset.image f Finset.univ).card = r) :
    ∀ i, (Finset.image f Finset.univ).orderEmbOfFin hcard i = f i := by
  intro i
  have := Finset.orderEmbOfFin_unique hcard (f := f)
    (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩) hmono
  exact (congrFun this i).symm

private theorem vli_tau_notMem {n r : ℕ} (hn : 3 * r ≤ n)
    (F : Finset (Finset (Fin n)))
    (hF_shift : is_left_shifted F)
    (hF_match : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)
    (e : Finset (Fin n)) (hdom : finset_dominates r e (matching_threshold_tau n r hn)) :
    e ∉ F := by
  classical
  intro heF
  have htauF : matching_threshold_tau n r hn ∈ F := vli_closure_dominates F hF_shift hdom heF
  have hmono0 : StrictMono (vli_f0 n r hn) := by
    intro i j hij; rw [Fin.lt_def]; simp only [vli_f0]; have := Fin.lt_def.mp hij; omega
  have hmono1 : StrictMono (vli_f1 n r hn) := by
    intro i j hij; rw [Fin.lt_def]; simp only [vli_f1]; have := Fin.lt_def.mp hij; omega
  have hmono2 : StrictMono (vli_f2 n r hn) := by
    intro i j hij; rw [Fin.lt_def]; simp only [vli_f2]; have := Fin.lt_def.mp hij; omega
  have hcard0 : (Finset.image (vli_f0 n r hn) Finset.univ).card = r := by
    rw [Finset.card_image_of_injective _ hmono0.injective, Finset.card_fin]
  have hcard1 : (Finset.image (vli_f1 n r hn) Finset.univ).card = r := by
    rw [Finset.card_image_of_injective _ hmono1.injective, Finset.card_fin]
  have hcard2 : (Finset.image (vli_f2 n r hn) Finset.univ).card = r := by
    rw [Finset.card_image_of_injective _ hmono2.injective, Finset.card_fin]
  have htau_eq : matching_threshold_tau n r hn = Finset.image (vli_f2 n r hn) Finset.univ := by
    simp only [matching_threshold_tau]
    exact Finset.image_congr (fun i _ => Fin.ext rfl)
  have htauc : (matching_threshold_tau n r hn).card = r := by rw [htau_eq, hcard2]
  have hemb0 : ∀ i, (Finset.image (vli_f0 n r hn) Finset.univ).orderEmbOfFin hcard0 i = vli_f0 n r hn i :=
    vli_orderEmbOfImage _ hmono0 hcard0
  have hemb1 : ∀ i, (Finset.image (vli_f1 n r hn) Finset.univ).orderEmbOfFin hcard1 i = vli_f1 n r hn i :=
    vli_orderEmbOfImage _ hmono1 hcard1
  have hemb2 : ∀ i, (matching_threshold_tau n r hn).orderEmbOfFin htauc i = vli_f2 n r hn i := by
    intro i
    have := Finset.orderEmbOfFin_unique htauc (f := vli_f2 n r hn)
      (fun x => by rw [htau_eq]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩) hmono2
    exact (congrFun this i).symm
  have hdom0 : finset_dominates r (matching_threshold_tau n r hn)
      (Finset.image (vli_f0 n r hn) Finset.univ) := by
    refine ⟨htauc, hcard0, ?_⟩
    intro i
    rw [hemb0 i, hemb2 i, Fin.le_def]
    simp only [vli_f0, vli_f2]; omega
  have hdom1 : finset_dominates r (matching_threshold_tau n r hn)
      (Finset.image (vli_f1 n r hn) Finset.univ) := by
    refine ⟨htauc, hcard1, ?_⟩
    intro i
    rw [hemb1 i, hemb2 i, Fin.le_def]
    simp only [vli_f1, vli_f2]; omega
  have ht0F := vli_closure_dominates F hF_shift hdom0 htauF
  have ht1F := vli_closure_dominates F hF_shift hdom1 htauF
  have hd01 : Disjoint (Finset.image (vli_f0 n r hn) Finset.univ)
      (Finset.image (vli_f1 n r hn) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨i, -, hi⟩ := ha
    obtain ⟨j, -, hj⟩ := hb
    have hv : (vli_f0 n r hn i).val = (vli_f1 n r hn j).val := by rw [hi, hj]
    simp only [vli_f0, vli_f1] at hv
    omega
  have hd02 : Disjoint (Finset.image (vli_f0 n r hn) Finset.univ)
      (matching_threshold_tau n r hn) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at ha
    obtain ⟨i, -, hi⟩ := ha
    rw [htau_eq] at hb
    rw [Finset.mem_image] at hb
    obtain ⟨j, -, hj⟩ := hb
    have hv : (vli_f0 n r hn i).val = (vli_f2 n r hn j).val := by rw [hi, hj]
    simp only [vli_f0, vli_f2] at hv
    omega
  have hd12 : Disjoint (Finset.image (vli_f1 n r hn) Finset.univ)
      (matching_threshold_tau n r hn) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at ha
    obtain ⟨i, -, hi⟩ := ha
    rw [htau_eq] at hb
    rw [Finset.mem_image] at hb
    obtain ⟨j, -, hj⟩ := hb
    have hv : (vli_f1 n r hn i).val = (vli_f2 n r hn j).val := by rw [hi, hj]
    simp only [vli_f1, vli_f2] at hv
    omega
  exact hF_match ⟨_, ht0F, _, ht1F, _, htauF, hd01, hd02, hd12⟩

/-- Valid linear inequalities (S), (T), (M), (P) for left-shifted 3-matching-free hypergraphs (Lemma 4.1). -/
theorem valid_linear_inequalities_left_shifted_matching_free
    (n r : ℕ) (hr : 1 ≤ r) (hn : 3 * r ≤ n)
    (F : Finset (Finset (Fin n)))
    (hF_unif : ∀ e ∈ F, e.card = r)
    (hF_shift : is_left_shifted F)
    (hF_match : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :
    let x : Finset (Fin n) → ℝ := fun e => if e ∈ F then 1 else 0
    let tau := matching_threshold_tau n r hn
    (∀ u v : Finset (Fin n), u.card = r → v.card = r → finset_dominates r u v → x u - x v ≤ 0) ∧
    (∀ e : Finset (Fin n), e.card = r → finset_dominates r e tau → x e = 0) ∧
    (∀ a b c : Finset (Fin n), a.card = r → b.card = r → c.card = r →
      Disjoint a b → Disjoint a c → Disjoint b c → x a + x b + x c ≤ 2) ∧
    (∀ e c : Finset (Fin n), e.card = r → c.card = r →
      (∃ a b : Finset (Fin n), a.card = r ∧ b.card = r ∧
        Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧
        finset_dominates r e a ∧ finset_dominates r e b) →
      x e + x c ≤ 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huc hvc hdom
    by_cases hu : u ∈ F
    · rw [if_pos hu, if_pos (vli_closure_dominates F hF_shift hdom hu)]; norm_num
    · by_cases hv : v ∈ F
      · rw [if_neg hu, if_pos hv]; norm_num
      · rw [if_neg hu, if_neg hv]; norm_num
  · intro e he hdom
    rw [if_neg (vli_tau_notMem hn F hF_shift hF_match e hdom)]
  · intro a b c ha hb hc hdab hdac hdbc
    have hnotall : ¬ (a ∈ F ∧ b ∈ F ∧ c ∈ F) :=
      fun ⟨haF, hbF, hcF⟩ => hF_match ⟨a, haF, b, hbF, c, hcF, hdab, hdac, hdbc⟩
    by_cases haF : a ∈ F <;> by_cases hbF : b ∈ F <;> by_cases hcF : c ∈ F
    · exact absurd ⟨haF, hbF, hcF⟩ hnotall
    · rw [if_pos haF, if_pos hbF, if_neg hcF]; norm_num
    · rw [if_pos haF, if_neg hbF, if_pos hcF]; norm_num
    · rw [if_pos haF, if_neg hbF, if_neg hcF]; norm_num
    · rw [if_neg haF, if_pos hbF, if_pos hcF]; norm_num
    · rw [if_neg haF, if_pos hbF, if_neg hcF]; norm_num
    · rw [if_neg haF, if_neg hbF, if_pos hcF]; norm_num
    · rw [if_neg haF, if_neg hbF, if_neg hcF]; norm_num
  · intro e c he hc hex
    obtain ⟨a, b, ha, hb, hdab, hdac, hdbc, hdea, hdeb⟩ := hex
    by_cases heF : e ∈ F
    · have haF : a ∈ F := vli_closure_dominates F hF_shift hdea heF
      have hbF : b ∈ F := vli_closure_dominates F hF_shift hdeb heF
      have hcF : c ∉ F := fun hcF => hF_match ⟨a, haF, b, hbF, c, hcF, hdab, hdac, hdbc⟩
      rw [if_pos heF, if_neg hcF]; norm_num
    · by_cases hcF : c ∈ F
      · rw [if_neg heF, if_pos hcF]; norm_num
      · rw [if_neg heF, if_neg hcF]; norm_num
