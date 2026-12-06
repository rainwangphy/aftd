import AFTD.Prelude
import AFTD.Kb.Tcs.HittingWeightAdjoinUnconditionalGe
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.HittingWeightEmpty
import AFTD.Kb.Tcs.MinimalHittingSets
import AFTD.Kb.Tcs.M

/-!
# uniform_transversal_half_activity_row_bound

Topic: combinatorics   Node: 9839f9a5900b

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

At normalization 2d every family of d-element rows has minimal-transversal weight at least one half to the number of rows. A local adjunction at normalization s costs at most the factor |D|/s when d+|D|≤s.
-/

open Finset
namespace TransversalShort
variable {V : Type*} [DecidableEq V]
theorem scaled_extension (s d : ℕ) (hs : 0 < s) (hd : 0 < d) (ds : d ≤ s) (A : Finset (Finset V))
    (hA : ∀ R∈A,R.card=d) (T : Finset V) (hT : T∈minimal_hitting_sets A) (c : V) (hc : c∈T) :
    ∑ Q∈(minimal_hitting_sets A).filter (fun Q => T \ {c} ⊆ Q), (s:ℝ)^(-(Q.card:ℤ)) ≤ (d:ℝ)*(s:ℝ)^(-(T.card:ℤ)) := by
  classical
  let C := T \ {c}
  have hz : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have s0 : (0:ℝ)<s := by exact_mod_cast hs
  let a : ℝ := d/s
  have a0 : 0≤a := div_nonneg (by positivity) s0.le
  have a1 : a ≤ 1 := (div_le_one s0).mpr (by exact_mod_cast ds)
  have scale (k : ℕ) : (s:ℝ)^(-(k:ℤ)) = a^k*(d:ℝ)^(-(k:ℤ)) := by
    simp only [zpow_neg,zpow_natCast,a,div_pow]
    field_simp
  have cut : C ⊆ A.biUnion id := sdiff_subset.trans (hitting_weight_adjoin_unconditional_ge_aux3 hT)
  have orig := hitting_weight_adjoin_unconditional_ge_aux9 d hd A hA C cut
  have smaller : C.card+1=T.card := by
    dsimp only [C]; rw [sdiff_singleton_eq_erase,card_erase_add_one hc]
  calc _ ≤ ∑ Q∈(minimal_hitting_sets A).filter (fun Q => C ⊆ Q), a^T.card*(d:ℝ)^(-(Q.card:ℤ)) := by
             apply sum_le_sum; intro Q hQ
             obtain ⟨qm,cq⟩ := mem_filter.mp hQ
             have neq : C ≠ Q := by
               intro eq
               have hCT := hitting_weight_adjoin_unconditional_ge_aux5 hT (S:=C) sdiff_subset
                 (eq.symm ▸ hitting_weight_adjoin_unconditional_ge_aux2 qm)
               exact (show c∉C by simp [C]) (hCT.symm ▸ hc)
             have nq := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨cq,neq⟩)
             have tq : T.card ≤ Q.card := smaller ▸ Nat.succ_le_of_lt nq
             rw [scale]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a0 a1 tq) (zpow_nonneg (by positivity) _)
       _ = a^T.card * ∑ Q∈(minimal_hitting_sets A).filter (fun Q => C ⊆ Q), (d:ℝ)^(-(Q.card:ℤ)) := (mul_sum ..).symm
       _ ≤ a^T.card*(d:ℝ)^(-(C.card:ℤ)) := mul_le_mul_of_nonneg_left orig (pow_nonneg a0 _)
       _ = _ := by rw [show (d:ℝ)^(-(C.card:ℤ)) = d*(d:ℝ)^(-(T.card:ℤ)) from hitting_weight_adjoin_unconditional_ge_aux14 d hd hc,scale T.card]; ring

theorem adjoin (s d : ℕ) (hs : 0 < s) (hd : 0 < d) (A : Finset (Finset V)) (hA : ∀ R∈A,R.card=d)
    (D : Finset V) (cap : d+D.card ≤ s) :
    (D.card/s:ℝ)*hitting_weight s A ≤ hitting_weight s (insert D A) := by
  classical
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  let w : Finset V → ℝ := fun T => (s:ℝ)^(-(T.card:ℤ))
  let M : Finset (Finset V) := minimal_hitting_sets A
  let MHs : Finset (Finset V) := minimal_hitting_sets (insert D A)
  let H : ℝ := ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), w T
  let S : ℝ := ∑ T ∈ M.filter (fun T => ¬(T ∩ D).Nonempty), w T
  let Ext : Finset (Finset V × V) := M.filter (fun Q => ¬(Q ∩ D).Nonempty) ×ˢ D
  let E : Finset V × V → Finset V := fun e => e.1 ∪ {e.2}
  let ExtMin : Finset (Finset V × V) := Ext.filter (fun e => E e ∈ MHs)
  have hW : hitting_weight s A = H + S := by
    show (∑ T ∈ M, w T) = H + S
    exact (Finset.sum_filter_add_sum_filter_not M (fun T => (T ∩ D).Nonempty) w).symm
  have hV : hitting_weight s (insert D A) = H + ∑ U ∈ MHs \ M, w U := by
    show (∑ U ∈ MHs, w U) = H + ∑ U ∈ MHs \ M, w U
    have hinter : M ∩ MHs = M.filter (fun T => (T ∩ D).Nonempty) := by
      rw [Finset.inter_comm]; exact hitting_weight_adjoin_unconditional_ge_aux12 A D
    have hsplit := Finset.sum_sdiff (s₁ := M ∩ MHs) (s₂ := MHs) (f := w) inter_subset_right
    have hdiff : MHs \ (M ∩ MHs) = MHs \ M := by
      ext U; simp only [mem_sdiff, mem_inter]; tauto
    rw [hdiff, hinter] at hsplit
    linarith [hsplit]
  have hExtN : ∑ e ∈ ExtMin, w (E e) ≤ ∑ U ∈ MHs \ M, w U := by
    have hinj : ∀ e ∈ ExtMin, ∀ e' ∈ ExtMin, E e = E e' → e = e' := by
      intro e he e' he' heq
      obtain ⟨heExt, -⟩ := mem_filter.1 he
      obtain ⟨heExt', -⟩ := mem_filter.1 he'
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      obtain ⟨hQ', hc'⟩ := mem_product.1 heExt'
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hQd' : e'.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ').2
      obtain ⟨h1, h2⟩ := hitting_weight_adjoin_unconditional_ge_aux16 hQd hc hQd' hc' heq
      obtain ⟨a, b⟩ := e
      obtain ⟨a', b'⟩ := e'
      simp only at h1 h2
      rw [h1, h2]
    have himage : ExtMin.image E ⊆ MHs \ M := by
      intro U hU
      obtain ⟨e, he, rfl⟩ := mem_image.1 hU
      obtain ⟨heExt, heMems⟩ := mem_filter.1 he
      refine mem_sdiff.mpr ⟨heMems, ?_⟩
      intro hEM
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      have hQM : e.1 ∈ M := (mem_filter.1 hQ).1
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hcQ : e.2 ∉ e.1 := by
        intro h
        have hm : e.2 ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hc⟩
        rw [hQd] at hm
        exact absurd hm (by simp)
      have hne : e.1 ≠ E e := by
        intro h
        exact hcQ (h ▸ mem_union_right e.1 (mem_singleton_self e.2))
      exact hne (hitting_weight_adjoin_unconditional_ge_aux5 hEM subset_union_left
        (hitting_weight_adjoin_unconditional_ge_aux2 hQM))
    calc ∑ e ∈ ExtMin, w (E e) = ∑ U ∈ ExtMin.image E, w U := (Finset.sum_image hinj).symm
      _ ≤ ∑ U ∈ MHs \ M, w U :=
          Finset.sum_le_sum_of_subset_of_nonneg himage (fun i _ _ => zpow_nonneg (le_of_lt hspos) _)
  have hExtSum : ∑ e ∈ Ext, w (E e) = (D.card:ℝ) * (s:ℝ)⁻¹ * S := by
    have h := hitting_weight_adjoin_unconditional_ge_aux17 (s := s) hs A D
    calc ∑ e ∈ Ext, w (E e) = (D.card : ℝ) * ((s:ℝ)⁻¹ * S) := h
      _ = (D.card:ℝ) * (s:ℝ)⁻¹ * S := by ring
  have hLsdiff : ∑ e ∈ Ext \ ExtMin, w (E e) + ∑ e ∈ ExtMin, w (E e) = ∑ e ∈ Ext, w (E e) :=
    Finset.sum_sdiff (s₁ := ExtMin) (s₂ := Ext) (f := fun e => w (E e)) (filter_subset _ _)
  have hLH : ∑ e ∈ Ext \ ExtMin, w (E e) ≤ ((d:ℝ)/(s:ℝ)) * H := by
    have hperT : ∀ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
        ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) ≤ ((d:ℝ)/(s:ℝ)) * w T := by
      intro T hT
      have hTM : T ∈ M := (mem_filter.1 hT).1
      have hTne : (T ∩ D).Nonempty := (mem_filter.1 hT).2
      by_cases hsing : ∃ c, T ∩ D = {c}
      · obtain ⟨c0, hc0⟩ := hsing
        have hc0mem : c0 ∈ T ∩ D := by rw [hc0]; exact mem_singleton_self c0
        have hc0T : c0 ∈ T := mem_of_mem_inter_left hc0mem
        have hstep : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), e.2 = c0 ∧ T \ {c0} ⊆ e.1 := by
          intro e he
          obtain ⟨hes1, hTE⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hED : (E e) ∩ D = {e.2} := hitting_weight_adjoin_unconditional_ge_aux15 hQd hc
          have hsubT : T ∩ D ⊆ {e.2} := by
            rw [← hED]
            intro y hy
            exact mem_inter.mpr ⟨hTE (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
          have hc2 : e.2 = c0 := by
            have h1 : c0 ∈ {e.2} := hsubT hc0mem
            rw [mem_singleton] at h1
            exact h1.symm
          refine ⟨hc2, ?_⟩
          intro y hy
          rw [mem_sdiff, mem_singleton] at hy
          have hyE : y ∈ e.1 ∪ {e.2} := hTE hy.1
          rcases mem_union.1 hyE with h | h
          · exact h
          · rw [mem_singleton] at h
            exact absurd (h.trans hc2) hy.2
        have hinj : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e),
            ∀ e' ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), e.1 = e'.1 → e = e' := by
          intro e he e' he' hEq
          obtain ⟨h1, -⟩ := hstep e he
          obtain ⟨h2, -⟩ := hstep e' he'
          obtain ⟨a, b⟩ := e
          obtain ⟨a', b'⟩ := e'
          simp only at h1 h2 hEq
          rw [h1, h2, hEq]
        have hwE : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) = w (e.1) * (s:ℝ)⁻¹ := by
          intro e he
          obtain ⟨hes1, -⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hcQ : e.2 ∉ e.1 := by
            intro h
            have hm : e.2 ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hc⟩
            rw [hQd] at hm
            exact absurd hm (by simp)
          exact hitting_weight_adjoin_unconditional_ge_aux13 s hs hcQ
        have hbig : ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1) ≤ (d:ℝ) * w T := by
          have himg : ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1)
              = ∑ Q ∈ ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1), w Q :=
            (Finset.sum_image hinj).symm
          have hsub : ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1)
              ⊆ M.filter (fun Q => ¬(Q ∩ D).Nonempty ∧ T \ {c0} ⊆ Q) := by
            intro Q hQ
            obtain ⟨e, he, rfl⟩ := mem_image.1 hQ
            obtain ⟨hes1, hTE⟩ := mem_filter.1 he
            obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
            obtain ⟨hQm, -⟩ := mem_product.1 heExt
            exact mem_filter.mpr ⟨(mem_filter.1 hQm).1, (mem_filter.1 hQm).2, (hstep e he).2⟩
          have sub : ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1)
              ⊆ M.filter (fun Q => T \ {c0} ⊆ Q) := by
            intro Q hQ
            obtain ⟨hm,_,hsu⟩ := mem_filter.mp (hsub hQ)
            exact mem_filter.mpr ⟨hm,hsu⟩
          calc _ = _ := himg
               _ ≤ ∑ Q∈M.filter (fun Q => T \ {c0} ⊆ Q), w Q :=
                    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zpow_nonneg hspos.le _)
               _ ≤ (d:ℝ)*w T := scaled_extension s d hs hd (by omega) A hA T hTM c0 hc0T
        calc ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e)
            = ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1) * (s:ℝ)⁻¹ := sum_congr rfl hwE
          _ = (∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1)) * (s:ℝ)⁻¹ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((d:ℝ) * w T) * (s:ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
          _ = ((d:ℝ)/(s:ℝ)) * w T := by ring
      · have hempty : (Ext \ ExtMin).filter (fun e => T ⊆ E e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.2
          intro e he
          obtain ⟨hes1, hTE⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hED : (E e) ∩ D = {e.2} := hitting_weight_adjoin_unconditional_ge_aux15 hQd hc
          apply hsing
          refine ⟨e.2, ?_⟩
          apply Finset.Subset.antisymm
          · intro y hy
            have h1 : y ∈ (E e) ∩ D := mem_inter.mpr ⟨hTE (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
            rwa [hED] at h1
          · intro y hy
            rw [mem_singleton] at hy
            obtain ⟨y0, hy0⟩ := hTne
            have hy0' := mem_inter.mp hy0
            have h1 : y0 ∈ (E e) ∩ D := mem_inter.mpr ⟨hTE hy0'.1, hy0'.2⟩
            rw [hED, mem_singleton] at h1
            rw [hy, ← h1]
            exact mem_inter.mpr ⟨hy0'.1, hy0'.2⟩
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hspos)) (zpow_nonneg (le_of_lt hspos) _)
    have hex : ∀ e ∈ Ext \ ExtMin, ∃ T ∈ M.filter (fun T => (T ∩ D).Nonempty), T ⊆ E e := by
      intro e he
      obtain ⟨heExt, heNotMin⟩ := mem_sdiff.1 he
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      have hQM : e.1 ∈ M := (mem_filter.1 hQ).1
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hEhit : ∀ L ∈ insert D A, ((E e) ∩ L).Nonempty := by
        intro L hL
        rcases mem_insert.1 hL with rfl | hL
        · exact ⟨e.2, mem_inter.mpr ⟨mem_union_right e.1 (mem_singleton_self e.2), hc⟩⟩
        · obtain ⟨x, hx⟩ := hitting_weight_adjoin_unconditional_ge_aux2 hQM L hL
          rw [mem_inter] at hx
          exact ⟨x, mem_inter.mpr ⟨mem_union_left {e.2} hx.1, hx.2⟩⟩
      obtain ⟨U, hUE, hUmin⟩ := hitting_weight_adjoin_unconditional_ge_aux7 (insert D A) hEhit
      have hUne : U ≠ E e := fun h => heNotMin (mem_filter.mpr ⟨heExt, h ▸ hUmin⟩)
      have hUhitA : ∀ L ∈ A, (U ∩ L).Nonempty :=
        fun L hL => hitting_weight_adjoin_unconditional_ge_aux2 hUmin L (mem_insert_of_mem hL)
      obtain ⟨T, hTU, hTM⟩ := hitting_weight_adjoin_unconditional_ge_aux7 A hUhitA
      have hTUe : T ⊆ E e := fun y hy => hUE (hTU hy)
      refine ⟨T, mem_filter.mpr ⟨hTM, ?_⟩, hTUe⟩
      by_contra hcon
      have hTsub : T ⊆ e.1 := by
        intro y hy
        have hyE : y ∈ e.1 ∪ {e.2} := hTUe hy
        rcases mem_union.1 hyE with h | h
        · exact h
        · rw [mem_singleton] at h
          subst h
          exact absurd ⟨e.2, mem_inter.mpr ⟨hy, hc⟩⟩ hcon
      have hTeq : T = e.1 :=
        hitting_weight_adjoin_unconditional_ge_aux5 hQM hTsub (hitting_weight_adjoin_unconditional_ge_aux2 hTM)
      have hqU : e.1 ⊆ U := fun y hy => hTU (hTeq ▸ hy)
      have hUD : (U ∩ D).Nonempty :=
        hitting_weight_adjoin_unconditional_ge_aux2 hUmin D (mem_insert_self D A)
      obtain ⟨z, hz⟩ := hUD
      have hz' := mem_inter.mp hz
      have hzE : z ∈ e.1 ∪ {e.2} := hUE hz'.1
      have hzc : z = e.2 := by
        rcases mem_union.1 hzE with h | h
        · have hzQ : z ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hz'.2⟩
          rw [hQd] at hzQ
          exact absurd hzQ (by simp)
        · rw [mem_singleton] at h; exact h
      have hEU : E e ⊆ U := by
        intro y hy
        rcases mem_union.1 hy with h | h
        · exact hqU h
        · rw [mem_singleton] at h
          rw [h, ← hzc]
          exact hz'.1
      exact hUne (Subset.antisymm hUE hEU)
    have hsingle : ∀ e ∈ Ext \ ExtMin, w (E e) ≤
        ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), (if T ⊆ E e then w (E e) else 0) := by
      intro e he
      obtain ⟨T0, hT0, hT0sub⟩ := hex e he
      have hnonneg : ∀ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
          0 ≤ (if T ⊆ E e then w (E e) else 0) := by
        intro T _
        by_cases h : T ⊆ E e
        · simp only [h, if_true]; exact zpow_nonneg (le_of_lt hspos) _
        · simp only [h, if_false]; exact le_refl 0
      have hle := Finset.single_le_sum hnonneg hT0
      simpa [hT0sub] using hle
    calc ∑ e ∈ Ext \ ExtMin, w (E e)
        ≤ ∑ e ∈ Ext \ ExtMin,
            ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), (if T ⊆ E e then w (E e) else 0) :=
          Finset.sum_le_sum hsingle
      _ = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
            ∑ e ∈ Ext \ ExtMin, (if T ⊆ E e then w (E e) else 0) := Finset.sum_comm
      _ = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
            ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) := by
          apply Finset.sum_congr rfl
          intro T _
          exact (Finset.sum_filter _ _).symm
      _ ≤ ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), ((d:ℝ)/(s:ℝ)) * w T :=
          Finset.sum_le_sum hperT
      _ = ((d:ℝ)/(s:ℝ)) * H := by
          rw [show H = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), w T from rfl, Finset.mul_sum]
  have h1 : hitting_weight s (insert D A) ≥ H + ((D.card:ℝ)/(s:ℝ))*S - ∑ e ∈ Ext \ ExtMin, w (E e) := by
    have hEl : ∑ e ∈ ExtMin, w (E e) = (D.card:ℝ)*(s:ℝ)⁻¹*S - ∑ e ∈ Ext \ ExtMin, w (E e) := by
      linarith [hLsdiff, hExtSum]
    have hds : (D.card:ℝ)/(s:ℝ) = (D.card:ℝ)*(s:ℝ)⁻¹ := div_eq_mul_inv (D.card:ℝ) (s:ℝ)
    rw [hds]
    linarith [hV, hExtN, hEl]
  have capR : (d:ℝ)+(D.card:ℝ)≤ s := by exact_mod_cast cap
  have frac : (d:ℝ)/s + (D.card:ℝ)/s ≤ 1 := by rw [←add_div]; exact (div_le_one hspos).mpr capR
  have H0 : 0≤H := sum_nonneg (fun _ _ => zpow_nonneg hspos.le _)
  rw [hW]
  nlinarith [mul_le_mul_of_nonneg_right frac H0]

theorem uniform_half [Fintype V] (d : ℕ) (hd : 0 < d) (A : Finset (Finset V)) (hA : ∀ R∈A,R.card=d) :
    (1/2:ℝ)^A.card ≤ uniform_minimal_transversal_weight (2*d) A := by
  rw [TransversalLeaf.to_hitting]
  induction A using Finset.induction_on with
  | empty => simp [hitting_weight_empty]
  | @insert R A hr ih =>
    have sz := hA R (mem_insert_self ..)
    have szA : ∀ E∈A,E.card=d := fun E he => hA E (mem_insert_of_mem he)
    have h := adjoin (2*d) d (by omega) hd A szA R (by omega)
    have e : (R.card:ℝ)/(2*d:ℕ) = 1/2 := by rw [sz]; push_cast; field_simp
    rw [e] at h
    rw [card_insert_of_notMem hr,pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left (ih szA) (by norm_num)).trans h
end TransversalShort

open TransversalShort Finset in
open scoped Classical in
theorem uniform_transversal_half_activity_row_bound {V : Type*} [DecidableEq V] [Fintype V] (d : ℕ) (hd : 0 < d) (A : Finset (Finset V)) (hA : ∀ R∈A,R.card=d) :
    (1/2:ℝ)^A.card ≤ uniform_minimal_transversal_weight (2*d) A := by
  exact TransversalShort.uniform_half d hd A hA
