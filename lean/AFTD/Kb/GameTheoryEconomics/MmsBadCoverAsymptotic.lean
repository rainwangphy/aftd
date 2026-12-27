import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsHasBadCover
import AFTD.Kb.GameTheoryEconomics.MmsBadCover
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_bad_cover_asymptotic

Topic: fair_division   Node: 3f6accff4bd7

Provenance: helper lemma. step towards mms_threshold_monotone_upper_asymptotic

Upper-bound partition family of arXiv:2610.06125 Section 3: there is g(n) = n + log₂ n + o(log₂ n) such that for all large n the n agents' partitions of the g(n) goods admit no covering allocation (no rainbow/transversal choice of one block per agent).
-/

theorem mms_has_bad_cover_of_central_binom {n t : ℕ} (hn : 2 ≤ n)
    (ht : n ≤ Nat.centralBinom t) : mms_has_bad_cover n (n + 2*t) := by
  classical
  have hcount : Fintype.card (Fin n) ≤
      ((Finset.univ : Finset (Fin (2*t))).powersetCard t).card := by
    simpa [Finset.card_powersetCard,Nat.centralBinom] using ht
  obtain ⟨X,hX⟩ := Function.Embedding.exists_of_card_le_finset hcount
  have sizes (i : Fin n) : (X i).card = t :=
    (Finset.mem_powersetCard.mp (hX ⟨i,rfl⟩)).2
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let E : Fin n ⊕ Fin (2*t) ≃ Fin (n+2*t) := finSumFinEquiv
  let P : Fin n → Fin (n+2*t) → Fin n :=
    fun i y => Sum.elim id (fun z => if z ∈ X i then a else b) (E.symm y)
  have anchor (i k : Fin n) : P i (E (.inl k)) = k := by simp [P]
  have side (i : Fin n) (z : Fin (2*t)) :
      P i (E (.inr z)) = if z ∈ X i then a else b := by simp [P]
  refine ⟨P,fun i k => ⟨_,anchor i k⟩,?_⟩
  rintro ⟨σ,hσ⟩
  choose k hk using hσ
  have forced (i : Fin n) (y : Fin (n+2*t)) (hy : P i y = k i) : σ y = i :=
    (Finset.mem_filter.mp (hk i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩))).2
  have inj : Function.Injective k := by
    intro i j e
    exact (forced i _ (anchor i (k i))).symm.trans (forced j _ ((anchor j (k i)).trans e))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj a
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj b
  have ne : i ≠ j := fun e => ab (hi.symm.trans ((congrArg k e).trans hj))
  have sub : X i ⊆ X j := by
    intro z hz
    by_contra miss
    apply ne
    have oi := forced i (E (.inr z)) (by rw [side,if_pos hz,hi])
    have oj := forced j (E (.inr z)) (by rw [side,if_neg miss,hj])
    exact oi.symm.trans oj
  exact ne (X.injective (Finset.eq_of_subset_of_card_le sub (by rw [sizes,sizes])))

theorem mms_bad_cover_asymptotic :
    ∃ g : ℕ → ℕ,
      (fun n : ℕ => (g n : ℝ) - (n : ℝ) - Real.logb 2 (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ => Real.logb 2 (n : ℝ)) ∧
      ∀ᶠ n in Filter.atTop, mms_has_bad_cover n (g n) := by
  let L (n : ℕ) := Real.logb 2 (n:ℝ)
  let t (n : ℕ) := ⌈(L n + Real.logb 2 (L n))/2⌉₊
  have grow : Filter.Tendsto L Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have small : (fun n => Real.logb 2 (L n)) =o[Filter.atTop] L :=
    Real.isLittleO_logb_id_atTop.comp_tendsto grow
  have two : (fun _ : ℕ => (2:ℝ)) =o[Filter.atTop] L :=
    (Real.isLittleO_const_logb_atTop (b := 2) (by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have ev : ∀ᶠ n in Filter.atTop, 2 ≤ n ∧ 4 ≤ t n ∧ (t n : ℝ) ≤ L n ∧
      0 ≤ 2*(t n : ℝ) - L n ∧ 2*(t n : ℝ) - L n ≤ Real.logb 2 (L n) + 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2, grow.eventually (Filter.eventually_ge_atTop 8),
      small.def (by norm_num : (0:ℝ) < 1/2)] with n hn large h
    have a : 0 ≤ Real.logb 2 (L n) := Real.logb_nonneg (by norm_num) (by linarith)
    have b : 0 ≤ L n := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg b] at h
    have l : (L n + Real.logb 2 (L n))/2 ≤ (t n:ℝ) := Nat.le_ceil _
    have u : (t n:ℝ) < (L n + Real.logb 2 (L n))/2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ht : (4:ℝ) ≤ t n := by linarith
    exact ⟨hn,by exact_mod_cast ht,by linarith,by linarith,by linarith⟩
  refine ⟨fun n => n + 2*t n,?_,?_⟩
  · apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [ev,(small.add two).def hε] with n h s
    change ‖Real.logb 2 (L n) + 2‖ ≤ ε * ‖L n‖ at s
    apply le_trans _ s
    push_cast
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    have he : (n:ℝ) + 2*(t n:ℝ) - n - Real.logb 2 n = 2*(t n:ℝ) - L n := by
      unfold L
      ring
    rw [he,abs_of_nonneg h.2.2.2.1]
    exact h.2.2.2.2.trans (le_abs_self _)
  filter_upwards [ev] with n h
  obtain ⟨hn,ht,hle,_⟩ := h
  apply mms_has_bad_cover_of_central_binom hn
  have hp : 0 < (t n:ℝ) := by exact_mod_cast (by omega : 0 < t n)
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.logb 2 ((t n:ℝ)*n) ≤ (↑(2*t n) : ℝ) := by
    rw [Real.logb_mul hp.ne' np.ne']
    push_cast
    have l : (L n + Real.logb 2 (L n))/2 ≤ (t n:ℝ) := Nat.le_ceil _
    have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp hle
    change Real.logb 2 (t n) + L n ≤ 2*(t n:ℝ)
    linarith
  have he := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (mul_pos hp np)).mp hlog
  rw [Real.rpow_natCast,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at he
  have le : t n*n ≤ 4^t n := by exact_mod_cast he
  exact le_of_lt (lt_of_mul_lt_mul_left (le.trans_lt
    (Nat.four_pow_lt_mul_centralBinom (t n) ht)) (Nat.zero_le _))
