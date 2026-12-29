import AFTD.Prelude
import AFTD.Kb.Tcs.CarpoolStep
import AFTD.Kb.Tcs.CarpoolEdgeCrosses
import AFTD.Kb.Tcs.ForestCarpoolComponentCoinLocality
import AFTD.Kb.Tcs.ForestCarpoolMaximumFibonacciTail
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_2130_path_interval_barrier_step

Topic: online_algorithms   Node: ab0503000119

Provenance: helper lemma. OP-2130, first crossing of a quadratic interval bound for greedy path requests. Related backward witness argument in arXiv:2611.00388, Section 4.

Write F(k) = k(2K − k). If every nonempty interval of at most K path vertices has absolute discrepancy sum strictly below F of its size, then any such interval reaching its bound in one greedy step has size K and is crossed by the request.
-/

private lemma op_2130_path_interval_barrier_step_convex_insert {n : ℕ} {I : Finset (Fin n)} {a b : Fin n}
    (hconv : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (ha : a ∈ I) (hb : b ∉ I)
    (hadj : (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) :
    ∀ x y z : Fin n,
      x ∈ insert b I → z ∈ insert b I → x ≤ y → y ≤ z → y ∈ insert b I := by
  intro x y z hx hz hxy hyz
  rcases hadj with hba | hab
  · have hIle : ∀ w : Fin n, w ∈ I → w ≤ a := by
      intro w hw
      by_contra hwa
      have haw : a < w := lt_of_not_ge hwa
      have hab_le : a ≤ b := by
        rw [Fin.le_def]; omega
      have hbw : b ≤ w := by
        rw [Fin.le_def]; omega
      exact hb (hconv a b w ha hw hab_le hbw)
    have hlt_ab : a < b := by rw [Fin.lt_def]; omega
    rw [Finset.mem_insert] at hx hz ⊢
    rcases hx with hxb | hxI
    · subst x
      rcases hz with hzb | hzI
      · subst z
        exact Or.inl (le_antisymm hyz hxy)
      · exfalso
        have h1 : (b : ℕ) ≤ (y : ℕ) := Fin.le_def.mp hxy
        have h2 : (y : ℕ) ≤ (z : ℕ) := Fin.le_def.mp hyz
        have h3 : (z : ℕ) ≤ (a : ℕ) := Fin.le_def.mp (hIle z hzI)
        have h4 : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hlt_ab
        omega
    · rcases hz with hzb | hzI
      · subst z
        by_cases hyb : y = b
        · exact Or.inl hyb
        · right
          have hyb_le : y ≤ b := hyz
          have hyltb : y < b := lt_of_le_of_ne hyb_le hyb
          have hya : y ≤ a := by
            rw [Fin.le_def]
            have := Fin.lt_def.mp hyltb
            omega
          exact hconv x y a hxI ha hxy hya
      · exact Or.inr (hconv x y z hxI hzI hxy hyz)
  · have hIge : ∀ w : Fin n, w ∈ I → a ≤ w := by
      intro w hw
      by_contra haw
      have hwa : w < a := lt_of_not_ge haw
      have hwb : w ≤ b := by
        rw [Fin.le_def]
        have := Fin.lt_def.mp hwa
        omega
      have hba_le : b ≤ a := by
        rw [Fin.le_def]; omega
      exact hb (hconv w b a hw ha hwb hba_le)
    have hlt_ba : b < a := by rw [Fin.lt_def]; omega
    rw [Finset.mem_insert] at hx hz ⊢
    rcases hx with hxb | hxI
    · subst x
      rcases hz with hzb | hzI
      · subst z
        exact Or.inl (le_antisymm hyz hxy)
      · by_cases hyb : y = b
        · exact Or.inl hyb
        · right
          have hby : b ≤ y := hxy
          have hbly : b < y := lt_of_le_of_ne hby (Ne.symm hyb)
          have hay : a ≤ y := by
            rw [Fin.le_def]
            have := Fin.lt_def.mp hbly
            omega
          exact hconv a y z ha hzI hay hyz
    · rcases hz with hzb | hzI
      · subst z
        exfalso
        have h1 : (a : ℕ) ≤ (x : ℕ) := Fin.le_def.mp (hIge x hxI)
        have h2 : (x : ℕ) ≤ (y : ℕ) := Fin.le_def.mp hxy
        have h3 : (y : ℕ) ≤ (b : ℕ) := Fin.le_def.mp hyz
        have h4 : (b : ℕ) < (a : ℕ) := Fin.lt_def.mp hlt_ba
        omega
      · exact Or.inr (hconv x y z hxI hzI hxy hyz)

private lemma op_2130_path_interval_barrier_step_convex_erase {n : ℕ} {I : Finset (Fin n)} {a b : Fin n}
    (hconv : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (ha : a ∈ I) (hb : b ∉ I)
    (hadj : (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) :
    ∀ x y z : Fin n,
      x ∈ I.erase a → z ∈ I.erase a → x ≤ y → y ≤ z → y ∈ I.erase a := by
  intro x y z hx hz hxy hyz
  rw [Finset.mem_erase] at hx hz ⊢
  rcases hx with ⟨hxa, hxI⟩
  rcases hz with ⟨hza, hzI⟩
  have hyI : y ∈ I := hconv x y z hxI hzI hxy hyz
  refine ⟨?_, hyI⟩
  intro hy_eq
  subst y
  rcases hadj with hba | hab
  · have hIle : ∀ w : Fin n, w ∈ I → w ≤ a := by
      intro w hw
      by_contra hwa
      have haw : a < w := lt_of_not_ge hwa
      have hab_le : a ≤ b := by
        rw [Fin.le_def]; omega
      have hbw : b ≤ w := by
        rw [Fin.le_def]; omega
      exact hb (hconv a b w ha hw hab_le hbw)
    have hza_le : z ≤ a := hIle z hzI
    exact hza (le_antisymm hza_le hyz)
  · have hIge : ∀ w : Fin n, w ∈ I → a ≤ w := by
      intro w hw
      by_contra haw
      have hwa : w < a := lt_of_not_ge haw
      have hwb : w ≤ b := by
        rw [Fin.le_def]
        have := Fin.lt_def.mp hwa
        omega
      have hba_le : b ≤ a := by
        rw [Fin.le_def]; omega
      exact hb (hconv w b a hw ha hwb hba_le)
    have hax : a ≤ x := hIge x hxI
    exact hxa (le_antisymm hxy hax)

private lemma op_2130_path_interval_barrier_step_gbit_oriented_nonneg (n : ℕ) (d : Fin n → ℤ)
    (e : Fin n × Fin n) (c : Bool) :
    0 ≤ (if ForestCarpoolLocal.gbit d e c then (1 : ℤ) else -1) * (d e.2 - d e.1) := by
  unfold ForestCarpoolLocal.gbit
  by_cases h1 : d e.1 < d e.2
  · simp [h1]
    linarith
  · by_cases h2 : d e.2 < d e.1
    · simp [h1, h2]
      linarith
    · have hEq : d e.1 = d e.2 := by
        exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      simp [hEq]

private lemma op_2130_path_interval_barrier_step_abs_two_mul_add_ge (a b : ℤ) (h : 0 ≤ a * b) :
    2 * |a| ≤ |2 * a + b| := by
  by_cases ha0 : a = 0
  · subst a
    simp
  · rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · have hb_nonpos : b ≤ 0 := by
        by_contra hb
        have hbpos : 0 < b := lt_of_not_ge hb
        have := mul_neg_of_neg_of_pos haneg hbpos
        linarith
      have hsum_nonpos : 2 * a + b ≤ 0 := by nlinarith
      rw [abs_of_nonpos hsum_nonpos, abs_of_nonpos (le_of_lt haneg)]
      omega
    · have hb_nonneg : 0 ≤ b := by
        by_contra hb
        have hbneg : b < 0 := lt_of_not_ge hb
        have := mul_neg_of_pos_of_neg hapos hbneg
        linarith
      have hsum_nonneg : 0 ≤ 2 * a + b := by nlinarith
      rw [abs_of_nonneg hsum_nonneg, abs_of_nonneg (le_of_lt hapos)]
      omega

theorem op_2130_path_interval_barrier_step {n : ℕ} (K : ℕ)
    (d : Fin n → ℤ) (e : Fin n × Fin n)
    (he : (SimpleGraph.pathGraph n).Adj e.1 e.2) (c : Bool)
    (hprev : ∀ J : Finset (Fin n),
      (∀ x y z : Fin n, x ∈ J → z ∈ J → x ≤ y → y ≤ z → y ∈ J) →
      1 ≤ J.card → J.card ≤ K →
      |∑ v ∈ J, d v| < (J.card : ℤ) * (2 * (K : ℤ) - J.card))
    (I : Finset (Fin n))
    (hI : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I)
    (h1 : 1 ≤ I.card) (hK : I.card ≤ K)
    (hhit : (I.card : ℤ) * (2 * (K : ℤ) - I.card) ≤
      |∑ v ∈ I, carpool_step n d e (ForestCarpoolLocal.gbit d e c) v|) :
    I.card = K ∧ carpool_edge_crosses e.1 e.2 I := by
  classical
  let g := ForestCarpoolLocal.gbit d e c
  let δ : ℤ := if g then 1 else -1
  let k : ℕ := I.card
  let F : ℕ → ℤ := fun m => (m : ℤ) * (2 * (K : ℤ) - (m : ℤ))
  let S : ℤ := ∑ v ∈ I, d v
  let T : ℤ := ∑ v ∈ I, carpool_step n d e g v
  have hS_lt : |S| < F k := by
    simpa [S, F, k] using hprev I hI h1 hK
  have hT_ge : F k ≤ |T| := by
    simpa [T, F, k, g] using hhit
  have hTformula : T = S + (if e.1 ∈ I then δ else 0) + (if e.2 ∈ I then -δ else 0) := by
    dsimp [T, S]
    calc
      ∑ v ∈ I, carpool_step n d e g v =
          (∑ v ∈ I, d v) +
            (if e.1 ∈ I then (if g then (1 : ℤ) else -1) else 0) +
            (if e.2 ∈ I then (if g then (-1 : ℤ) else 1) else 0) := by
        simp only [carpool_step, Finset.sum_add_distrib, Finset.sum_ite_eq']
      _ = (∑ v ∈ I, d v) +
            (if e.1 ∈ I then δ else 0) +
            (if e.2 ∈ I then -δ else 0) := by
        by_cases hg : g <;> simp [δ, hg]
  have hcross : carpool_edge_crosses e.1 e.2 I := by
    by_cases hmem1 : e.1 ∈ I
    · by_cases hmem2 : e.2 ∈ I
      · exfalso
        have hT_eq_S : T = S := by
          rw [hTformula]
          simp [hmem1, hmem2]
        have : F k ≤ |S| := by
          simpa [hT_eq_S] using hT_ge
        linarith
      · exact Or.inl ⟨hmem1, hmem2⟩
    · by_cases hmem2 : e.2 ∈ I
      · exact Or.inr ⟨hmem2, hmem1⟩
      · exfalso
        have hT_eq_S : T = S := by
          rw [hTformula]
          simp [hmem1, hmem2]
        have : F k ≤ |S| := by
          simpa [hT_eq_S] using hT_ge
        linarith
  refine ⟨?_, hcross⟩
  change k = K
  by_contra hne
  have hkpos : 1 ≤ k := by simpa [k] using h1
  have hklt : k < K := lt_of_le_of_ne (by simpa [k] using hK) hne
  have core : ∀ (p q : Fin n) (Δ : ℤ),
      p ∈ I → q ∉ I →
      ((p : ℕ) + 1 = (q : ℕ) ∨ (q : ℕ) + 1 = (p : ℕ)) →
      (Δ = 1 ∨ Δ = -1) →
      T = S + Δ →
      0 ≤ Δ * (d q - d p) → False := by
    intro p q Δ hp hq hadj hΔpm hTeq hΔgreedy
    have hΔabs : |Δ| = 1 := by
      rcases hΔpm with h | h <;> simp [h]
    have hTge' : F k ≤ |S + Δ| := by
      simpa [hTeq] using hT_ge
    have htri : |S + Δ| ≤ |S| + 1 := by
      have h := abs_add_le S Δ
      rw [hΔabs] at h
      exact h
    have hSabs : |S| = F k - 1 := by omega
    have hTabs : |S + Δ| = F k := by omega
    have hΔsq : Δ * Δ = 1 := by
      rcases hΔpm with h | h <;> norm_num [h]
    have hprod : S * Δ = F k - 1 := by
      have hsqS : |S| ^ 2 = S ^ 2 := sq_abs S
      have hsqT : |S + Δ| ^ 2 = (S + Δ) ^ 2 := sq_abs (S + Δ)
      rw [hSabs] at hsqS
      rw [hTabs] at hsqT
      nlinarith [hsqS, hsqT, hΔsq]
    have hSΔ_nonneg : 0 ≤ S * Δ := by
      have hnonneg : 0 ≤ F k - 1 := by linarith [abs_nonneg S, hSabs]
      rw [hprod]
      exact hnonneg
    have hmul := mul_nonneg hSΔ_nonneg hΔgreedy
    have hprod_eq : (S * Δ) * (Δ * (d q - d p)) = S * (d q - d p) := by
      calc
        (S * Δ) * (Δ * (d q - d p)) = S * (Δ * Δ) * (d q - d p) := by ring
        _ = S * (d q - d p) := by rw [hΔsq]; ring
    rw [hprod_eq] at hmul
    have habs2 : 2 * |S| ≤ |2 * S + (d q - d p)| :=
      op_2130_path_interval_barrier_step_abs_two_mul_add_ge S (d q - d p) hmul
    have hins := op_2130_path_interval_barrier_step_convex_insert hI hp hq hadj
    have herase := op_2130_path_interval_barrier_step_convex_erase hI hp hq hadj
    have hcardIns : (insert q I).card = k + 1 := by
      dsimp [k]
      rw [Finset.card_insert_of_notMem hq]
    let Rplus : ℤ := ∑ v ∈ insert q I, d v
    let Rminus : ℤ := ∑ v ∈ I.erase p, d v
    have hplus_lt : |Rplus| < F (k + 1) := by
      have hnon : 1 ≤ (insert q I).card := by omega
      have hleK : (insert q I).card ≤ K := by omega
      have hb := hprev (insert q I) hins hnon hleK
      simpa [Rplus, hcardIns, F] using hb
    have hminus_le : |Rminus| ≤ F (k - 1) := by
      by_cases hkone : k = 1
      · have hcardErase : (I.erase p).card = 0 := by
          rw [Finset.card_erase_of_mem hp]
          dsimp [k] at hkone
          omega
        have hempty : I.erase p = ∅ := Finset.card_eq_zero.mp hcardErase
        have hR0 : Rminus = 0 := by simp [Rminus, hempty]
        have hk0 : k - 1 = 0 := by omega
        rw [hR0, hk0]
        simp [F]
      · have hkge2 : 2 ≤ k := by omega
        have hcardErase : (I.erase p).card = k - 1 := by
          dsimp [k]
          exact Finset.card_erase_of_mem hp
        have hnon : 1 ≤ (I.erase p).card := by omega
        have hleK : (I.erase p).card ≤ K := by omega
        have hb := hprev (I.erase p) herase hnon hleK
        exact le_of_lt (by simpa [Rminus, hcardErase, F] using hb)
    have hRplus_sum : Rplus = S + d q := by
      dsimp [Rplus, S]
      rw [Finset.sum_insert hq]
      ring
    have hRminus_sum : Rminus = S - d p := by
      dsimp [Rminus, S]
      have h := Finset.sum_erase_add I d hp
      linarith
    have hRsum : Rplus + Rminus = 2 * S + (d q - d p) := by
      rw [hRplus_sum, hRminus_sum]
      ring
    have htriR : |Rplus + Rminus| ≤ |Rplus| + |Rminus| := abs_add_le _ _
    have hup : |Rplus + Rminus| < F (k + 1) + F (k - 1) := by
      linarith
    have hlow : 2 * (F k - 1) ≤ |Rplus + Rminus| := by
      calc
        2 * (F k - 1) = 2 * |S| := by rw [hSabs]
        _ ≤ |2 * S + (d q - d p)| := habs2
        _ = |Rplus + Rminus| := by rw [hRsum]
    have hident : F (k + 1) + F (k - 1) = 2 * (F k - 1) := by
      dsimp [F]
      have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hkm1]
      ring
    linarith
  rcases hcross with ⟨h1in, h2out⟩ | ⟨h2in, h1out⟩
  · have hΔpm : δ = 1 ∨ δ = -1 := by
      by_cases hg : g <;> simp [δ, g, hg]
    have hTeq : T = S + δ := by
      rw [hTformula]
      simp [h1in, h2out]
    have hΔgreedy : 0 ≤ δ * (d e.2 - d e.1) := by
      simpa [δ, g] using op_2130_path_interval_barrier_step_gbit_oriented_nonneg n d e c
    exact core e.1 e.2 δ h1in h2out (SimpleGraph.pathGraph_adj.mp he) hΔpm hTeq hΔgreedy
  · have hΔpm : -δ = 1 ∨ -δ = -1 := by
      by_cases hg : g <;> simp [δ, g, hg]
    have hTeq : T = S + (-δ) := by
      rw [hTformula]
      simp [h1out, h2in]
    have hΔgreedy : 0 ≤ (-δ) * (d e.1 - d e.2) := by
      have hbase : 0 ≤ δ * (d e.2 - d e.1) := by
        simpa [δ, g] using op_2130_path_interval_barrier_step_gbit_oriented_nonneg n d e c
      have heq : (-δ) * (d e.1 - d e.2) = δ * (d e.2 - d e.1) := by ring
      rw [heq]
      exact hbase
    exact core e.2 e.1 (-δ) h2in h1out (Or.symm (SimpleGraph.pathGraph_adj.mp he))
      hΔpm hTeq hΔgreedy
