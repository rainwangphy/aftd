import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeRealWeightIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCoverOfRealCover
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificate
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakeSmallCommonWeights
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_common_certificate_of_real_certificate

Topic: fair_division   Node: 7517adc21870

Provenance: helper lemma. step towards cake_common_query_curve

Let n ≥ 2, T be a natural number and ε > 0. If there exist t ≤ T, m with 1 ≤ m ≤ t+1, cell owners o, query agent and endpoint maps who, lo, hi, and real weights v ≥ 0 with ∑ v = 1 satisfying all the structural rank conditions, the real prefix covers for new right endpoints, and the real terminal covers of 1_{o=j} − 1_{o=i} with bound ε, then cake_common_certificate n T ε holds.
-/

namespace CakeSmall

lemma score_bound {t m T : ℕ} (ht : t ≤ T) (hm : m ≤ t+1)
    (z : ℤ) (a : Fin t → ℤ) (hz : |z| ≤ m) (ha : ∀ g, |a g| ≤ m)
    (P : Fin t → Prop) [DecidablePred P] :
    |z + ∑ g : Fin t, if P g then a g else 0| + 1 ≤ (((T+2)^2 : ℕ) : ℤ) := by
  have hs : |∑ g : Fin t, if P g then a g else 0| ≤ (t:ℤ) * m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _g : Fin t, (m : ℤ) := by
        apply Finset.sum_le_sum
        intro g _
        split
        · exact ha g
        · simp
      _ = _ := by simp
  have hmt : (m : ℤ) ≤ T + (1:ℤ) := by exact_mod_cast hm.trans (Nat.add_le_add_right ht 1)
  have htt : (t : ℤ) ≤ T := by exact_mod_cast ht
  have hp := mul_le_mul htt hmt (by positivity) (by positivity)
  have hsum := (abs_add_le z _).trans (add_le_add hz hs)
  push_cast
  nlinarith

lemma add_interval {m : ℕ} (u : Fin m → ℝ) (f : Fin m → ℤ) (P : Fin m → Prop)
    [DecidablePred P] :
    (∑ l, u l * ((f l + if P l then 1 else 0 : ℤ) : ℝ)) =
      (∑ l, u l * (f l : ℝ)) + ∑ l, if P l then u l else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp [mul_add]

end CakeSmall

/-- Arithmetic normalization: a real-weight common certificate yields an integer-weight one with bounded W. -/
theorem cake_common_certificate_of_real_certificate (n T : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (he : 0 < ε) :
    let RealCover := fun {m t : ℕ} (who : Fin t → Fin n) (lo hi : Fin t → ℕ)
        (v : Fin m → ℝ) (ii : Fin n) (r : ℕ) (d : Fin m → ℤ) (u : ℝ) =>
      ∃ z : ℝ, ∃ a : Fin t → ℝ,
        (∀ l : Fin m, (d l : ℝ) ≤ z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = ii ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0) ∧
        (∑ l : Fin m, v l * (z + ∑ g : Fin t,
          if (g : ℕ) < r ∧ who g = ii ∧ lo g ≤ l.val ∧ l.val < hi g
          then a g else 0)) ≤ u
    let RealCert := ∃ t m : ℕ, t ≤ T ∧ 1 ≤ m ∧ m ≤ t + 1 ∧
      ∃ (o : Fin m → Fin n) (who : Fin t → Fin n) (lo hi : Fin t → ℕ)
        (v : Fin m → ℝ),
        (∀ l, 0 ≤ v l) ∧ (∑ l, v l = 1) ∧
        (∀ b : ℕ, 0 < b → b < m → ∃ g : Fin t, hi g = b) ∧
        (∀ g : Fin t,
          lo g < hi g ∧ hi g ≤ m ∧
          (lo g = 0 ∨ lo g = m ∨ ∃ a : Fin t, a < g ∧ hi a = lo g) ∧
          (¬ (hi g = 0 ∨ hi g = m ∨ ∃ a : Fin t, a < g ∧ hi a = hi g) →
            RealCover who lo hi v (who g) g.val
              (fun l => if l.val < lo g then 1 else 0)
              (1 - ∑ l : Fin m,
                if lo g ≤ l.val ∧ l.val < hi g then v l else 0))) ∧
        ∀ i j : Fin n,
          RealCover who lo hi v i t
            (fun l => (if o l = j then 1 else 0) - if o l = i then 1 else 0)
            ε
    RealCert → cake_common_certificate n T ε := by
  intro RealCover RealCert h
  obtain ⟨t,m,ht,hm,hmt,o,who,lo,hi,v,hv,h1,hr,hq,hf⟩ := h
  have hB : 1 ≤ (T+2)^2 := by exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨w,hw,hwB,hw1,hwe⟩ := cake_small_common_weights _ hB v hv h1 ε he.le
  have hW : (∑ l, w l) ≤ Nat.factorial (T+2) * ((T+2)^2)^(T+2) := by
    refine hwB.trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) ?_)
    exact Nat.pow_le_pow_right hB (by omega)
  refine ⟨t,m,ht,hm,hmt,o,w,who,lo,hi,hw,hW,hr,?_,?_⟩
  · intro g
    obtain ⟨hl,hu,hk,hc⟩ := hq g
    refine ⟨hl,hu,hk,?_⟩
    intro hnew
    have hd : ∀ l : Fin m, |(if l.val < lo g then 1 else 0 : ℤ)| ≤ 1 := by
      intro l
      split <;> simp
    obtain ⟨z,a,hz,ha,hdom,hcost⟩ := cake_real_weight_interval_cover hm who lo hi v hv
      (who g) g.val _ _ hd (hc hnew)
    let P := fun l : Fin m => lo g ≤ l.val ∧ l.val < hi g
    let f := fun l : Fin m => z + ∑ k : Fin t,
      if (k : ℕ) < g.val ∧ who k = who g ∧ lo k ≤ l.val ∧ l.val < hi k then a k else 0
    have hf' (l) : |f l| + 1 ≤ (((T+2)^2 : ℕ) : ℤ) :=
      CakeSmall.score_bound ht hmt z a hz ha
        (fun k => (k : ℕ) < g.val ∧ who k = who g ∧ lo k ≤ l.val ∧ l.val < hi k)
    have hb (l) : |f l + (if P l then 1 else 0 : ℤ)| ≤ (((T+2)^2 : ℕ) : ℤ) := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hf' l))
      split <;> simp
    have hvf : (∑ l, v l * (f l : ℝ)) ≤
        1 - ∑ l, if P l then v l else 0 := by
      simpa [f,P] using hcost
    have hwf := hw1 (fun l => f l + if P l then 1 else 0) hb
      (by rw [CakeSmall.add_interval]; exact le_sub_iff_add_le.mp hvf)
    rw [CakeSmall.add_interval] at hwf
    refine ⟨z,a,hz,ha,hdom,?_⟩
    change ((∑ l, (w l : ℤ) * f l : ℤ) : ℝ) ≤
      ((∑ l, w l) : ℕ) - ∑ l, if P l then (w l : ℝ) else 0
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] using le_sub_iff_add_le.mpr hwf
  intro i j
  have hd : ∀ l : Fin m, |(if o l = j then 1 else 0 : ℤ) - (if o l = i then 1 else 0)| ≤ 1 := by
    intro l
    split_ifs <;> norm_num
  obtain ⟨z,a,hz,ha,hdom,hcost⟩ := cake_real_weight_interval_cover hm who lo hi v hv
    i t _ _ hd (hf i j)
  let f := fun l : Fin m => z + ∑ k : Fin t,
    if (k : ℕ) < t ∧ who k = i ∧ lo k ≤ l.val ∧ l.val < hi k then a k else 0
  have hb (l) : |f l| ≤ (((T+2)^2 : ℕ) : ℤ) := by
    have h' : |f l| + 1 ≤ (((T+2)^2 : ℕ) : ℤ) :=
      CakeSmall.score_bound ht hmt z a hz ha
        (fun k => (k : ℕ) < t ∧ who k = i ∧ lo k ≤ l.val ∧ l.val < hi k)
    exact (le_add_of_nonneg_right (by norm_num : (0:ℤ) ≤ 1)).trans h'
  have hwf := hwe f hb (by simpa [f] using hcost)
  refine ⟨z,a,hz,ha,hdom,?_⟩
  change ((∑ l, (w l : ℤ) * f l : ℤ) : ℝ) ≤ ε * (∑ l, w l)
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] using hwf
