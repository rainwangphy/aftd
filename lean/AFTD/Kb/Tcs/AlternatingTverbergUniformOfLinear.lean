import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergAsymptoticAdditivity
import AFTD.Kb.Tcs.AlternatingTverbergRankLimit
import AFTD.Kb.Tcs.AlternatingTverbergRankStep
import AFTD.Kb.Tcs.AlternatingTverbergPaddingFailure
import AFTD.Kb.Tcs.AlternatingTverbergFailureOfInsertion
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_uniform_of_linear

Topic: combinatorics   Node: 2e036a708986

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Questions 1 and 3. Uses the linear bound of the online interleaving-convex-curves argument, Corollary 5, as an explicit hypothesis.

Suppose the zero-tolerance thresholds satisfy c₀(d,r)−1 ≤ Br(d+1) for all d and r ≥ 2 with one constant B. For every positive ε and all sufficiently large dimensions d, simultaneously for all r ≥ 2 and t, the alternating threshold cₜ(d,r) is at least c₀(d,r)+rt−εrd.
-/

set_option maxHeartbeats 3000000
open Filter Topology

/-- Suppose the zero-tolerance thresholds satisfy c₀(d,r)−1 ≤ Br(d+1) for all d and r ≥ 2 with one constant B. For every positive ε and all sufficiently large dimensions d, simultaneously for all r ≥ 2 and t, the alternating threshold cₜ(d,r) is at least c₀(d,r)+rt−εrd. -/
theorem alternating_tverberg_uniform_of_linear
    (hlin : ∃ B : ℝ, ∀ d r : ℕ, 2 ≤ r →
      (alternating_tverberg_number d r 0 : ℝ) - 1 ≤ B*r*((d:ℝ)+1)) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ r : ℕ, 2 ≤ r → ∀ t : ℕ,
      (alternating_tverberg_number d r 0 : ℝ) + (r:ℝ)*t ≤
        (alternating_tverberg_number d r t : ℝ) + ε*r*d := by
  classical
  let f (r k : ℕ) := (alternating_tverberg_number (k-1) r 0 : ℝ) - 1
  let S := {x : ℝ | ∃ r k : ℕ, 2 ≤ r ∧ 1 ≤ k ∧ x = f r k / k / r}
  have hne : S.Nonempty := ⟨_,2,1,by decide,by decide,rfl⟩
  have hbd : BddAbove S := by
    obtain ⟨B,hB⟩ := hlin
    refine ⟨B,?_⟩
    rintro _ ⟨r,k,hr,hk,rfl⟩
    have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    rw [div_le_iff₀ hr',div_le_iff₀ hk']
    have h := hB (k-1) r hr
    rw [← Nat.cast_succ,show (k-1).succ = k by omega] at h
    exact h
  let C := sSup S
  have top (d r : ℕ) (hr : 2 ≤ r) :
      (alternating_tverberg_number d r 0 : ℝ) - 1 ≤ C*r*((d:ℝ)+1) := by
    have h : f r (d+1) / ((d+1:ℕ):ℝ) / r ≤ C := le_csSup hbd ⟨r,d+1,hr,by omega,rfl⟩
    have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    rw [div_le_iff₀ hr',div_le_iff₀ (by positivity : (0:ℝ)<((d+1:ℕ):ℝ))] at h
    simpa [f] using h
  have padding (d m r : ℕ) (hd : 1 ≤ d) (hm : 2 ≤ m) (hr : m ≤ r) :
      f m d * r ≤ f r d * m := by
    let n := alternating_tverberg_number (d-1) m 0 - 1
    have bad0 := alternating_tverberg_failure_of_insertion hm
      (alternating_tverberg_simplex_site (d:=d-1) (n:=d-1+1) hm
        (Nat.le_mul_of_pos_right _ (by omega))) 0
    have gt : d-1+1+m*0 < alternating_tverberg_number (d-1) m 0 :=
      lt_of_not_ge (fun h => bad0 (alternating_tverberg_tolerant_mono _ _ _ _ _ h
        (alternating_tverberg_threshold_mem hm _)))
    have bad : ¬ alternating_tverberg_tolerant (d-1) m 0 n := by
      intro h
      have hh : alternating_tverberg_number (d-1) m 0 ≤ n :=
        Nat.sInf_le (s := {j | alternating_tverberg_tolerant (d-1) m 0 j}) h
      unfold n at hh
      omega
    have hh := alternating_tverberg_padding_failure (by unfold n; omega) hm hr bad
    have hu : n+(n/m+1)*(r-m) < alternating_tverberg_number (d-1) r 0 :=
      lt_of_not_ge (fun h => hh (alternating_tverberg_tolerant_mono _ _ _ _ _ h
        (alternating_tverberg_threshold_mem (by omega) _)))
    have ht : n < (n/m+1)*m := by
      rw [Nat.succ_mul,Nat.mul_comm (n/m)]
      have := Nat.mod_add_div n m
      have := Nat.mod_lt n (by omega : 0 < m)
      omega
    have hmr : n*r ≤ (alternating_tverberg_number (d-1) r 0 - 1)*m := by
      calc
        n*r = n*m+n*(r-m) := by rw [← Nat.mul_add,Nat.add_sub_of_le hr]
        _ ≤ n*m+((n/m+1)*m)*(r-m) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ht.le) _
        _ = (n+(n/m+1)*(r-m))*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hreal : (n:ℝ)*r ≤ ((alternating_tverberg_number (d-1) r 0 - 1 : ℕ):ℝ)*m := by
      exact_mod_cast hmr
    unfold n at hreal
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hreal
    exact hreal
  intro ε hε
  obtain ⟨_,⟨m,k,hm,hk,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne
    (show C - ε/2 < sSup S by unfold C; linarith)
  obtain ⟨L,hlim,hup⟩ := alternating_tverberg_rank_limit hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlo : (C-ε/2)*m < L := ((lt_div_iff₀ hm').mp hnear).trans_le (hup k hk)
  have hsmall : ∀ᶠ d : ℕ in atTop, ∀ i : Fin m, 2 ≤ i.val → ∀ t : ℕ,
      (alternating_tverberg_number d i.val 0 : ℝ) + (i.val:ℝ)*t ≤
        (alternating_tverberg_number d i.val t : ℝ) + ε*d := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : 2 ≤ i.val
    · obtain ⟨D,hD⟩ := alternating_tverberg_asymptotic_additivity hi ε hε
      filter_upwards [eventually_ge_atTop D] with d hd _
      exact hD d hd
    · exact Eventually.of_forall fun _ h => False.elim (hi h)
  have hc : Tendsto (fun d : ℕ => C / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := eventually_atTop.1
    (((hlim.eventually (lt_mem_nhds hlo)).and
      (hc.eventually (gt_mem_nhds (half_pos hε)))).and
        (hsmall.and (eventually_ge_atTop 1)))
  refine ⟨D,fun d hd r hr t => ?_⟩
  obtain ⟨⟨hlo',hc'⟩,hsm,hd'⟩ := hD d hd
  have hdpos : (0:ℝ)<d := by exact_mod_cast (show 0 < d by omega)
  by_cases hrm : r < m
  · have h' := hsm ⟨r,hrm⟩ hr t
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    refine h'.trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le h1) hdpos.le
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hlow : (C-ε/2)*r*d ≤ f r d := by
    apply le_of_mul_le_mul_right _ hm'
    calc
      (C-ε/2)*r*d*m = (C-ε/2)*m*d*r := by ring
      _ ≤ f m d * r := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hdpos).mp hlo').le hr'.le
      _ ≤ _ := padding d m r hd' hm (by omega)
  have hh := alternating_tverberg_rank_step hr (d-1) t
  rw [Nat.sub_add_cancel hd'] at hh
  have hn : alternating_tverberg_number (d-1) r 0 + r*t ≤ alternating_tverberg_number d r t := by omega
  have hs : (alternating_tverberg_number (d-1) r 0 : ℝ) + (r:ℝ)*t ≤
      (alternating_tverberg_number d r t : ℝ) := by exact_mod_cast hn
  have hc'' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hdpos).mp hc') hr'
  unfold f at hlow
  linarith only [hlow,hs,hc'',top d r hr]
