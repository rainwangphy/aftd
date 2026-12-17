import AFTD.Prelude
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_remote_weight_ratio_identity

Topic: classical_mechanics   Node: ed2dc61bd2cc

Provenance: helper lemma. step towards spring_chain_remote_weight_ratio

For a symmetric chain with spectral data V and W, if u_j ≤ n/(2B) and displacements occur only above n/B, the ratio of scaled weights c W.p j / V.p j equals the product over CradleCuts.other j of (v_l²/u_l²)((u_l²−u_j²)/(v_l²−u_j²)).
-/

open Finset
set_option maxHeartbeats 1000000

/-- Relative weight ratio identity as a product over CradleCuts.other j. -/
theorem spring_chain_remote_weight_ratio_identity {n : ℕ} (pn : 1 ≤ n) (B : ℝ) (pb : 1 ≤ B)
    {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (u0 : u 0 = 0) (v0 : v 0 = 0)
    (sep_u : ∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j - u i)
    (sep_v : ∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j - v i)
    (far : ∀ i, u i ≠ v i → (n:ℝ)/B ≤ u i ∧ (n:ℝ)/B ≤ v i)
    {c : ℝ} (cp : 0 < c) (scale : c * W.p 0 = V.p 0)
    (j : Fin (n+1)) (hj : j ≠ 0) (hj_le : u j ≤ (n:ℝ)/(2*B)) :
    c * W.p j / V.p j =
      ∏ l ∈ CradleCuts.other j, (v l^2 / u l^2) * ((u l^2 - u j^2) / (v l^2 - u j^2)) := by
  have bp : 0<B := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have same : u j=v j := by
    by_contra h
    have z := (far j h).1
    have := (le_div_iff₀ (by positivity : 0<2*B)).mp hj_le
    have := (div_le_iff₀ bp).mp z
    nlinarith
  have inc (a : Fin (n+1) → ℝ) (e : a 0=0)
      (q : ∀ i j : Fin (n+1), i≤j → ((j.val:ℝ)-i.val)/100 ≤ a j-a i) :
      StrictMono (fun i => a i^2) := by
    have mon : StrictMono a := by
      intro i j h
      have : (i.val:ℝ)<j.val := by exact_mod_cast h
      linarith [q i j h.le]
    intro i j h
    have f : 0≤a i := e ▸ mon.monotone (Fin.zero_le i)
    exact pow_lt_pow_left₀ (mon h) f (by decide)
  have mu := inc u u0 sep_u
  have mv := inc v v0 sep_v
  have z : c*W.p j / V.p j = (W.p j/W.p 0)/(V.p j/V.p 0) := by
    have := V.pp j
    have := W.pp 0
    have := V.pp 0
    rw [←scale]
    field_simp
  rw [z,CradleCuts.endpoint_product W (by simp [v0]) mv j hj,
    CradleCuts.endpoint_product V (by simp [u0]) mu j hj,←prod_div_distrib]
  refine prod_congr rfl ?_
  intro l a
  have q := (mem_erase.mp a).1
  rw [←same]
  have eq : (|u l^2-u j^2|/|v l^2-u j^2|) = (u l^2-u j^2)/(v l^2-u j^2) := by
    rcases lt_or_gt_of_ne q with t|t
    · rw [abs_of_neg (sub_neg.mpr (mu t)),abs_of_neg (sub_neg.mpr (by rw [same];exact mv t)),
        neg_div_neg_eq]
    rw [abs_of_pos (sub_pos.mpr (mu t)),abs_of_pos (sub_pos.mpr (by rw [same];exact mv t))]
  rw [←eq,div_div_div_comm,div_div_eq_mul_div,mul_div_assoc]
