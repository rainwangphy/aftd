import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerConcentrationOfData
import AFTD.Kb.Tcs.LuRootLayerConcentration
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.C

/-!
# lu_girth_unit_slope_coprime

Topic: graphs   Node: 14c6ef34ae4a

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Refine the method in lu_girth_linear_fields using a weighted prime-factor recurrence.

For a finite field of odd characteristic with n nonzero in the field, q≥n+21000, k≥2 and either k+4=2n or k+5=2n, the graph in OP-3475 has girth 2n.
-/

namespace LUMass
open Polynomial Finset LUCount LUPoly LUMark Classical
variable {F : Type} [Field F] [Fintype F] {K : F} {n d : ℕ}
noncomputable section

def lowerSum (n : ℕ) (K : F) :=
  ∑ s ∈ range (compressedWidth n), amount n K (LUCount.c n) s

lemma bottom_pos (hn : 3 ≤ n) : 0 < lowerSum n (-1:F) := by
  let b := LUCount.c n
  have hc : b=1-n%2 := rfl
  have m0 : 0 < compressedWidth n := by unfold compressedWidth LUCount.c;omega
  have one : (1:F[X]) ∈ mons F 0 := mem_mons.mpr ⟨monic_one,natDegree_one⟩
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨0,mem_range.mpr m0,?_⟩
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨1,one,card_pos.mpr ?_⟩
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · have hm : 0 < n/2 := by omega
    refine ⟨1,?_⟩
    simp [solutions,mem_small,LUCount.c,h,H,X_dvd_iff,coeff_X_pow,hm.ne]
  · refine ⟨0,?_⟩
    simp [solutions,mem_small,LUCount.c,h]

lemma lower_sum_bound (n : ℕ) (K : F) :
    (total n K (n/2-1)).card ≤ lowerSum n K := by
  rw [total_sum,lowerSum]
  have eq (i : ℕ) : (layer n K (i+LUCount.c n)).card = amount n K (LUCount.c n) i :=
    amount_layer n i K
  simp_rw [←eq]
  unfold compressedWidth
  rcases (show LUCount.c n=0 ∨ LUCount.c n=1 by unfold LUCount.c;omega) with h|h
  · simp only [h,Nat.sub_zero,Nat.add_zero]
    cases n/2 with
    | zero => simp
    | succ s =>
      rw [sum_range_succ' (fun i => (layer n K i).card)]
      simp
  · rw [h]

lemma above (n : ℕ) (hn : 3 ≤ n) (K : F) :
    (total n K (n/2)).card = (total n K (n/2-1)).card +
      amount n K (LUCount.c n) (compressedWidth n) := by
  rw [total_sum,total_sum,←amount_layer,
    show compressedWidth n + LUCount.c n=n/2 by unfold compressedWidth LUCount.c;omega]
  have eq := sum_range_succ (fun i => (layer n K (i+1)).card) (n/2-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n/2)] at eq

lemma compare_layers (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0)
    (hq : 5 ≤ Nat.card F) (hd : 2 ≤ d)
    (hsize : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(d/2))
    (hr : 2*radius d ≤ compressedWidth n) :
    ((compressedWidth n:ℝ) - radius d)*((Nat.card F:ℝ)-1)*(lowerSum n K:ℝ) ≤
      ((compressedWidth n:ℝ)+7*radius d)*(amount n K (LUCount.c n) (compressedWidth n):ℝ) := by
  rw [lowerSum,Nat.cast_sum]
  exact lu_root_layer_concentration h2 hn hk _ hq hd hsize hr
    (by unfold compressedWidth;omega)

lemma dominates {x y a b : ℝ} (h : x*a ≤ y*b) (hy : 0 < y) (w : ℝ)
    (g : w*y < x) (ha : 0 < a) : w*a < b := by
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [h,mul_lt_mul_of_pos_right g ha]

lemma near_linear (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0)
    (hq : n+21000 ≤ Nat.card F) (hl : Nat.card F ≤ 20*n) :
    n * (total n (-1:F) (n/2-1)).card < (total n (-1:F) (n/2)).card := by
  let m := compressedWidth n
  have hm : 534 ≤ m := by unfold m compressedWidth LUCount.c;omega
  have hn' : n ≤ 2*m+2 := by unfold m compressedWidth LUCount.c;omega
  have hmn : (534:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 2*radius 4 ≤ compressedWidth n := by
    norm_num [radius]
    exact_mod_cast hm
  have siz : (n:ℝ)^2 ≤ (Nat.card F:ℝ)^(4/2) := by
    change (n:ℝ)^2 ≤ (Nat.card F:ℝ)^2
    exact_mod_cast (Nat.pow_le_pow_left (show n ≤ Nat.card F by omega) 2)
  have c := compare_layers h2 hn (neg_ne_zero.mpr one_ne_zero) (by omega) (by decide) siz hr
  have r4 : radius 4=267 := by norm_num [radius]
  have g : (n:ℝ)*((m:ℝ)+7*radius 4) < ((m:ℝ)-radius 4)*((Nat.card F:ℝ)-1) := by
    have l : (n:ℝ) ≤ 2*(m:ℝ)+2 := by exact_mod_cast hn'
    have q : (n:ℝ)+21000 ≤ Nat.card F := by exact_mod_cast hq
    rw [r4]
    linarith only [l,hmn,mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ (m:ℝ)-267)]
  have bn : 0 < (lowerSum n (-1:F):ℝ) := by
    exact_mod_cast (bottom_pos (F:=F) (show 3 ≤ n by omega))
  have h := dominates c (by rw [r4];positivity) n g bn
  have z : n*lowerSum n (-1:F) < amount n (-1:F) (LUCount.c n) (compressedWidth n) :=
    by exact_mod_cast h
  rw [above n (by omega)]
  exact ((Nat.mul_le_mul_left n (lower_sum_bound ..)).trans_lt z).trans_le (Nat.le_add_left _ _)

end
end LUMass

open Polynomial Finset LUCount in
theorem lu_girth_unit_slope_coprime {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (k n : ℕ) (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n)
    (hq : n+21000 ≤ Nat.card F) (hn : (n:F) ≠ 0) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
  classical
  rcases lt_or_ge (20*n) (Nat.card F) with e|e
  · exact lu_girth_linear_coprime h2 k n hk hkn e hn
  let := Fintype.ofFinite F
  let K := (-1:F)
  let S := (total n K (n/2)).image (pack n)
  apply lu_girth_shift_count h2 k n hk hkn K (neg_ne_zero.mpr one_ne_zero) S
  · intro t
    unfold S
    rw [mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (pack_state _ _ _).mpr (mem_total.mp hv)
    · intro h
      obtain ⟨v,hv⟩ := state_pack h2 h
      refine ⟨v,mem_total.mpr ((pack_state _ _ _).mp ?_),hv⟩
      rw [hv]
      exact h
  · have he : (total n K (n/2)).filter (fun v => (pack n v).1.natDegree ≠ n-1) =
        total n K (n/2-1) := by ext w; exact below_iff w
    unfold S
    rw [filter_image,he,card_image_of_injective _ (pack_inj n),card_image_of_injective _ (pack_inj n)]
    exact LUMass.near_linear h2 hn hq e
