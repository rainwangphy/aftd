import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013GridReflectionWidth
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_optimized_width_square

Topic: automata   Node: bb600f2ffbad

Provenance: helper lemma. Arithmetic optimization of op_3013_grid_reflection_width, a partial bound for OP-3013.

For any finite composite language over a finite alphabet with index N, the square of its width is at most 1925 times the cube of the product of N and its binary digit count.
-/

theorem op_3013_optimized_width_square {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    language_width L ^ 2 ≤
      1925 * (myhill_nerode_index L * (Nat.log 2 (myhill_nerode_index L)+1))^3 := by
  let N := myhill_nerode_index L
  let b := Nat.log 2 N+1
  let k := 77*b^3
  have hk : 3 ≤ k := by
    have hb : 0 < b^3 := Nat.pow_pos (Nat.succ_pos _)
    unfold k
    omega
  have hkp : 0 < k := by omega
  have eq : 25*N^3*k = 1925*(N*b)^3 := by unfold k; ring
  change language_width L ^ 2 ≤ 1925*(N*b)^3
  rw [← eq]
  by_cases small : N ≤ k
  · have h : language_width L ≤ N-1+N^2/4 :=
      (op_3013_alphabet_sensitive_width L fin comp).trans (min_le_left _ _)
    have h2 : language_width L ≤ 2*N^2 := by
      have hs := Nat.le_mul_self N
      rw [← pow_two] at hs
      omega
    calc
      _ ≤ (2*N^2)^2 := Nat.pow_le_pow_left h2 _
      _ = 4*N^3*N := by ring
      _ ≤ 25*N^3*k := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 4 ≤ 25)) small
  let s := Nat.sqrt (N/k)
  have hs : 1 ≤ s := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hkp).mpr (by omega))
  have hlow : s^2*k ≤ N := (Nat.le_div_iff_mul_le hkp).mp (Nat.sqrt_le' _)
  have hhigh : N < (s+1)^2*k := (Nat.div_lt_iff_lt_mul hkp).mp (Nat.lt_succ_sqrt' _)
  have hu : N/(s+1) ≤ (s+1)*k := by
    apply Nat.div_le_of_le_mul
    exact hhigh.le.trans (le_of_eq (by ring))
  have hgrid : language_width L ≤ N*(N/(s+1)+3+77*(s+1)*b^3) :=
    op_3013_grid_reflection_width L fin comp (s+1) (Nat.succ_pos _)
  have hc : N/(s+1)+3+77*(s+1)*b^3 ≤ 5*s*k := by
    rw [show 77*(s+1)*b^3 = (s+1)*k by unfold k; ring]
    nlinarith [Nat.mul_le_mul_right k hs]
  calc
    _ ≤ (N*(5*s*k))^2 := Nat.pow_le_pow_left (hgrid.trans (Nat.mul_le_mul_left _ hc)) _
    _ = 25*N^2*k*(s^2*k) := by ring
    _ ≤ 25*N^2*k*N := Nat.mul_le_mul_left _ hlow
    _ = _ := by ring
