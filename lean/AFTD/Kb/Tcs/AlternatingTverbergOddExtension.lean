import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousOddSlide
import AFTD.Kb.Tcs.AlternatingTverbergFlanked
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousPullback
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing

/-!
# alternating_tverberg_odd_extension

Topic: combinatorics   Node: e4a5b26cd784

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In odd dimension, if n ≥ d+1 and n+1 is divisible by r ≥ 2, a failure of the tolerance guarantee at n extends to a failure at n+1 with the same tolerance.
-/

set_option maxHeartbeats 2800000
open OrderedSmoothing
open scoped Fin.CommRing

/-- In odd dimension, if n ≥ d+1 and n+1 is divisible by r ≥ 2, a failure of the tolerance guarantee at n extends to a failure at n+1 with the same tolerance. -/
theorem alternating_tverberg_odd_extension {d n r t : ℕ} (hd : Odd d) (hn : d+1 ≤ n)
    (hr : 2 ≤ r) (hdiv : r ∣ n+1) (bad : ¬ alternating_tverberg_tolerant d r t n) :
    ¬ alternating_tverberg_tolerant d r t (n+1) := by
  classical
  have : NeZero r := ⟨by omega⟩
  let c := (n : Fin r)
  have hc : c+1 = 0 := by
    rw [show c+1 = ((n+1:ℕ):Fin r) by simp [c]]
    exact Fin.ext (Nat.mod_eq_zero_of_dvd hdiv)
  obtain ⟨q,Y,L,b,hq,hY,he,hg,hdir⟩ := alternating_tverberg_flanked
    (by obtain ⟨k,hk⟩ := hd; omega) hn hr c bad
  have extend (a z : Fin (n+2)) (ha : (a=0 ∧ z=Fin.last (n+1)) ∨ (a=Fin.last (n+1) ∧ z=0))
      (hlt : L c (q z) < L c (q a)) :
      ∃ w : Fin (n+2) → Fin d → ℝ, is_order_type_homogeneous d (n+2) w ∧
        b c < L c (w a) ∧ ∀ i : Fin n, w i.succ.castSucc = q i.succ.castSucc := by
    let t := (|b c - L c (q a)| + 1) / (L c (q a) - L c (q z))
    have ht : 0 < t := div_pos (by positivity) (sub_pos.mpr hlt)
    refine ⟨slide q a z (-t),order_type_homogeneous_odd_slide hd q hq a z ha _ (by linarith),?_,?_⟩
    · have eq : t * (L c (q a) - L c (q z)) = |b c - L c (q a)| + 1 :=
        div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
      rw [slide,if_pos rfl,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      linarith [le_abs_self (b c - L c (q a))]
    · intro i
      have hi : i.succ.castSucc ≠ a := by
        rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact (Fin.succ_pos i.castSucc).ne'
        · exact (Fin.castSucc_lt_last i.succ).ne
      rw [slide,if_neg hi]
  intro good
  rcases lt_or_gt_of_ne hdir with h|h
  · obtain ⟨w,hw,hend,hmid⟩ := extend _ _ (.inr ⟨rfl,rfl⟩) h
    let e : Fin (n+1) ↪o Fin (n+2) := OrderEmbedding.ofStrictMono Fin.succ
      (fun _ _ h => by simpa using h)
    obtain ⟨x,hx⟩ := good _ (is_order_type_homogeneous_pullback _ _ _ w hw e)
      (Y.image Fin.castSucc) (Finset.card_image_le.trans hY)
    obtain ⟨i,hi⟩ := he x
    apply not_lt.mpr hi
    have hcv : Convex ℝ {z | b i < L i z} := convex_halfSpace_gt (L i).toLinearMap.isLinear _
    refine convexHull_min ?_ hcv (Set.mem_iInter.mp hx i)
    rintro _ ⟨j,⟨hji,hjy⟩,rfl⟩
    change b i < L i (w j.succ)
    cases j using Fin.lastCases with
    | last =>
      have : c = i := Fin.ext hji
      subst i
      exact hend
    | cast j =>
      have heq : j.castSucc.succ = j.succ.castSucc := rfl
      rw [heq,hmid]
      exact hg j i hji (fun hy => hjy (Finset.mem_image.mpr ⟨j,hy,rfl⟩))
  · obtain ⟨w,hw,hend,hmid⟩ := extend _ _ (.inl ⟨rfl,rfl⟩) h
    let e : Fin (n+1) ↪o Fin (n+2) := Fin.castLEOrderEmb (by omega)
    obtain ⟨x,hx⟩ := good _ (is_order_type_homogeneous_pullback _ _ _ w hw e)
      (Y.image Fin.succ) (Finset.card_image_le.trans hY)
    obtain ⟨i,hi⟩ := he x
    apply not_lt.mpr hi
    have hcv : Convex ℝ {z | b i < L i z} := convex_halfSpace_gt (L i).toLinearMap.isLinear _
    refine convexHull_min ?_ hcv (Set.mem_iInter.mp hx (i+1))
    rintro _ ⟨j,⟨hji,hjy⟩,rfl⟩
    have hcast : (j.val:Fin r) = i+1 := Fin.ext hji
    change b i < L i (w j.castSucc)
    cases j using Fin.cases with
    | zero =>
      have eq : c = i := add_right_cancel (hc.trans (by simpa using hcast))
      subst i
      exact hend
    | succ j =>
      have hj : (j.val : Fin r) = i := add_right_cancel (show (j.val:Fin r)+1 = i+1 by
        simpa using hcast)
      rw [hmid]
      exact hg j i (congrArg Fin.val hj) (fun hy => hjy (Finset.mem_image.mpr ⟨j,hy,rfl⟩))
