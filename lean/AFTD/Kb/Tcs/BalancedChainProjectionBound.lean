import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainCountMoment
import AFTD.Kb.Tcs.BalancedChainHalfMoment
import AFTD.Kb.Tcs.BalancedChainAffineCover

/-!
# balanced_chain_projection_bound

Topic: combinatorics   Node: bea7237b860b

Provenance: helper lemma. OP-4444, arXiv:2612.39219 §§2, 6 and 7. Helper for balanced_chain_projection_product and the size question balanced_chain_quadratic.

Let p be prime and at least eight. Take lists A and B of a and b subsets of Fin p times Bool with b positive and 16384 b less than p squared. Every A-set has size between p/2 and 3p/2. Suppose for all p-sets X and Y there are indices i and j with equal signed sums on A(i) for X and B(j) for Y, where a signed sum is twice the intersection count minus the set size. Then p to the fifth power is at most 4198400 times a to the fifth power times b cubed.
-/

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_projection_bound {p a b : ℕ} [Fact p.Prime] (hp : 8 ≤ p)
    (hb : 0 < b) (hsmall : 16384 * b < p^2)
    (A : Fin a → Finset (Fin p × Bool)) (B : Fin b → Finset (Fin p × Bool))
    (middle : ∀ i, p ≤ 2*(A i).card ∧ 2*(A i).card ≤ 3*p)
    (hit : ∀ X Y : Finset (Fin p × Bool), X.card = p → Y.card = p →
      ∃ i j, 2*(X ∩ A i).card + (B j).card = 2*(Y ∩ B j).card + (A i).card) :
    p^5 ≤ 4198400 * a^5 * b^3 := by
  classical
  obtain ⟨Y,hY,h⟩ := balanced_chain_half_moment B
  let f (j : Fin b) := 2*(Y ∩ B j).card + (2*p - (B j).card)
  have cb (j) : (B j).card ≤ 2*p := by simpa [mul_comm] using card_le_univ (B j)
  have eq (j) : (f j : ℝ) = 2 * ((Y ∩ B j).card : ℝ) - (B j).card + 2 * p := by
    unfold f
    rw [Nat.cast_add,Nat.cast_sub (cb j)]
    push_cast
    ring
  let F := univ.image f
  have interior (r) (hr : r ∈ F) : 7*p < 4*r ∧ 4*r < 9*p := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    have item := (single_le_sum (f := fun j => (2 * ((Y ∩ B j).card : ℝ) - (B j).card)^4)
      (fun _ _ => by positivity) (mem_univ j)).trans h
    have hs : 16384 * (b : ℝ) < p^2 := by exact_mod_cast hsmall
    have d : (2 * ((Y ∩ B j).card : ℝ) - (B j).card)^4 < ((p : ℝ) / 4)^4 := by
      apply lt_of_le_of_lt item
      calc
        _ ≤ 64 * (b : ℝ) * (p : ℝ)^2 := by gcongr; exact min_le_right _ _
        _ < _ := by nlinarith only [mul_lt_mul_of_pos_right hs (by positivity : (0:ℝ)<(p:ℝ)^2)]
    have d' : |2 * ((Y ∩ B j).card : ℝ) - (B j).card| < (p:ℝ) / 4 := by
      by_contra! e
      have z := pow_le_pow_left₀ (by positivity) e 4
      rw [Even.pow_abs (by decide : Even 4)] at z
      exact d.not_ge z
    have hl : 7 * (p : ℝ) < 4 * f j := by linarith only [eq j,(abs_lt.mp d').1]
    have hu : 4 * (f j : ℝ) < 9 * p := by linarith only [eq j,(abs_lt.mp d').2]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  let I := (univ : Finset (Fin a)) ×ˢ F
  let w (z : Fin a × ℕ) (x : Fin p × Bool) : ZMod p := if x ∈ A z.1 then 1 else 0
  let t (z : Fin a × ℕ) := ((A z.1).card + z.2 - 2*p)/2
  have hU : (univ : Finset (Fin p × Bool)).card = 2*p := by simp [mul_comm]
  have cover : p ≤ I.card := by
    apply balanced_chain_affine_cover _ hU I w (fun z => (t z : ZMod p))
    · intro z hz
      have mid := middle z.1
      have cf := interior z.2 (mem_product.mp hz).2
      exact mt (ZMod.natCast_eq_zero_iff _ _).mp
        (Nat.not_dvd_of_pos_of_lt (by unfold t; omega) (by unfold t; omega))
    · intro X _ hX
      obtain ⟨i,j,e⟩ := hit X Y hX hY
      refine ⟨(i,f j),mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩,?_⟩
      have he : t (i, f j) = (X ∩ A i).card := by
        have := cb j
        dsimp only [t,f]
        omega
      rw [he]
      simp only [w,sum_boole,show X.filter (· ∈ A i) = X ∩ A i by ext; simp]
  have fm : F.card^5 ≤ 4198400 * b^3 := by
    have cc := balanced_chain_count_moment f (4*p) hb
    have he (j) : (2 * (f j : ℝ) - ↑(4*p : ℕ))^4 =
        16 * (2 * ((Y ∩ B j).card : ℝ) - (B j).card)^4 := by
      rw [eq]; push_cast; ring
    simp_rw [he,← mul_sum] at cc
    have z : 64 * (b:ℝ) * (min b p : ℕ)^2 ≤ 64 * (b:ℝ)^3 := by
      rw [show 64 * (b:ℝ)^3 = 64 * b * (b:ℝ)^2 by ring]
      gcongr
      exact min_le_left _ _
    have ble : (b:ℝ) ≤ (b:ℝ)^3 := by
      exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) b)
    have bd : ((F.card : ℝ))^5 ≤ 4198400 * (b:ℝ)^3 := by
      unfold F
      linarith only [cc,h,z,ble]
    exact_mod_cast bd
  unfold I at cover
  rw [card_product,card_univ,Fintype.card_fin] at cover
  calc
    p^5 ≤ (a*F.card)^5 := Nat.pow_le_pow_left cover _
    _ ≤ a^5 * (4198400 * b^3) := by rw [mul_pow]; gcongr
    _ = _ := by ring
