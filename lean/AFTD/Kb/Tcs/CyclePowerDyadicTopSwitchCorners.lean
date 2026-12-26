import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_top_switch_corners

Topic: combinatorics   Node: c57e6d87c2c0

Provenance: helper lemma. OP-205, RT-1, IN-2665 (arXiv:2610.15635). Integer class model reduction for the cycle power problem. No vertex counts or periodicity used.

Consider a tight integer Boolean class model of width 8G where G = 2^j, with exact dyadic ownership and coverage at every ordinary distance from 1 to 8G−1. Suppose v ≤ w. A class at v−a contains v+4G for some 0 ≤ a < 2G. A class at w−b contains w for some 2G ≤ b < 4G. Then there is a root q with v < q+2G ≤ w at which both offsets 2G−1 and 6G are present.
-/

set_option maxHeartbeats 1800000

theorem cycle_power_dyadic_top_switch_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (G : ℕ) (hG : G = 2^j)
    (v w : ℤ) (hle : v ≤ w)
    (a b : ℕ) (ha : a < 2*G) (hb : 2*G ≤ b) (hb' : b < 4*G)
    (high : x (v-(a:ℤ)) (a+4*G) = true) (low : x (w-(b:ℤ)) b = true) :
    ∃ q : ℤ, v < q+2*(G:ℤ) ∧ q+2*(G:ℤ) ≤ w ∧
      x q (2*G-1) = true ∧ x q (6*G) = true := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let R := fun z : ℤ => ∃ t : ℕ, t < 2*G ∧ x (z-(t:ℤ)) (t+4*G) = true
  have disj : ∀ z : ℤ, R z → ∀ c : ℕ, 2*G ≤ c → c < 4*G →
      x (z-(c:ℤ)) c = true → False := by
    rintro z ⟨t,ht,h⟩ c hc hc' k
    have par := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2)
      (by omega) (by omega) (x q) (htight q)
    have half : (2:ℕ)^(j+2-1) = 2*G := eQ
    have t0 := (par (z-(t:ℤ)) t (by omega)).1 (by omega)
      (by rwa [show t+2^(j+3)-2^(j+2)=t+4*G by omega])
    have c1 := (par (z-(c:ℤ)) c (by omega)).2 (by omega) k
    have := rt1h_own (j+3) x hexact (j+2) (by omega) (z-(t:ℤ)) (z-(c:ℤ))
      t (t+4*G) c _ (by omega) (by omega) (by omega) rfl (by omega) t0 h k c1
    omega
  by_contra no
  have step : ∀ z : ℤ, v ≤ z → z < w → R z → R (z+1) := by
    intro z zv zw hz
    obtain ⟨c,hc,l,u⟩ := hcover (4*G+1) (by omega) (by omega) z
    have lt : c < 2*G := by
      by_contra! h
      exact disj z hz c h (by omega) l
    by_cases e : c+1=2*G
    · exfalso
      refine no ⟨z-(c:ℤ),by omega,by omega,?_,?_⟩
      · rwa [show 2*G-1=c by omega]
      · rwa [show 6*G=c+(4*G+1) by omega]
    exact ⟨c+1,by omega,by rwa [show z+1-((c+1:ℕ):ℤ)=z-(c:ℤ) by omega,
      show c+1+4*G=c+(4*G+1) by omega]⟩
  have prop : ∀ n : ℕ, v+(n:ℤ) ≤ w → R (v+(n:ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero,add_zero]
      exact ⟨a,ha,high⟩
    | succ n ih =>
      intro hn
      rw [show v+((n+1:ℕ):ℤ)=v+(n:ℤ)+1 by omega]
      exact step _ (by omega) (by omega) (ih (by omega))
  have fin := prop (w-v).toNat (by omega)
  rw [show v+((w-v).toNat:ℤ)=w by omega] at fin
  exact disj w fin b hb hb' low
