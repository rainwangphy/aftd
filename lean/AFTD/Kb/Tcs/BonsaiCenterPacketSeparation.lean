import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRationalPacketCenter
import AFTD.Kb.Tcs.BonsaiRationalCommonParameter
import AFTD.Kb.Tcs.BonsaiTwoPacketSeparation
import AFTD.Kb.Tcs.BonsaiRationalPacketAffine

/-!
# bonsai_center_packet_separation

Topic: combinatorics   Node: 3e89a8842b72

Provenance: helper lemma. OP-3598, arXiv:2612.18870, IN-2386. Experiments 69948 and 69951, combining the two mean tests with the growing gap.

On two sequences of natural arguments x and y tending to infinity with y−x tending to infinity and y eventually at most kx, two rational identities with the stated pole conditions cannot both hold eventually. The two reduced monic denominators on y have different means of roots. All poles of the first function on x are integral, and for every prime some two genuine poles on y of the first function differ by a positive integer not divisible by that prime.
-/

open Polynomial Filter in
theorem bonsai_center_packet_separation (x y : ℕ → ℕ)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (sep : Tendsto (fun i => y i - x i) atTop atTop)
    (k : ℕ) (bound : ∀ᶠ i in atTop, y i ≤ k*x i)
    (P Q U V p q u v : ℚ[X]) (nz : Q ≠ 0) (nz' : q ≠ 0)
    (m : V.Monic) (m' : v.Monic) (cu : IsCoprime U V) (cu' : IsCoprime u v)
    (a : 0 < V.natDegree) (a' : 0 < v.natDegree)
    (diff : (v.natDegree:ℚ)*V.nextCoeff ≠ (V.natDegree:ℚ)*v.nextCoeff)
    (ints : ∀ z : ℚ, Q.eval z = 0 → ∃ c : ℤ, z = c)
    (gaps : ∀ l : ℕ, l.Prime → ∃ w : ℚ, ∃ d : ℕ, ¬l ∣ d ∧
      V.eval w = 0 ∧ U.eval w ≠ 0 ∧ V.eval (w+d) = 0 ∧ U.eval (w+d) ≠ 0)
    (eq : ∀ᶠ i in atTop, P.eval (x i:ℚ)/Q.eval (x i:ℚ) = U.eval (y i:ℚ)/V.eval (y i:ℚ))
    (eq' : ∀ᶠ i in atTop, p.eval (x i:ℚ)/q.eval (x i:ℚ) = u.eval (y i:ℚ)/v.eval (y i:ℚ)) :
    False := by
  let z := fun i => (k+1)*x i
  have l (i : ℕ) : x i ≤ z i := Nat.le_mul_of_pos_left _ (by omega)
  have hz : Tendsto z atTop atTop := tendsto_atTop_mono l hx
  have b : ∀ᶠ i in atTop, y i ≤ z i := by
    filter_upwards [bound] with i hi
    exact hi.trans (Nat.mul_le_mul_right (x i) (by omega : k ≤ k+1))
  have lift (s : ℚ[X]) (h : BonsaiCenters.poly y x s) : BonsaiCenters.poly y z s := by
    obtain ⟨t,ht⟩ := h
    refine ⟨t.comp (X * C (((k+1:ℕ):ℚ)⁻¹)),?_⟩
    filter_upwards [ht] with i hi
    rw [eval_comp,eval_mul,eval_X,eval_C,hi]
    congr 1
    unfold z
    rw [Nat.cast_mul]
    have : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
    field_simp
  by_cases lin : ∃ a b : ℚ, ∀ᶠ i in atTop, (y i:ℚ) = a*(z i:ℚ)+b
  · obtain ⟨c,d,t⟩ := lin
    have g : c ≠ 0 := by
      intro h
      obtain ⟨i,hi,e⟩ := (((BonsaiDirections.castTop hy).eventually (eventually_gt_atTop d)).and t).exists
      change d < (y i:ℚ) at hi
      simp [h] at e
      exact hi.ne' e
    apply BonsaiDirections.poleBlock hx hy sep P Q U V nz m.ne_zero ints gaps eq
      ((c*((k+1:ℕ):ℚ))⁻¹) (-d/(c*((k+1:ℕ):ℚ)))
    filter_upwards [t] with i e
    rw [e]
    unfold z
    rw [Nat.cast_mul]
    have : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨T,d,h⟩ := BonsaiCenters.allPolys hy hz b lin
  have tv := (BonsaiCenters.both hy hx m.ne_zero nz (show BonsaiCenters.same y x U V P Q from
    eq.mono fun _ t => t.symm) cu).2
  have tw := (BonsaiCenters.both hy hx m'.ne_zero nz' (show BonsaiCenters.same y x u v p q from
    eq'.mono fun _ t => t.symm) cu').2
  exact diff (BonsaiCenters.agree m m' a a' d (h _ (lift _ tv)) (h _ (lift _ tw)))
