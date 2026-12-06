import AFTD.Prelude
import AFTD.Kb.Tcs.OseIntegralChordDivisorBound
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_integral_bounded_steps_divisor_obstruction

Topic: algorithms   Node: 356bb6c28b99

Provenance: helper lemma. OP-1304, arXiv:2611.08546, sections 2–4. Related integral-point geometry: arXiv:2606.26311. The hypotheses permit a different Euclidean realization for each probe.

In the integral chord setting, assume each ordered distinct pair has a positive geodesic first step of length at most a positive integer M. Then some positive N ≤ 4D²A² has D strictly less than M times the number of divisors of N.
-/

namespace OSEIntegral
private theorem band {X : Type*} [MetricSpace X] (hint : ∀ x y : X, ∃ n : ℕ, dist x y = n)
    (M : ℕ) (hm : 0<M)
    (hs : ∀ a b : X, a ≠ b → ∃ x, 0<dist a x ∧ dist a x≤M ∧ dist a b=dist a x+dist x b)
    (r : ℕ) (a b : X) (hr : r ≤ dist a b) :
    ∃ x, dist a b=dist a x+dist x b ∧ r≤dist a x ∧ dist a x < r+M := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    by_cases hzero : r=0
    · subst r
      exact ⟨a,by simp,by simp,by simpa using (show (0:ℝ)<M by exact_mod_cast hm)⟩
    have hp : 0<(r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hab : a ≠ b := dist_pos.mp (hp.trans_le hr)
    obtain ⟨z,hz,hM,he⟩ := hs a b hab
    by_cases hle : (r:ℝ) ≤ dist a z
    · exact ⟨z,he,hle,by linarith⟩
    obtain ⟨j,hj⟩ := hint a z
    have hjr : j<r := by exact_mod_cast (hj ▸ lt_of_not_ge hle : (j:ℝ)<r)
    have hjp : 0<j := by exact_mod_cast (hj ▸ hz : (0:ℝ)<j)
    have hcast : ((r-j:ℕ):ℝ) = (r:ℝ)-j := Nat.cast_sub hjr.le
    obtain ⟨x,he',hlo,hhi⟩ := ih (r-j) (by omega) z (by rw [hcast]; linarith only [hr,he,hj])
    have eqx : dist a x=dist a z+dist z x :=
      le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle a x b])
    rw [hcast] at hlo hhi
    exact ⟨x,by linarith,by linarith,by linarith⟩
end OSEIntegral

theorem ose_integral_bounded_steps_divisor_obstruction {X : Type*} [MetricSpace X]
    (U : Set X) (hU : IsOneStronglyEuclidean U) (hint : ∀ x y : X, ∃ n : ℕ, dist x y = n)
    (M : ℕ) (hm : 0<M)
    (hstep : ∀ a b : X, a ≠ b → ∃ x, 0<dist a x ∧ dist a x≤M ∧ dist a b=dist a x+dist x b)
    (a b c : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (A B D : ℕ) (hA : dist c a = A) (hB : dist c b = B) (hD : dist a b = D)
    (ht₁ : D < A+B) (ht₂ : B < A+D) (ht₃ : A < B+D) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 4*D^2*A^2 ∧ D < M*N.divisors.card := by
  classical
  let I := Fin (D/M+1)
  have hbnd (j : I) : (j.val*M : ℕ) ≤ D := Nat.mul_le_of_le_div M j.val D (by have := j.isLt; omega)
  have samples (j : I) : ∃ (t : ℕ) (x : X),
      j.val*M ≤ t ∧ t < (j.val+1)*M ∧ dist a x = t ∧ dist a b = dist a x + dist b x := by
    obtain ⟨x,he,hl,hu⟩ := OSEIntegral.band hint M hm hstep (j.val*M) a b (by rw [hD]; exact_mod_cast hbnd j)
    obtain ⟨t,ht⟩ := hint a x
    rw [ht] at hl hu
    refine ⟨t,x,by exact_mod_cast hl,?_,ht,by rwa [dist_comm b x]⟩
    rw [Nat.add_mul,one_mul]
    exact_mod_cast hu
  choose t x hl hu ht he using samples
  have inj : Function.Injective t := by
    intro i j hij
    have mono (s r : I) (h : s.val<r.val) : t s<t r :=
      (hu s).trans_le ((Nat.mul_le_mul_right M (by omega : s.val+1≤r.val)).trans (hl r))
    exact Fin.ext (le_antisymm (le_of_not_gt (fun h => (mono j i h).ne hij.symm))
        (le_of_not_gt (fun h => (mono i j h).ne hij)))
  let S := Finset.univ.image t
  have hS : S.card=D/M+1 := by simp [S,Finset.card_image_of_injective _ inj,I]
  obtain ⟨N,hN,hbound,hcard⟩ := ose_integral_chord_divisor_bound U hU hint a b c ha hb hc
    A B D hA hB hD ht₁ ht₂ ht₃ S (by
      intro n hn
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨x j,ht j,he j⟩)
  rw [hS] at hcard
  refine ⟨N,hN,hbound,?_⟩
  calc D < (D/M+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
       _ ≤ N.divisors.card*M := Nat.mul_le_mul_right _ hcard
       _ = _ := Nat.mul_comm _ _
