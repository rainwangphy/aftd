import AFTD.Prelude
import AFTD.Kb.Tcs.OseOneStrongChordDistanceIdentity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_integral_chord_divisor_bound

Topic: algorithms   Node: 189a45d13321

Provenance: helper lemma. OP-1304, arXiv:2611.08546, sections 2–4. Related integral-point geometry: arXiv:2606.26311. The hypotheses permit a different Euclidean realization for each probe.

In an integer-distance metric, fix three terminals in a one-strongly Euclidean set with nondegenerate integer side lengths A,B,D. The cardinality of any finite collection of distinct realized geodesic layers on the D side is bounded by the number of divisors of one positive integer N at most 4D²A².
-/

namespace OSEIntegral
private theorem chord_layer_eq {X : Type*} [MetricSpace X] {U : Set X} (hU : IsOneStronglyEuclidean U)
    (a b c x : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (he : dist a b = dist a x + dist b x) :
    dist c a ^ 2 * dist b x + dist c b ^ 2 * dist a x =
      dist a b * (dist c x ^ 2 + dist a x * dist b x) := by
  by_cases hax : a = x
  · subst x; simp [dist_comm,mul_comm]
  by_cases hbx : b = x
  · subst x; simp [mul_comm]
  exact ose_one_strong_chord_distance_identity hU x c a b x (Or.inl hc) (Or.inl ha)
    (Or.inl hb) (Or.inr rfl) (dist_pos.mpr hax) (dist_pos.mpr hbx) he

private theorem factors (a b d t h : ℤ) (hd : 0 < d) (hh : 0 ≤ h)
    (ht₁ : a+b>d) (ht₂ : a+d>b) (ht₃ : b+d>a)
    (heq : a^2*(d-t)+b^2*t = d*(h^2 + t*(d-t))) :
    let P := d^2+a^2-b^2
    let N := 4*d^2*a^2-P^2
    ∃ l r : ℕ, l*r = N.toNat ∧ 0<l ∧ (r:ℤ)-l = 4*d*t-2*P := by
  intro P N
  let l := 2*d*h - (2*d*t-P)
  let r := 2*d*h + (2*d*t-P)
  have hN : 0 < N := by
    have hp := mul_pos (mul_pos (mul_pos (show 0<a+b+d by omega) (show 0<a+b-d by omega))
      (show 0<a+d-b by omega)) (show 0<b+d-a by omega)
    dsimp [N,P]; linarith only [hp]
  have hmul : l*r = N := by
    dsimp [l,r,N,P]
    linear_combination -4*d*heq
  have hpos : 0<l ∧ 0<r := by
    rcases mul_pos_iff.mp (show 0 < l*r by rw [hmul]; exact hN) with h|h
    · exact h
    · have hsum : 0 ≤ l+r := by dsimp [l,r]; linarith [mul_nonneg hd.le hh]
      omega
  refine ⟨l.toNat,r.toNat,?_,by omega,?_⟩
  · rw [←Int.toNat_mul hpos.1.le hpos.2.le,hmul]
  · rw [Int.toNat_of_nonneg hpos.1.le,Int.toNat_of_nonneg hpos.2.le]
    dsimp [r,l]; ring
end OSEIntegral

theorem ose_integral_chord_divisor_bound {X : Type*} [MetricSpace X]
    (U : Set X) (hU : IsOneStronglyEuclidean U) (hint : ∀ x y : X, ∃ n : ℕ, dist x y = n)
    (a b c : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (A B D : ℕ) (hA : dist c a = A) (hB : dist c b = B) (hD : dist a b = D)
    (ht₁ : D < A+B) (ht₂ : B < A+D) (ht₃ : A < B+D)
    (s : Finset ℕ) (hs : ∀ t ∈ s, ∃ x : X, dist a x = t ∧ dist a b = dist a x + dist b x) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 4*D^2*A^2 ∧ s.card ≤ N.divisors.card := by
  classical
  let P : ℤ := (D:ℤ)^2+(A:ℤ)^2-(B:ℤ)^2
  let N : ℤ := 4*(D:ℤ)^2*(A:ℤ)^2-P^2
  have t₁ : (D:ℤ)<A+B := by exact_mod_cast ht₁
  have t₂ : (B:ℤ)<A+D := by exact_mod_cast ht₂
  have t₃ : (A:ℤ)<B+D := by exact_mod_cast ht₃
  have hDpos : 0<(D:ℤ) := by omega
  have hN : 0<N := by
    have hp := mul_pos (mul_pos (mul_pos (show 0<(A:ℤ)+B+D by omega) (show 0<(A:ℤ)+B-D by omega))
      (show 0<(A:ℤ)+D-B by omega)) (show 0<(B:ℤ)+D-A by omega)
    dsimp [N,P]; linarith only [hp]
  have hspec (t : s) : ∃ l r : ℕ, l*r = N.toNat ∧ 0<l ∧ (r:ℤ)-l = 4*(D:ℤ)*t.val-2*P := by
    obtain ⟨x,htx,hseg⟩ := hs t t.property
    obtain ⟨h,hh⟩ := hint c x
    have he := OSEIntegral.chord_layer_eq hU a b c x ha hb hc hseg
    rw [hD,htx] at hseg
    rw [htx,hA,hB,hD,hh,show dist b x = D - (t.val:ℝ) by linarith only [hseg]] at he
    apply OSEIntegral.factors _ _ _ _ _ hDpos (Int.natCast_nonneg h) t₁ t₂ t₃
    exact_mod_cast he
  choose l r hm hl hdif using hspec
  have hNnat : 0<N.toNat := by omega
  let code (t : s) : N.toNat.divisors :=
    ⟨l t,Nat.mem_divisors.mpr ⟨⟨r t,(hm t).symm⟩,hNnat.ne'⟩⟩
  have inj : Function.Injective code := by
    intro t u he
    have hl' : l t = l u := congrArg Subtype.val he
    have hr' : r t = r u := by
      have hmul := (hm t).trans (hm u).symm
      rw [← hl'] at hmul
      exact Nat.eq_of_mul_eq_mul_left (hl t) hmul
    have h := hdif t
    rw [hl',hr', hdif u] at h
    apply Subtype.ext
    have heq : (4*(D:ℤ))*u.val = (4*(D:ℤ))*t.val := by omega
    have : (u.val:ℤ) = t.val := mul_left_cancel₀ (by positivity : 4*(D:ℤ) ≠ 0) heq
    omega
  refine ⟨N.toNat,hNnat,?_,by simpa using Fintype.card_le_of_injective code inj⟩
  have hle : N ≤ 4*(D:ℤ)^2*(A:ℤ)^2 := sub_le_self _ (sq_nonneg P)
  have hcN : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN.le
  rw [←hcN] at hle
  exact_mod_cast hle
