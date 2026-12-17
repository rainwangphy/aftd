import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.ConstantDistancePotentialOfAngularLadder
import AFTD.Kb.Tcs.Op3583VolterraCount
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3583MomentsAtEqualRadii
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583PositiveTransport
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# constant_distance_potential_fisher_rigidity

Topic: combinatorics   Node: 00addd51ab6a

Provenance: original. Related work: Tirasan Khandhawit, Constant distance potentials, cross-polytopes and tight spherical 5-designs, arXiv:2612.17520, Conjecture 4.3. The spherical design condition is given by the unit-sphere directional moments through degree p.

Let d,p,N be natural numbers with d,p at least two. For N indexed points a_i in Euclidean real d-space, repetitions allowed, a center c and a positive real R, assume at least one a_i differs from c and the sum of the (2p)-th powers of the distances from x to a_i is constant as x varies over the sphere of center c and radius R. Then the number of indices with a_i different from c is at least spherical_design_fisher_number d p. If N equals this number D(d,p) defined by spherical_design_fisher_number, the points a_i are pairwise distinct and there exists a common distance r>0 of every a_i from c. For this r, for every j from 1 through p and every unit vector u, the sum over i of the j-th powers of the inner products of u with (a_i−c)/r equals zero for odd j and N times the product of (2t+1)/(d+2t) over t=0,...,j/2−1 for even j. This is the tight spherical p-design moment condition.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4500
open Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
lemma PowerSweep.off {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hdim : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u)
    (b : ℕ → ℝ)
    (heq : 1 + (∑ j ∈ range p, b j * H (p-j) 1) = (D:ℝ))
    (hh : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * H (p-j) z)
    (htr : ∀ z : ℝ, |z| ≤ 1 → ∀ x t : ℝ, 0 ≤ x → x ≤ t →
      0 ≤ Real.exp t/Real.exp x + ∑ j ∈ range p, b j * H (p-j) z *
        (op3583_radial_term d p j (Real.exp (t/p))/op3583_radial_term d p j (Real.exp (x/p))))
    (hg : ∀ {ι : Type} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → ∀ j < p, ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k,
      b j * H (p-j) (inner ℝ (v k) (v i)) = ∑ l, A l i * A l k)
    (a : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∀ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ Fintype.card ι ∧
    (Fintype.card ι = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  let ρ := fun i => ‖a i - c‖
  let r := fun i => ρ i/R
  let v := fun i => (ρ i)⁻¹ • (a i-c)
  let t := fun i => (r i + (r i)⁻¹)/2
  have hd i : 0 < ρ i := norm_pos_iff.mpr (sub_ne_zero.mpr (ha i))
  have hr i : 0 < r i := div_pos (hd i) hR
  have hv i : ‖v i‖ = 1 := by
    have hi := hd i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hi.ne'
  have hnorm (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (i : ι) :
      ‖c + R • u - a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (v i))) := by
    rw [show c+R • u-a i = R • u-(a i-c) by abel,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg hR.le,hu,real_inner_smul_left]
    change (R*1)^2 - 2*(R*inner ℝ u (a i-c)) + (ρ i)^2 = _
    dsimp only [t,r,v]
    rw [real_inner_smul_right]
    have hi := hd i
    field_simp
    ring
  obtain ⟨K,hK⟩ := hconst
  have hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * (t i - inner ℝ u (v i))^p) = C := by
    refine ⟨K/(2*R^2)^p,fun u hu => ?_⟩
    have hru : ‖c+R • u-c‖ = R := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hu,mul_one]
    apply (eq_div_iff (by positivity)).2
    rw [← hK _ hru,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pow_mul,hnorm u hu]
    simp only [mul_pow]
    ring
  have ht i : 1 ≤ t i := by
    have hi := hr i
    unfold t
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hdim
  have hex (m) (hm : m ≤ p) := hexp m hm 1 le_rfl
  have hm := op3583_all_degree_moments hdim H h0 hact (hexp p le_rfl) v hv r t ht hc
  obtain ⟨hbound,he⟩ := op3583_volterra_count hdim hp hD H b heq hh htr v hv (hg _ hv) r hr hm
  refine ⟨hbound,fun heq => ?_⟩
  obtain ⟨hreq,hiv⟩ := he heq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ i : ρ i = ρ i₀ := (div_left_inj' hR.ne').mp (hreq i i₀)
  refine ⟨fun i j hij => hiv (by simp only [v,ρ,hij]),ρ i₀,hd i₀,hρ,?_⟩
  have hc' (j) (hj : j < p) (u) (hu : ‖u‖ = 1) :
      (∑ i, H (p-j) (inner ℝ u (v i))) = 0 := by
    have hco := mul_pos (pow_pos (hr i₀) p)
      (op3583_radial_term_pos hd' hj.le (ht i₀))
    apply mul_left_cancel₀ hco.ne'
    rw [mul_zero,mul_sum]
    refine Eq.trans ?_ (hm j hj u hu)
    apply sum_congr rfl
    intro i _
    dsimp only [t]
    rw [hreq i i₀]
  have hdsg := op3583_moments_at_equal_radii hdim H h0 hex v hv hc'
  have hveq : v = fun i => (ρ i₀)⁻¹ • (a i-c) := by
    funext i
    dsimp only [v]
    rw [hρ i]
  rw [hveq] at hdsg
  exact hdsg
open Polynomial Finset in
theorem DistanceAux.ConstantDistancePotentialOfPositiveTransport (d p D N : ℕ)
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u)
    (b : ℕ → ℝ)
    (heq : 1 + (∑ j ∈ range p, b j * H (p-j) 1) = (D:ℝ))
    (hh : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * H (p-j) z)
    (htr : ∀ z : ℝ, |z| ≤ 1 → ∀ x t : ℝ, 0 ≤ x → x ≤ t →
      0 ≤ Real.exp t/Real.exp x + ∑ j ∈ range p, b j * H (p-j) z *
        (op3583_radial_term d p j (Real.exp (t/p))/op3583_radial_term d p j (Real.exp (x/p))))
    (hg : ∀ {ι : Type} [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → ∀ j < p, ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k,
      b j * H (p-j) (inner ℝ (v k) (v i)) = ∑ l, A l i * A l k)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    D ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = D → Function.Injective a ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i, ‖a i - c‖ = b) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((b⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d:ℝ)+2*(l : ℝ))) else 0) := by
  classical
  let P := fun i => a i ≠ c
  obtain ⟨i₀,hi₀⟩ := ha
  let : Nonempty (Subtype P) := ⟨⟨i₀,hi₀⟩⟩
  have hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x-c‖ = R →
      (∑ i : Subtype P, ‖x - a i‖^(2*p)) = K := by
    obtain ⟨K,hK⟩ := hconst
    refine ⟨K-∑ _i : {i // ¬ P i}, R^(2*p),fun x hx => ?_⟩
    rw [eq_sub_iff_add_eq,← hK x hx,← Fintype.sum_subtype_add_sum_subtype P]
    congr 1
    apply sum_congr rfl
    intro i _
    have hi : a i = c := by simpa [P] using i.property
    rw [hi,hx]
  have hb := (PowerSweep.off hd hp hD H h0 hact hexp b heq hh htr (@hg) (fun i : Subtype P => a i) c R hR
    (fun i => i.property) hc).1
  have hn : D ≤ {i : Fin N | a i ≠ c}.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact hb
  refine ⟨hn,fun hN => ?_⟩
  let : Nonempty (Fin N) := ⟨i₀⟩
  have he : ∀ i, a i ≠ c := by
    rw [Set.ncard_eq_toFinset_card'] at hn
    have hs := eq_univ_of_card {i : Fin N | a i ≠ c}.toFinset
      (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; omega))
    intro i
    have hi : i ∈ {i : Fin N | a i ≠ c}.toFinset := by rw [hs]; exact mem_univ _
    simpa using hi
  simpa only [Fintype.card_fin] using
    (PowerSweep.off hd hp hD H h0 hact hexp b heq hh htr (@hg) a c R hR he hconst).2 (by rw [Fintype.card_fin,hN])

theorem DistanceAux.SphericalDesignFisherNumberPos (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) :
    0 < spherical_design_fisher_number d p  := by
  have t := Nat.choose_pos (show p/2 ≤ d+p/2-1 by omega)
  unfold spherical_design_fisher_number
  dsimp only
  split
  · exact Nat.add_pos_left t _
  exact Nat.mul_pos (by decide) t

theorem constant_distance_potential_fisher_rigidity (d p N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ (2*p)) = K) :
    spherical_design_fisher_number d p ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = spherical_design_fisher_number d p → Function.Injective a ∧
      ∃ r : ℝ, 0 < r ∧ (∀ i, ‖a i - c‖ = r) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ p → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((r⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ t ∈ Finset.range (j/2),
              ((2*(t : ℝ)+1) / ((d : ℝ)+2*(t : ℝ))) else 0) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨H,h0,hact,hexp⟩ := op3583_all_degree_expansion d hd' p
  obtain ⟨b,hb,h,hg⟩ := op3583_fisher_gram d p hd hp H h0 hact hexp
  have ht := op3583_positive_transport d p hd hp H h0 hact hexp b h
  exact DistanceAux.ConstantDistancePotentialOfPositiveTransport d p _ N hd hp
    (DistanceAux.SphericalDesignFisherNumberPos d p hd hp) H h0 hact hexp b hb h ht (@hg) a c R hR ha hconst
