import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraGram
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.Op3583VolterraPointwise
import AFTD.Kb.Tcs.Op3583VolterraOuter
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op3583_volterra_count

Topic: combinatorics   Node: 57007be84840

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

Assume unit directions, positive radii and the vanishing weighted moments of all nonconstant modes. Suppose an angular sum with constant one and value D at one has Gram components on these directions, is nonnegative on the unit interval [−1,1], and remains nonnegative under outward radial transport with the exponential constant mode. Then the number of indices is at least D. At equality all radii coincide and the directions are pairwise distinct.
-/

open Polynomial Finset in
theorem op3583_volterra_count {ι : Type} [Fintype ι] [Nonempty ι] {d p D : ℕ}
    (hd : 2 ≤ d) (hp : 2 ≤ p) (hD : 0 < D)
    (H : ℕ → ℝ → ℝ) (b : ℕ → ℝ)
    (he : 1 + (∑ j ∈ range p, b j * H (p-j) 1) = (D:ℝ))
    (h : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + ∑ j ∈ range p, b j * H (p-j) z)
    (htr : ∀ z : ℝ, |z| ≤ 1 → ∀ x t : ℝ, 0 ≤ x → x ≤ t →
      0 ≤ Real.exp t/Real.exp x + ∑ j ∈ range p, b j * H (p-j) z *
        (op3583_radial_term d p j (Real.exp (t/p))/op3583_radial_term d p j (Real.exp (x/p))))
    (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (hg : ∀ j < p, ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i k,
      b j * H (p-j) (inner ℝ (v k) (v i)) = ∑ l, A l i * A l k)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j ((r i+(r i)⁻¹)/2) * H (p-j) (inner ℝ u (v i))) = 0) :
    D ≤ Fintype.card ι ∧
      (Fintype.card ι = D → (∀ i j, r i = r j) ∧ Function.Injective v) := by
  classical
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0<p)
  let w := fun i => (r i)^p
  let T := fun i => (r i+(r i)⁻¹)/2
  let u := fun i => p*Real.log (T i)
  let G := fun j (t : ℝ) => op3583_radial_term d p j (Real.exp (t/p))
  let m := fun j i k => b j * H (p-j) (inner ℝ (v k) (v i))
  let L := fun j i k => m j i k * (1+PowerSweep.ker (PowerSweep.inc (G j)) (u i) (u k))
  let P := fun i k => ((w i)^2+(w k)^2)/2+w i*w k*(∑ j ∈ range p, L j i k)
  have ht (i) : 1 ≤ T i := by
    have hi := hr i
    unfold T
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hu (i) : 0 ≤ u i := mul_nonneg pp.le (Real.log_nonneg (ht i))
  have pw (i) : 0 < w i := pow_pos (hr i) p
  have hg' (j) (hj : j<p) := op3583_volterra_radial d hd' p j hj
  have nneg (i k) : 0 ≤ PowerSweep.base (u i) (u k) + ∑ j ∈ range p, L j i k := by
    have z := abs_real_inner_le_norm (v k) (v i)
    rw [hv,hv,one_mul] at z
    have w' := op3583_volterra_pointwise p G (fun j _ => PowerSweep.radialContinuous _ _ _)
      (fun j hj => (hg' j hj).choose_spec.pg) (fun j => m j i k) (h _ z)
      (min (u i) (u k)) (max (u i) (u k)) (le_min (hu i) (hu k)) min_le_max
      (fun x hx xt => htr _ z x _ ((le_min (hu i) (hu k)).trans hx) xt)
    have c : PowerSweep.base (min (u i) (u k)) (max (u i) (u k)) =
        PowerSweep.base (u i) (u k) := by
      rcases le_total (u i) (u k) with l|l
      · rw [min_eq_left l,max_eq_right l]
      rw [min_eq_right l,max_eq_left l,PowerSweep.base,PowerSweep.base,add_comm]
    rw [c] at w'
    exact w'
  have hpp (i k) : 0 ≤ P i k ∧ (P i k = 0 → r i = r k) := by
    have a := mul_nonneg (mul_pos (pw i) (pw k)).le (nneg i k)
    rw [mul_add] at a
    unfold P
    by_cases e : r i = r k
    · refine ⟨?_,fun _ => e⟩
      have eu : u i = u k := by simp [u,T,e]
      have ew : w i = w k := by simp [w,e]
      have eb : PowerSweep.base (u i) (u k) = 1 := by
        rw [eu,PowerSweep.base,div_self (Real.exp_pos _).ne']
        norm_num
      rw [eb,ew] at a
      rw [ew]
      linarith only [a]
    have b' : w i*w k*PowerSweep.base (u i) (u k) < ((w i)^2+(w k)^2)/2 :=
      op3583_volterra_outer p (by omega) _ _ (hr i) (hr k) e
    constructor
    · linarith only [a,b']
    intro hz
    linarith only [a,b',hz]
  have diag (i) : P i i = (D:ℝ)*(w i)^2 := by
    have el (j) : L j i i = b j * H (p-j) 1 := by
      simp [L,m,PowerSweep.ker,PowerSweep.inc,PowerSweep.lag,hv]
    unfold P
    simp_rw [el]
    rw [←he]
    ring
  have mode (j) (hj : j∈range p) : (∑ i, ∑ k, w i*w k*L j i k) ≤ 0 := by
    obtain ⟨a,ha⟩ := hg' j (mem_range.mp hj)
    simp only [L,←mul_assoc]
    apply op3583_volterra_gram _ a _ _ ha w u hu (m j) (hg j (mem_range.mp hj))
    intro k
    trans b j*(∑ i, (r i)^p * op3583_radial_term d p j (T i) * H (p-j) (inner ℝ (v k) (v i)))
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have eq : Real.exp (u i/p) = T i := by
        rw [show u i/(p:ℝ) = Real.log (T i) by unfold u; field_simp,Real.exp_log (by linarith [ht i])]
      unfold m w
      rw [eq]
      ring
    rw [hm j (mem_range.mp hj) _ (hv k),mul_zero]
  let W := ∑ i, (w i)^2
  have pos : 0 < W := sum_pos (fun i _ => pow_pos (pw i) 2) univ_nonempty
  have total : (∑ i, ∑ k, P i k) ≤ (Fintype.card ι : ℝ)*W := by
    have a : (∑ i, ∑ k, w i*w k*(∑ j ∈ range p, L j i k)) ≤ 0 := by
      simp_rw [mul_sum]
      simp_rw [sum_comm (s := (univ:Finset ι)) (t := range p)]
      exact sum_nonpos mode
    have b' : (∑ i, ∑ k, ((w i)^2+(w k)^2)/2) = (Fintype.card ι : ℝ)*W := by
      simp_rw [←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
      unfold W
      ring
    simp only [P,sum_add_distrib,b']
    exact add_le_of_nonpos_right a
  have e : (∑ i, ∑ k ∈ univ.erase i, P i k) ≤
      ((Fintype.card ι:ℝ)-(D:ℝ))*W := by
    simp_rw [sum_erase_eq_sub (mem_univ _),diag]
    rw [sum_sub_distrib,←mul_sum,sub_mul]
    exact sub_le_sub total le_rfl
  have hnn (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ k ∈ univ.erase i, P i k :=
    sum_nonneg (fun k _ => (hpp i k).1)
  have hh := sum_nonneg hnn
  constructor
  · have z := sub_nonneg.mp (nonneg_of_mul_nonneg_left (hh.trans e) pos)
    exact_mod_cast z
  intro hcard
  rw [hcard,sub_self,zero_mul] at e
  have hoff (i k : ι) (hne : k ≠ i) : P i k = 0 := by
    have hi := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm e hh) i (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg (fun l _ => (hpp i l).1)).mp hi k (mem_erase.mpr ⟨hne,mem_univ _⟩)
  have heq (i k : ι) : r i = r k := by
    by_cases hik : k = i
    · rw [hik]
    exact (hpp i k).2 (hoff i k hik)
  refine ⟨heq,?_⟩
  intro i k hik
  by_contra hn
  have hz := hoff i k (Ne.symm hn)
  have hsame : P i k = P i i := by simp only [P,L,m,w,u,T,←hik,←heq i k]
  rw [hsame,diag] at hz
  exact (mul_pos (by positivity : (0:ℝ)<D) (pow_pos (pw i) 2)).ne' hz
