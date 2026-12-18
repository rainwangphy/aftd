import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.C

/-!
# op3950_volterra_cost

Topic: combinatorics   Node: 1264f955cc5c

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

Suppose PowerSweep.Data G a J Z holds, with q≥0 and (1−(1−a(t))²)f≤q or f≤0 at each t≥0. If the Gram matrix M kills the vector with entries wᵢG(uᵢ) for nonnegative times uᵢ, its weighted quadratic form after entrywise multiplication by f+qJ(min uᵢ uⱼ,max uᵢ uⱼ) is nonpositive.
-/

open Finset
namespace DualSweep
open PowerSweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

lemma endpoint (a W Z f q : ℝ) (ha : a<1) (h : 0<a ∨ a=0 ∧ W=0)
    (hq : 0 ≤ q) (cost : (1-(1-a)^2)*f ≤ q ∨ f ≤ 0) :
    f*W^2 ≤ q*store a W Z := by
  rcases h with p|⟨rfl,rfl⟩
  · have b : 0<1-a := sub_pos.mpr ha
    have s : 0 ≤ store a W Z := by unfold store; positivity
    have e : (a^2+2*a*(1-a))*store a W Z-W^2 =
        (2*a*(1-a)*Z-a*(W-a*Z))^2/(2*a*(1-a)) := by
      unfold store
      field_simp
      ring
    have n : 0≤(a^2+2*a*(1-a))*store a W Z-W^2 := by rw [e]; positivity

    rcases le_total f 0 with hf | hf
    · exact (mul_nonpos_of_nonpos_of_nonneg hf (sq_nonneg _)).trans (mul_nonneg hq s)
    have hc : (1-(1-a)^2)*f ≤ q := by
      rcases cost with c|c
      · exact c
      rw [le_antisymm c hf, mul_zero]
      exact hq
    nlinarith only [mul_nonneg hf n, mul_nonneg (sub_nonneg.mpr hc) s]
  simpa [store] using mul_nonneg hq (sq_nonneg Z)

lemma scalar {ι : Type} [Fintype ι] (G a : ℝ → ℝ)
    (J Z : ℝ → ℝ → ℝ) (h : PowerSweep.Data G a J Z)
    (f q : ℝ) (hq : 0 ≤ q) (hc : ∀ t, 0 ≤ t → (1-(1-a t)^2)*f ≤ q ∨ f ≤ 0)
    (v u : ι → ℝ) (hu : ∀ i, 0≤u i) (mom : ∑ i, v i*G (u i)=0) :
    (∑ i, ∑ j, v i*v j*(f+q*PowerSweep.ker J (u i) (u j))) ≤ 0 := by
  classical
  let t := ∑ i, u i
  have pt : 0≤t := sum_nonneg (fun i _ => hu i)
  have top (i : ι) (_ : i∈(univ:Finset ι)) : u i≤t :=
    single_le_sum (fun j _ => hu j) (mem_univ _)
  have b := PowerSweep.bound h v u hu univ t pt top
  have zero : PowerSweep.run G v u univ t=0 := by simp [PowerSweep.run,mom]
  have z : 0<a t ∨ a t=0 ∧ ∑ i, v i=0 := by
    rcases h.lower with l|⟨l,r⟩
    · exact Or.inl (l t pt)
    exact Or.inr ⟨by rw [l],by simpa [r] using mom⟩
  have c := endpoint _ _ (PowerSweep.acc Z v u univ t) f q (h.upper t pt) z hq (hc t pt)
  rw [PowerSweep.energy,zero,sub_zero,mul_zero,zero_mul,sub_zero] at b
  calc
    _ = f*(∑ i, v i)^2 + q*PowerSweep.bill J v u univ := by
      rw [sq,sum_mul_sum,PowerSweep.bill]
      simp_rw [mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ 0 := by linarith only [c,mul_nonpos_of_nonneg_of_nonpos hq b]

end DualSweep

open Polynomial Finset in
theorem op3950_volterra_cost {ι : Type} [Fintype ι] (G a : ℝ → ℝ)
    (J Z : ℝ → ℝ → ℝ) (h : PowerSweep.Data G a J Z)
    (f q : ℝ) (hq : 0 ≤ q) (hc : ∀ t, 0 ≤ t → (1-(1-a t)^2)*f ≤ q ∨ f ≤ 0)
    (w u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (M : ι → ι → ℝ)
    (gram : ∃ n : ℕ, ∃ A : Fin n → ι → ℝ, ∀ i j, M i j = ∑ l, A l i*A l j)
    (mom : ∀ j, ∑ i, w i*G (u i)*M i j=0) :
    (∑ i, ∑ j, w i*w j*M i j*(f+q*PowerSweep.ker J (u i) (u j))) ≤ 0 := by
  classical
  obtain ⟨n,A,hA⟩ := gram
  let v := fun l i => w i*A l i
  have swap (T : ι → ι → ℝ) :
      (∑ i, ∑ j, w i*w j*M i j*T i j) =
      ∑ l, ∑ i, ∑ j, v l i*v l j*T i j := by
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    apply sum_congr rfl
    intro j _
    rw [hA,mul_sum,sum_mul]
    apply sum_congr rfl
    intro l _
    unfold v
    ring
  let b := fun l => ∑ i, v l i*G (u i)
  have zero : ∑ l, (b l)^2 = 0 := by
    trans ∑ l, ∑ i, ∑ j, v l i*v l j*(G (u i)*G (u j))
    · apply sum_congr rfl
      intro l _
      unfold b
      rw [sq,sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [←swap (fun i j => G (u i)*G (u j)),sum_comm]
    apply sum_eq_zero
    intro j _
    trans (∑ i, w i*G (u i)*M i j)*(w j*G (u j))
    · rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [mom,zero_mul]
  rw [swap]
  apply sum_nonpos
  intro l hl
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (b k))).mp zero l hl
  exact DualSweep.scalar G a J Z h f q hq hc (v l) u hu (sq_eq_zero_iff.mp z)
