import AFTD.Prelude

/-!
# op4252_normalized_contact_limit

Topic: combinatorics   Node: 432880bdec9b

Provenance: helper lemma. OP-4252, IN-2597. Analytic step for the proposed two-mode contact rule below the dimension threshold in Hexagon 2612.00434v1, Theorem 1. The equations are hypotheses. See state/campaigns/spherical_design_lp_golden_ratio_transition.md.

For real c>0 suppose q,t,u,h,j,k,r,e,v tend respectively to 0,0,1,1,c−1,c,1,0,1 and q is eventually nonzero. Suppose eventually −3/2≤a≤0, 0≤z≤1 and, with T=1+qt and g=qh+y−z², the equations Ty+quz=1+a(1−z), ag=z(Ty−(1+qj)), qe+y(1+qk)−T²y²−a²g−qrz²=0 hold. Then 1+v(1−z)²/g tends to (c+sqrt(c²+4))/2. The variables apart from c are real sequences indexed by the naturals.
-/

open Filter Topology
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
namespace DesignWindow

lemma balance (q a z y t u h j k r e : ℝ) (nq : q ≠ 0)
    (node : (1+q*t)*y + q*u*z = 1 + a*(1-z))
    (mid : a*(q*h + y-z^2) = z*((1+q*t)*y - (1+q*j)))
    (last : q*e + y*(1+q*k) - (1+q*t)^2*y^2 - a^2*(q*h+y-z^2) - q*r*z^2 = 0) :
    e + y*k - (1+a)*t*y + u*(1+q*t)*y*z + (u-r)*z^2 + (1+a)*z*j + a*h = 0 := by
  apply mul_left_cancel₀ nq
  linear_combination last + (a+1)*mid + ((1+q*t)*y+z)*node

lemma root (c a z y : ℝ) (hc : 0 < c) (ha : a ∈ Set.Icc (-(3:ℝ)/2) 0)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ya : y = 1+a*(1-z))
    (first : a*(y-z^2) = z*(y-1))
    (second : y*c + y*z + (1+a)*z*(c-1) + a = 0) :
    y-z^2 ≠ 0 ∧ 1+(1-z)^2/(y-z^2) = (c+Real.sqrt (c^2+4))/2 := by
  have na : a ≠ 0 := by
    intro e
    rw [e] at ya second
    norm_num at ya
    rw [ya] at second
    nlinarith [hz.1]
  have yz : y = z := by
    apply mul_left_cancel₀ na
    linear_combination first + z*ya
  rw [yz] at ya second ⊢
  have ne : z ≠ 1 := by
    intro h
    rw [h] at second
    nlinarith [mul_le_mul_of_nonneg_right ha.1 hc.le]
  have aa : a = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm ne) : 1-z ≠ 0)
    linarith only [ya]
  rw [aa] at second
  have poly : z^2+c*z = 1 := by linarith only [second]
  have hp : 0 < z := hz.1.lt_of_ne (by intro h;rw [←h] at poly; norm_num at poly)
  have den : 0 < z-z^2 := by nlinarith [hz.2.lt_of_ne ne]
  have sq : Real.sqrt (c^2+4) = 2*z+c := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    linarith only [poly]
  refine ⟨den.ne',?_⟩
  rw [sq]
  rw [add_comm,←eq_sub_iff_add_eq,div_eq_iff den.ne']
  linear_combination (z-1)*poly
end DesignWindow

theorem op4252_normalized_contact_limit (c : ℝ) (hc : 0 < c)
    (q t u h j k r e v a z y : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 1)) (hh : Tendsto h atTop (𝓝 1))
    (hj : Tendsto j atTop (𝓝 (c-1))) (hk : Tendsto k atTop (𝓝 c))
    (hr : Tendsto r atTop (𝓝 1)) (he : Tendsto e atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 1))
    (sys : ∀ᶠ n in atTop, q n ≠ 0 ∧ a n ∈ Set.Icc (-(3:ℝ)/2) 0 ∧
      z n ∈ Set.Icc (0:ℝ) 1 ∧
      (1+q n*t n)*y n + q n*u n*z n = 1 + a n*(1-z n) ∧
      a n*(q n*h n + y n-z n^2) = z n*((1+q n*t n)*y n - (1+q n*j n)) ∧
      q n*e n + y n*(1+q n*k n) - (1+q n*t n)^2*y n^2 -
        a n^2*(q n*h n+y n-z n^2) - q n*r n*z n^2 = 0) :
    Tendsto (fun n => 1 + v n*(1-z n)^2/(q n*h n+y n-z n^2)) atTop
      (𝓝 ((c+Real.sqrt (c^2+4))/2)) := by
  apply tendsto_of_subseq_tendsto
  intro p hp
  let S := Set.Icc (-(3:ℝ)/2) 0 ×ˢ Set.Icc (0:ℝ) 1
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hit : ∀ᶠ l in atTop, (a (p l),z (p l)) ∈ S :=
    (hp.eventually sys).mono fun _ H => ⟨H.2.1,H.2.2.1⟩
  obtain ⟨⟨A,Z⟩,mem,φ,mono,lim⟩ := cs.tendsto_subseq' hit.frequently
  let m := p ∘ φ
  have hm := hp.comp mono.tendsto_atTop
  have ca : Tendsto (fun n => a (m n)) atTop (𝓝 A) := (continuous_fst.tendsto (A,Z)).comp lim
  have cz : Tendsto (fun n => z (m n)) atTop (𝓝 Z) := (continuous_snd.tendsto (A,Z)).comp lim
  have cq : Tendsto (fun n => q (m n)) atTop (𝓝 0) := hq.comp hm
  have ct : Tendsto (fun n => t (m n)) atTop (𝓝 0) := ht.comp hm
  have cu : Tendsto (fun n => u (m n)) atTop (𝓝 1) := hu.comp hm
  have ch : Tendsto (fun n => h (m n)) atTop (𝓝 1) := hh.comp hm
  have cj : Tendsto (fun n => j (m n)) atTop (𝓝 (c-1)) := hj.comp hm
  have ck : Tendsto (fun n => k (m n)) atTop (𝓝 c) := hk.comp hm
  have cr : Tendsto (fun n => r (m n)) atTop (𝓝 1) := hr.comp hm
  have ce : Tendsto (fun n => e (m n)) atTop (𝓝 0) := he.comp hm
  have cv : Tendsto (fun n => v (m n)) atTop (𝓝 1) := hv.comp hm
  have ss : ∀ᶠ i in atTop, q (m i) ≠ 0 ∧ a (m i) ∈ Set.Icc (-(3:ℝ)/2) 0 ∧
      z (m i) ∈ Set.Icc (0:ℝ) 1 ∧
      (1+q (m i)*t (m i))*y (m i) + q (m i)*u (m i)*z (m i) = 1 + a (m i)*(1-z (m i)) ∧
      a (m i)*(q (m i)*h (m i) + y (m i)-z (m i)^2) =
        z (m i)*((1+q (m i)*t (m i))*y (m i) - (1+q (m i)*j (m i))) ∧
      q (m i)*e (m i) + y (m i)*(1+q (m i)*k (m i)) - (1+q (m i)*t (m i))^2*y (m i)^2 -
        a (m i)^2*(q (m i)*h (m i)+y (m i)-z (m i)^2) - q (m i)*r (m i)*z (m i)^2 = 0 :=
    hm.eventually sys
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  let Y := 1+A*(1-Z)
  have T : Tendsto (fun n => 1+q (m n)*t (m n)) atTop (𝓝 1) := by
    simpa using one.add (cq.mul ct)
  have cy : Tendsto (fun n => y (m n)) atTop (𝓝 Y) := by
    have div := ((one.add (ca.mul (one.sub cz))).sub ((cq.mul cu).mul cz)).div T one_ne_zero
    have eq : ∀ᶠ n in atTop, (1+a (m n)*(1-z (m n))-q (m n)*u (m n)*z (m n)) /
        (1+q (m n)*t (m n)) = y (m n) := by
      filter_upwards [ss,T.eventually_ne one_ne_zero] with i H hn
      apply (div_eq_iff hn).mpr
      linarith only [H.2.2.2.1]
    simpa [Y] using div.congr' eq
  have cg : Tendsto (fun n => q (m n)*h (m n)+y (m n)-z (m n)^2) atTop (𝓝 (Y-Z^2)) := by
    simpa using ((cq.mul ch).add cy).sub (cz.pow 2)
  have first : A*(Y-Z^2)=Z*(Y-1) := by
    have v1 := ca.mul cg
    have v2 := cz.mul ((T.mul cy).sub (one.add (cq.mul cj)))
    simpa using tendsto_nhds_unique_of_eventuallyEq v1 v2 (ss.mono fun i H => H.2.2.2.2.1)
  have second : Y*c+Y*Z+(1+A)*Z*(c-1)+A=0 := by
    have bal := (((((ce.add (cy.mul ck)).sub (((one.add ca).mul ct).mul cy)).add
       (((cu.mul T).mul cy).mul cz)).add ((cu.sub cr).mul (cz.pow 2))).add
       (((one.add ca).mul cz).mul cj)).add (ca.mul ch)
    have eq := tendsto_nhds_unique_of_eventuallyEq bal (tendsto_const_nhds (x:=(0:ℝ)))
      (ss.mono fun i H => DesignWindow.balance _ _ _ _ _ _ _ _ _ _ _ H.1 H.2.2.2.1
        H.2.2.2.2.1 H.2.2.2.2.2)
    simpa using eq
  obtain ⟨non,sol⟩ := DesignWindow.root c A Z Y hc mem.1 mem.2 rfl first second
  refine ⟨φ,?_⟩
  rw [← sol]
  simpa [m,Function.comp_def] using one.add ((cv.mul ((one.sub cz).pow 2)).div cg non)
