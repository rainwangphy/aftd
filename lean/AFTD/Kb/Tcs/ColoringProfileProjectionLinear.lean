import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_projection_linear

Topic: information   Node: 9639fcd3810c

Provenance: original. Related work: OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Retain the all-query, forward and reverse inequalities after projecting onto three rows. Linearize without discarding the products of charges in the opposite classes. Decrease the mixed term by the sum of the xᵢyᵢ and the third cumulant by the sum of the xᵢCᵢ, flooring both at zero. The reduced quantities obey linear caps and any violating first zero still violates the objective bound. Compare experiments 89961, 90012, 90024 and 90031, with tools coloring_linear_prices and rational_simplex_nonnegative.

Let F be a finite family of rows on Fin n, let R,S,T be any rows and let r be a covered-graph independence radius after inserting R,S,T into F. Assume 0<z≤1/2 and ColoringProjection.Budget z F E. Length means cardinality times z. Looking only at R,S,T, let pᵢ be the length in just row i, bᵢ in the other two only, and h in all three. Suppose pᵢ+E<1 for each i. Write dᵢ=1−pᵢ, ε=1−z. Assume the following linear program has objective bounded above by d₁d₂d₃−Σ dᵢbᵢ−h for every feasible point. The twelve variables xᵢ,yᵢ,Cᵢ,e,U,K for i=1,2,3 are nonnegative. If pᵢ,bᵢ,h vanish then xᵢ,yᵢ,e respectively vanish. Require e+Σ(xᵢ+yᵢ)≤E, U≤Σ(bᵢpᵢ+bᵢxᵢ+pᵢyᵢ), and for cyclic i,j,k require Cᵢ≤pⱼpₖ+(pₖ+E/4)xⱼ+(pⱼ+E/4)xₖ, K≤pⱼCⱼ+pₖCₖ, Cⱼ+Cₖ+U+K≤ε(E−e−xᵢ−yⱼ−yₖ), Cⱼ+Cₖ+U≤ε(E−e−yᵢ−xⱼ−xₖ). If 3z≤1 also require ε(Cⱼ+Cₖ+U)+K≤ε²(E−e−xᵢ−yⱼ−yₖ) for all cyclic triples. The objective is e+U+K+Σ[dᵢ(yᵢ+Cᵢ)+(dⱼdₖ−bᵢ)xᵢ]. Then z≤r.
-/

namespace ColoringDiff
open ColoringProjection Finset
noncomputable section
variable {z E : ℝ}
lemma first_order {a b c x y w : ℝ}
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : w ≤ c)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (wn : 0 ≤ w) :
    a*b*c-(x*b*c+y*a*c+w*a*b) ≤ (a-x)*(b-y)*(c-w) := by
  linarith only [mul_nonneg (mul_nonneg xn yn) (sub_nonneg.mpr cn),
    mul_nonneg (mul_nonneg xn bn) wn,mul_nonneg (mul_nonneg an yn) wn]

lemma price_one {p a x y C d e b u z δ : ℝ} (xn : 0 ≤ x) (yn : 0 ≤ y)
    (cn : 0 ≤ C) (un : 0 ≤ u) (low : d*e-b ≤ z+(1-z)*u+δ)
    (up : u ≤ p) (zp : 0 ≤ z) (eq : a = 1-p) :
    (a-x)*(b+y+C) - a*b + x*d*e ≤
    δ*x + (z+(1-z)*u)*x + (1-(1-z)*u)*y + (1-u)*C := by
  subst a
  linarith only [mul_le_mul_of_nonneg_right low xn,mul_le_mul_of_nonneg_right up yn,
    mul_le_mul_of_nonneg_right up cn,mul_nonneg (mul_nonneg zp un) yn,
    mul_nonneg xn yn,mul_nonneg xn cn]


set_option maxHeartbeats 1200000 in
lemma price_sum {p₁ p₂ p₃ b₁ b₂ b₃ h u₁ u₂ u₃ x₁ x₂ x₃ y₁ y₂ y₃ C₁ C₂ C₃ Z δ : ℝ}
    (zp : 0 ≤ z) (dn : 0 ≤ δ)
    (x1 : 0 ≤ x₁) (x2 : 0 ≤ x₂) (x3 : 0 ≤ x₃)
    (y1 : 0 ≤ y₁) (y2 : 0 ≤ y₂) (y3 : 0 ≤ y₃)
    (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (c3 : 0 ≤ C₃)
    (p1 : p₁ ≤ 1) (p2 : p₂ ≤ 1) (p3 : p₃+x₃ ≤ 1)
    (U1 : 0 ≤ u₁ ∧ u₁ ≤ p₁ ∧ (1-p₂)*(1-p₃)-b₁ ≤ z+(1-z)*u₁+δ)
    (U2 : 0 ≤ u₂ ∧ u₂ ≤ p₂ ∧ (1-p₁)*(1-p₃)-b₂ ≤ z+(1-z)*u₂+δ)
    (U3 : 0 ≤ u₃ ∧ u₃ ≤ p₃ ∧ (1-p₁)*(1-p₂)-b₃ ≤ z+(1-z)*u₃+δ)
    (slack : E+δ*E ≤ (1-p₁)*(1-p₂)*(1-p₃) -
      (1-p₁)*b₁-(1-p₂)*b₂-(1-p₃)*b₃-h)
    (xx : x₁+x₂+x₃ ≤ E)
    (pay : Z + ((z+(1-z)*u₁)*x₁ + (1-(1-z)*u₁)*y₁ + (1-u₁)*C₁) +
      ((z+(1-z)*u₂)*x₂ + (1-(1-z)*u₂)*y₂ + (1-u₂)*C₂) +
      ((z+(1-z)*u₃)*x₃ + (1-(1-z)*u₃)*y₃ + (1-u₃)*C₃) ≤ E) :
    (1-p₁-x₁)*(b₁+y₁+C₁) + (1-p₂-x₂)*(b₂+y₂+C₂) +
      (1-p₃-x₃)*(b₃+y₃+C₃) + (h+Z) ≤ (1-p₁-x₁)*(1-p₂-x₂)*(1-p₃-x₃) := by
  have a := price_one x1 y1 c1 U1.1 U1.2.2 U1.2.1 zp rfl
  have b := price_one x2 y2 c2 U2.1 U2.2.2 U2.2.1 zp rfl
  have c := price_one x3 y3 c3 U3.1 U3.2.2 U3.2.1 zp rfl
  have d := first_order (sub_nonneg.mpr p1) (sub_nonneg.mpr p2)
    (show x₃ ≤ 1-p₃ by linarith only [p3]) x1 x2 x3
  linarith only [a,b,c,d,slack,mul_le_mul_of_nonneg_left xx dn,pay]


lemma combine {x y w a b c i j k U u v l : ℝ}
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (l0 : 0 ≤ l) (sum : u + v + l = 1)
    (a1 : j+k+U+(x+b+c)+z*(a+y+w) ≤ E)
    (a2 : i+k+U+(y+a+c)+z*(b+x+w) ≤ E)
    (a3 : i+j+U+(w+a+b)+z*(c+x+y) ≤ E) :
    U + ((z+(1-z)*u)*x + (1-(1-z)*u)*a + (1-u)*i) +
      ((z+(1-z)*v)*y + (1-(1-z)*v)*b + (1-v)*j) +
      ((z+(1-z)*l)*w + (1-(1-z)*l)*c + (1-l)*k) ≤ E := by
  linarith only [mul_le_mul_of_nonneg_left a1 u0,mul_le_mul_of_nonneg_left a2 v0,
    mul_le_mul_of_nonneg_left a3 l0,
    congrArg (fun r => r*(E-i-j-k-U-z*(x+y+w)-a-b-c)) sum]


end
end ColoringDiff
open ColoringProjection ColoringDiff Finset in
set_option maxHeartbeats 3000000 in
theorem coloring_profile_projection_prices {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r δ u₁ u₂ u₃ : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (zl : 2*z ≤ 1) (bd : Budget z F E)
    (dn : 0 ≤ δ) (us : u₁+u₂+u₃=1) :
    let p₁ := ((solo R S T).card:ℝ)*z
    let p₂ := ((solo S R T).card:ℝ)*z
    let p₃ := ((solo T R S).card:ℝ)*z
    let b₁ := ((pair R S T).card:ℝ)*z
    let b₂ := ((pair S R T).card:ℝ)*z
    let b₃ := ((pair T R S).card:ℝ)*z
    let h := ((core R S T).card:ℝ)*z
    p₁ + E < 1 → p₂ + E < 1 → p₃ + E < 1 →
    (0 ≤ u₁ ∧ u₁ ≤ p₁ ∧ (1-p₂)*(1-p₃)-b₁ ≤ z+(1-z)*u₁+δ) →
    (0 ≤ u₂ ∧ u₂ ≤ p₂ ∧ (1-p₁)*(1-p₃)-b₂ ≤ z+(1-z)*u₂+δ) →
    (0 ≤ u₃ ∧ u₃ ≤ p₃ ∧ (1-p₁)*(1-p₂)-b₃ ≤ z+(1-z)*u₃+δ) →
    E+δ*E ≤ (1-p₁)*(1-p₂)*(1-p₃) -
      (1-p₁)*b₁-(1-p₂)*b₂-(1-p₃)*b₃-h → z ≤ r := by
  intro p₁ p₂ p₃ b₁ b₂ b₃ h p1 p2 p3 U1 U2 U3 slack
  by_contra! small
  obtain ⟨x,y,w,a,b,c,i,j,k,e,t,k3,x1,x2,x3,y1,y2,y3,c1,c2,c3,en,tn,kn,_,_,_,_,_,_,_,
    _,_,_,_,all,bnd1,bnd2,bnd3,_,_,_,_,_,_,_,lt⟩ :=
    coloring_profile_projection_cuts hr zp zl bd small p1 p2 p3
  have pay := combine (z := z) (E := E) (U := e+t+k3)
    (x := x) (y := y) (w := w) (a := a) (b := b) (c := c) (i := i) (j := j) (k := k)
    U1.1 U2.1 U3.1 us (by linarith only [bnd1,mul_le_mul_of_nonneg_left all zp.le])
      (by linarith only [bnd2,mul_le_mul_of_nonneg_left all zp.le])
      (by linarith only [bnd3,mul_le_mul_of_nonneg_left all zp.le])
  have xx : x+y+w ≤ E := by linarith only [all,en,y1,y2,y3]
  have ub := price_sum zp.le dn x1 x2 x3 y1 y2 y3 c1 c2 c3 (by linarith only [p1,xx,x1,x2,x3])
    (by linarith only [p2,xx,x1,x2,x3]) (by linarith only [p3,xx,x1,x2]) U1 U2 U3 slack xx pay
  rw [add_assoc h e t,add_assoc h (e+t) k3] at lt
  exact lt.not_ge ub
namespace ColoringDiff
noncomputable section

lemma product_cap {x y E p q : ℝ} (xn : 0 ≤ x) (yn : 0 ≤ y) (bound : x + y ≤ E) :
    (p+x)*(q+y) ≤ p*q + (q+E/4)*x + (p+E/4)*y := by
  linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_right bound (add_nonneg xn yn)]

lemma trim_cap {c d x y a b : ℝ}
    (xn : 0 ≤ x) (yn : 0 ≤ y) (an : 0 ≤ a) (bn : 0 ≤ b)
    (bound : c-d ≤ a*x+b*y) :
    max 0 (c-d) ≤ a*x+b*y :=
  max_le (add_nonneg (mul_nonneg an xn) (mul_nonneg bn yn)) bound

end
end ColoringDiff

open ColoringProjection ColoringDiff Finset in
set_option maxHeartbeats 3000000 in
theorem coloring_profile_projection_linear {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (zl : 2*z ≤ 1) (bd : Budget z F E) :
    let p₁ := ((solo R S T).card:ℝ)*z
    let p₂ := ((solo S R T).card:ℝ)*z
    let p₃ := ((solo T R S).card:ℝ)*z
    let b₁ := ((pair R S T).card:ℝ)*z
    let b₂ := ((pair S R T).card:ℝ)*z
    let b₃ := ((pair T R S).card:ℝ)*z
    let h := ((core R S T).card:ℝ)*z
    p₁ + E < 1 → p₂ + E < 1 → p₃ + E < 1 →

    (∀ x₁ x₂ x₃ y₁ y₂ y₃ C₁ C₂ C₃ e U K : ℝ,
      0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → 0 ≤ y₁ → 0 ≤ y₂ → 0 ≤ y₃ →
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ e → 0 ≤ U → 0 ≤ K →
      (p₁ = 0 → x₁ = 0) → (p₂ = 0 → x₂ = 0) → (p₃ = 0 → x₃ = 0) →
      (b₁ = 0 → y₁ = 0) → (b₂ = 0 → y₂ = 0) → (b₃ = 0 → y₃ = 0) →
      (h = 0 → e = 0) →
      C₁ ≤ p₂*p₃ + (p₃+E/4)*x₂ + (p₂+E/4)*x₃ →
      C₂ ≤ p₁*p₃ + (p₃+E/4)*x₁ + (p₁+E/4)*x₃ →
      C₃ ≤ p₁*p₂ + (p₂+E/4)*x₁ + (p₁+E/4)*x₂ →
      U ≤ (b₁*p₁+b₂*p₂+b₃*p₃) + (b₁*x₁+b₂*x₂+b₃*x₃) + (p₁*y₁+p₂*y₂+p₃*y₃) →
      e+x₁+x₂+x₃+y₁+y₂+y₃ ≤ E →
      C₂+C₃+U+K ≤ (1-z)*(E-e-x₁-y₂-y₃) →
      C₁+C₃+U+K ≤ (1-z)*(E-e-x₂-y₁-y₃) →
      C₁+C₂+U+K ≤ (1-z)*(E-e-x₃-y₁-y₂) →
      C₂+C₃+U ≤ (1-z)*(E-e-y₁-x₂-x₃) →
      C₁+C₃+U ≤ (1-z)*(E-e-y₂-x₁-x₃) →
      C₁+C₂+U ≤ (1-z)*(E-e-y₃-x₁-x₂) →
      (3*z ≤ 1 →
        (1-z)*(C₂+C₃+U)+K ≤ (1-z)^2*(E-e-x₁-y₂-y₃) ∧
        (1-z)*(C₁+C₃+U)+K ≤ (1-z)^2*(E-e-x₂-y₁-y₃) ∧
        (1-z)*(C₁+C₂+U)+K ≤ (1-z)^2*(E-e-x₃-y₁-y₂)) →
      K ≤ p₂*C₂+p₃*C₃ → K ≤ p₁*C₁+p₃*C₃ → K ≤ p₁*C₁+p₂*C₂ →
      e+U+K + (1-p₁)*(y₁+C₁) + (1-p₂)*(y₂+C₂) + (1-p₃)*(y₃+C₃) +
        ((1-p₂)*(1-p₃)-b₁)*x₁ + ((1-p₁)*(1-p₃)-b₂)*x₂ + ((1-p₁)*(1-p₂)-b₃)*x₃ ≤
      (1-p₁)*(1-p₂)*(1-p₃) - (1-p₁)*b₁ - (1-p₂)*b₂ - (1-p₃)*b₃ - h) → z ≤ r := by
  intro p₁ p₂ p₃ b₁ b₂ b₃ h p1 p2 p3 test
  by_contra! small
  obtain ⟨x,y,w,a,b,c,i,j,k,e,t,l,x1,x2,x3,y1,y2,y3,c1,c2,c3,en,tn,kn,
    vx,vy,vw,va,vb,vc,ve,cap1,cap2,cap3,mix,all,bnd1,bnd2,bnd3,r1,r2,r3,bnd,
    k1,k2,k3,lt⟩ := coloring_profile_projection_cuts hr zp zl bd small p1 p2 p3
  have s1 : 0 ≤ p₁ := by unfold p₁; positivity
  have s2 : 0 ≤ p₂ := by unfold p₂; positivity
  have s3 : 0 ≤ p₃ := by unfold p₃; positivity
  have d1 : 0 ≤ b₁ := by unfold b₁; positivity
  have d2 : 0 ≤ b₂ := by unfold b₂; positivity
  have d3 : 0 ≤ b₃ := by unfold b₃; positivity
  have xx : x+y+w ≤ E := by linarith only [all,en,y1,y2,y3]
  let T := max 0 (t-(x*a+y*b+w*c))
  let J := max 0 (l-(x*i+y*j+w*k))
  have t0 : 0 ≤ T := le_max_left _ _
  have j0 : 0 ≤ J := le_max_left _ _
  have th : T ≤ t := max_le tn (sub_le_self _ (by positivity))
  have jh : J ≤ l := max_le kn (sub_le_self _ (by positivity))
  have tj : T+J ≤ t+l := add_le_add th jh
  have an := sub_nonneg.mpr (show p₁ ≤ 1 by linarith only [p1,xx,x1,x2,x3])
  have bn := sub_nonneg.mpr (show p₂ ≤ 1 by linarith only [p2,xx,x1,x2,x3])
  have loss := first_order an bn (show w ≤ 1-p₃ by linarith only [p3,xx,x1,x2]) x1 x2 x3
  have ub := test x y w a b c i j k e T J x1 x2 x3 y1 y2 y3 c1 c2 c3 en t0 j0
    vx vy vw va vb vc ve
    (cap1.trans (product_cap x2 x3 (by linarith only [xx,x1])))
    (cap2.trans (product_cap x1 x3 (by linarith only [xx,x2])))
    (cap3.trans (product_cap x1 x2 (by linarith only [xx,x3])))
    (max_le (by positivity) (by linarith only [mix])) all
    (by linarith only [bnd1,tj]) (by linarith only [bnd2,tj]) (by linarith only [bnd3,tj])
    (by linarith only [r1,th]) (by linarith only [r2,th]) (by linarith only [r3,th]) (by
      intro zs
      have te := mul_le_mul_of_nonneg_left th (show 0 ≤ 1-z by linarith only [zl])
      exact ⟨by linarith only [(bnd zs).1,te,jh],by linarith only [(bnd zs).2.1,te,jh],
        by linarith only [(bnd zs).2.2,te,jh]⟩)
    (trim_cap c2 c3 s2 s3 (by linarith only [k1,mul_nonneg x1 c1]))
    (trim_cap c1 c3 s1 s3 (by linarith only [k2,mul_nonneg x2 c2]))
    (trim_cap c1 c2 s1 s2 (by linarith only [k3,mul_nonneg x3 c3]))
  have tl : t-(x*a+y*b+w*c) ≤ T := le_max_right _ _
  have jl : l-(x*i+y*j+w*k) ≤ J := le_max_right _ _
  linarith only [ub,tl,jl,loss,lt]
