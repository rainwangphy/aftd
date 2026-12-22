import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040CoordinatePositiveConvex
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op4040MixedCoordinateExists
import AFTD.Kb.Tcs.Op4040InverseCoordinateLink
import AFTD.Kb.Tcs.Op4040MixedInverseSpeed
import AFTD.Kb.Tcs.Op4040MixedMass
import AFTD.Kb.Tcs.G

/-!
# op4040_shell_midpoint

Topic: combinatorics   Node: 230230f501aa

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

In dimension d≥2 and at integer order p≥2 there is a positive convex function ρ on positive inputs with h=1/sinh²(ρ) satisfying h′=((1+h)/h)^p h/(h+p). There are coordinates A(t,x) positive for t positive and x nonnegative and a nonnegative midpoint M(x,y). As t tends to infinity, ρ(A(t,x)) tends to x and ρ of the average of the two coordinates tends to M. The midpoint fixes the diagonal. For the radial term G of index p evaluated at cosh, G(x)G(y)/G(M)² is at most cosh(p(y−x)), strictly for unequal nonnegative x and y.
-/

set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
namespace CoordinateShell
open Real Filter Topology
noncomputable section

def a (p : ℕ) (x : ℝ) := 1/((sinh x)^2*(cosh x)^(2*(p-1)))
def approx (p : ℕ) (t x : ℝ) := if x=0 then t else a p x
def mid (p : ℕ) (ρ : ℝ → ℝ) (x y : ℝ) :=
  if x=0 ∨ y=0 then 0 else ρ ((a p x+a p y)/2)
def mass (d : ℝ) (p : ℕ) (x : ℝ) := op3583_radial_term d p p (cosh x)

variable (p : ℕ) (ρ : ℝ → ℝ)
  (pr : ∀ t : ℝ, 0 < t → 0 < ρ t)
  (er : ∀ t : ℝ, 0 < t → t*(sinh (ρ t))^2*(cosh (ρ t))^(2*(p-1))=1)
  (ir : ∀ x : ℝ, 0 < x → ρ (a p x)=x)

lemma pa (x : ℝ) (hx : 0 < x) : 0 < a p x := by
  have := sinh_pos_iff.mpr hx
  have := cosh_pos x
  unfold a
  positivity

lemma pos (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) : 0 < approx p t x := by
  rcases hx.eq_or_lt with rfl|h
  · simpa [approx]
  · simpa [approx,h.ne'] using pa p x h

include pr er in
lemma zero : Tendsto ρ atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have g : 0 < ε^2 := pow_pos he _
  filter_upwards [eventually_gt_atTop (1/ε^2)] with t ht
  have pt := lt_trans (by positivity : 0 < 1/ε^2) ht
  have r := pr t pt
  have m : t*(ρ t)^2 ≤ 1 := by
    apply le_trans _ (er t pt).le
    have h := one_le_pow₀ (one_le_cosh (ρ t)) (n:=2*(p-1))
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ r.le (self_le_sinh_iff.mpr r.le) _) pt.le).trans
      (le_mul_of_one_le_right (by positivity) h)
  rw [Real.dist_eq,sub_zero,abs_of_pos r]
  have e := (div_lt_iff₀ g).mp ht
  by_contra! h
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h 2) pt.le) m)) e

include pr er ir in
lemma point (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun t => ρ (approx p t x)) atTop (𝓝 x) := by
  rcases hx.eq_or_lt with rfl|h
  · simpa [approx] using zero p ρ pr er
  simpa [approx,h.ne',ir x h] using (tendsto_const_nhds (x:=x) (f:=(atTop : Filter ℝ)))

include pr in
lemma pm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mid p ρ x y := by
  unfold mid
  split
  · exact le_rfl
  next h => exact (pr _ (half_pos (add_pos (pa p x (hx.lt_of_ne (Ne.symm fun e => h (.inl e))))
      (pa p y (hy.lt_of_ne (Ne.symm fun e => h (.inr e))))))).le

include pr er in
lemma points (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun t => ρ ((approx p t x+approx p t y)/2)) atTop (𝓝 (mid p ρ x y)) := by
  unfold mid
  split
  next h =>
    apply (zero p ρ pr er).comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b),eventually_gt_atTop (0:ℝ)] with t ht ht'
    have px := pos p t x ht' hx
    have py := pos p t y ht' hy
    rcases h with h|h
    · rw [show approx p t x=t by simp [approx,h]]; linarith
    · rw [show approx p t y=t by simp [approx,h]]; linarith
  next h =>
    push Not at h
    simp only [approx,if_neg h.1,if_neg h.2]
    exact tendsto_const_nhds

include ir in
lemma diag (x : ℝ) (hx : 0 ≤ x) : mid p ρ x x = x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [mid]
  · simpa [mid,h.ne',add_self_div_two] using ir x h

lemma swap (x y : ℝ) : mid p ρ x y = mid p ρ y x := by
  simp only [mid,or_comm,add_comm]

include pr er in
lemma less (d : ℝ) (hd : 2 ≤ d) (hp : 2 ≤ p) (x y : ℝ) (hx : 0 ≤ x) (lt : x < y) :
    mass d p x*mass d p y / (mass d p (mid p ρ x y))^2 < cosh (p*(y-x)) := by
  have hy := hx.trans_lt lt
  refine op4040_mixed_mass d hd p hp x y _ hx lt (pm p ρ pr _ _ hx hy.le)
    (fun h => by simp [mid,h]) ?_
  intro px
  let z := (a p x+a p y)/2
  have pz : 0 < z := half_pos (add_pos (pa p x px) (pa p y hy))
  rw [show mid p ρ x y = ρ z by simp [mid,px.ne',hy.ne',z]]
  refine ⟨pr _ pz,?_⟩
  have ps := sinh_pos_iff.mpr (pr _ pz)
  have pc := cosh_pos (ρ z)
  change 2 / _ = a p x+a p y
  rw [div_eq_iff (by positivity)]
  have e := er z pz
  change z*_ * _ = 1 at e
  rw [show a p x+a p y = 2*z by unfold z; ring]
  linarith only [e]

end
end CoordinateShell

open Real Filter Topology CoordinateShell in
theorem op4040_shell_midpoint (d : ℝ) (hd : 2 ≤ d) (p : ℕ) (hp : 2 ≤ p) :
    ∃ (ρ : ℝ → ℝ) (A M : ℝ → ℝ → ℝ),
    let h := fun a => ((sinh (ρ a))^2)⁻¹
    let G := fun t => op3583_radial_term d p p (cosh t)
    (∀ x : ℝ, 0 < x → 0 < ρ x) ∧ ConvexOn ℝ (Set.Ioi 0) ρ ∧
    (∀ x : ℝ, 0 < x → HasDerivAt h (((1+h x)/h x)^p*h x/(h x+p)) x) ∧
    (∀ t x : ℝ, 0 < t → 0 ≤ x → 0 < A t x) ∧
    (∀ x : ℝ, 0 ≤ x → Tendsto (fun t => ρ (A t x)) atTop (𝓝 x)) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ M x y ∧
      Tendsto (fun t => ρ ((A t x+A t y)/2)) atTop (𝓝 (M x y))) ∧
    (∀ x : ℝ, 0 ≤ x → M x x=x) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      G x*G y/G (M x y)^2 ≤ cosh (p*(y-x)) ∧
      (x ≠ y → G x*G y/G (M x y)^2 < cosh (p*(y-x))) := by
  obtain ⟨ρ,pr,er,ir⟩ := op4040_mixed_coordinate_exists p hp
  obtain ⟨ch,eh⟩ := op4040_inverse_coordinate_link p hp ρ pr er
  refine ⟨ρ,approx p,mid p ρ,pr,op4040_coordinate_positive_convex p hp ρ pr er,?_,
    pos p,point p ρ pr er ir,fun x y hx hy =>
      ⟨pm p ρ pr x y hx hy,points p ρ pr er x y hx hy⟩,diag p ρ ir,?_⟩
  · exact op4040_mixed_inverse_speed p hp _ ch (fun x hx => (eh x hx).1)
      (fun x hx => (eh x hx).2.1)
  intro x y hx hy
  rcases lt_trichotomy x y with h|rfl|h
  · have q := less p ρ pr er d hd hp _ _ hx h
    exact ⟨q.le,fun _ => q⟩
  · have g : 0 < op3583_radial_term d p p (cosh x) :=
      op3583_radial_term_pos hd le_rfl (one_le_cosh _)
    rw [diag p ρ ir x hx,sub_self,mul_zero,cosh_zero,←sq,div_self (pow_ne_zero _ g.ne')]
    simp
  · have q := less p ρ pr er d hd hp _ _ hy h
    rw [swap p ρ x y,mul_comm (op3583_radial_term _ _ _ (cosh x)),
      show (p:ℝ)*(y-x) = -(p*(x-y)) by ring,cosh_neg]
    exact ⟨q.le,fun _ => q⟩
