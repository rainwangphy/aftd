import AFTD.Prelude
import AFTD.Kb.Physics.CradleArcsineIntervalBounds

/-!
# cradle_rounded_carrier_phase

Topic: classical_mechanics   Node: 061a0ec0c9aa

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Separate the two phase remainders from the linear shift and the quantization error. The integer lift parity cancels the reflected sign and leaves an integer multiple of 2π, even after an integer repair of the saw value.

Let Pᵢ(x)=∑_{k<i}2 arcsin(aₖx) for 1/4≤aₖ≤1, Dᵢ=Pᵢ′(0), S=Dₙ>0, i≤n. Suppose x,y are in [0,t] with t≤1/2, |Pₙ(x)−πj|≤ε, ASx=π(j+2z+2v) for z integral, S(y−x)=−2πev. For integers m,l and naturals r,j with m−l+r even set κ=Dᵢ/S+mA−l. The signed cosine (−1)^(rj) cos(Pᵢ(y)+mASy−lPₙ(y)) differs from cos(Pᵢ(x)+2π(m−eκ)v) by at most (1+|l|)(ε+2t²|S(y−x)|).
-/

open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200

namespace CradleShift
open Real
lemma identity (m l : ℤ) (r j : ℕ) (z : ℤ) (par : Even (m-l+(r:ℤ)))
    {x y A S e v D : ℝ} (ps : 0 < S)
    (grid : A*S*x = π*((j:ℝ)+2*z+2*v)) (shift : S*(y-x) = -(2*π*e*v))
    (a b c d : ℝ) :
    let κ := D/S + (m:ℝ)*A - l
    let δ := b-a-D*(y-x)-(l:ℝ)*(d-c-S*(y-x)+(c-π*j))
    (-1:ℝ)^(r*j)*cos (b+(m:ℝ)*A*S*y-(l:ℝ)*d) =
      cos (a + 2*π*((m:ℝ)-e*κ)*v + δ) := by
  intro κ δ
  obtain ⟨h,hh⟩ := par
  have eq : (m:ℝ)-l+r = h+h := by exact_mod_cast hh
  have ke : D+(m:ℝ)*A*S-(l:ℝ)*S = κ*S := by
    unfold κ
    field_simp
  rw [← cos_add_nat_mul_pi,← cos_add_int_mul_two_pi
    (a+2*π*((m:ℝ)-e*κ)*v+δ) (h*(j:ℤ)+m*z)]
  congr 1
  push_cast
  unfold δ
  linear_combination (m:ℝ)*grid + κ*shift + (y-x)*ke + π*(j:ℝ)*eq

end CradleShift

theorem cradle_rounded_carrier_phase {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1) (i : ℕ) (hi : i ≤ n)
    (m l : ℤ) (r j : ℕ) (par : Even (m-l+(r:ℤ)))
    {t x y ε A e v : ℝ} (st : t ≤ 1/2) (px : 0 ≤ x) (sx : x ≤ t)
    (py : 0 ≤ y) (sy : y ≤ t) :
    let P := fun (h : ℕ) (w : ℝ) => ∑ k ∈ Finset.range h, 2*Real.arcsin (a k*w)
    let D := fun h => ∑ k ∈ Finset.range h, 2*a k
    let S := D n
    let κ := D i/S + (m:ℝ)*A - l
    0 < S → |P n x-Real.pi*j| ≤ ε →
    (∃ z : ℤ, A*S*x = Real.pi*((j:ℝ)+2*z+2*v)) → S*(y-x) = -(2*Real.pi*e*v) →
      |(-1:ℝ)^(r*j)*Real.cos (P i y+(m:ℝ)*A*S*y-(l:ℝ)*P n y) -
        Real.cos (P i x + 2*Real.pi*((m:ℝ)-e*κ)*v)| ≤
          (1+|(l:ℝ)|)*(ε+2*t^2*|S*(y-x)|) := by
  intro P D S κ ps hq grid shift
  obtain ⟨z,hz⟩ := grid
  have idn := CradleShift.identity m l r j z par (D:=D i) ps hz shift
    (P i x) (P i y) (P n x) (P n y)
  dsimp only at idn
  rw [idn]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  let d := fun k => P k y-P k x-D k*(y-x)
  change |P i x + 2*Real.pi*((m:ℝ)-e*κ)*v +
    (d i-(l:ℝ)*(d n+(P n x-Real.pi*j))) - (P i x + 2*Real.pi*((m:ℝ)-e*κ)*v)| ≤ _
  rw [add_sub_cancel_left]
  have h (k) (hk : k ≤ n) : |d k| ≤ 2*t^2*|S*(y-x)| := by
    obtain ⟨_,sk,_,row⟩ := cradle_arcsine_interval_bounds a ha k hk
    have k' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have h' : D k ≤ S := by
      change D k + ((n:ℝ)-k)/2 ≤ S at sk
      linarith
    apply (row t x y st px sx py sy).1.trans
    rw [abs_mul,abs_of_pos ps,←mul_assoc (2*t^2) S,mul_comm (2*t^2) S]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have pe := (abs_nonneg _).trans hq
  have hn : |d n+(P n x-Real.pi*j)| ≤ ε+2*t^2*|S*(y-x)| :=
    (abs_add_le _ _).trans (by linarith [h n le_rfl])
  linarith only [h i hi,pe,mul_le_mul_of_nonneg_left hn (abs_nonneg (l:ℝ))]
