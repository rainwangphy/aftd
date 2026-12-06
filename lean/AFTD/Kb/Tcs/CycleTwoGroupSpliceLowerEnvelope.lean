import AFTD.Prelude

/-!
# cycle_two_group_splice_lower_envelope

Topic: graphs   Node: 55b3dc7f6d6e

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Closed rational lower estimate for the common-root splice of arms a and b on a g-cycle. It evaluates the truncated switching moments and the better of two mixed-row estimates, with the short-arm crossing correction.
-/

namespace CycleGroupPoly

def moment6 (g b n : ℚ) : ℚ :=
  6*g*(b+1)*n - 3*(g+b+1)*n*(n+1) + n*(n+1)*(2*n+1)

def path3 (g a b n N : ℚ) : ℚ :=
  g*a*(a+1)*(a+2-3*b) + 3*a*(a+1)*n*(2*g-n-1) +
    a*(moment6 g b N-moment6 g b n)

def cube (v : ℚ) : ℚ := v^3-v

def mixed3 (sparse alternate : Bool) (g a b h d : ℚ) : ℚ :=
  if sparse then (g-1)*(3*a*b*(2*g-1)+cube (a+b-g)-cube d)
  else if alternate then h*3*(g-1)*a*b*(2*g-1)-a*(g-b)*(a+b)*(g^2-1)
  else h*3*(g-1)*a*b*(g+b-1)

def numerator (sparse alternate short : Bool) (g a b n N h u d : ℚ) : ℚ :=
  let z := if short then 4*u*(g+b-a) else (a+b)*g
  2*g*(h*path3 g a b n N+mixed3 sparse alternate g a b h d)+h*(u+1)*(g^2-1)*z

def difference (balanced triangle sparse alternate short : Bool) (g a b n N h u d : ℚ) : ℚ :=
  let T := a+b
  let K := 3*g+T
  let v := numerator sparse alternate short g a b n N h u d
  if balanced then 4*K*v-h*T^2*(g^2-1)*(2*K^2+T^2)
  else 4*v-3*(g^2-(if triangle then 1 else 0))*h*(K+T)*a*(2*b+a-1)

def positive (balanced triangle sparse : Bool) (g a b n N h u d : ℚ) : Prop :=
  (0 < difference balanced triangle sparse false false g a b n N h u d ∨
   0 < difference balanced triangle sparse true false g a b n N h u d) ∧
  (0 < difference balanced triangle sparse false true g a b n N h u d ∨
   0 < difference balanced triangle sparse true true g a b n N h u d)

end CycleGroupPoly

namespace CycleGroupPoly

def energy (g a b : ℚ) : ℚ :=
  let T := a+b
  let K := 3*g+T
  T^2*(g^2-1)/(12*g)*(K+T^2/(2*K))

def diameter (g a b : ℕ) : ℚ :=
  (3*(g:ℚ)+2*((a:ℚ)+b))*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*((g*g/4:ℕ):ℚ)/g

def cap (g a b : ℕ) : ℚ :=
  if b ≤ 2*a then energy g a b else min (energy g a b) (diameter g a b)

def lower (g a b : ℕ) : ℚ :=
  let T : ℚ := (a:ℚ)+b
  let n : ℚ := (min g (b-a) : ℕ)
  let N : ℚ := (min g b : ℕ)
  let h : ℚ := if g ≤ b then 1 else (g:ℚ)+a-b
  let u : ℚ := if g ≤ b then a else (a+b-g:ℕ)
  let d : ℚ := (b-a-g:ℕ)
  let sparse := decide (g ≤ b)
  let z := min (T*g) (4*u*((g:ℚ)+b-a))
  let m := max (mixed3 sparse false g a b h d) (mixed3 sparse true g a b h d)
  (2*(g:ℚ)*(h*path3 g a b n N+m)+h*(u+1)*((g:ℚ)^2-1)*z)/(6*g*h)

end CycleGroupPoly

def cycle_two_group_splice_lower_envelope (g a b : ℕ) : ℚ := CycleGroupPoly.lower g a b
