import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# primitive_triangle_positive_lattice_representatives

Topic: elementary_number_theory   Node: a708bbc1b7f3

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Let integer vectors a,b,c have det(a,b)>0 and the three minors have gcd one. Every integer vector p equals ua+vb+tc for integers u,v,t with 1≤t≤det(a,b).
-/

theorem primitive_triangle_positive_lattice_representatives
    (a b c p : ℤ×ℤ) (hd : 0 < davenport_det a b) (hw : davenport_triangle_weight a b c=1) :
    ∃ u v t : ℤ,0 < t ∧ t ≤ davenport_det a b ∧
      p.1=u*a.1+v*b.1+t*c.1 ∧ p.2=u*a.2+v*b.2+t*c.2 := by
  let X := davenport_det b c
  let Y := davenport_det c a
  let D := davenport_det a b
  let g : ℕ := Int.gcd X Y
  have gc : Int.gcd (g:ℤ) D=1 := by
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast,g,X,Y,D,davenport_triangle_weight] using hw
  have first := Int.gcd_eq_gcd_ab X Y
  change (g:ℤ)=_ at first
  have second := Int.gcd_eq_gcd_ab (g:ℤ) D
  rw [gc,Nat.cast_one] at second
  let l := Int.gcdA X Y*Int.gcdA g D
  let n := Int.gcdB X Y*Int.gcdA g D
  let k := Int.gcdB g D
  have one : X*l+Y*n+D*k=1 := by
    dsimp [l,n,k]
    linear_combination -(Int.gcdA (g:ℤ) D)*first - second
  let u := n*davenport_det c p+k*davenport_det p b
  let v := l*davenport_det p c+k*davenport_det a p
  let z := l*davenport_det b p+n*davenport_det p a
  have ex : p.1=u*a.1+v*b.1+z*c.1 := by
    dsimp only [u,v,z,davenport_det] at ⊢
    dsimp only [X,Y,D,davenport_det] at one
    linear_combination -p.1*one
  have ey : p.2=u*a.2+v*b.2+z*c.2 := by
    dsimp only [u,v,z,davenport_det] at ⊢
    dsimp only [X,Y,D,davenport_det] at one
    linear_combination -p.2*one
  let j := (z-1)/D
  let t := (z-1)%D+1
  have d : 0 < D := hd
  have t0 : 0 < t := by have := Int.emod_nonneg (z-1) (ne_of_gt d); dsimp [t]; omega
  have tD : t ≤ D := by have := Int.emod_lt_of_pos (z-1) d; dsimp [t]; omega
  have eq : t+D*j=z := by have := Int.emod_add_mul_ediv (z-1) D; dsimp [t,j]; omega
  have e1 : X*a.1+Y*b.1+D*c.1=0 := by dsimp [X,Y,D,davenport_det]; ring
  have e2 : X*a.2+Y*b.2+D*c.2=0 := by dsimp [X,Y,D,davenport_det]; ring
  refine ⟨u-j*X,v-j*Y,t,t0,tD,?_,?_⟩
  · linear_combination ex-c.1*eq+j*e1
  · linear_combination ey-c.2*eq+j*e2
