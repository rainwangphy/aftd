import AFTD.Prelude

/-!
# kneser_overlap_critical_interpolation

Topic: combinatorics   Node: e814a7da86ff

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

For natural numbers l,u,h,a,b,c,d,q assume 0<l≤u≤h, b≤q≤l+u, ha≤uc, hb≤lc and a+q≤d+l+u. Put g=max(l+u−h,0) and z=max(a+b−c−d,0). Then lz≤gq and uz≤g(l+u−q).
-/

theorem kneser_overlap_critical_interpolation {l u h a b c d q : ℕ}
    (pos : 0 < l) (lu : l ≤ u) (uh : u ≤ h)
    (mark : b ≤ q) (tot : q ≤ l+u)
    (a0 : h*a ≤ u*c) (a1 : h*b ≤ l*c) (a2 : a+q ≤ d+(l+u)) :
    let g := l+u-h
    let z := (a+b)-(c+d)
    l*z ≤ g*q ∧ u*z ≤ g*(l+u-q) := by
  intro g z
  have hh : 0 < h := by omega
  have mix : l*a+(h-u)*b ≤ l*c := by
    apply Nat.le_of_mul_le_mul_left _ hh
    have eq : h = h-u+u := by omega
    calc
      _ = l*(h*a)+(h-u)*(h*b) := by ring
      _ ≤ l*(u*c)+(h-u)*(l*c) := Nat.add_le_add
        (Nat.mul_le_mul_left _ a0) (Nat.mul_le_mul_left _ a1)
      _ = (h-u+u)*(l*c) := by ring
      _ = _ := by rw [← eq]
  by_cases empty : a+b ≤ c+d
  · simp [z,Nat.sub_eq_zero_of_le empty]
  have e : z+(c+d)=a+b := Nat.sub_add_cancel (by omega)
  have zz : 0 < l*z := Nat.mul_pos pos (by unfold z; omega)
  have one : l*z+(h-u)*b ≤ l*b := by
    have m := congrArg (l * ·) e
    rw [mul_add,mul_add,mul_add] at m
    omega
  have bound : h ≤ l+u := by
    by_contra! fail
    have le := Nat.mul_le_mul_right b (show l ≤ h-u by omega)
    omega
  have ge : g+(h-u)=l := by unfold g; omega
  have gx : l*z ≤ g*b := by
    have := congrArg (· * b) ge
    rw [add_mul] at this
    omega
  refine ⟨gx.trans (Nat.mul_le_mul_left _ mark),?_⟩
  have fee : l*z+(h-l)*b ≤ l*(l+u-q) := by
    have m := congrArg (l * ·) e
    rw [mul_add,mul_add,mul_add] at m
    have p := Nat.mul_le_mul_left l (show a ≤ d+(l+u-q) by omega)
    rw [mul_add] at p
    have t := congrArg (· * b) (show h-l+l=h by omega)
    rw [add_mul] at t
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = g*(l*z)+(h-l)*(l*z) := by
      rw [← add_mul,show g+(h-l)=u by unfold g; omega]
      ring
    _ ≤ g*(l*z)+(h-l)*(g*b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ gx) _
    _ = g*(l*z+(h-l)*b) := by ring
    _ ≤ g*(l*(l+u-q)) := Nat.mul_le_mul_left _ fee
    _ = _ := by ring
