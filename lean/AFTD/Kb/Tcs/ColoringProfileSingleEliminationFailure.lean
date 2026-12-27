import AFTD.Prelude

/-!
# coloring_profile_single_elimination_failure

Topic: information   Node: 40958f6e5666

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Experiments 83319, 83320 and 83322. The integer expression clears the four-row two-list signed value at 6/47 by 47^4 for sizes 5,4,4,4. Count choices using no distinguished letter, one letter or a compatible left-right pair. The two negative evaluations have two or zero active right groups. Enumerating the feasible counts with exactly one such group gives a positive value throughout. This refutes elimination of one right group at a time in the count test.

For the integer function ColoringIsland.sign, evaluated with arguments in order h,r,u,v,x,y,w, the value at (1,0,1,1,0,1,1) equals −4799 and that at (1,1,0,0,1,0,0) equals −61991. For every six natural numbers h,r,u,v,x,y such that h+v≤4, 0<v, r≤h, u≤5−h, r+u+v≤4, x≤h, y≤5−h, and x+y≤4, the value at (h,r,u,v,x,y,0) is strictly positive.
-/

namespace ColoringIsland

-- Fix sizes 5,4,4,4. The two triples are the common, left and right
-- counts on the last two rows. Use aligned common and left lists.
-- sign is 47^4 times the signed polynomial at activity 6/47.
def sign (h r u v x y w : ℕ) : ℤ :=
  let i := 6 * (4 - (r + u + v))
  let j := 6 * (4 - (x + y + w))
  let e := 47 - i
  let f := 47 - j
  let mass := fun a b c k : ℕ => a*e*f + i*b*f + j*c*e + i*j*k
  let l := 5 - h
  let B := 4 - h
  let k := min u y
  let singles := mass 5 (r+u) (x+y) (min r x+k) + mass B v w 0
  let pairs := (B-v-w)*mass l u y k + v*47*((l-u)*f+j*(y-k)) + w*47*((l-y)*e+i*(u-k))
  ((47*47*e*f + 6*6*pairs : ℕ) : ℤ) - ((6*47*singles : ℕ) : ℤ)

def isolated (h v r u x y : ℕ) : Bool :=
  decide (0 < sign h r u v x y 0)

set_option maxHeartbeats 1200000 in
lemma every :
    ((List.range 4).all fun h =>
     (List.range (4-h)).all fun m =>
     (List.range (h+1)).all fun r =>
     (List.range (4-m-r)).all fun u =>
     (List.range (h+1)).all fun x =>
     (List.range (min (5-h) (4-x)+1)).all fun y =>
     isolated h (m+1) r u x y) = true := by
  decide +kernel

end ColoringIsland

open ColoringIsland in
theorem coloring_profile_single_elimination_failure :
    sign 1 0 1 1 0 1 1 = -4799 ∧ sign 1 1 0 0 1 0 0 = -61991 ∧
    ∀ h r u v x y : ℕ, h + v ≤ 4 → 0 < v → r ≤ h → u ≤ 5-h → r+u+v ≤ 4 →
      x ≤ h → y ≤ 5-h → x+y ≤ 4 → 0 < sign h r u v x y 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h r u v x y hv vp rh _ ru xh yh xy
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vp.ne'
  have S := every
  simp only [List.all_eq_true, List.mem_range] at S
  exact of_decide_eq_true (S h (by omega) m (by omega) r (by omega) u (by omega)
    x (by omega) y (by omega))
