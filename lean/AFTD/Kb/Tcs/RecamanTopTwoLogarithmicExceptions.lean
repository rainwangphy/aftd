import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# recaman_top_two_logarithmic_exceptions

Topic: combinatorics   Node: 0dec12cda02f

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Localized logarithmic descent test at the upper two heights. See In1777/TopTwo.md and experiments 60215 and 60217.

The affine estimates for the number Z of rises departing the penultimate layer leave only four possible tuples violating the top-two logarithmic inequality. Here n and d count the two lower descent layers and q and u count the two top layers of unwitnessed rises.
-/

namespace RecamanPenultimate

theorem double_line {x y a : Nat} (start : x < a) (slope : y ≤ a) (j : Nat) :
    x + y*j < a*2^j := by
  have h := Nat.mul_le_mul_left a (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  have g := Nat.mul_le_mul_right j slope
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem high {a n : Nat} (np : 1≤n) (ha : 3*n+3≤2*a) (d : Nat) (hd : 3≤d) :
    4*(62*n+92+42*(d-2)*n+21*(d-2)*(d-1)) < 42*(a*2^d) := by
  obtain ⟨t,rfl⟩ : ∃ t,d=t+3 := ⟨d-3,by omega⟩
  simp only [show ∀ x : Nat, x+3-2=x+1 from fun x => by omega,
    show ∀ x : Nat, x+3-1=x+2 from fun x => by omega]
  clear hd
  induction t with
  | zero => norm_num; omega
  | succ t ih =>
    rw [show t.succ+3=t+3+1 by omega,pow_succ]
    have a1 := Nat.zero_le (t*n)
    have a2 := Nat.zero_le (t*t)
    nlinarith only [ih,a1,a2]

end RecamanPenultimate

theorem recaman_top_two_logarithmic_exceptions {n d Z q u : Nat}
    (zero : n = 0 → Z = q) (terminal : d = 0 → u = 1)
    (base : d = 0 → 3*Z ≤ n+2+4*q)
    (one : d = 1 → 7*Z ≤ 5*n+12+14*q)
    (few : d = 1 → n = 1 → Z ≤ 1+q)
    (more : 2 ≤ d → 42*Z ≤ 62*n+92+84*q+42*(d-2)*n+21*(d-2)*(d-1))
    (fail : 2^(Nat.log 2 (3*n+2)+d+q+u) ≤ 4*Z) :
    q = 0 ∧ u = 0 ∧
      ((d = 1 ∧ ((n = 4 ∧ Z = 4) ∨ (n = 9 ∧ Z = 8) ∨ (n = 20 ∧ Z = 16))) ∨
       (d = 2 ∧ n = 4 ∧ Z = 8)) := by
  let p:=Nat.log 2 (3*n+2)
  let a:=2^p
  have pa : a ≤ 3*n+2 := Nat.pow_log_le_self _ (by omega)
  have pb : 3*n+3 ≤ 2*a := by
    have hi:=Nat.lt_pow_succ_log_self (by decide : 1<(2:Nat)) (3*n+2)
    rw [pow_succ] at hi
    change 3*n+2 < a*2 at hi
    omega
  change 2^(p+d+q+u) ≤ 4*Z at fail
  rw [Nat.add_assoc (p+d),pow_add,pow_add] at fail
  change a*2^d*2^(q+u) ≤ 4*Z at fail
  by_cases n0 : n=0
  · have h:=zero n0
    have a2 : 2≤a := by omega
    have nz : 1≤d+u := by have :=terminal; omega
    have du:=Nat.pow_le_pow_right (by decide : 0<2) nz
    have b : 4≤a*2^(d+u) := le_trans (by decide : 4≤2*2^1) (Nat.mul_le_mul a2 du)
    have v:=Nat.mul_le_mul_right (2^q) b
    rw [mul_assoc a,←pow_add,show d+u+q=d+(q+u) by omega,pow_add _ d,←mul_assoc] at v
    have big : q<2^q := Nat.lt_two_pow_self
    omega
  have np : 1≤n := by omega
  have p2 : 2≤p := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have a4 : 4≤a := by exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) p2
  by_cases d0 : d=0
  · have h:=base d0
    rw [d0,terminal d0,pow_zero,mul_one,pow_succ,mul_comm (2^q),←mul_assoc] at fail
    cases q with
    | zero => norm_num at fail;omega
    | succ j =>
      rw [pow_succ,mul_comm (2^j),←mul_assoc] at fail
      have b:=RecamanPenultimate.double_line (show 4*n+24<3*(a*2*2) by omega)
        (show 16≤3*(a*2*2) by omega) j
      rw [mul_assoc 3] at b
      omega
  have d2 : d≤2 := by
    by_contra! bad
    have h:=more (by omega)
    have g:=RecamanPenultimate.high np pb d bad
    have low : 8≤2^d := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bad
    have b:=Nat.mul_le_mul a4 low
    have bound:=RecamanPenultimate.double_line g (show 336≤42*(a*2^d) by omega) (q+u)
    rw [mul_assoc 42 (a*2^d)] at bound
    omega
  have none : q+u=0 := by
    by_contra nz
    obtain ⟨j,hj⟩ : ∃ j,q+u=j+1 := ⟨q+u-1,by omega⟩
    rw [hj,pow_succ,mul_comm (2^j),←mul_assoc] at fail
    rcases (show d=1 ∨ d=2 by omega) with e|e
    · have h:=one e
      rw [e,pow_one] at fail
      by_cases first : n=1
      · have b:=few e first
        have bound:=RecamanPenultimate.double_line (show 8<a*2*2 by omega)
          (show 4≤a*2*2 by omega) j
        omega
      have a8 : 8 ≤ a := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
        (show 3 ≤ p from Nat.le_log_of_pow_le (by decide) (by norm_num;omega))
      have bound:=RecamanPenultimate.double_line (show 20*n+104<7*(a*2*2) by omega)
        (show 56≤7*(a*2*2) by omega) j
      rw [mul_assoc 7] at bound
      omega
    · have h:=more (by omega)
      rw [e,show 2^2=(4:Nat) by decide] at fail
      rw [e] at h
      norm_num at h
      have bound:=RecamanPenultimate.double_line (show 248*n+704<42*(a*4*2) by omega)
        (show 336≤42*(a*4*2) by omega) j
      rw [mul_assoc 42] at bound
      omega
  have q0 : q=0 := by omega
  have u0 : u=0 := by omega
  refine ⟨q0,u0,?_⟩
  rw [none,pow_zero,mul_one] at fail
  have amax : a≤63 := by
    rcases (show d=1 ∨ d=2 by omega) with e|e
    · have h:=one e
      rw [e,pow_one] at fail
      omega
    · have h:=more (by omega)
      rw [e] at h fail
      norm_num at h fail
      omega
  have pmax : p≤5 := by
    by_contra! bad
    have : 64≤a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bad
    omega
  have possible : a=4 ∨ a=8 ∨ a=16 ∨ a=32 := by
    dsimp only [a]
    interval_cases p <;> norm_num
  rcases (show d=1 ∨ d=2 by omega) with e|e
  · have h := one e
    rw [e,pow_one] at fail
    omega
  · have h := more (by omega)
    rw [e] at h fail
    norm_num at h fail
    omega
