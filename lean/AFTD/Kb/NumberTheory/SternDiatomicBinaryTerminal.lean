import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicBinaryPeriod
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows

/-!
# stern_diatomic_binary_terminal

Topic: elementary_number_theory   Node: 8757aadbafa9

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

Let b be half the sum of three consecutive diatomic values modulo two and filt its three-term sum. For natural a, positive k, h at most 2^(a+1), and n at most m=4·2^a k, if n+h is at least m, singularity of the binary Hankel matrix of b at shift h and order n is equivalent to n<m<n+h. The same holds for filt with n+h+2 replacing n+h.
-/

namespace DiatomicPeriod
open DiatomicBinary PowerSeries LUMoment
noncomputable section
set_option maxHeartbeats 1200000

lemma edge {P Q g : S} {n d l : ℕ} (hl : l≤d) (hn : n<d) (hh : d<n+l)
    (hp : P ≠ 0) (lp : low P (d-l)) (lq : low Q d)
    (hv : (X:S)^(2*d) ∣ Q+P*g) : Bad g l n := by
  let r:=n+l-(d+1)
  refine ⟨X^r*P,X^r*Q,mul_ne_zero (pow_ne_zero _ X_ne_zero) hp,?_,?_,?_⟩
  · intro i hi
    exact ((lowX r).mul lp) i (by unfold r; omega)
  · intro i hi
    exact ((lowX r).mul lq) i (by unfold r; omega)
  · rw [mul_assoc,← mul_add, add_comm (P*g)]
    apply dvd_trans (pow_dvd_pow X (by unfold r;omega : 2*n+l≤r+2*d))
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) hv

lemma forced (a k h n : ℕ) (hk : 1≤k) (hh : h≤2^(a+1)) (hn : n<4*(2^a*k)) :
    (4*(2^a*k)<n+h → (hankel b h n).det = 0) ∧
    (4*(2^a*k)<n+h+2 → (hankel filt h n).det = 0) := by
  let j:=2^a*k
  have hp : 0<2^a := pow_pos (by decide) _
  have hj : 2^a ≤ j := Nat.le_mul_of_pos_right _ hk
  rw [pow_succ] at hh
  obtain ⟨u,v,he,hu,hv,_,cv⟩:=dyadic R eqn a k hk
  rw [pow_succ] at hv
  have nv : v ≠ 0 := by intro z;rw [z,map_zero] at cv;exact zero_ne_one cv
  have nr : rho ≠ 0 := by
    have e : constantCoeff rho=1 := by simp [rho]
    intro z
    rw [z,map_zero] at e
    exact zero_ne_one e
  have hv' : (X:S)^(2*(4*j)) ∣ u+v*R := by
    rw [← he]
    have hs : IsUnit ((W R+rho)^j) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [W,init,rho,cR]
    apply cancelUnit hs
    change X^(2*(4*j)) ∣ (W R+rho)^j * W R^j
    rw [mul_comm ((W R+rho)^j),←mul_pow,norm_W R eqn,←pow_mul,show 8*j=2*(4*j) by omega]
  change n<4*j at hn
  change low u (4*j) at hu
  change low v (4*j-2^a*2-2) at hv
  constructor
  · intro hz
    change 4*j<n+h at hz
    rw [criterion b h h G (fun x i => row_eq_G x h i)]
    apply edge (d:=4*j) (by omega) hn hz (mul_ne_zero nv nr)
      ((hv.mul rhoLow).mono (by omega)) hu
    rw [mul_assoc]
    exact hv'
  · intro hz
    change 4*j<n+h+2 at hz
    rw [criterion filt h (h+2) R (fun x i => by rw [← Nat.add_assoc];exact row_eq x h i)]
    exact edge (d:=4*j) (by omega) hn (by omega) nv (hv.mono (by omega)) hu hv'
end
end DiatomicPeriod

theorem stern_diatomic_binary_terminal (a k h n : ℕ) (hk : 1≤k) (hh : h≤2^(a+1))
    (hn : n≤4*(2^a*k)) :
    (4*(2^a*k)≤n+h →
      ((LUMoment.hankel DiatomicBinary.b h n).det=0 ↔
       4*(2^a*k)<n+h ∧ n<4*(2^a*k))) ∧
    (4*(2^a*k)≤n+h+2 →
      ((LUMoment.hankel DiatomicBinary.filt h n).det=0 ↔
       4*(2^a*k)<n+h+2 ∧ n<4*(2^a*k))) := by
  constructor
  · intro hm
    constructor
    · intro hz
      have hx : ¬(n+h=4*(2^a*k) ∨ n=4*(2^a*k)) :=
        fun e => DiatomicBinary.regularG a k hk h n hh e hz
      omega
    · exact fun ⟨e,f⟩ => (DiatomicPeriod.forced a k h n hk hh f).1 e
  · intro hm
    constructor
    · intro hz
      have hx : ¬(n+h+2=4*(2^a*k) ∨ n=4*(2^a*k)) :=
        fun e => DiatomicBinary.regular a k hk h n hh e hz
      omega
    · exact fun ⟨e,f⟩ => (DiatomicPeriod.forced a k h n hk hh f).2 e
