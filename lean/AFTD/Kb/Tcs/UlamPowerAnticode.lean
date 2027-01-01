import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLinearAnticode
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_power_anticode

Topic: combinatorics   Node: ff6e110477af

Provenance: original. Related work: IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Extends ulam_fixed_ratio_anticode to a growing ratio using a larger scale than the minimum logarithmic width.

There exists a natural number T such that for all natural numbers n,t,d with n=d+t, d^201 ≤ t^202 and T ≤ t, the following holds. Let F be a finite set of permutations of n labels with Ulam diameter at most d, meaning that each pair agrees in relative order on at least t labels. If F has at least n falling d members, then there exist a set Q of exactly d free labels and a permutation b such that F equals cylinder b Q, the full family of all permutations agreeing with b in relative order on the t labels outside Q. Permutations map positions to labels.
-/

open UBound UFixed Finset
set_option maxHeartbeats 700000
namespace UWide

lemma pad {n t d R H : ℕ} (dn : n = d+t) (dt : d ≤ R*t)
    (rh : R+1 ≤ H) (large : 2^48 ≤ H) (ht : (3*H)^100 ≤ t) :
    ∃ r : ℕ, H ≤ r ∧ n+1 ≤ 2^r ∧ (r+1)^100 ≤ t := by
  by_cases high : 2^H ≤ t
  · exact UFixed.growth dn dt rh large high
  refine ⟨H+H,by omega,?_,(Nat.pow_le_pow_left (by omega : H+H+1 ≤ 3*H) _).trans ht⟩
  have xn : n ≤ H*t := by
    have u := dt.trans (Nat.mul_le_mul_right t (show R ≤ H-1 by omega))
    rw [Nat.sub_mul,one_mul] at u
    have pos := Nat.mul_le_mul_right t (show 1 ≤ H by omega)
    rw [one_mul] at pos
    omega
  rw [pow_add]
  exact Nat.succ_le_of_lt (xn.trans_lt (Nat.mul_lt_mul_of_le_of_lt
    (Nat.lt_two_pow_self (n:=H)).le (by omega : t < 2^H) (by positivity)))

lemma certificate {n t d R : ℕ} (dn : n = d+t) (dt : d ≤ R*t) (dl : t ≤ 4096*d)
    (large : (3*(2^48*(R+1)^2))^100 ≤ t)
    (F : Fam n) (anti : Anti F d) (size : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  obtain ⟨h,he⟩ : ∃ h : ℕ, h = 8192*(R+1) := ⟨_,rfl⟩
  obtain ⟨s,se⟩ : ∃ s : ℕ, s = 32*h*(R+1) := ⟨_,rfl⟩
  obtain ⟨H,rh,hl,sh,hh,big⟩ : ∃ H : ℕ, R+1 ≤ H ∧ 2^48 ≤ H ∧ s ≤ H ∧ h ≤ H ∧
      (3*H)^100 ≤ t := by
    subst s; subst h
    refine ⟨2^48*(R+1)^2,?_,?_,?_,?_,large⟩ <;>
      nlinarith
  have hp : 0 < h := by rw [he]; positivity
  obtain ⟨r,hr,log,ht⟩ := pad dn dt rh hl big
  let b := r+1
  let w := t/2
  have bl : 2^48 ≤ b := (hl.trans hr).trans (Nat.le_succ _)
  have dp := dt.trans (Nat.mul_le_mul_right t (show R ≤ b by unfold b; omega))
  have tp : 4 ≤ t := by have := (Nat.le_self_pow (by decide : 100 ≠ 0) (r+1)).trans ht; omega
  have wl : t ≤ 3*w := by unfold w; omega
  have wh : w ≤ t := by unfold w; omega
  have tn : t ≤ n := by omega
  have ab : d ≤ (R+1)*t := dt.trans (Nat.mul_le_mul_right _ (Nat.le_succ R))
  have cap : 2^13*d ≤ t*h := by
    rw [he]
    exact (Nat.mul_le_mul_left _ ab).trans_eq (by ring)
  have pay : 32*h*d ≤ t*s := by
    rw [se]
    exact (Nat.mul_le_mul_left _ ab).trans_eq (by ring)
  clear he se
  have room : 4*(s+h) < t := by
    have sq : b*b ≤ t := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 100)).trans ht
    have e := (Nat.mul_le_mul_right b (show 9 ≤ b by omega)).trans sq
    unfold b at e
    omega
  obtain ⟨excl,high,base,price⟩ := bill2 (show b=r+1 from rfl) bl
    ((sh.trans hr).trans (Nat.le_succ _)) log tn
  obtain ⟨stab,space,side,ml,mroom,logs,sm,lg⟩ := baseprice2 (show b=r+1 from rfl)
    bl dp (by omega) ht wl log tn
  have steps := midprice (show b=r+1 from rfl) bl dp ht wl wh log tn
  exact UFixed.tests dn tp hp cap pay room excl high
    (show 0 < w by omega) (by unfold w; omega) (show n < 2^r from log)
    base stab space side ml mroom logs sm lg (le_refl _) price steps F anti size
end UWide

theorem ulam_power_anticode :
    ∃ T : ℕ, ∀ (n t d : ℕ), n = d+t → d^201 ≤ t^202 → T ≤ t →
      ∀ F : Fam n, Anti F d → n.descFactorial d ≤ F.card →
        ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  let L : ℕ := 2^54
  obtain ⟨T,th⟩ := ulam_fixed_ratio_anticode (L^100)
  refine ⟨T+1,?_⟩
  intro n t d dn rel hi F anti size
  by_cases small : d ≤ L^100*t
  · exact th n t d dn small (by omega) F anti size
  have lt : t ≤ d := by
    have := Nat.mul_le_mul_right t (show 1 ≤ L^100 by change 0 < L^100; unfold L; positivity)
    rw [one_mul] at this
    omega
  let R := d/t+1
  have tp : 0 < t := by omega
  have dt : d ≤ R*t := by
    unfold R
    rw [add_mul,one_mul,Nat.mul_comm (d/t)]
    have := Nat.div_add_mod d t
    have := Nat.mod_lt d tp
    omega
  have cap : (R+1)*t ≤ 3*d := by
    unfold R
    simp only [add_mul,one_mul]
    have := Nat.div_mul_le_self d t
    omega
  apply UWide.certificate dn dt (by omega) _ F anti size
  have start : (3*(2^48*(R+1)^2))*t^2 ≤ L*d^2 := by
    calc
      _ = 3*2^48*((R+1)*t)^2 := by ring
      _ ≤ 3*2^48*(3*d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
      _ ≤ _ := by unfold L; nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^201 by positivity)
  calc
    _ = ((3*(2^48*(R+1)^2))*t^2)^100*t := by
      rw [mul_pow _ (t^2),← pow_mul t,mul_assoc,← pow_succ t]
    _ ≤ (L*d^2)^100*t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left start _)
    _ = d^200*(L^100*t) := by rw [mul_pow L,← pow_mul d,mul_comm (L^100),mul_assoc]
    _ ≤ d^200*d := Nat.mul_le_mul_left _ (by omega)
    _ = d^201 := (pow_succ _ _).symm
    _ ≤ _ := rel.trans_eq (pow_succ' _ _)
