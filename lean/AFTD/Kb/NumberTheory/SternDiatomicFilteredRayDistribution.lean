import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingSlope
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic

/-!
# stern_diatomic_filtered_ray_distribution

Topic: elementary_number_theory   Node: a5beae4d8016

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Distribution of the normalized gap determinant and its consequences for the dyadic half-grid.

For natural m,t,r,a with t+10 at most 2^(r+1) and a at least (t+11)(r+1), write R(p,u) for the normalized half-filter determinant at order n=8·2^u·(m+1) modulo 2^(p+1). Its numerator is the determinant at shift four and order n−2 and its denominator is at shift zero and order n. If R(9,a) is divisible by 64, then for each z modulo 2^(t+10) agreeing with R(8,a) modulo 512, R(t+9,a+2j)=z holds exactly on one residue class of natural j modulo 2^(t+1).
-/

namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
variable (S : Scaling)
include S
lemma hit (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a)
    (lo : Low m a) (z : A (t+9)) (hz : cut (t+9) 8 (by omega) z=ray m a 8) :
    ∃ i, ray m (a+2*i) (t+9)=z := by
  have h : ∀ (u : ℕ) (_ : u≤t+1), ∃ i, ray m (a+2*i) (u+8)=cut (t+9) (u+8) (by omega) z := by
    intro u
    induction u with
    | zero =>
      intro _
      exact ⟨0,hz.symm⟩
    | succ u ih =>
      intro hu
      obtain ⟨i,hi⟩:=ih (by omega)
      let v:=cut (t+9) (u+9) (by omega) z
      have hcut : cut (u+9) (u+8) (by omega) v=cut (t+9) (u+8) (by omega) z := by
        unfold v
        rw [←ZMod.natCast_zmod_val z,map_natCast,map_natCast,map_natCast]
      have dv : (2:A (u+9))^(u+9) ∣ v-ray m (a+2*i) (u+9) := by
        apply recover (cut (u+9) (u+8) (by omega)) (by omega)
        rw [map_sub,hcut,reduceRay,hi,sub_self]
        exact dvd_zero _
      obtain ⟨d,hd⟩:=dv
      have step:=iterateStep S m u r (a+2*i) (by omega) (by nlinarith only [hu,ha])
        (along (by nlinarith only [hu,ha]) lo i) d.val
      rw [ZMod.natCast_zmod_val,mul_comm d,←hd] at step
      refine ⟨i+2^u*d.val,?_⟩
      rw [mul_add,←add_assoc,←mul_assoc,←pow_succ']
      exact sub_left_inj.mp step
  obtain ⟨i,hi⟩:=h (t+1) le_rfl
  refine ⟨i,hi.trans ?_⟩
  change cut (t+9) (t+9) _ z=z
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_zmod_val]

end
end DiatomicTail
namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
variable (S : Scaling)
include S
lemma equalIff (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a)
    (lo : Low m a) (k : ℕ) :
    ray m (a+2*k) (t+9)=ray m a (t+9) ↔ 2^(t+1) ∣ k := by
  constructor
  · intro eq
    suffices ∀ s, s≤t+1 → 2^s ∣ k from this _ le_rfl
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      obtain ⟨u,hu⟩:=ih (by omega)
      have f:=iterateStep S m s r a (by omega) (by nlinarith only [ha,hs]) lo u
      have h1:=congrArg (cut (t+9) (s+9) (by omega)) eq
      rw [reduceRay,reduceRay,hu,←mul_assoc,←pow_succ'] at h1
      rw [h1,sub_self] at f
      have d : 2^(s+10) ∣ u*2^(s+9) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        exact f.symm
      rw [show s+10=s+9+1 by rfl,pow_succ,mul_comm u] at d
      have dd : 2∣u:=Nat.dvd_of_mul_dvd_mul_left (by positivity) d
      rw [hu,pow_succ]
      exact mul_dvd_mul (dvd_refl _) dd
  · rintro ⟨u,rfl⟩
    have f:=iterateStep S m t r a hp ha lo (2*u)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:A (t+9)),mul_assoc,←pow_succ'] at f
    have nil : (2:A (t+9))^(t+9+1)=0 := by
      exact_mod_cast (ZMod.natCast_self (2^(t+9+1)))
    rw [nil,mul_zero,sub_eq_zero] at f
    rw [←mul_assoc,mul_comm (2:ℕ) (2^(t+1)),mul_assoc]
    exact f

end
end DiatomicTail
namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
variable (S : Scaling)
include S
lemma phase (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a)
    (lo : Low m a) (z : A (t+9)) (hz : cut (t+9) 8 (by omega) z=ray m a 8) :
    ∃ e, e<2^(t+1) ∧ ∀ j, ray m (a+2*j) (t+9)=z ↔ j%2^(t+1)=e := by
  have same (i j : ℕ) (hij : i≤j) :
      ray m (a+2*j) (t+9)=ray m (a+2*i) (t+9) ↔ j%2^(t+1)=i%2^(t+1) := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
    rw [mul_add,←add_assoc,equalIff S m t r _ hp (by omega) (along (by nlinarith) lo i)]
    rw [←Nat.modEq_zero_iff_dvd]
    change Nat.ModEq _ k 0 ↔ Nat.ModEq _ (i+k) i
    exact ⟨fun h=>by simpa using Nat.ModEq.add_left i h,
      fun h=>Nat.ModEq.add_left_cancel' i (by simpa using h)⟩
  obtain ⟨i,hi⟩:=hit S m t r a hp ha lo z hz
  refine ⟨i%2^(t+1),Nat.mod_lt _ (by positivity),fun j => ?_⟩
  rw [←hi]
  rcases le_total i j with l|l
  · exact same i j l
  exact (eq_comm.trans (same j i l)).trans eq_comm
end
end DiatomicTail

theorem stern_diatomic_filtered_ray_distribution (m t r a : ℕ)
    (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) :
    let b := fun (p i : ℕ) =>
      (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ZMod (2^(p+1)))
    let H := fun (p h n : ℕ) => (Matrix.of (fun i j : Fin n => b p (i.val+j.val+h))).det
    let R := fun p u : ℕ =>
      let n:=4*(2^(u+1)*(m+1))
      H p 4 (n-2)*Ring.inverse (H p 0 n)
    (64:ZMod 1024) ∣ R 9 a → ∀ z : ZMod (2^(t+10)), (z.val:ZMod 512)=R 8 a →
      ∃ e : ℕ, e<2^(t+1) ∧ ∀ j : ℕ, R (t+9) (a+2*j)=z ↔ j%2^(t+1)=e := by
  intro b H R h z hz
  apply DiatomicTail.phase DiatomicTail.law m t r a hp ha h z
  rw [←ZMod.natCast_zmod_val z,map_natCast]
  exact hz
