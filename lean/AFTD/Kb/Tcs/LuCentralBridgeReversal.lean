import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuExactSplitWindows

/-!
# lu_central_bridge_reversal

Topic: graphs   Node: 789a31cf68e3

Provenance: helper lemma. Campaign OP-3475, arXiv:2612.15984, Conjecture 1. The two fractions in lu_girth_central_bridge_iff. Experiments 63698, 63708, 63714, 63716.

In the four identities of LUGlue.system at r=m−2, assume K≠0, f and g nonzero with respective degrees ⌈r/2⌉+1 and ⌊r/2⌋. If the histories of A/(X^(r mod 2)g) and B/(X^(1−r mod 2)f) pass through r and r+1, the identities and histories still hold when swapping A with E and B with T and replacing Q by X^(1−r mod 2)fA+X^(r mod 2)gB.
-/

namespace LUGlue
open Polynomial LUCurve LUCount LUGap LUHeads LUPivotNorm
variable {F : Type} [Field F] {P T D f g A B E R S Q : F[X]} {i j k r m : ℕ} {K : F}

lemma mirror (hk : K ≠ 0) (dn : D≠0) (h : D ∣ P*T-C K)
    (u : splitTest D P i) (hi : D.natDegree ≤ i+1) (hj : j ≤ D.natDegree) :
    splitTest D T j := by
  rw [mul_comm P] at h
  refine ⟨hj,?_⟩
  intro a b ab _
  by_cases z : b=0
  · intro l n hl hn d
    have t : n=0 := by ext e;simpa using hn e (by omega)
    rw [t,mul_zero,sub_zero] at d
    exact ⟨from_low (hl.mono (show a≤D.natDegree by omega)) (degree_eq_natDegree dn) d,t⟩
  exact dual hk h u ab (by omega)

lemma cancelX (dn : D≠0) (hj : j ≤ D.natDegree) :
    splitTest (X*D) (X*P) j ↔ splitTest D P j := by
  have dg : (X*D).natDegree=1+D.natDegree := by rw [natDegree_mul X_ne_zero dn,natDegree_X]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hj,?_⟩
    intro a b ab jl l n hl hn d
    have lo : Low (X*l) (a+1) := by
      intro e he
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e≠0 by omega)
      rw [coeff_X_mul,hl i (by omega)]
    have di : X*D ∣ X*l-X*P*n := by
      rw [mul_assoc,←mul_sub]
      exact mul_dvd_mul_left X d
    obtain ⟨u,v⟩ := h (a+1) b (by omega) jl (X*l) n lo hn di
    exact ⟨(mul_eq_zero.mp u).resolve_left X_ne_zero,v⟩
  intro h
  refine ⟨by omega,?_⟩
  intro a b ab jl l n hl hn d
  obtain ⟨p,hp⟩ := d
  have eq : l=X*(D*p+P*n) := by linear_combination hp
  let t := D*p+P*n
  have lo : Low t (a-1) := by
    intro e he
    have h' := hl (e+1) (by omega)
    rw [eq,coeff_X_mul] at h'
    exact h'
  obtain ⟨u,v⟩ := h.2 (a-1) b (by omega) jl t n lo hn ⟨p,by unfold t;ring⟩
  change l=X*t at eq
  exact ⟨by rw [eq,u,mul_zero],v⟩

lemma twisted (hk : K≠0) (dn : D≠0)
    (h : D ∣ X*P*T-C K) (u : history r D P)
    (l : D.natDegree ≤ r/2+1) (j : (r+1)/2≤ D.natDegree) :
    history r D T := by
  refine ⟨mirror hk dn h u.2 l j,mirror hk dn ?_ u.1 (by omega) (by omega)⟩
  rw [show P*(X*T)=X*P*T by ring]
  exact h

lemma ordinary (hk : K≠0) (dn : D≠0)
    (h : X*D ∣ P*T-C K) (u : history r (X*D) P)
    (l : D.natDegree ≤ (r+1)/2) (j : r/2≤ D.natDegree) :
    history r (X*D) T := by
  have dg : (X*D).natDegree=1+D.natDegree := by rw [natDegree_mul X_ne_zero dn,natDegree_X]
  refine ⟨mirror hk (mul_ne_zero X_ne_zero dn) h u.1 (by omega) u.1.1,?_⟩
  rw [cancelX dn j]
  exact mirror hk dn (dvd_trans (dvd_mul_left D X) h) ((cancelX dn j).mp u.2) (by omega) j

end LUGlue

open Polynomial LUGlue LUPivotNorm in
theorem lu_central_bridge_reversal {F : Type} [Field F] {K : F} (hk : K≠0)
    {r : ℕ} {f g Q A B E T R S : F[X]} (fnz : f≠0) (gnz : g≠0)
    (fd : f.natDegree=(r+1)/2+1) (gd : g.natDegree=r/2)
    (hs : system (X^(r%2)) (X^(1-r%2)) f g (C K) (X^(r+2)) Q A B E T R S)
    (a : history r (X^(r%2)*g) A) (b : history (r+1) (X^(1-r%2)*f) B) :
    system (X^(r%2)) (X^(1-r%2)) f g (C K) (X^(r+2))
      (X^(1-r%2)*f*A+X^(r%2)*g*B) E T A B R S ∧
    history r (X^(r%2)*g) E ∧ history (r+1) (X^(1-r%2)*f) T := by
  refine ⟨LUGlue.reverse hs,?_⟩
  have u : X^(r%2)*g ∣ X^(1-r%2)*A*E-C (-1) :=
    ⟨R,by rw [hs.1,map_neg,map_one];ring⟩
  have v : X^(1-r%2)*f ∣ X^(r%2)*B*T-C (-K) :=
    ⟨S,by rw [hs.2.1,map_neg];ring⟩
  rcases (show r%2=0 ∨ r%2=1 by omega) with e|e
  · simp only [e,Nat.sub_zero,pow_one,pow_zero,one_mul] at a b u v ⊢
    exact ⟨twisted (neg_ne_zero.mpr one_ne_zero) gnz u a (by omega) (by omega),
      ordinary (neg_ne_zero.mpr hk) fnz v b (by omega) (by omega)⟩
  simp only [e,Nat.sub_self,pow_one,pow_zero,one_mul] at a b u v ⊢
  exact ⟨ordinary (neg_ne_zero.mpr one_ne_zero) gnz u a (by omega) (by omega),
    twisted (neg_ne_zero.mpr hk) fnz v b (by omega) (by omega)⟩
