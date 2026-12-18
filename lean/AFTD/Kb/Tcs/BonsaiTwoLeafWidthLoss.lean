import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSixLeafPellLoss
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# bonsai_two_leaf_width_loss

Topic: combinatorics   Node: 3dc8c10a2f86

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiment 67051. Obstruction to a single bounded interval for the first differing weighted row.

For every d≥3 there are two rooted ancestor orders on 2d+1 vertices with two leaves each agreeing in every raw hook row above order d+1 through the whole order. The difference at d+1 is 1−(X−1)X^(d−1).
-/

namespace BonsaiPell
open Finset
open scoped Classical
attribute [local instance] Forest.ft
noncomputable section
set_option maxHeartbeats 3600000
variable {R : Type} [CommRing R]

theorem W_last (a : Forest) (t z : R) (ht : t^(sz a+1)=0) :
    W (cap a) t z = (1+t)*E a t z + t*W a t z := by
  change (∑ s, mass (capRel a) t z s * (common (capRel a) s:R)) = _
  rw [sum_cap]
  simp_rw [fun s => (cap_parts a s t z).1,fun s => (cap_parts a s t z).2.1,
    fun s => (cap_parts a s t z).2.2.1,fun s => (cap_parts a s t z).2.2.2]
  have u : t*(z-1)*(t*z)^sz a = 0 := by
    rw [mul_pow]
    linear_combination ((z-1)*z^sz a)*ht
  simp only [u,ite_self,add_zero,Nat.cast_one,Nat.cast_add,
    mul_one,E,W,score,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring



def forkA (d : ℕ) := cap (plus one (broom (d-2) 0))
def forkB (d : ℕ) := plus one (broom (d-1) 0)
def forkErr (d : ℕ) (z : R) := 1-(z-1)*z^(d-1)

lemma forkSize {d : ℕ} (hd : 3 ≤ d) : sz (forkA d)=d+1 ∧ sz (forkB d)=d+1 := by
  simp only [forkA,forkB,sz_cap,sz_plus,one,sz_broom,sz_nil]; omega
lemma forkTips {d : ℕ} (hd : 3 ≤ d) :
    tips (pad d (forkA d))=2 ∧ tips (pad d (forkB d))=2 := by
  rw [padTips _ _ (by rw [(forkSize hd).1]; omega),padTips _ _ (by rw [(forkSize hd).2]; omega),
    forkA,forkB,tipCap _ (by rw [sz_plus,sz_broom]; omega),tipPlus,tipPlus,
    tipOne,tipPath,tipPath]
  decide
lemma forkBase {d : ℕ} (hd : 3 ≤ d) {t : R} (ht : t^(d+1)=0) (z : R) :
    E (forkA d) t z - E (forkB d) t z = t^d*(-(z-1)*z^(d-1)) ∧
    t^d*(W (forkA d) t z - W (forkB d) t z) = t^d := by
  have s : sz one=1 := by rw [one,sz_cap,sz_nil]
  have sz : sz (plus one (broom (d-2) 0)) = d := by rw [sz_plus,s,sz_broom]; omega
  have e : t^d*t = 0 := by rw [←pow_succ,ht]
  have f := step (d-2) t z
  rw [show d-2+1=d-1 by omega,show d-2+2=d by omega] at f
  constructor
  · rw [forkA,forkB,E_cap,sz,E_add,E_add,f,E_one,mul_pow]
    rw [show z^d=z^(d-1)*z by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    ring
  have aa : t^d*W (forkA d) t z = t^d := by
    rw [forkA,W_last _ _ _ (by rwa [sz]),E_add,E_one]
    obtain ⟨x,b⟩ := jet_chain t z (d-2)
    rw [b]
    have a (p : R) : t^d*(1+t*p)=t^d := by rw [mul_add,mul_one,←mul_assoc,e,zero_mul,add_zero]
    rw [mul_add,←mul_assoc (t^d) t,e,zero_mul,add_zero,←mul_assoc,
      show t^d*(1+t)=t^d by simpa using a 1,←mul_assoc,a,a]
  have bb : t^d*W (forkB d) t z = 0 := by
    rw [forkB,W_add,s,pow_one,sz_broom,mul_pow,mul_add,←mul_assoc,←mul_assoc,
      ←pow_add,zero_of ht (show d+1 ≤ d+(d-1+(0+1)) by omega),zero_mul,zero_mul,zero_add,
      ←mul_assoc,←mul_assoc,e,zero_mul,zero_mul]
  rw [mul_sub,aa,bb,sub_zero]

lemma forkCompare {d : ℕ} (hd : 3 ≤ d) {t : R} (ht : t^(d+1)=0) (z : R) :
    W (pad d (forkA d)) t z - W (pad d (forkB d)) t z = t^d*forkErr d z := by
  let F := forkA d
  let G := forkB d
  let c := -(z-1)*z^(d-1)
  have a : (1+t)*(t^d*c)=t^d*c := by
    rw [add_mul,one_mul,←mul_assoc t,←pow_succ',ht,zero_mul,add_zero]
  have b (j : ℕ) : E (pad j F) t z - E (pad j G) t z = t^d*c := by
    induction j with
    | zero => exact (forkBase hd ht z).1
    | succ j ih =>
      rw [pad,pad,E_cap,E_cap,padSize,padSize,(forkSize hd).1,(forkSize hd).2,
        add_sub_add_right_eq_sub,←mul_sub,ih,a]
  have w (j : ℕ) :
      W (pad (j+1) F) t z - W (pad (j+1) G) t z =
      t^d*c + t^(j+1)*(W F t z - W G t z) := by
    have sw (i : ℕ) :
        W (pad (i+1) F) t z - W (pad (i+1) G) t z =
          t^d*c + t*(W (pad i F) t z - W (pad i G) t z) := by
      rw [pad,pad,W_cap _ _ _ (zero_of ht (by rw [padSize,(forkSize hd).1]; omega)),
        W_cap _ _ _ (zero_of ht (by rw [padSize,(forkSize hd).2]; omega)),
        add_sub_add_comm,←mul_sub,←mul_sub,b,a]
    induction j with
    | zero => simpa [pad] using sw 0
    | succ j ih =>
      rw [sw,ih,mul_add,←mul_assoc t (t^d),←pow_succ',ht,zero_mul,zero_add,
        ←mul_assoc t (t^(j+1)),←pow_succ']
  have e := w (d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e
  unfold F G at e
  rw [e,(forkBase hd ht z).2,forkErr]
  unfold c; ring

open Polynomial in
theorem fork_diff {n m : ℕ} (d : ℕ) (A B : Fin n → Fin n → Prop)
    (hm : m ≤ n) (hk : n-m ≤ d)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^(d+1)=0 →
      score A t z - score B t z = t^(d)*forkErr d z) :
    layer A m - layer B m = if d = n-m then forkErr d X else 0 := by
  let P := Polynomial (Polynomial ℤ)
  let I : Ideal P := Ideal.span {(X:P)^(d+1)}
  let f := Ideal.Quotient.mk I
  have hx : (f X)^(d+1)=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : f (score A (X:P) (C X) - score B (X:P) (C X) - C (forkErr d X)*X^(d)) = 0 := by
    have hc (a : ℕ) : f (a:Polynomial (Polynomial ℤ)) = (a:P ⧸ I) := map_natCast f a
    rw [map_sub,sub_eq_zero,map_sub,map_mul]
    refine Eq.trans ?_ (mul_comm (f ((X:P)^(d))) (f (C (forkErr d X))))
    have g : C (forkErr d (X:Polynomial ℤ)) = forkErr d (C X : P) := by
      simp [forkErr]
    rw [g]
    simpa only [score,mass,forkErr,map_sub,map_one,map_sum,map_mul,map_pow,hc]
      using h (P ⧸ I) (f X) (f (C X)) hx
  have hd : (X:P)^(d+1) ∣
      score A (X:P) (C X) - score B (X:P) (C X) - C (forkErr d X)*X^(d) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp hd (Fintype.card (Fin n) - m) (by rw [Fintype.card_fin]; omega)
  have hmn : m ≤ Fintype.card (Fin n) := by simpa using hm
  rw [coeff_sub,coeff_sub,extract A _ hmn,extract B _ hmn,coeff_C_mul_X_pow,
    Fintype.card_fin,sub_eq_zero] at hc
  simpa [eq_comm] using hc

lemma forkMake (d : ℕ) (hd : 3 ≤ d) {n : ℕ} (szn : n=2*d+1) :
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=2 ∧ {x | ∀ y, B x y → x=y}.ncard=2 ∧
      (∀ i : ℕ, d+1 < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) ∧
      bonsai_hook_row A (d+1) - bonsai_hook_row B (d+1) = forkErr d Polynomial.X := by
  let T := pad d (forkA d)
  let Z := pad d (forkB d)
  have ht : sz T = n := by unfold T; rw [padSize,(forkSize hd).1]; omega
  have hu : sz Z = n := by unfold Z; rw [padSize,(forkSize hd).2]; omega
  letI : Fintype T.V := T.ft
  letI : Fintype Z.V := Z.ft
  let e : Fin n ≃ T.V := (Fintype.equivFinOfCardEq ht).symm
  let f : Fin n ≃ Z.V := (Fintype.equivFinOfCardEq hu).symm
  let A := liftA T e
  let B := liftA Z f
  have h (R : Type) [CommRing R] (t z : R) (a : t^(d+1)=0) :
      score A t z - score B t z = t^d*forkErr d z := by
    unfold A B
    rw [lift_score,lift_score]
    exact forkCompare hd a z
  refine ⟨A,B,padOrder _ _ e (by omega),padOrder _ _ f (by omega),
    (tipLift _ e).trans (forkTips hd).1,(tipLift _ f).trans (forkTips hd).2,?_,?_⟩
  · intro i hi hu
    have q := fork_diff d A B hu (by omega) h
    rw [if_neg (by omega),sub_eq_zero] at q
    rw [row_eq,row_eq B,q]
  have q := fork_diff d (m:=d+1) A B (by omega) (by omega) h
  rw [if_pos (by omega)] at q
  rw [row_eq,row_eq B,q]
end
end BonsaiPell

theorem bonsai_two_leaf_width_loss (d : ℕ) (hd : 3 ≤ d) :
    let n := 2*d+1
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=2 ∧ {x | ∀ y, B x y → x=y}.ncard=2 ∧
      (∀ i : ℕ, d+1 < i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) ∧
      bonsai_hook_row A (d+1) - bonsai_hook_row B (d+1) =
        1 - (Polynomial.X-1)*Polynomial.X^(d-1) := by
  exact BonsaiPell.forkMake d hd rfl
