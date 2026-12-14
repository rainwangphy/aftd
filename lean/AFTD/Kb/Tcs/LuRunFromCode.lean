import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuTwoSplitPrimeCodes
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuPrescribedRootWindow
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# lu_run_from_code

Topic: graphs   Node: f7b3cfed73c0

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Forcing an initial string of successful splits over small fixed fields. See experiment 61088.

For 2 and K nonzero in a field of size q with H n K soluble modulo X^(LUCount.c n), 2≤j, 0<2s≤jt, 32tj+2<floor(n/2), q^floor(j/2)≥100n and 2^(2t)>8nq^(2s), assume a binary code W of length 8t, size at least 2^(2t) and distance at least t. Assume also the inverse residue set bound of lu_root_inverse_residues for degree 16tj+c and complementary degree floor(n/2)−16tj−c, with c=1−n mod 2 using the remainder before subtraction. Then some monic D of degree floor((n−1)/2) has a root passing the first 2s splits.
-/

namespace LUCover
open Polynomial Finset LUCount LUPoly Classical
variable {F : Type} [Field F] [Fintype F] {K : F} {n j k m r : ℕ}
noncomputable section

lemma abundant (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hj : 2 ≤ j) (hn : j ≤ n)
    (hs : 100*n ≤ Nat.card F^(j/2)) (hk' : 2*k*j ≤ n) :
    ∃ p : Bool → Fin k → F[X], Function.Injective (fun z : Bool × Fin k => p z.1 z.2) ∧
      ∀ e i, p e i ∈ primes F j ∧ 2 ≤ (solutions n K (p e i)).card := by
  let S := splitPrimes n K j
  have v : 100*n ≤ 4*j*S.card :=
    (hs.trans (Nat.pow_le_pow_right Nat.card_pos (show j/2 ≤ j by omega))).trans
      (lu_split_prime_supply h2 hk hj hn hs)
  have h : 2*k ≤ S.card := by
    by_contra! z
    have w := Nat.mul_lt_mul_of_pos_left z (show 0<j by omega)
    nlinarith only [v,hk',w]
  obtain ⟨f⟩ : Nonempty ((Bool × Fin k) ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun e i => f (e,i),fun x y e => f.injective (Subtype.ext e),
    fun e i => mem_filter.mp (f (e,i)).2⟩

lemma many_good (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (hj : 2 ≤ j) (hm : j ≤ m) (hn : m ≤ n)
    (hs : 100*n ≤ Nat.card F^(j/2)) : Nat.card F ^ m ≤ 4*m*(good n K m).card := by
  have l := hs.trans (Nat.pow_le_pow_right Nat.card_pos (show j/2 ≤ m/2 by omega))
  apply (lu_split_prime_supply h2 hk (hj.trans hm) hn l).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  have z := (mem_primes.mp a).2.2
  have e : p ≠ X := by intro eq; rw [eq,natDegree_X] at z;omega
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0<(solutions n K p).card by omega)
  exact mem_filter.mpr ⟨a,e,Y,((mem_sol (mem_primes.mp a).1.ne_zero).mp hY).2⟩

lemma enough {q d t a b c : ℕ} (hq : 0 < q) (hd : d ≤ m) (hm : m ≤ n)
    (h : q^m ≤ 4*m*a) (ha : a ≤ b*q^(m-d)) (hb : 2^(2*t) ≤ c)
    (sz : 8*n*q^r < 2^(2*t)) :
    2*q^d*q^r < b*c := by
  have hk := (h.trans (Nat.mul_le_mul_left _ ha)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have le : q^d ≤ 4*n*b := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (m-d))
    rw [←pow_add,Nat.add_sub_of_le hd,Nat.mul_assoc]
    exact hk
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at le; exact (pow_pos hq d).not_ge le)
  have l := Nat.mul_lt_mul_of_pos_left (sz.trans_le hb) bp
  linarith only [l,Nat.mul_le_mul_right (q^r) le]

omit [Fintype F] in
lemma Separate.stretch {P T A B z u v : F[X]} (h : Separate P r A B) (e : u*T+v*P=1) :
    Separate (T*P) r (u*T*A+z) (u*T*B+z) := by
  obtain ⟨D,R,hp,hd,hc,hr⟩ := h
  refine ⟨T*D,R,by rw [hp,mul_assoc],?_,?_,hr⟩
  · obtain ⟨C,hC⟩ := hd
    exact ⟨u*C,by linear_combination (u*T)*hC⟩
  · rw [add_sub_add_right_eq_sub,←mul_sub]
    apply IsCoprime.mul_left _ hc
    exact ⟨1,v*D,by rw [hp] at e;linear_combination e⟩

omit [Fintype F] in
lemma combine {P T A B Z u v : F[X]} (e : u*T+v*P=1)
    (h : P ∣ H n K (A+B)) (g : T ∣ H n K Z) :
    T*P ∣ H n K (u*T*A+v*P*Z+(u*T*B+0)) := by
  apply (show IsCoprime T P from ⟨u,v,e⟩).mul_dvd
  · apply H_dvd g
    exact ⟨u*(A+B-Z),by linear_combination Z*e⟩
  · apply H_dvd h
    exact ⟨v*(Z-A-B),by linear_combination (A+B)*e⟩

end
end LUCover

open LUCover Finset Polynomial LUCount LUPoly LUMark Classical in
theorem lu_run_from_code {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {K : F} (hk : K ≠ 0) {n j t s : ℕ} (hX : ∃ Z : F[X], X^(LUCount.c n) ∣ H n K Z) (hj : 2 ≤ j) (hs : 0 < s)
    (len : 2*s ≤ j*t) (cap : 32*t*j+2 < n/2) (field : 100*n ≤ Nat.card F^(j/2))
    (room : 8*n*Nat.card F^(2*s) < 2^(2*t))
    (W : Finset (Fin (8*t) → Bool)) (hw : 2^(2*t) ≤ W.card)
    (dist : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → t ≤ (univ.filter fun i => x i ≠ y i).card)
    (inv : ∀ P : F[X], P ≠ 0 → P.natDegree=16*t*j+LUCount.c n →
      ∃ S : Finset F[X], S ⊆ small F P.natDegree ∧
        (good n K (n/2-P.natDegree)).card ≤ S.card * Nat.card F ^ (n/2-P.natDegree-P.natDegree) ∧
        ∀ U ∈ S, ∃ Q V : F[X], Q.Monic ∧ Q.natDegree=n/2-P.natDegree ∧ P ∣ Q*U-1 ∧
          V.degree < Q.degree ∧ Q ∣ H n K V) :
    ∃ D : F[X], D.Monic ∧ D.natDegree+LUCount.c n=n/2 ∧ (cutRoots n K (2*s) D).Nonempty := by
  have ht : 1 ≤ t := by by_contra! z;rw [show t=0 by omega,mul_zero] at len;omega
  have lt : j ≤ t*j := by simpa using Nat.mul_le_mul_right j ht
  have a : 2*(8*t)*j ≤ n := by
    rw [show 2*(8*t)*j=16*(t*j) by ring]
    rw [Nat.mul_assoc] at cap
    omega
  rw [Nat.mul_assoc] at cap
  obtain ⟨p,inj,hp⟩ := abundant h2 hk hj (show j ≤ n by omega) field a
  let P := (∏ i, p false i) * ∏ i, p true i
  have pr (e i) := mem_primes.mp (hp e i).1
  have mon (e) : (∏ i, p e i).Monic := monic_prod_of_monic _ _ (fun i _ => (pr e i).1)
  have pm : P.Monic := (mon false).mul (mon true)
  have deg (e) : (∏ i, p e i).natDegree=8*t*j := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (pr e i).1),
      sum_congr rfl (g:=fun _ => j) (fun i _ => (pr e i).2.2),
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have d : P.natDegree=16*t*j := by
    unfold P
    rw [natDegree_mul (mon false).ne_zero (mon true).ne_zero,deg,deg]
    ring
  have c0 : LUCount.c n ≤ 1 := by unfold LUCount.c;omega
  let T := (X:F[X])^(LUCount.c n)
  let R := T*P
  have rm : R.Monic := (monic_X_pow _).mul pm
  have dr : R.natDegree = 16*t*j+LUCount.c n := by
    unfold R T
    rw [natDegree_mul (monic_X_pow _).ne_zero pm.ne_zero,natDegree_X_pow,d,add_comm]
  obtain ⟨S,hsub,hc,hsol⟩ := inv R rm.ne_zero dr
  obtain ⟨a,b,ha,hb,hh⟩ := lu_two_split_prime_codes p inj hp W
    (fun x hx y hy ne => len.trans (Nat.mul_le_mul_left j (dist x hx y hy ne)))
  have cop (e) : IsCoprime X (∏ i, p e i) := by
    apply IsCoprime.prod_right
    intro i _
    have ne : X ≠ p e i := by
      intro E
      have z := (pr e i).2.2
      rw [←E,natDegree_X] at z
      omega
    exact irreducible_X.coprime_iff_not_dvd.mpr
      (LUPoly.sep ⟨monic_X,irreducible_X⟩ ⟨(pr e i).1,(pr e i).2.1⟩ ne)
  obtain ⟨u,v,eq⟩ := (show IsCoprime T P from ((cop false).mul_right (cop true)).pow_left)
  obtain ⟨Z,hZ⟩ := hX
  let a' := fun x => u*T*a x+v*P*Z
  let b' := fun x => u*T*b x+0
  have ha' : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate R (2*s) (a' x) (a' y) :=
    fun x hx y hy ne => (ha x hx y hy ne).stretch eq
  have hb' : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → Separate R (2*s) (b' x) (b' y) :=
    fun x hx y hy ne => (hb x hx y hy ne).stretch eq
  have hh' : ∀ x ∈ W, ∀ y ∈ W, R ∣ H n K (a' x+b' y) :=
    fun x hx y hy => combine eq (hh x hx y hy) hZ
  rw [Nat.mul_assoc] at dr d
  rw [Nat.mul_comm j t] at len
  let m := n/2-R.natDegree
  have dm : R.natDegree ≤ m := by unfold m;omega
  have jm : j ≤ m := by omega
  have mn : m ≤ n := by unfold m;omega
  have g := many_good h2 hk hj jm mn field
  obtain ⟨Q,mq,eq',h⟩ := lu_prescribed_root_window rm.ne_zero (by omega : 2*s ≤ R.natDegree)
    S hsub W a' b' ha' hb' hh' hsol (enough Nat.card_pos dm mn g hc hw room)
  have sz : Q.natDegree+R.natDegree=n/2 := by omega
  have degD : (Q*P).natDegree+LUCount.c n=n/2 := by rw [natDegree_mul mq.ne_zero pm.ne_zero];omega
  refine ⟨Q*P,mq.mul pm,degD,lu_shift_from_coefficient_window h2 (mq.mul pm) degD hs
    (by rw [natDegree_mul mq.ne_zero pm.ne_zero];omega) ?_⟩
  rw [show X^(LUCount.c n)*(Q*P)=Q*R by unfold R T;ring]
  simpa only [show n/2-R.natDegree+R.natDegree=n/2 by omega,
    show n/2-R.natDegree+(R.natDegree-2*s)=n/2-2*s by omega] using h
