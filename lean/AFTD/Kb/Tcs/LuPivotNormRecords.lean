import AFTD.Prelude
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuGirthOfTraceLoss
import AFTD.Kb.Tcs.LuPrimePrefixFibre
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthOfTracePair
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.C

/-!
# lu_pivot_norm_records

Topic: graphs   Node: 42cbba37e48e

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Paired split tests at fixed field size. AFTD experiments 62976, 62978.

Put m=⌊(n−1)/2⌋ and r=2k+s, s=0 or 1, r<⌊(n−2)/2⌋. Fix a prime Q of degree m and admissible z at zero. Count reduced U with both prior histories valid and the root equation for z+X^c U. Equivalently count monic g of degree k and f of degree <m−k with Q dividing the displayed norm polynomial, for which f/(X^s g) mod Q has both prior histories. The same identity holds when restricting to failures at the next forward test by imposing just f_{m−k−1}=0.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUPivotNorm
open Polynomial Finset Classical LUCount LUPoly LUMark LUMoment LUHeads LUCurve LUGap
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n r k m s : ℕ} {Q U V f g : F[X]} {K z : F}

def history (r : ℕ) (Q U : F[X]) : Prop :=
  splitTest Q U ((r+1)/2) ∧ splitTest Q (X*U) (r/2)

def prior (m r : ℕ) (Q U : F[X]) : Prop :=
  history r Q U ∧ history r Q (X^m-U)

def poly (n s : ℕ) (K z : F) (f g : F[X]) :=
  let m := compressedWidth n
  X^(m+1)*f*g-X^(1-s)*f^2+C z*X^(m+s)*g^2-2*C z*f*g-
    (if n%2=1 then C K*X^s*g^2 else 0)

def pool (n r : ℕ) (K z : F) (Q : F[X]) (loss : Bool) :=
  (small F (compressedWidth n)).filter fun U =>
    prior (compressedWidth n) r Q U ∧ Q ∣ H n K (C z + X^(LUCount.c n)*U) ∧
      (loss=true → ¬splitTest Q (X^(r%2)*U) (r/2+1))

def records (n r : ℕ) (K z : F) (Q : F[X]) (loss : Bool) :=
  let m := compressedWidth n
  let k := r/2
  let s := r%2
  (small F (m-k) ×ˢ small F k).filter fun p =>
    let g := X^k+p.2
    Q ∣ poly n s K z p.1 g ∧ (loss=true → p.1.coeff (m-k-1)=0) ∧
      ∃ U ∈ small F m, prior m r Q U ∧ Q ∣ p.1-X^s*U*g

lemma shift (h : history r Q U) : splitTest Q (X^(r%2)*U) (r/2) := by
  rcases (show r%2=0 ∨ r%2=1 by omega) with a|a
  · rw [a,pow_zero,one_mul,show r/2=(r+1)/2 by omega]
    exact h.1
  rw [a,pow_one]
  exact h.2

lemma cop (hq : Q ∈ primes F m) (hm : 2≤ m)
    (hg : g ∈ small F k) (hk : k< m) (s : ℕ) :
    IsCoprime Q (X^s*(X^k+g)) := by
  have l : X^k+g ∈ mons F k := mem_image_of_mem _ hg
  obtain ⟨a,b⟩ := mem_mons.mp l
  exact (LUFlag.coprime hq hm a.ne_zero (by omega) s).symm

lemma congruent (d : Q ∣ f-X^s*U*g) :
    Q ∣ poly n s K z f g - poly n s K z (X^s*U*g) g := by
  apply dvd_trans d
  exact ⟨X^(compressedWidth n+1)*g-X^(1-s)*(f+X^s*U*g)-2*C z*g,by unfold poly;ring⟩

lemma norm_eq (hn : 5≤n) (hz : origin n K z) (hs : s≤1) (U g : F[X]) :
    X^(LUCount.c n)*poly n s K z (X^s*U*g) g =
      X^s*g^2*H n K (C z+X^(LUCount.c n)*U) := by
  have l : n/2=compressedWidth n + LUCount.c n := by unfold compressedWidth LUCount.c;omega
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
  · have he : LUCount.c n=1 := by unfold LUCount.c;omega
    have e := congrArg (C : F →+* F[X]) (hz.2 a)
    rw [map_mul,map_neg] at e
    unfold poly H
    rw [l,he,a]
    interval_cases s
    · simp [pow_succ]
      linear_combination g^2*e
    · simp [pow_succ]
      linear_combination X*g^2*e
  · have he : LUCount.c n=0 := by unfold LUCount.c;omega
    unfold poly H
    rw [l,he,a,hz.1 a]
    interval_cases s <;> simp only [if_true,map_zero,Nat.reduceSubDiff,
      pow_zero,pow_one,Nat.add_zero,pow_succ] <;> ring

lemma test (hn : 5≤n) (hz : origin n K z) (hs : s≤1)
    (hq : Q ∈ primes F (compressedWidth n)) (hm : 2≤compressedWidth n)
    (hg : g ∈ small F k) (hk : k<compressedWidth n)
    (d : Q ∣ f-X^s*U*(X^k+g)) :
    Q ∣ poly n s K z f (X^k+g) ↔ Q ∣ H n K (C z+X^(LUCount.c n)*U) := by
  have a := cop hq hm hg hk s
  have v : IsCoprime Q (X^s*(X^k+g)^2) :=
    (IsCoprime.mul_right_iff.mp a).1.mul_right ((IsCoprime.mul_right_iff.mp a).2.pow_right)
  have w := (IsCoprime.mul_right_iff.mp (cop hq hm hg hk (LUCount.c n))).1
  have u := norm_eq hn hz hs U (X^k+g)
  have t := congruent (n:=n) (K:=K) (z:=z) d
  constructor
  · intro e
    have p := dvd_mul_of_dvd_right ((dvd_sub_right e).mp t) (X^(LUCount.c n))
    rw [u] at p
    exact v.dvd_of_dvd_mul_left p
  · intro e
    have p := dvd_mul_of_dvd_right e (X^s*(X^k+g)^2)
    rw [←u] at p
    exact (dvd_sub_left (w.dvd_of_dvd_mul_left p)).mp t

lemma unique (hq : Q ∈ primes F m) (hm : 2≤ m)
    (hg : g ∈ small F k) (hk : k< m) (hu : U ∈ small F m) (hv : V ∈ small F m)
    (d : Q ∣ f-X^s*U*(X^k+g)) (t : Q ∣ f-X^s*V*(X^k+g)) : U=V := by
  obtain ⟨q,_,eq⟩ := mem_primes.mp hq
  have he : Q.degree=↑m := (degree_eq_natDegree q.ne_zero).trans (by rw [eq])
  have p : Q ∣ X^s*(X^k+g)*(U-V) := by
    convert dvd_sub t d using 1
    ring
  exact short_eq q.ne_zero ((mem_small.mp hu).trans_eq he.symm)
    ((mem_small.mp hv).trans_eq he.symm) ((cop hq hm hg hk s).dvd_of_dvd_mul_left p)

lemma eq_rep {u v : F[X]} (h : splitTest Q (X^s*U) k) (l : Q.natDegree=m) (hk : k≤ m)
    (hf : f ∈ small F (m-k)) (hg : g ∈ small F k)
    (hu : u ∈ small F (m-k)) (hv : v ∈ small F k)
    (d : Q ∣ f-X^s*U*(X^k+g)) (t : Q ∣ u-X^s*U*(X^k+v)) : (f,g)=(u,v) := by
  have z : Q ∣ f-u-X^s*U*(g-v) := by convert dvd_sub d t using 1;ring
  have low {i} (a : F[X]) (ha : a ∈ small F i) : Low a i :=
    (degree_lt_iff_coeff_zero _ _).mp (mem_small.mp ha)
  have a := h.2 _ _ (show m-k+k=Q.natDegree by omega) le_rfl _ _
    (sub_low (low f hf) (low u hu)) (sub_low (low g hg) (low v hv)) z
  exact Prod.ext (sub_eq_zero.mp a.1) (sub_eq_zero.mp a.2)

lemma extend (h : splitTest Q (X^s*U) k) (l : Q.natDegree=m) (hk : k< m)
    (hf : f ∈ small F (m-k)) (hg : g ∈ small F k)
    (d : Q ∣ f-X^s*U*(X^k+g)) :
    ¬ splitTest Q (X^s*U) (k+1) ↔ f.coeff (m-k-1)=0 := by
  have lf : Low f (m-k-1+1) := by
    rw [show m-k-1+1=m-k by omega]
    exact (degree_lt_iff_coeff_zero _ _).mp (mem_small.mp hf)
  have lg : Low g k := (degree_lt_iff_coeff_zero _ _).mp (mem_small.mp hg)
  rw [LUHeads.extension h (show m-k-1+1+k=Q.natDegree by omega) lf lg d,not_not]

end
end LUPivotNorm

open Polynomial Finset Classical LUCount LUPoly LUMark LUMoment LUPivotNorm LUHeads LUCurve LUGap in
theorem lu_pivot_norm_records {F : Type} [Field F] [Fintype F] {n r : ℕ} {Q : F[X]} {z K : F}
    (hn : 5≤n) (hz : origin n K z) (hq : Q ∈ primes F (compressedWidth n))
    (hr : r<(n-2)/2) (loss : Bool) :
    (pool n r K z Q loss).card = (records n r K z Q loss).card := by
  let m := compressedWidth n
  let k := r/2
  let s := r%2
  have hm : 2≤ m := by unfold m compressedWidth LUCount.c;omega
  have hk : k< m := by unfold k m compressedWidth LUCount.c;omega
  have hs : s≤1 := by unfold s;omega
  obtain ⟨q,_,qd⟩ := mem_primes.mp hq
  have hq' : Q.degree=↑m := (degree_eq_natDegree q.ne_zero).trans (by rw [qd])
  let A := pool n r K z Q loss
  let D := records n r K z Q loss
  have ex (U) (hu : U ∈ A) :
      ∃ p : F[X] × F[X], p ∈ D ∧ Q ∣ p.1-X^s*U*(X^k+p.2) := by
    obtain ⟨u,h,d,v⟩ := mem_filter.mp hu
    have a := LUPivotNorm.shift h.1
    obtain ⟨f,g,hf,hg,b⟩ := LUHeads.solve hq' a (show m-k+k=m by omega)
    have l : f ∈ small F (m-k) := mem_small.mpr ((degree_lt_iff_coeff_zero ..).mpr hf)
    have p : g ∈ small F k := mem_small.mpr ((degree_lt_iff_coeff_zero ..).mpr hg)
    exact ⟨(f,g),mem_filter.mpr ⟨mem_product.mpr ⟨l,p⟩,(LUPivotNorm.test hn hz hs hq hm p hk b).mpr d,
      fun t => (LUPivotNorm.extend a qd hk l p b).mp (v t),U,u,h,b⟩,b⟩
  choose w hw using ex
  apply card_bij w (fun u h => (hw u h).1)
  · intro U hu V hv e
    have d := (hw U hu).2
    rw [e] at d
    have p := (mem_product.mp (mem_filter.mp (hw V hv).1).1).2
    exact LUPivotNorm.unique hq hm p hk (mem_filter.mp hu).1 (mem_filter.mp hv).1 d (hw V hv).2
  · rintro ⟨f,g⟩ t
    obtain ⟨u,d,v,U,hu,prior,dv⟩ := mem_filter.mp t
    obtain ⟨a,b⟩ := mem_product.mp u
    have pass := LUPivotNorm.shift prior.1
    have l : U ∈ A := mem_filter.mpr ⟨hu,prior,(LUPivotNorm.test hn hz hs hq hm b hk dv).mp d,
      fun e => (LUPivotNorm.extend pass qd hk a b dv).mpr (v e)⟩
    obtain ⟨a',b'⟩ := mem_product.mp (mem_filter.mp (hw U l).1).1
    exact ⟨U,l,eq_rep pass qd hk.le a' b' a b (hw U l).2 dv⟩
