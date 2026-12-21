import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_observable_minimal_coloring

Topic: quantum   Node: db1784c8af08

Provenance: original. Related work: OP-4066. See arXiv:2509.17782, Definition 4.1, for the coloring of an operator system by projections, and arXiv:2610.36076, Theorem 2, for families selected from a Pauli basis. Experiments 70852 and 70853.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r=k² with k an integer at least two. Suppose k Hermitian projections P s sum to the identity, with P s times A i times P s a complex scalar multiple of P s for every s and i. Then m=(k−1)(r+1) and (m+r+1)²=r(r+1)².
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatColor
open QUniform FlatAction FlatCode
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t : ℝ}

lemma sum_norm (hk : 0 < k) (D : Fam r k) :
    energy (∑ s,D s) ≤ (k:ℝ)*∑ s, energy (D s) := by
  let T := ∑ s, D s
  have h : 0 ≤ ∑ s, energy ((k:ℂ) • D s - (1:ℂ) • T) :=
    sum_nonneg fun _ _ => ep _
  have p : ∑ s, ((D s)ᴴ*T).trace.re = energy T := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,← conjTranspose_sum]
    rfl
  simp only [cs0,Complex.normSq_natCast,map_natCast,map_one,mul_one,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,p,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : 0 < (k:ℝ))
  change (k:ℝ)*energy T ≤ _
  nlinarith only [h]

lemma row (hk : 0 < k) (u : Fin k → ℝ) (s : Fin k) (h : ∑ j, u j = 0) :
    (k:ℝ)*(u s)^2 ≤ ((k:ℝ)-1)*∑ j,(u j)^2 := by
  have a := sum_erase_add _ u (mem_univ s)
  have a' : ∑ j ∈ univ.erase s, u j = -u s := by rw [h] at a;linarith
  have b := sum_erase_add _ (fun j => (u j)^2) (mem_univ s)
  have z := sq_sum_le_card_mul_sum_sq (s:=univ.erase s) (f:=u)
  rw [a',neg_sq,card_erase_of_mem (mem_univ s),card_univ,Fintype.card_fin,
    Nat.cast_sub hk,Nat.cast_one] at z
  rw [← b]
  linarith

def atom (A : Fam r m) (B : Mat r) (i : Fin m) : Mat r :=
  (A i * B).trace • B

lemma gram (ha : ∀ i, (A i).IsHermitian) (B : Fam r k) (bh : ∀ s, (B s).IsHermitian)
    (bp : ∀ s, part A (B s) = B s) :
    ∑ i, energy (∑ s, atom A (B s) i) =
      ∑ s, ∑ u, (B s * B u).trace.re^2 := by
  have q (s u : Fin k) :
      ∑ i, (((atom A (B s) i)ᴴ * atom A (B u) i).trace).re =
        (B s * B u).trace.re^2 := by
    have e (i : Fin m) : ((atom A (B s) i)ᴴ * atom A (B u) i).trace =
        conj (A i*B s).trace * (A i*B u).trace * (B s*B u).trace := by
      rw [atom,atom,conjTranspose_smul,(bh s).eq,Matrix.smul_mul,Matrix.mul_smul,
        trace_smul,trace_smul,Complex.star_def,smul_eq_mul,smul_eq_mul,mul_assoc]
    have v (i : Fin m) : conj (A i*B s).trace =
        ((A i)ᴴ*B s).trace := by
      rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,(bh s).eq,trace_mul_comm]
    have z : (∑ i, conj (A i*B s).trace * (A i*B u).trace) = (B s*B u).trace := by
      have w := congrArg (fun X : Mat r => (Xᴴ*B u).trace) (bp s)
      simp only [part,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,trace_sum,
        Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.star_def,(bh s).eq] at w
      simpa only [v,fun i => (ha i).eq] using w
    simp_rw [e]
    rw [← Complex.re_sum,← sum_mul,z]
    conv_lhs => rw [← hermreal (bh s) (bh u)]
    simp [sq]
  simp only [energy,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [q u s,trace_mul_comm]

lemma centered (ha : ∀ i, (A i).IsHermitian) (hk : 2 ≤ k) (B : Fam r k) (bh : ∀ s, (B s).IsHermitian)
    (bp : ∀ s, part A (B s) = B s) (bn : ∀ s, energy (B s) = r*t)
    (bz : ∑ s, B s = 0) (D : Fin k → Fin m → Mat r)
    (hd : ∀ i, ∑ s, D s i = ∑ s, atom A (B s) i) :
    (k:ℝ)*((r:ℝ)*t)^2 ≤ ((k:ℝ)-1)*(∑ s, ∑ i, energy (D s i)) := by
  have g : (k:ℝ)*((k:ℝ)*((r:ℝ)*t)^2) ≤
      ((k:ℝ)-1)*(∑ i, energy (∑ s, atom A (B s) i)) := by
    rw [gram ha B bh bp, mul_sum]
    have const : (∑ _ : Fin k, (k:ℝ)*((r:ℝ)*t)^2) = (k:ℝ)*((k:ℝ)*((r:ℝ)*t)^2) := by simp
    rw [← const]
    refine sum_le_sum fun s _ => ?_
    have hz : ∑ u,(B s * B u).trace.re=0 := by
      rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,bz,Matrix.mul_zero,trace_zero]
      rfl
    have a := row (by omega : 0 < k) (fun u => (B s * B u).trace.re) s hz
    have e := bn s
    rw [energy,(bh s).eq] at e
    rwa [e] at a
  have v : ∑ i, energy (∑ s, atom A (B s) i) ≤ (k:ℝ)*(∑ s, ∑ i, energy (D s i)) := by
    rw [sum_comm (f:=fun s i => energy (D s i)),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← hd]
    exact sum_norm (by omega) (fun s => D s i)
  have p : 1 < (k:ℝ) := by exact_mod_cast (show 1<k by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
  linarith only [g,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr p.le)]

def defect (A : Fam r m) (B : Mat r) (i : Fin m) : Mat r :=
  atom A B i - (r:ℂ) • part A (B * A i)

lemma defect_energy (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (et : t=c*r) {B : Mat r} (bh : B.IsHermitian) (bp : part A B=B)
    (bn : energy B=r*t) (bt : B.trace=0) :
    ∑ i, energy (defect A B i) =
    ((r:ℝ)*t)^2 + (r:ℝ)^2*t*(t*(t+3)-r) - 2*r*(B*B*B).trace.re := by
  have e : ∑ i, energy (part A (B * A i)) = t*(t*(t+3)-r) := by
    rw [genR h ha ht hg,bp,bn,bt,map_zero,et]
    ring
  have s : ∑ i, energy (atom A B i) = ((r:ℝ)*t)^2 := by
    obtain ⟨_,sb⟩ := coord ha bh bp bn
    have f (i : Fin m) : energy (atom A B i) = (A i*B).trace.re^2 * energy B := by
      rw [atom,esc,← hermreal (ha i) bh,Complex.normSq_ofReal,Complex.ofReal_re,sq]
    simp_rw [f]
    rw [← sum_mul,sb,bn,sq]
  have eq : ∑ i, ((atom A B i)ᴴ * part A (B*A i)).trace = (B*B*B).trace := by
    have e1 (i : Fin m) : ((atom A B i)ᴴ * part A (B*A i)).trace =
        (B*B*((A i*B).trace • A i)).trace := by
      have er : conj (A i*B).trace=(A i*B).trace := by
        rw [← hermreal (ha i) bh,Complex.conj_ofReal]
      rw [atom,conjTranspose_smul,bh.eq,Complex.star_def,er,Matrix.smul_mul,
        trace_smul,← self (A:=A),bp,Matrix.mul_smul,trace_smul,Matrix.mul_assoc]
    simp_rw [e1]
    rw [← trace_sum,← Matrix.mul_sum,← part,bp]
  have de (i : Fin m) : energy (defect A B i) =
      energy (atom A B i) + (r:ℝ)*energy (part A (B * A i))*(r:ℝ) -
      2*(r:ℝ)*((atom A B i)ᴴ * part A (B*A i)).trace.re := by
    have hh := cs0 (atom A B i) (part A (B*A i)) 1 (r:ℂ)
    simp only [one_smul,map_one,one_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Complex.normSq_natCast] at hh
    rw [defect,hh]
    ring
  simp_rw [de]
  rw [sum_sub_distrib,sum_add_distrib,s,← sum_mul,← mul_sum,e,← mul_sum,← Complex.re_sum,eq]
  ring

lemma all_rows (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (et : t=c*r) (hk : 2 ≤ k) (tp : 0 < t)
    (B : Fam r k) (bh : ∀ s, (B s).IsHermitian)
    (bp : ∀ s, part A (B s) = B s) (bn : ∀ s, energy (B s) = r*t)
    (bt : ∀ s,(B s).trace=0) (bz : ∑ s, B s = 0)
    (lo : ∀ s, t*(2*(k:ℝ)*(t+1)^2-r*(t+3)) ≤ (B s*B s*B s).trace.re) :
    (k:ℝ)*((r:ℝ)*t)^2 ≤ ((k:ℝ)-1)*(k*((r*t)^2+(r:ℝ)^2*t*(t*(t+3)-r)
        -2*r*(t*(2*(k:ℝ)*(t+1)^2-r*(t+3))))) := by
  have dx (i : Fin m) : ∑ s, defect A (B s) i = ∑ s, atom A (B s) i := by
    have pz : ∑ s, part A (B s*A i) = 0 := by
      simp only [part]
      rw [sum_comm]
      simp only [← sum_smul,← trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,bz,Matrix.zero_mul,
        Matrix.mul_zero,trace_zero,zero_smul,sum_const_zero]
    simp only [defect,sum_sub_distrib,← smul_sum,pz,smul_zero,sub_zero]
  refine (centered ha hk B bh bp bn bz (fun s => defect A (B s)) dx).trans ?_
  have p : 1 < (k:ℝ) := by exact_mod_cast (show 1<k by omega)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr p.le)
  have each (s : Fin k) : ∑ i, energy (defect A (B s) i) ≤
      ((r:ℝ)*t)^2+(r:ℝ)^2*t*(t*(t+3)-r)-2*r*(t*(2*(k:ℝ)*(t+1)^2-r*(t+3))) := by
    rw [defect_energy h ha ht hg et (bh s) (bp s) (bn s) (bt s)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (lo s) (by positivity)) _
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun s _ => each s)

lemma arithmetic {q : ℝ} (hq : 2 ≤ q) (ht : 0 < t)
    (he : t+1 ≤ q) (hp : q^2 ≤ t*(t+3))
    (hg : q*(q^2*t)^2 ≤ (q-1)*(q*((q^2*t)^2+(q^2)^2*t*(t*(t+3)-q^2)
        -2*q^2*(t*(2*q*(t+1)^2-q^2*(t+3))))))
    (hcase : q=2 ∨ 3 ≤ q) : t+1=q := by
  rcases hcase with rfl|h
  · nlinarith
  have p : 0 < q^3+q^2*t-5*q*t-6*q+4*t+4 := by
    have a : 0 ≤ (q-3)*(q^2+3*q+1) := mul_nonneg (by linarith) (by nlinarith)
    have b : 0 ≤ (q-3)^2*t := by positivity
    have e : 0 ≤ (q-3)*t := mul_nonneg (by linarith) ht.le
    nlinarith only [a,b,e,he,h,ht]
  by_contra g
  have v : 0 < q^4*t*((q-t-1)*(q^3+q^2*t-5*q*t-6*q+4*t+4)) :=
    mul_pos (by positivity) (mul_pos (by linarith only [lt_of_le_of_ne he g]) p)
  linarith only [hg,v]

lemma ranks (hr : r=k^2) (hk : 2 ≤ k)
    (hc : 0 < c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Fam r k) (ph : ∀ s,(P s).IsHermitian) (pp : ∀ s,P s * P s = P s)
    (pe : ∑ s,P s = 1) (hp : ∀ s i, ∃ a : ℂ, P s * A i * P s = a • P s) :
    ∀ s,(P s).trace=k := by
  have hr' : 2 ≤ r := by rw [hr];nlinarith
  choose n hn using fun s => FlatIntegral.trace_integer (P s) (pp s)
  have hn' (s : Fin k) : n s ≤ k := by
    by_cases hz : 0 < n s
    · have u := (flat_observable_scalar_compression_bound hr' hz A c hc ha ht hg hf (P s)
        (ph s) (pp s) (hn s) (hp s)).1
      rw [hr] at u
      nlinarith
    omega
  have su : ∑ s,n s = r := by
    apply Nat.cast_injective (R:=ℂ)
    rw [Nat.cast_sum]
    simp_rw [← hn]
    rw [← trace_sum,pe,trace_one,Fintype.card_fin]
  intro s
  rw [hn]
  congr 1
  by_contra h
  have a := sum_lt_sum (s:=univ) (f:=n) (g:=fun _ => k) (fun u _ => hn' u)
    ⟨s,mem_univ s,lt_of_le_of_ne (hn' s) h⟩
  rw [su,hr,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq] at a
  exact (lt_irrefl _) a

lemma lift (hr : r=k^2) (hk : 2 ≤ k)
    (hc : 0 < c) (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (P : Fam r k) (ph : ∀ s,(P s).IsHermitian) (pp : ∀ s,P s * P s = P s)
    (pe : ∑ s,P s = 1) (hp : ∀ s i, ∃ a : ℂ, P s * A i * P s = a • P s)
    (pk : ∀ s,(P s).trace=k) (et : t=c*r) :
    t+1=k := by
  have hr' : 2 ≤ r := by rw [hr];nlinarith
  have tp : 0 < t := by rw [et];positivity
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  choose a ea using hp
  let B := fun s => (k:ℂ) • part A (P s)
  have bh (s : Fin k) : (B s).IsHermitian := by
    change (B s)ᴴ=B s
    simp [B,part_star ha,(ph s).eq]
  have bp (s : Fin k) : part A (B s) = B s := by
    simp only [B,part_scale,part_proj hg]
  have bt (s : Fin k) : (B s).trace=0 := by simp [B,part,trace_sum,ht]
  have bz : ∑ s, B s = 0 := by
    have q : ∑ s, part A (P s) = 0 := by
      simp only [part]
      rw [sum_comm]
      simp only [← sum_smul,← trace_sum,← Matrix.mul_sum,pe,Matrix.mul_one,ht,zero_smul,
        sum_const_zero]
    rw [show (∑ s,B s)=(k:ℂ) • ∑ s, part A (P s) by rw [smul_sum],q,smul_zero]
  have be (s : Fin k) : B s * P s = (t:ℂ) • P s := by
    have v := (compress hr' (by omega) hc h ha ht hg (ph s) (pp s) (pk s) (a s) (ea s)).2.2
    rw [show B s=(k:ℂ) • part A (P s) by rfl,Matrix.smul_mul,v,smul_smul,et]
    congr 1
    rw [hr]
    push_cast
    ring_nf
  have bn (s : Fin k) : energy (B s) = r*t := by
    have g := self (A:=A) (P s) (B s)
    rw [bp,trace_mul_comm (P s),be,trace_smul,smul_eq_mul,pk] at g
    apply Complex.ofReal_injective
    rw [ec,(bh s).eq,show B s=(k:ℂ) • part A (P s) by rfl]
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
    change (k:ℂ)*(part A (P s)*B s).trace=_
    rw [g,hr]
    push_cast
    ring
  have core (s : Fin k) := residual (bh s) (bn s) (bt s) (ph s) (pp s) (pk s) (be s)
    tp (psd h ha et tp (bh s) (bp s) (bn s))
  let s : Fin k := ⟨0,by omega⟩
  have q2 : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have kg : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have less : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
    rw [← sq,← q2]
    exact (core s).1
  have pos : (r:ℝ) ≤ t*(t+3) := by
    have z := genR h ha ht hg (B s)
    rw [bp,bn,bt,map_zero,mul_zero,add_zero] at z
    have v : 0 ≤ ∑ i, energy (part A (B s*A i)) := sum_nonneg (fun _ _ => ep _)
    rw [z,← et] at v
    have f : 0 ≤ t*(t*(t+3)-r) := by
      rw [et] at v ⊢
      nlinarith only [v]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left tp).mp f)
  have e := all_rows h ha ht hg et hk tp B bh bp bn bt bz (fun s => (core s).2)
  rw [q2] at e pos
  refine arithmetic kg tp less pos e ?_
  exact_mod_cast (show k=2 ∨ 3 ≤ k by omega)
end
end FlatColor

theorem flat_observable_minimal_coloring {r m k : ℕ} (hr : r=k^2) (hk : 2 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Fin k → Matrix (Fin r) (Fin r) ℂ) (ph : ∀ s,(P s).IsHermitian)
    (pp : ∀ s,P s * P s = P s) (pe : ∑ s,P s = 1)
    (hp : ∀ s i, ∃ a : ℂ, P s * A i * P s = a • P s) :
    m=(k-1)*(r+1) ∧ r*(r+1)^2=(m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have pk := FlatColor.ranks hr hk hc ha ht hg hf P ph pp pe hp
  have b := FlatColor.lift hr hk hc h ha ht hg P ph pp pe hp pk rfl
  have e : m=(k-1)*(r+1) := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_add,
      Nat.cast_one,QUniform.scale h ht hg,← b]
    ring
  refine ⟨e,?_⟩
  have g : m+r+1=k*(r+1) := by
    calc
      _ = (k-1)*(r+1)+1*(r+1) := by rw [e];ring
      _ = _ := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  rw [g,mul_pow,← hr]
