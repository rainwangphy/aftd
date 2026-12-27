import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableMinimalColoring
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_observable_two_codes

Topic: quantum   Node: 77cc95a542dd

Provenance: original. Related work: OP-4066. Related work includes arXiv:2509.17782, Definition 4.1, on full colorings of an operator system and arXiv:2610.36076, Theorem 2, on Pauli subsets. Extends flat_observable_minimal_coloring by a paired trace inequality.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Let k be an integer at least two and r=k². Suppose P and Q are Hermitian idempotent r by r matrices of trace k with P Q = 0. For every i suppose P A i P is a complex scalar multiple of P and Q A i Q is a complex scalar multiple of Q, allowing different scalars. Then m=(k−1)(r+1) and r(r+1)²=(m+r+1)².
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatPair
noncomputable section
open QUniform FlatCode FlatAction FlatColor
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t b : ℝ} {B C P Q : Mat r}

lemma minus (X Y : Mat r) : energy (X-Y) = energy X + energy Y - 2*(Xᴴ*Y).trace.re := by
  simpa using cs0 X Y 1 1

lemma atom_inner (ha : ∀ i, (A i).IsHermitian)
    (bh : B.IsHermitian) (bp : part A B = B) (ch : C.IsHermitian) :
    ∑ i, ((atom A B i)ᴴ * atom A C i).trace.re = (B*C).trace.re^2 := by
  have e (i : Fin m) : ((atom A B i)ᴴ * atom A C i).trace =
      (A i * B).trace * (A i * C).trace * (B*C).trace := by
    rw [atom,atom,conjTranspose_smul,bh.eq,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
      trace_smul,Complex.star_def,← hermreal (ha i) bh,Complex.conj_ofReal,smul_eq_mul,
      smul_eq_mul,mul_assoc]
  have q : ∑ i, (A i * B).trace * (A i * C).trace = (B*C).trace := by
    have z := congrArg (fun X : Mat r => (X*C).trace) bp
    simpa only [part,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul] using z
  rw [← Complex.re_sum]
  simp_rw [e]
  rw [← sum_mul,q,← hermreal bh ch]
  simp [sq]

lemma eval (ha : ∀ i, (A i).IsHermitian) (bh : B.IsHermitian) (bp : part A B = B)
    (Z : Mat r) :
    ∑ i, ((atom A B i)ᴴ * part A (Z*A i)).trace.re = (B*B*Z).trace.re := by
  have e1 (i : Fin m) : ((atom A B i)ᴴ * part A (Z*A i)).trace =
      (B*Z*((A i*B).trace • A i)).trace := by
    have er : conj (A i*B).trace=(A i*B).trace := by
      rw [← hermreal (ha i) bh,Complex.conj_ofReal]
    rw [atom,conjTranspose_smul,bh.eq,Complex.star_def,er,Matrix.smul_mul,
      trace_smul,← self (A:=A),bp,Matrix.mul_smul,trace_smul,Matrix.mul_assoc]
  simp_rw [e1]
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,← part,bp,trace_mul_cycle]
lemma paired (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (et : t=c*r)
    (bh : B.IsHermitian) (bp : part A B=B) (bn : energy B=r*t) (bt : B.trace=0)
    (ch : C.IsHermitian) (cp : part A C=C) (cn : energy C=r*t) (ct : C.trace=0)
    (bc : (B*C).trace.re = r*b) (rp : 0 < (r:ℝ)) :
    (B*B*(B-C)).trace.re + (C*C*(C-B)).trace.re ≤
      r*(t-b)*(t+b+(t*(t+3)-r)) := by
  let D := B-C
  have d : energy D = 2*r*(t-b) := by rw [show D=B-C from rfl,minus,bh.eq,bn,cn,bc];ring
  have f : ∑ i, energy (part A (D * A i)) = 2*(t*(t+3)-r)*(t-b) := by
    have dp : part A D=D := by simp only [D,part_sub,bp,cp]
    have dt : D.trace=0 := by simp [D,bt,ct]
    rw [genR h ha ht hg,dp,dt,map_zero,d,et]
    ring
  have s : ∑ i, energy (atom A B i - atom A C i) = 2*((r:ℝ)^2)*(t-b)*(t+b) := by
    have one (Y : Mat r) (yh : Y.IsHermitian) (yp : part A Y=Y)
        (yn : energy Y=r*t) : ∑ i, energy (atom A Y i) = (r*t)^2 := by
      have yy : (Y*Y).trace.re=r*t := by simpa only [energy,yh.eq] using yn
      rw [← yy,← atom_inner ha yh yp yh]
      rfl
    simp_rw [minus]
    rw [sum_sub_distrib,sum_add_distrib,one B bh bp bn,one C ch cp cn,
        ← mul_sum,atom_inner ha bh bp ch,bc]
    ring
  have u : 0 ≤ ∑ i, energy ((1:ℂ) • (atom A B i - atom A C i) -
      (r:ℂ) • part A (D*A i)) := sum_nonneg (fun _ _ => ep _)
  simp_rw [cs0] at u
  simp only [map_one,one_mul,Complex.normSq_natCast,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,conjTranspose_sub,Matrix.sub_mul,trace_sub,
    Complex.sub_re] at u
  rw [sum_sub_distrib,sum_add_distrib,s,← mul_sum,f,← mul_sum,← mul_sum,sum_sub_distrib,
    eval ha bh bp,eval ha ch cp] at u
  have g : (C*C*(C-B)).trace.re = -(C*C*D).trace.re := by
    simp only [D,Matrix.mul_sub,trace_sub,Complex.sub_re];ring
  rw [g]
  change (B*B*D).trace.re + _ ≤ _
  apply le_of_mul_le_mul_left _ rp
  linarith only [u]
structure Mark (A : Fam r m) (k : ℕ) (t : ℝ) (P B : Mat r) : Prop where
  ph : P.IsHermitian
  pp : P*P=P
  pk : P.trace=k
  bh : B.IsHermitian
  bp : part A B=B
  bn : energy B=r*t
  bt : B.trace=0
  be : B*P=(t:ℂ) • P
  link : B=(k:ℂ) • part A P
  pos : (B+(t:ℂ) • (1:Mat r)).PosSemidef
  neg : (-B+(t:ℂ) • (1:Mat r)).PosSemidef

lemma low (z : Mark A k t P B) (w : Mark A k t Q C)
    (eqr : (r:ℝ)=(k:ℝ)^2) (hk : 0 < k) (bc : (B*C).trace.re = r*b) :
    (k*(t+1)^2-2*r)*(t-b) - 2*t*(t+1)*(r-k*(t+1)) ≤ (B*B*(B-C)).trace.re := by
  let M := B + 1 - ((t:ℂ)+1) • P
  have mh : Mᴴ=M := by simp [M,z.bh.eq,z.ph.eq]
  have eb : P*B=(t:ℂ) • P := by
    simpa [z.bh.eq,z.ph.eq] using congrArg Matrix.conjTranspose z.be
  have mP : M*P = 0 := by
    rw [show M=B+1-((t:ℂ)+1) • P by rfl,Matrix.sub_mul,Matrix.add_mul,
      Matrix.one_mul,Matrix.smul_mul,z.pp,z.be,add_smul,one_smul,sub_self]
  have mm : Mᴴ*M = B*B+B+B+1-((t:ℂ)+1)^2 • P := by
    rw [mh,show M*M = M*(B+1-((t:ℂ)+1) • P) by rfl,
      Matrix.mul_sub,Matrix.mul_smul,mP,smul_zero,sub_zero]
    unfold M
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.one_mul,Matrix.smul_mul,eb]
    module
  have tb : (B*B).trace = (r:ℂ)*t := by
    simpa only [z.bh.eq,z.bn,Complex.ofReal_mul,Complex.ofReal_natCast] using (ec B).symm
  have v : (P*C).trace.re=k*b := by
    have g : (B*C).trace = (k:ℂ)*(P*C).trace := by
      rw [z.link,Matrix.smul_mul,trace_smul,self,w.bp,smul_eq_mul]
    rw [g,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,eqr] at bc
    apply mul_left_cancel₀ (show (k:ℝ)≠0 by exact_mod_cast hk.ne')
    linear_combination bc
  have norm : (Mᴴ*M).trace = (((t+1)*(r-k*(t+1)):ℝ):ℂ) := by
    rw [mm,trace_sub,trace_add,trace_add,trace_add,trace_one,Fintype.card_fin,
      trace_smul,smul_eq_mul,z.bt,z.pk,tb]
    push_cast
    ring
  have ps : (B-C+((2:ℂ)*t) • (1:Mat r)).PosSemidef := by
    convert z.pos.add w.neg using 1
    module
  have pm := (ps.conjTranspose_mul_mul_same Mᴴ).trace_nonneg.1
  rw [conjTranspose_conjTranspose,trace_mul_cycle,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,norm,mm,
    Matrix.sub_mul,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,
    Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,trace_add,trace_add,trace_add,
    Matrix.mul_sub B B C,Matrix.mul_sub P B C,trace_sub,trace_sub,trace_sub,
    z.bt,w.bt,eb,trace_smul,smul_eq_mul,z.pk,tb] at pm
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      Complex.one_re,Complex.one_im,Complex.zero_re,show (2:ℂ).re=2 by norm_num,
      show (2:ℂ).im=0 by norm_num,sq,bc,v] at pm
  linarith only [pm]
lemma numeric {q : ℝ} (hq : q=2 ∨ q=3 ∨ 4 ≤ q) (ht : 0 < t)
    (le : t+1 ≤ q) (cu : q^2 ≤ t*(t+3)) (bi : b ≤ q-t-2)
    (ineq : 2*((q*(t+1)^2-2*q^2)*(t-b) - 2*t*(t+1)*(q^2-q*(t+1))) ≤
      q^2*(t-b)*(t+b+(t*(t+3)-q^2))) : t+1=q := by
  by_contra ne
  have d : 0 < q-t-1 := by linarith only [lt_of_le_of_ne le ne]
  rcases hq with e|h
  · rw [e] at cu d; nlinarith [mul_pos (show 0 < 1-t by linarith) (show 0 < t+4 by linarith)]
  have ge : 3 ≤ q := by rcases h with h|h <;> linarith
  have u : 1 < t := by nlinarith
  have n : 0 < q := by linarith
  have w : 0 < 2*t+2-q := by nlinarith
  have poly : 4*t*(t+1) < (q*(q+t)-2*(t+1))*(2*t+2-q) := by
    rcases h with h|h
    · rw [h] at le ⊢
      nlinarith [mul_pos (show 0 < t-1 by linarith) (show 0 < 7-2*t by linarith)]
    have hi : 3/2 < t := by nlinarith
    have lo : (q:ℝ) - 3/2 < t := by
      by_contra! he
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ q+t+3/2 by linarith)]
    have e1 : 3 ≤ 2*t+2-q := by linarith
    have e2 : 2*t-1 ≤ q+t-2 := by linarith
    have e3 : q*(2*t-1) ≤ q*(q+t)-2*(t+1) := by nlinarith
    have e4 := mul_le_mul e3 e1 (by norm_num) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left le ht.le,mul_pos n (show 0 < 2*t-3 by linarith)]
  have x : q*(q+t)-2*(t+1) > 0 := pos_of_mul_pos_left
    (lt_trans (by positivity : 0 < 4*t*(t+1)) poly) w.le
  have e1 := mul_le_mul_of_nonneg_left (show 2*t+2-q ≤ t-b by linarith) x.le
  have e2 := mul_lt_mul_of_pos_left (poly.trans_le e1) (mul_pos n d)
  have e3 := mul_le_mul_of_nonneg_left bi (mul_nonneg (sq_nonneg q) (show 0 ≤ t-b by linarith))
  linarith only [ineq,e2,e3]
lemma build (hr : r=k^2) (hk : 2 ≤ k) (hc : 0 < c)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (et : t=c*r)
    (ph : P.IsHermitian) (pp : P*P=P) (pk : P.trace=k)
    (hp : ∀ i, ∃ a : ℂ, P*A i*P=a • P) :
    ∃ B, Mark A k t P B := by
  have hr' : 2 ≤ r := by rw [hr];nlinarith
  have tp : 0 < t := by rw [et];positivity
  choose a ea using hp
  let Y := (k:ℂ) • part A P
  have bh : Y.IsHermitian := by
    change Yᴴ=Y
    simp [Y,part_star ha,ph.eq]
  have bp : part A Y = Y := by simp only [Y,part_scale,part_proj hg]
  have bt : Y.trace=0 := by simp [Y,part,trace_sum,ht]
  have be : Y * P = (t:ℂ) • P := by
    have v := (compress hr' (by omega) hc h ha ht hg ph pp pk a ea).2.2
    rw [show Y=(k:ℂ) • part A P by rfl,Matrix.smul_mul,v,smul_smul,et]
    congr 1
    rw [hr]
    push_cast
    ring_nf
  have bn : energy Y = r*t := by
    have g := self (A:=A) P Y
    rw [bp,trace_mul_comm P,be,trace_smul,smul_eq_mul,pk] at g
    apply Complex.ofReal_injective
    rw [ec,bh.eq,show Y=(k:ℂ) • part A P by rfl]
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
    change (k:ℂ)*(part A P*Y).trace=_
    rw [g,hr]
    push_cast
    ring
  refine ⟨Y,ph,pp,pk,bh,bp,bn,bt,be,rfl,psd h ha et tp bh bp bn,?_⟩
  have p : part A (-Y) = -Y := by
    simpa only [neg_one_smul,bp] using part_scale A (-1:ℂ) Y
  have n : energy (-Y) = r*t := by simpa [energy] using bn
  exact psd h ha et tp bh.neg p n

lemma correlation (ht : ∀ i,(A i).trace=0) (ha : ∀ i,(A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (w : Mark A k t Q C) (pq : P*Q=0)
    (eqr : (r:ℝ)=(k:ℝ)^2) (rp : 0 < (r:ℝ)) (bc : (B*C).trace.re=r*b) :
    b ≤ k-t-2 := by
  let Y := (k:ℂ) • (P+Q) - (2:ℂ) • (1:Mat r)
  have e0 : part A (1:Mat r) = 0 := by simp [part,ht]
  have e : part A Y=B+C := by
    rw [show Y=(k:ℂ) • (P+Q) - (2:ℂ) • (1:Mat r) by rfl,part_sub,part_scale,
      part_scale,e0,smul_zero,sub_zero,part_add,smul_add,← z.link,← w.link]
  have n : energy Y = 2*(r:ℝ)*(k-2) := by
    have qp : Q*P=0 := by
      simpa [z.ph.eq,w.ph.eq] using congrArg Matrix.conjTranspose pq
    have g : energy (P+Q) = 2*(k:ℝ) := by
      simp [energy,z.ph.eq,w.ph.eq,Matrix.add_mul,Matrix.mul_add,z.pp,w.pp,pq,qp,
        trace_add,z.pk,w.pk,two_mul]
    rw [show Y=(k:ℂ) • (P+Q) - (2:ℂ) • (1:Mat r) by rfl,cs0,g,eu 1 (by simp),
      conjTranspose_add,z.ph.eq,w.ph.eq,Matrix.mul_one,trace_add,z.pk,w.pk]
    norm_num [eqr]
    ring
  have p := ep (Y-part A Y)
  rw [projnorm ha hg,n,e,diag_cross,z.bn,w.bn,z.bh.eq,w.bh.eq,trace_mul_comm C,bc] at p
  apply le_of_mul_le_mul_left _ rp
  linarith only [p]
lemma close (hr : r=k^2) (hk : 2 ≤ k) (hc : 0 < c)
    (h : flat A c) (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (et : t=c*r)
    (z : Mark A k t P B) (w : Mark A k t Q C) (pq : P*Q=0) :
    t+1=k := by
  have hr' : 2 ≤ r := by rw [hr];nlinarith
  have tp : 0 < t := by rw [et];positivity
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  let b := (B*C).trace.re / r
  have bc : (B*C).trace.re = r*b := (mul_div_cancel₀ _ rp.ne').symm
  have cb : (C*B).trace.re = r*b := by rw [trace_mul_comm,bc]
  have q2 : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have kg : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have less : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
    rw [← sq,← q2]
    exact (residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos).1
  have pos : (r:ℝ) ≤ t*(t+3) := by
    have e := genR h ha ht hg B
    rw [z.bp,z.bn,z.bt,map_zero,mul_zero,add_zero] at e
    have v : 0 ≤ ∑ i, energy (part A (B*A i)) := sum_nonneg (fun _ _ => ep _)
    rw [e] at v
    have f : 0 ≤ t*(t*(t+3)-r) := by
      rw [et] at v ⊢
      nlinarith only [v]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left tp).mp f)
  have x := low z w q2 (by omega) bc
  have y := low w z q2 (by omega) cb
  have v := paired h ha ht hg et z.bh z.bp z.bn z.bt w.bh w.bp w.bn w.bt bc rp
  have bi := correlation ht ha hg z w pq q2 rp bc
  rw [q2] at pos x y v
  refine numeric ?_ tp less pos bi ?_
  · exact_mod_cast (show k=2 ∨ k=3 ∨ 4≤k by omega)
  · linarith only [x,y,v]
end
end FlatPair

theorem flat_observable_two_codes {r m k : ℕ} (hr : r=k^2) (hk : 2 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (Q : Matrix (Fin r) (Fin r) ℂ) (qh : Q.IsHermitian) (qq : Q * Q = Q) (qk : Q.trace = k)
    (hq : ∀ i, ∃ a : ℂ, Q * A i * Q = a • Q) (pq : P*Q=0) :
    m=(k-1)*(r+1) ∧ r*(r+1)^2=(m+r+1)^2 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  obtain ⟨B,z⟩ := FlatPair.build hr hk hc h ha ht hg rfl ph pp pk hp
  obtain ⟨C,w⟩ := FlatPair.build hr hk hc h ha ht hg rfl qh qq qk hq
  have b := FlatPair.close hr hk hc h ha ht hg rfl z w pq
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
