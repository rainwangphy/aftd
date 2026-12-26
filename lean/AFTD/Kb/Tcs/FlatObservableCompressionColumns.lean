import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_compression_columns

Topic: quantum   Node: 54c52b21f169

Provenance: original. Related work: OP-4066. Reuses the scalar compression bound for the upper bound on the largest eigenspace. Compare the dimension threshold for a correctable subspace in arXiv:2612.14414 and the Pauli selections of arXiv:2610.36076, Theorem 2.

Let r and m be natural numbers. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some positive real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². Suppose r is at least two, k is a positive integer, and P is a Hermitian r by r matrix with P²=P and trace k. Suppose for each i there is a complex number a such that P times A i times P equals a times P. Then k times (r minus k) plus one is at most m.
-/

open scoped Matrix ComplexConjugate
open Finset Matrix
namespace FlatFiber
noncomputable section
open QUniform FlatCode FlatAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
variable {r m k l : ℕ} {A : Fam r m} {c : ℝ} {P Z R : Mat r}

lemma support (B : Mat r) (bh : B.IsHermitian) :
    ∃ H S : Mat r, H.IsHermitian ∧ H * H = H ∧ B * H = 0 ∧ S * B = 1-H ∧
      H * S = 0 ∧ S * H = 0 := by
  classical
  let U : Mat r := bh.eigenvectorUnitary
  let d := fun i => (bh.eigenvalues i : ℂ)
  let p := fun i => if d i = 0 then (1:ℂ) else 0
  let s := fun i => (d i)⁻¹
  let T := fun f : Fin r → ℂ => U * diagonal f * Uᴴ
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self bh.eigenvectorUnitary
  have ev : B = T d := by
    simpa [T,U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using bh.spectral_theorem
  have prod (f g : Fin r → ℂ) : T f * T g = T (fun i => f i*g i) := by
    unfold T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,diagonal_mul_diagonal]
  have z : T 0 = 0 := by simp [T]
  have one : T 1 = 1 := by simpa [T] using mul_eq_one_comm.mp hu
  have sub : T (fun i => 1 - p i) = T 1 - T p := by
    have diag : diagonal (fun i => 1 - p i) = diagonal (1 : Fin r → ℂ) - diagonal p := (diagonal_sub (1 : Fin r → ℂ) p).symm
    simp only [T,diag, Matrix.mul_sub,Matrix.sub_mul]
  refine ⟨T p,T s,?_,?_,?_,?_,?_,?_⟩
  · change (T p)ᴴ = T p
    have hp : (diagonal p)ᴴ = diagonal p := by
      ext i j
      by_cases he : i=j <;> simp [p,he,Ne.symm]
    simp [T,hp,Matrix.mul_assoc]
  · rw [prod]
    congr 1
    funext i
    simp [p]
  · rw [ev,prod,← z]
    congr 1
    funext i
    simp [p]
  · rw [ev,prod,← one,← sub]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [s,p,h]
  · rw [prod,← z]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [s,p,h]
  · rw [prod,← z]
    congr 1
    funext i
    by_cases h : d i = 0 <;> simp [s,p,h]

lemma tr_compl {n : ℕ} {M : Mat n} (e : M*M=M) :
    ∃ b : ℕ, (n:ℂ) = M.trace + b := by
  have h : ((1:Mat n)-M)*(1-M)=1-M := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,e,sub_self,sub_zero]
  obtain ⟨b,hb⟩ := FlatIntegral.trace_integer _ h
  rw [trace_sub,trace_one,Fintype.card_fin] at hb
  exact ⟨b,by linear_combination hb⟩

lemma coeffs (pp : P*P=P) (pk : P.trace=k)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P) :
    part A P = (k:ℂ) • (∑ i, a i • A i) := by
  have tr (i : Fin m) : (A i*P).trace = (k:ℂ)*a i := by
    calc
      _ = (P*A i*P).trace := by rw [trace_mul_cycle,pp,trace_mul_comm]
      _ = _ := by rw [ac,trace_smul,pk,smul_eq_mul,mul_comm]
  simp only [part,tr,smul_sum,smul_smul]

lemma column (h : flat A c) (pp : P*P=P) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (z : Z = ∑ i, a i • A i) (Y : Mat r) :
    part A (Y*P) * P = ((c:ℂ) • (1:Mat r) - Z) * (Y*P) + ((c:ℂ)*(Y*P).trace) • P := by
  have e : avg A (Y*P)*P = Z*(Y*P) := by
    rw [z]
    simp only [avg,Matrix.sum_mul,Matrix.smul_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_assoc,ac,Matrix.mul_smul]
  have g := congrArg (fun M : Mat r => M*P) (channel h (Y*P))
  rw [Matrix.add_mul,e,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc Y,pp,
    Matrix.smul_mul,Matrix.one_mul, smul_add,smul_smul] at g
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  exact (eq_sub_of_add_eq' g).trans (by abel)

lemma rank_bound (h : flat A c) (pp : P*P=P) (pk : P.trace=k)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (z : Z = ∑ i, a i • A i)
    (rs : R*((c:ℂ) • (1:Mat r)-Z)=1-P) (b : ℂ)
    (bp : b*((k:ℂ)*c)=1) (rp : R*P=b • P) (pr : P*R=b • P) :
    k*(r-k)+1 ≤ m := by
  let M := Matrix.of fun i j => (A i * (R * A j * P)).trace
  have id (j : Fin m) : R * part A (R * A j * P) * P = R * A j * P := by
    have q : (R*A j*P).trace = b*a j*k := by
      rw [trace_mul_cycle,pr,Matrix.smul_mul,trace_smul,smul_eq_mul]
      have t : (P*A j).trace = a j*k := by
        rw [← show (P*A j*P).trace = (P*A j).trace by rw [trace_mul_cycle,pp],
          ac,trace_smul,pk,smul_eq_mul]
      rw [t,mul_assoc]
    have f : P*(R*A j*P) = (b*a j) • P := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pr,Matrix.smul_mul,Matrix.smul_mul,ac,smul_smul]
    have w : (c:ℂ)*(b*a j*k)*b = b*a j := by
      linear_combination b*a j*bp
    rw [Matrix.mul_assoc,column h pp ac z,Matrix.mul_add,← Matrix.mul_assoc,rs,
      Matrix.sub_mul,Matrix.one_mul,f,Matrix.mul_smul,rp,q,smul_smul,w,sub_add_cancel]
  have mm : M*M=M := by
    ext i j
    simp only [M,Matrix.mul_apply,of_apply]
    conv_rhs => rw [← id j]
    simp only [part,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul]
    exact sum_congr rfl fun u _ => mul_comm _ _
  have g : R * avg A P = (k:ℂ) • ((1:Mat r)-P) + ((c:ℂ)*b) • P := by
    have v := congrArg (fun T : Mat r => R*T) (channel h P)
    rw [coeffs pp pk ac,← z,pk,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_add,rp,Matrix.mul_smul,Matrix.mul_one,smul_add,smul_smul,smul_smul] at v
    rw [← rs,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,
      mul_comm (k:ℂ) (c:ℂ)]
    exact (eq_sub_of_add_eq v).trans (by abel)
  have tr : M.trace = (k:ℂ)*((r:ℂ)-k)+1 := by
    have e : M.trace = (R * avg A P).trace := by
      simp only [trace,diag_apply,M,of_apply,avg,Matrix.mul_sum, Matrix.sum_apply]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => (R*(A j*P*A j)) i i)]
      refine sum_congr rfl fun j _ => ?_
      change (A j * (R * A j * P)).trace = (R*(A j*P*A j)).trace
      rw [trace_mul_comm (A j)]; simp only [Matrix.mul_assoc]
    rw [e,g,trace_add,trace_smul,trace_smul,trace_sub,trace_one,Fintype.card_fin,pk,
      smul_eq_mul,smul_eq_mul]
    linear_combination bp
  obtain ⟨u,hu⟩ := tr_compl mm
  rw [tr] at hu
  obtain ⟨d,hd⟩ := tr_compl pp
  rw [pk] at hd
  have de : r=k+d := by exact_mod_cast hd
  have me : m=k*d+1+u := by
    rw [hd,add_sub_cancel_left] at hu
    exact_mod_cast hu
  rw [me,de,Nat.add_sub_cancel_left]
  omega

lemma lift (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ph : P.IsHermitian) (pp : P*P=P)
    {a : Fin m → ℂ} (ar : ∀ i, conj (a i)=a i)
    (az : ∑ i, a i • (P*A i*P) = (c:ℂ) • P) (aa : ∑ i, a i*a i = c) :
    ∀ i, P*A i*P=a i • P := by
  let U := fun i => P*A i*P
  let V := fun i => U i - a i • P
  have ux (i : Fin m) : (U i).trace = (A i*P).trace := by
    unfold U
    rw [trace_mul_cycle,pp,trace_mul_comm]
  have vh (i : Fin m) : (V i).IsHermitian := by
    change (V i)ᴴ=V i
    simp [V,U,conjTranspose_smul,ph.eq,(ha i).eq,ar,Matrix.mul_assoc]
  have vt (i : Fin m) : conj (V i).trace = (V i).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,(vh i).eq]
  have eq (i : Fin m) :
      V i*V i + (V i).trace • V i =
      (P*(A i*P*A i)*P + (A i*P).trace • U i) -
      (2 + P.trace) • (a i • U i) + (1 + P.trace) • ((a i*a i) • P) -
      (a i*(U i).trace) • P := by
    have l : P * U i = U i := by unfold U;rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
    have r' : U i * P = U i := by unfold U;rw [Matrix.mul_assoc,pp]
    have q : U i*U i = P*(A i*P*A i)*P := by
      unfold U
      rw [Matrix.mul_assoc (P*A i) P,← Matrix.mul_assoc P,← Matrix.mul_assoc P,pp]
      simp only [Matrix.mul_assoc]
    unfold V
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,q,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,pp,l,r',trace_sub,trace_smul,
      smul_eq_mul,ux]
    module
  have t : ∑ i, a i*(U i).trace = (c:ℂ)*P.trace := by
    simpa only [trace_sum,trace_smul,smul_eq_mul,U] using congrArg Matrix.trace az
  have u : ∑ i,(P*(A i*P*A i)*P+(A i*P).trace • U i) =
      (c:ℂ) • (P + P.trace • P) := by
    have v := congrArg (fun M : Mat _ => P*M*P) (channel h P)
    simp only [avg,part,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,pp,Matrix.mul_one] at v
    rw [sum_add_distrib]
    exact v
  have zero : ∑ i, (V i*V i+(V i).trace • V i) = 0 := by
    change ∑ i, a i • U i = (c:ℂ) • P at az
    simp_rw [eq]
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,u,← smul_sum,az,← smul_sum,
      ← sum_smul,aa,← sum_smul,t]
    module
  have norm : ∑ i, (energy (V i) + Complex.normSq (V i).trace) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero,← trace_zero (n:=Fin r) (R:=ℂ),← zero,trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_add,ec,(vh i).eq,Complex.normSq_eq_conj_mul_self,vt,
      trace_add,trace_smul,smul_eq_mul]
  intro i
  have q := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    add_nonneg (ep (V j)) (Complex.normSq_nonneg (V j).trace))).mp norm i (mem_univ _)
  apply sub_eq_zero.mp
  change V i=0
  by_contra he
  linarith [en he,Complex.normSq_nonneg (V i).trace]

lemma extension (hk : 0 < k) (hc : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian)
    (ph : P.IsHermitian) (pp : P*P=P) (pk : P.trace=k)
    (a : Fin m → ℂ) (ac : ∀ i, P*A i*P=a i • P) :
    ∃ l : ℕ, k ≤ l ∧ l*(r-l)+1 ≤ m ∧ ∃ H : Mat r, H.IsHermitian ∧ H*H=H ∧
      H.trace=l ∧ ∀ i, H*A i*H=a i • H := by
  let Z := ∑ i, a i • A i
  have e1 : part A P = (k:ℂ) • Z := coeffs pp pk ac
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have zh : Zᴴ=Z := by
    have e := part_star ha P
    rw [ph.eq,e1,conjTranspose_smul,Complex.star_def,map_natCast] at e
    exact (smul_right_injective _ kn) e
  have ar (i : Fin m) : conj (a i) = a i := by
    have e := congrArg Matrix.trace (congrArg Matrix.conjTranspose (ac i))
    rw [conjTranspose_mul,conjTranspose_mul,ph.eq,(ha i).eq,← Matrix.mul_assoc,ac,
        conjTranspose_smul,ph.eq,Complex.star_def,trace_smul,trace_smul,pk,
        smul_eq_mul,smul_eq_mul] at e
    exact mul_right_cancel₀ kn e.symm
  have zp : Z*P=(c:ℂ) • P := by
    have eq := column h pp ac (Z:=Z) rfl (1 : Mat r)
    rw [Matrix.one_mul,e1,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.one_mul,pk,mul_comm (c:ℂ) (k:ℂ),← smul_smul] at eq
    have hp : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
    apply smul_right_injective _ hp
    dsimp only
    rw [add_smul,one_smul,add_smul,one_smul,eq]
    abel
  have aa : ∑ i,a i*a i=c := by
    have e : (Z*P).trace = (c:ℂ)*k := by rw [zp,trace_smul,pk,smul_eq_mul]
    have t (i : Fin m) : (A i*P).trace = a i*k := by
      rw [← show (P*A i*P).trace = (A i*P).trace by rw [trace_mul_cycle,pp,trace_mul_comm],
          ac,trace_smul,pk,smul_eq_mul]
    simp only [Z,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,t,
      ← mul_assoc,← sum_mul] at e
    exact mul_right_cancel₀ kn e
  let B := (c:ℂ) • (1 : Mat r)-Z
  have bh : B.IsHermitian := by
    change Bᴴ=B
    simp [B,zh]
  obtain ⟨H,S,hh,hp,bh0,sb,hs,sh⟩ := support B bh
  have hp0 : H*P=P := by
    have bp : B*P=0 := by simp [B,Matrix.sub_mul,zp]
    have e := congrArg (fun T : Mat r => T*P) sb
    rw [Matrix.mul_assoc,bp,Matrix.mul_zero,Matrix.sub_mul,Matrix.one_mul] at e
    exact (sub_eq_zero.mp e.symm).symm
  have ph0 : P*H=P := by
    simpa only [conjTranspose_mul,ph.eq,hh.eq] using congrArg Matrix.conjTranspose hp0
  obtain ⟨l,hl⟩ := FlatIntegral.trace_integer _ hp
  obtain ⟨d,hd⟩ := FlatIntegral.trace_integer (H-P) (by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp,hp0,ph0,pp,sub_self,sub_zero])
  rw [trace_sub,hl,pk] at hd
  have le : k ≤ l := by
    have e : l=d+k := by exact_mod_cast sub_eq_iff_eq_add.mp hd
    omega
  have az : ∑ i,a i • (H*A i*H) = (c:ℂ) • H := by
    have v : Z*H=(c:ℂ) • H := by
      symm
      simpa only [B,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] using bh0
    have q := congrArg (fun M : Mat r => H*M) v
    simpa only [Z,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,hp,
      Matrix.mul_assoc] using q
  have ac' := lift h ha hh hp ar az aa
  refine ⟨l,le,?_,H,hh,hp,hl,ac'⟩
  let b := ((l:ℂ)*c)⁻¹
  have nb : b*((l:ℂ)*c)=1 := inv_mul_cancel₀ (mul_ne_zero (by exact_mod_cast (hk.trans_le le).ne') (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hb0 : H*B=0 := by
    simpa only [conjTranspose_mul,hh.eq,bh.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose bh0
  refine rank_bound (Z:=Z) (R:=S+b • H) h hp hl ac' rfl ?_ b nb ?_ ?_
  · change (S+b • H)*B=1-H
    rw [Matrix.add_mul,sb,Matrix.smul_mul,hb0,smul_zero,add_zero]
  · rw [Matrix.add_mul,sh,Matrix.smul_mul,hp,zero_add]
  · rw [Matrix.mul_add,hs,Matrix.mul_smul,hp,zero_add]

lemma mono (hr : 2 ≤ r) (hk : 0 < k) (kl : k ≤ l) (ll : l^2 ≤ r) :
    k*(r-k) ≤ l*(r-l) := by
  have h : 2*l ≤ r := by
    by_cases he : l ≤ 1
    · omega
    nlinarith
  have p : k*(r-k)+k*k=k*r := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have q : l*(r-l)+l*l=l*r := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  nlinarith [Nat.mul_le_mul (show k≤l from kl) (show k+l≤r by omega),
    Nat.mul_le_mul (Nat.zero_le (l-k)) (show k+l≤r by omega), Nat.sub_add_cancel kl]

end
end FlatFiber

theorem flat_observable_compression_columns {r m k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    k*(r-k)+1 ≤ m := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  choose a ac using hp
  obtain ⟨l,kl,lm,H,hh,he,hl,hs⟩ := FlatFiber.extension hk hc h ha ph pp pk a ac
  have ll := (FlatCode.compress hr (hk.trans_le kl) hc h ha ht hg hh he hl a hs).1
  exact (Nat.add_le_add_right (FlatFiber.mono hr hk kl ll) 1).trans lm
