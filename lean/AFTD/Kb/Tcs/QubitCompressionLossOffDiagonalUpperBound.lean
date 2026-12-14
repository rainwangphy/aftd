import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossLeOfZeroDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Wt

/-!
# qubit_compression_loss_off_diagonal_upper_bound

Topic: quantum   Node: 54bc739f1f0e

Provenance: original. Related work: OP-3544, using the two-frame loss of arXiv:2612.14414 Equation (3). The paper shows exact scalar compression for m ≤ n−2. Experiment 60559 checked the averaging identity in four small dimensions. This estimate interpolates between diagonal and arbitrary families.

For every n ≥ 3 and every natural m, take m traceless Hermitian complex n by n matrices A i with trace(A i * A i) = 1 for each i. Let E be the sum of the squared complex moduli of all off-diagonal entries of all m matrices. Some complex n by 2 matrix Q with QᴴQ = I has n²(n−1) times qubit_compression_loss A Q at most 2nm + (n−2)E.
-/

namespace QAverage
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin m → Matrix (Fin n) (Fin n) ℂ
local notation "Code" => Fin n → Fin 4
variable {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
def phase (p : Code) (a : Fin n) := I^(p a).val
def chi (p : Code) (a b : Fin n) := conj (phase p a)*phase p b
def num (n : ℕ) := Fintype.card (Fin n → Fin 4)
lemma num_pos (n : ℕ) : 0 < (num n:ℝ) := by unfold num; positivity
lemma phase_one (p : Code) (i : Fin n) : normSq (phase p i) = 1 := by
  simp [phase,map_pow]
lemma chi_one (p : Code) (a b : Fin n) : conj (chi p a b) * chi p a b = 1 := by
  rw [← normSq_eq_conj_mul_self]
  simp [chi,normSq_mul,phase_one]
lemma shift (p : Code) (i j : Fin n) : phase (p + Pi.single i 1) j =
    (if j=i then I else 1) * phase p j := by
  by_cases ji : j = i
  · subst j
    simp only [phase,Pi.add_apply,Pi.single_eq_same,if_true]
    generalize p i = k
    fin_cases k <;> norm_num [pow_succ,Fin.add_def]
  · simp [phase,ji,Pi.single_eq_of_ne ji]

lemma orth (a b c d : Fin n) (ab : a ≠ b) (cd : c ≠ d) :
    ∑ p : Fin n → Fin 4, conj (chi p a b) * chi p c d =
      if a=c ∧ b=d then (num n : ℂ) else 0 := by
  by_cases both : a=c ∧ b=d
  · rcases both with ⟨rfl,rfl⟩
    simp [chi_one,num]
  rw [if_neg both]
  let f := fun p : Fin n → Fin 4 => conj (chi p a b) * chi p c d
  suffices ∃ i : Fin n, ∃ z : ℂ, z ≠ 1 ∧ ∀ p, f (p + Pi.single i 1) = z*f p by
    obtain ⟨i,z,ne,e⟩ := this
    have h : z * (∑ p, f p) = 1 * (∑ p, f p) := by
      rw [one_mul,mul_sum]
      exact (sum_congr rfl fun p _ => (e p).symm).trans (Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Fin n → Fin 4)) f)
    exact (mul_eq_mul_right_iff.mp h).resolve_left ne
  by_cases ac : a=c
  · subst c
    have bd : b ≠ d := fun e => both ⟨rfl,e⟩
    refine ⟨b,-I,by intro h; have := congrArg Complex.im h; norm_num at this,?_⟩
    intro p
    simp only [f,chi,shift,if_neg ab,if_neg (Ne.symm bd),if_true,map_mul,conj_I,one_mul,
      starRingEnd_self_apply]
    ring
  by_cases da : d=a
  · subst d
    refine ⟨a,-1,by norm_num,?_⟩
    intro p
    simp only [f,chi,shift,if_neg (Ne.symm ab),if_neg (Ne.symm ac),if_true,map_mul,conj_I,one_mul,
      starRingEnd_self_apply]
    linear_combination (phase p a * conj (phase p b) * conj (phase p c) * phase p a)*I_mul_I
  refine ⟨a,I,by intro h; have := congrArg Complex.im h; norm_num at this,?_⟩
  intro p
  simp only [f,chi,shift,if_neg (Ne.symm ab),if_neg (Ne.symm ac),if_neg da,if_true,map_mul,conj_I,one_mul,
    starRingEnd_self_apply]
  ring

def wt (X : Mat) := ∑ a, ∑ b, normSq (if a=b then 0 else X a b)
def Z (X : Mat) (p : Code) := ∑ a, ∑ b, chi p a b * X a b
lemma parseval (X : Mat) (hx : ∀ a, X a a = 0) :
    ∑ p, normSq (Z X p) = (num n:ℝ) * ∑ a, ∑ b, normSq (X a b) := by
  apply Complex.ofReal_injective
  simp only [ofReal_mul,ofReal_natCast,ofReal_sum,normSq_eq_conj_mul_self]
  let f := fun p a b c d => (conj (chi p a b)*chi p c d) * (conj (X a b)*X c d)
  have expand : ∀ p, conj (Z X p) * Z X p = ∑ a, ∑ b, ∑ c, ∑ d, f p a b c d := by
    intro p
    unfold Z
    simp only [map_sum,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    simp only [f,map_mul]; ring
  have e : ∀ a b c d, ∑ p, f p a b c d =
      if a=c ∧ b=d then (num n:ℂ)*(conj (X a b)*X a b) else 0 := by
    intro a b c d
    by_cases ab : a=b
    · subst b; simp [f,hx]
    by_cases cd : c=d
    · subst d
      have ne : ¬(a=c ∧ b=c) := fun t => ab (t.1.trans t.2.symm)
      simp [f,hx,ne]
    unfold f
    rw [← sum_mul,orth _ _ _ _ ab cd]
    split_ifs with h
    · rw [← h.1,← h.2]
    · rw [zero_mul]
  simp_rw [expand]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Fin n → Fin 4)) (t:=univ (α:=Fin n))]
  simp [e,ite_and]

end
end QAverage
namespace QAverage
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin m → Matrix (Fin n) (Fin n) ℂ
local notation "Code" => Fin n → Fin 4
variable {A : Fin m → Matrix (Fin n) (Fin n) ℂ}

def unit (w : V) := ∀ a, normSq (w a) = 1
def flat (u : Fin n → Fin n → ℂ) :=
  (∀ i, unit (u i)) ∧ ∀ i j, i ≠ j → ∑ a, conj (u i a) * u j a = 0
lemma fourier (n : ℕ) (hn : 2 ≤ n) : ∃ u : Fin n → Fin n → ℂ, flat u := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have r : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  let q := fun i : Fin n => ζ^i.val
  have h : ∀ i, normSq (q i) = 1 := by
    intro i; simp only [q,normSq_eq_norm_sq,norm_pow,r.norm'_eq_one (by omega),one_pow]
  have e : ∀ i, q i ^ n = 1 := by
    intro i; unfold q; rw [← pow_mul,mul_comm,pow_mul,r.pow_eq_one,one_pow]
  refine ⟨fun i a => (q i)^a.val,?_,?_⟩
  · intro i a; rw [map_pow,h,one_pow]
  intro i j ij
  have p : conj (q i) * q j ≠ 1 := by
    intro eq
    have x : q i * conj (q i) = 1 := by rw [Complex.mul_conj,h,ofReal_one]
    have y : q i = q j := by rw [← one_mul (q j),← x,mul_assoc,eq,mul_one]
    exact ij (Fin.ext (r.pow_inj i.isLt j.isLt y))
  simp only [map_pow,← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => (conj (q i) * q j)^k)]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr p)
  rw [geom_sum_mul,mul_pow,← map_pow,e,e,map_one,one_mul,sub_self]

def W (u : Fin n → Fin n → ℂ) (s : ℝ) (p : Code) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a i => (s:ℂ) * phase p a * u i a

lemma W_unit (u : Fin n → Fin n → ℂ) (s : ℝ) (p : Code) (hu : flat u) (hs : s*s*n=1) :
    (W u s p)ᴴ * W u s p = 1 := by
  ext i j
  simp only [W,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,← starRingEnd_apply,Matrix.one_apply]
  have c : ∀ a, conj ((s:ℂ)*phase p a*u i a) * ((s:ℂ)*phase p a*u j a) =
      ((s:ℂ)*s)*(conj (u i a) * u j a) := by
    intro a
    have one : conj (phase p a)*phase p a = 1 := by rw [← normSq_eq_conj_mul_self,phase_one,ofReal_one]
    simp only [map_mul,conj_ofReal]
    linear_combination ((s:ℂ)*s*conj (u i a)*u j a)*one
  simp_rw [c]
  rw [← mul_sum]
  by_cases ij : i=j
  · subst j
    simp only [← normSq_eq_conj_mul_self,hu.1 i _,ofReal_one,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,if_true]
    exact_mod_cast hs
  rw [hu.2 _ _ ij,mul_zero,if_neg ij]

def Y (X : Mat) (w : V) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => if a=b then 0 else conj (w a)*w b*X a b
lemma Y_wt (X : Mat) (w : V) (hw : unit w) : ∑ a, ∑ b, normSq (Y X w a b) = wt X := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ab : a=b
  · subst b; simp [Y]
  simp only [Y,Matrix.of_apply,if_neg ab,normSq_mul,normSq_conj,hw a,hw b,one_mul]

lemma W_entry (u : Fin n → Fin n → ℂ) (s : ℝ) (p : Code) (hu : flat u)
    (X : Mat) (ht : X.trace = 0) (i : Fin n) :
    ((W u s p)ᴴ * X * W u s p) i i = ((s:ℂ)*s) * Z (Y X (u i)) p := by
  have t : ∑ a, ∑ b, (if a=b then X a a else 0) = 0 := by
    simpa [Matrix.trace,Matrix.diag] using ht
  rw [← add_zero (Z (Y X (u i)) p),← t,Matrix.mul_assoc]
  simp only [W,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    ← starRingEnd_apply,Z,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ab : a=b
  · subst b
    have o : conj (phase p a)*phase p a = 1 := by rw [← normSq_eq_conj_mul_self,phase_one,ofReal_one]
    have f : conj (u i a)*u i a = 1 := by rw [← normSq_eq_conj_mul_self,hu.1 i a,ofReal_one]
    simp only [Y,Matrix.of_apply,if_true,mul_zero,zero_add,map_mul,conj_ofReal]
    linear_combination ((s:ℂ)*s * X a a * conj (u i a)*u i a)*o + ((s:ℂ)*s * X a a)*f
  simp only [Y,Matrix.of_apply,if_neg ab,add_zero,map_mul,conj_ofReal,chi]
  ring

def diag (A : Fam) := ∑ j, ∑ k, normSq (A j k k)
def mass (A : Fam) := ∑ j, wt (A j)
def act (A : Fam) (U : Mat) := fun j => Uᴴ * A j * U
lemma mean (u : Fin n → Fin n → ℂ) (s : ℝ) (hu : flat u) (hs : s*s*n=1)
    (ht : ∀ j, (A j).trace = 0) :
    ∑ p : Fin n → Fin 4, (n:ℝ)*diag (act A (W u s p)) = (num n:ℝ)*mass A := by
  have es : (n:ℝ)*(n:ℝ)*((s*s)*(s*s))=1 := by linear_combination (s*s*n+1)*hs
  unfold diag act mass
  simp only [W_entry u s _ hu _ (ht _),normSq_mul,normSq_ofReal]
  rw [← mul_sum,sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have pp : ∀ k, ∑ p, ((s*s)*(s*s))*normSq (Z (Y (A j) (u k)) p) =
      ((s*s)*(s*s))*((num n:ℝ)*wt (A j)) := by
    intro k
    rw [← mul_sum,parseval _ (by simp [Y]),Y_wt _ _ (hu.1 k)]
  simp only [pp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination (num n:ℝ)*wt (A j)*es

lemma choose (hn : 2 ≤ n) (ht : ∀ j, (A j).trace = 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ*U = 1 ∧ (n:ℝ)*diag (act A U) ≤ mass A := by
  obtain ⟨u,hu⟩ := fourier n hn
  let s := (Real.sqrt (n:ℝ))⁻¹
  have hs : s*s*n=1 := by
    unfold s
    rw [← mul_inv,Real.mul_self_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  by_contra! h
  have lt := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun p _ => h (W u s p) (W_unit u s p hu hs))
  rw [mean u s hu hs ht,sum_const,card_univ,nsmul_eq_mul] at lt
  exact lt_irrefl _ lt

end
end QAverage
namespace QAverage
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin m → Matrix (Fin n) (Fin n) ℂ
local notation "Code" => Fin n → Fin 4
variable {A : Fin m → Matrix (Fin n) (Fin n) ℂ}

def normed (A : Fam) := ∀ j, (A j * A j).trace = 1
def herm (A : Fam) := ∀ j, (A j).IsHermitian
def zero (A : Fam) := ∀ j, (A j).trace = 0

lemma entry_total (X : Mat) (h : X.IsHermitian) (q : (X*X).trace=1) :
    ∑ a, ∑ b, normSq (X a b) = 1 := by
  apply Complex.ofReal_injective
  have st : ∀ a b, conj (X a b)=X b a := fun a b => h.apply b a
  simp only [ofReal_sum,normSq_eq_conj_mul_self,st,ofReal_one]
  rw [sum_comm]
  simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply] using q
lemma total (h : herm A) (q : normed A) : diag A + mass A = m := by
  have t : ∀ i, (∑ a, normSq (A i a a)) + wt (A i) = 1 := by
    intro i
    rw [← entry_total (A i) (h i) (q i),wt,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have e : ∀ b, normSq (if a=b then 0 else A i a b) =
        normSq (A i a b) - if b=a then normSq (A i a a) else 0 := by
      intro b
      by_cases ab : a=b
      · subst b; simp
      simp [ab,Ne.symm ab]
    simp [e,sum_sub_distrib]
  simp [diag,mass,← sum_add_distrib,t]

lemma act_all (h : herm A) (q : normed A) (t : zero A) (U : Mat) (hu : Uᴴ*U=1) :
    herm (act A U) ∧ normed (act A U) ∧ zero (act A U) := by
  have hu' : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  refine ⟨?_,?_,?_⟩
  · intro i; simp [act,Matrix.IsHermitian,conjTranspose_mul,(h i).eq,Matrix.mul_assoc]
  · intro i
    have e : act A U i * act A U i = Uᴴ * (A i * A i) * U := by
      calc
        _ = Uᴴ * A i * (U * Uᴴ) * A i * U := by simp only [act,Matrix.mul_assoc]
        _ = _ := by rw [hu',Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e,Matrix.trace_mul_cycle,hu',Matrix.one_mul,q i]
  · intro i; unfold act; rw [Matrix.trace_mul_cycle,hu',Matrix.one_mul,t i]

def price (X : Mat) (a b : Fin n) :=
  normSq (X a a - X b b)/2 + 2*normSq (if a=b then 0 else X a b)

lemma price_diag (X : Mat) (t : X.trace=0) :
    ∑ a, ∑ b, normSq (X a a - X b b)/2 = (n:ℝ)*∑ a, normSq (X a a) := by
  have z : ∑ k, X k k = 0 := t
  have c : ∀ a, ∑ b, (X a a * conj (X b b)).re = 0 := by
    intro a; rw [← re_sum,← mul_sum,← map_sum,z,map_zero,mul_zero,zero_re]
  simp only [← sum_div,normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,c,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma cost (t : zero A) :
    ∑ a, ∑ b, ∑ j, price (A j) a b = n*diag A + 2*mass A := by
  rw [sum_congr rfl (fun a _ => sum_comm),sum_comm]
  unfold diag mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [price,sum_add_distrib,price_diag _ (t i),← mul_sum,wt]

def pair (a b : Fin n) := Matrix.of fun (x : Fin n) (i : Fin 2) =>
  if x = ![a,b] i then (1:ℂ) else 0

lemma peval {a b : Fin n} (ab : a≠b) (h : herm A) :
    (pair a b)ᴴ * pair a b = 1 ∧
    qubit_compression_loss A (pair a b) = ∑ j, price (A j) a b := by
  constructor
  · have p := in1920_frame ![a,b] (1:Mat)
    rw [Matrix.mul_one] at p
    unfold pair
    rw [p]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,ab,Ne.symm ab]
  · unfold qubit_compression_loss pair
    apply sum_congr rfl
    intro j _
    rw [in1920_tl_normsq,in1920_frame]
    have c : A j b a = conj (A j a b) := ((h j).apply b a).symm
    simp [price,ab,c]
    <;> ring

lemma cheapest (hn : 3 ≤ n) (h : herm A) (q : normed A) (t : zero A) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
    n*((n:ℝ)-1)*qubit_compression_loss A Q ≤ 2*m+((n:ℝ)-2)*diag A := by
  let f := fun a b => ∑ i, price (A i) a b
  let L := 2*(m:ℝ)+((n:ℝ)-2)*diag A
  have eq : ∑ a, ∑ b, f a b = L := by
    unfold f L
    rw [cost t]
    linarith [total h q]
  by_contra! hc
  have p : (0:ℝ)<n*((n:ℝ)-1) := mul_pos (by positivity) (by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have e : ∑ _a : Fin n, ((n:ℝ)-1)*L <
      ∑ a : Fin n, (n*((n:ℝ)-1))*∑ b, f a b := by
    apply sum_lt_sum_of_nonempty ne
    intro a _
    have d : f a a=0 := by simp [f,price]
    rw [← add_sum_erase _ _ (mem_univ a),d,zero_add,mul_sum]
    have ne2 : (univ.erase a).Nonempty := by
      rw [← card_pos,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]; omega
    have lt : ∑ _b ∈ univ.erase a, L < ∑ b ∈ univ.erase a, n*((n:ℝ)-1)*f a b := by
      refine sum_lt_sum_of_nonempty ne2 fun b hb => ?_
      have ab := Ne.symm (ne_of_mem_erase hb)
      obtain ⟨h1,h2⟩ := peval ab h
      have v := hc _ h1
      rw [h2] at v
      exact v
    simpa only [sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using lt
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,eq] at e
  linarith

end
end QAverage
namespace QAverage
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {n m : ℕ}
local notation "V" => Fin n → ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Fam" => Fin m → Matrix (Fin n) (Fin n) ℂ
local notation "Code" => Fin n → Fin 4
variable {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
lemma liftQ (A : Fam) (U : Mat) (hu : Uᴴ * U = 1)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hq : Qᴴ * Q = 1) :
    (U*Q)ᴴ * (U*Q) = 1 ∧ qubit_compression_loss A (U*Q) = qubit_compression_loss (act A U) Q := by
  refine ⟨?_,(qubit_compression_loss_unitary_conj A U Q).symm⟩
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hu,Matrix.one_mul,hq]
lemma transfer (hn : 3 ≤ n) (h : herm A) (q : normed A) (t : zero A) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 ∧
      (n:ℝ)^2*(n-1)*qubit_compression_loss A Q ≤
        2*(n:ℝ)*m + ((n:ℝ)-2)*mass A := by
  obtain ⟨U,hu,lo⟩ := choose (by omega : 2 ≤ n) (A:=A) t
  obtain ⟨hh,hq,ht⟩ := act_all h q t U hu
  obtain ⟨Q,hi,c⟩ := cheapest hn hh hq ht
  obtain ⟨fr,eq⟩ := liftQ A U hu Q hi
  refine ⟨U*Q,fr,?_⟩
  rw [eq]
  have pn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  linear_combination (n:ℝ)*c + ((n:ℝ)-2)*lo
end
end QAverage

theorem qubit_compression_loss_off_diagonal_upper_bound (n m : ℕ) (hn : 3 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (ht : ∀ j, (A j).trace = 0)
    (hq : ∀ j, (A j * A j).trace = 1) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      (n:ℝ)^2 * ((n:ℝ)-1) * qubit_compression_loss A Q ≤
        2 * (n:ℝ) * m + ((n:ℝ)-2) *
          (∑ i, ∑ a, ∑ b, Complex.normSq (if a=b then 0 else A i a b)) := by
  exact QAverage.transfer hn hH hq ht
