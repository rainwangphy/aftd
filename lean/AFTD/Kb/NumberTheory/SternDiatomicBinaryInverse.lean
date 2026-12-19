import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_binary_inverse

Topic: elementary_number_theory   Node: 58c492c07be2

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.1 (OP-3911). Higher lifting of the two unresolved residue classes via the inverse of the binary block.

For every positive k and every pair of lifted coefficient lists u,v satisfying the recursive moment and degree conditions DiatomicPair.Pair at index k, put n=4k. Extend the inverse B of the order-n binary Hankel matrix of DiatomicBinary.filt at shift one by zeros outside its indices. In the binary field let p and q be the coefficient sequences of U+V and xU, where U,V have the lists of exponents u,v with multiplicities. For 0≤i,j≤n, B(i−1,j)+B(i,j−1)=p(i)q(j)+q(i)p(j).
-/

namespace DiatomicInv
open DiatomicPair
abbrev K := ZMod 2

def P (u v : List ℕ) (i : ℕ) : K := (u.count i + v.count i : ℕ)
def Q (u : List ℕ) (i : ℕ) : K := if i=0 then 0 else (u.count (i-1) : K)
def Filt (j : ℕ) := DiatomicBinary.filt (j+1)
def moment (n : ℕ) (w : ℕ → K) (i : ℕ) := ∑ j : Fin n, Filt (i+j.val) * w j.val

lemma counted (u : List ℕ) (j : ℕ) :
    S u (fun i => if i=j then 1 else 0) = (u.count j : ℤ) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [S_cons,ih,List.count_cons]
    by_cases h : i=j
    · subst i; simp [add_comm]
    · simp [h]

lemma top {k : ℕ} {u : List ℕ} (hk : 1 ≤ k) (hu : peak k u) (j : ℕ) (hj : 4*k ≤ j+4) :
    (u.count j : K) = if j=4*k-4 then 1 else 0 := by
  have h := hu (fun i => if i=j then 1 else 0) (fun i hi => if_neg (by omega))
  rw [counted,if_neg (by omega)] at h
  by_cases h' : j=4*k-4
  · rw [if_pos h',if_pos h'.symm] at *
    rw [show u.count j=1 by exact_mod_cast h,Nat.cast_one]
  · rw [if_neg h',if_neg (Ne.symm h')] at *
    rw [show u.count j=0 by exact_mod_cast h,Nat.cast_zero]

lemma linear {k n : ℕ} {u : List ℕ} (hk : 1 ≤ k) (hu : peak k u)
    (hn : 4*k ≤ n+3) (g : ℕ → ℤ) :
    ∑ j : Fin n, g j.val * (u.count j.val : ℤ) = S u g := by
  let f (j : Fin n) (i : ℕ) := g j.val * (if i=j.val then (1:ℤ) else 0)
  have e (l : List ℕ) : ∑ j : Fin n, S l (f j) = S l (fun i => ∑ j, f j i) := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [S_cons,Finset.sum_add_distrib,ih]
  have he (j : Fin n) : S u (f j) = g j.val * (u.count j.val : ℤ) := by
    rw [← counted,← S_mul]
  simp_rw [← he]
  rw [e]
  apply DiatomicPair.support hu
  intro i hi
  have h : i < n := by omega
  rw [Finset.sum_eq_single (⟨i,h⟩ : Fin n)]
  · simp [f]
  · intro j _ hj
    simp only [f,if_neg (show i≠j.val from fun e => hj (Fin.ext e.symm)),mul_zero]
  · simp

def t (i : ℕ) : ℤ := DiatomicLift.t i
def f (i : ℕ) := t (i+1)+t (i+2)+t (i+3)
lemma cast_f (i : ℕ) : (f i : K) = Filt i := by
  simp [f,Filt,t,DiatomicLift.t,DiatomicBinary.filt,DiatomicBinary.b,Nat.add_assoc]

lemma eval {k n : ℕ} {u : List ℕ} (hk : 1 ≤ k) (hu : peak k u)
    (hn : 4*k ≤ n+3) (i : ℕ) :
    (∑ j : Fin n, Filt (i+j.val) * (u.count j.val : K)) =
      ((T u (i+1)+T u (i+2)+T u (i+3) : ℤ) : K) := by
  have h := congrArg (Int.cast (R:=K)) (linear hk hu hn (fun j => f (i+j)))
  simp only [Int.cast_sum,Int.cast_mul,cast_f,Int.cast_natCast] at h
  rw [h]
  simp only [f,t,T,S_add,Nat.add_comm i,Nat.add_assoc]

lemma monic {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (h : Pair k u v) :
    P u v (4*k) = 1 ∧ Q u (4*k) = 0 ∧ Q u (4*k-3)=1 := by
  have h₁ := top hk h.1.1 (4*k) (by omega)
  have h₂ := top (Nat.succ_pos k) h.2.1.1 (4*k) (by omega)
  have h₃ := top hk h.1.1 (4*k-1) (by omega)
  have h₄ := top hk h.1.1 (4*k-3-1) (by omega)
  unfold P Q
  simp only [Nat.cast_add,h₁,h₂,h₃,h₄]
  split_ifs <;> first | omega | norm_num

lemma orthP {k : ℕ} {u v : List ℕ} (hk : 1 ≤ k) (h : Pair k u v)
    (i : ℕ) (hi : i<4*k) : moment (4*k+1) (P u v) i = 0 := by
  simp only [moment,P,Nat.cast_add,mul_add,Finset.sum_add_distrib]
  rw [eval hk h.1.1 (by omega), eval (Nat.succ_pos k) h.2.1.1 (by omega),← Int.cast_add]
  apply DiatomicLift.residue_zero
  have u₁ := h.1.2.1
  have v₁ := h.2.1.2.1
  have u₂ := h.1.2.2 (i+2) (by omega) (by omega)
  have v₂ := h.2.1.2.2 (i+2) (by omega) (by omega)
  have u₃ := h.1.2.2 (i+3) (by omega) (by omega)
  have v₃ := h.2.1.2.2 (i+3) (by omega) (by omega)
  by_cases hz : i=0
  · subst i
    simp only [Nat.zero_add] at u₂ v₂ u₃ v₃ ⊢
    omega
  · have u' := h.1.2.2 (i+1) (by omega) (by omega)
    have v' := h.2.1.2.2 (i+1) (by omega) (by omega)
    omega

lemma orthQ {k : ℕ} {u : List ℕ} (hk : 1 ≤ k) (h : good k u)
    (i : ℕ) (hi : i+1<4*k) : moment (4*k) (Q u) i = 0 := by
  unfold moment
  obtain ⟨m,hm⟩ : ∃ m,4*k=m+1 := ⟨4*k-1,by omega⟩
  rw [hm,Fin.sum_univ_succ]
  have eq (j : Fin m) : i+(j.val+1)=i+1+j.val := by omega
  simp only [Q,Fin.val_zero,Fin.val_succ,if_pos,Nat.add_one_ne_zero,if_false,eq,
    Nat.add_sub_cancel,mul_zero,zero_add]
  rw [eval hk h.1 (by omega)]
  apply DiatomicLift.residue_zero
  have ha := h.2.2 (i+1+1) (by omega) (by omega)
  have hb := h.2.2 (i+1+2) (by omega) (by omega)
  have hc := h.2.2 (i+1+3) (by omega) (by omega)
  have hd := DiatomicLift.two (i+1+1+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at ha hb hc hd ⊢
  omega

end DiatomicInv

namespace DiatomicInv
open Matrix LUMoment
noncomputable section

def B (n : ℕ) (i j : ℕ) : K :=
  if hi : i<n then if hj : j<n then
    (hankel DiatomicBinary.filt 1 n)⁻¹ ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

lemma nullity (n : ℕ) (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (q : ℕ → K) (hq : ∀ i < n, moment n q i = 0) (j : ℕ) (hj : j<n) : q j=0 := by
  by_contra he
  apply hp
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun l => q l.val,fun h => he (congrFun h ⟨j,hj⟩),?_⟩
  exact funext fun i => hq i i.isLt

lemma delta {n : ℕ} (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (i j : ℕ) (hi : i≤n) (hj : j<n) :
    moment n (B n i) j = if i=j then 1 else 0 := by
  by_cases hc : i=n
  · subst i
    simp [moment,B,show n≠j by omega]
  have hil : i<n := by omega
  let A := hankel DiatomicBinary.filt 1 n
  have he := congrArg (fun D : Matrix (Fin n) (Fin n) K => D ⟨i,hil⟩ ⟨j,hj⟩)
    (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hp))
  simp only [Matrix.mul_apply,Matrix.one_apply,Fin.mk.injEq] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro l _
  simp only [B,dif_pos hil,dif_pos l.isLt,Fin.eta]
  rw [mul_comm]
  simp [A,Filt,hankel,Nat.add_comm j]

lemma expand {n : ℕ} (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (i : ℕ) (hi : i≤n) (q : ℕ → K) :
    (∑ j : Fin n, B n i j.val * moment n q j.val) = if i<n then q i else 0 := by
  simp only [moment,Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (l : Fin n) : (∑ j : Fin n, B n i j.val * (Filt (j.val+l.val)*q l.val)) =
      (if i=l.val then 1 else 0)*q l.val := by
    rw [← delta hp i _ hi l.isLt,moment,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm j.val]
    ring
  simp_rw [ht]
  by_cases hh : i<n
  · rw [if_pos hh,Finset.sum_eq_single (⟨i,hh⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [if_neg (fun e => hj (Fin.ext e.symm)),zero_mul]
    · simp
  · rw [if_neg hh]
    exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega),zero_mul]

lemma border {n : ℕ} (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (p : ℕ → K) (hm : p n = 1) (h : ∀ i<n, moment (n+1) p i = 0)
    (i : ℕ) (hi : i≤n) : moment n (B n i) n = p i + if i=n then 1 else 0 := by
  have ha (j : Fin n) : moment n p j.val = Filt (n+j.val) := by
    have hx := h j j.isLt
    rw [moment,Fin.sum_univ_castSucc,Fin.val_last,hm,mul_one,Nat.add_comm j.val n] at hx
    change moment n p j.val + Filt (n+j.val) = 0 at hx
    have eq : ∀ a b : K, a+b=0 → a=b := by decide
    exact eq _ _ hx
  have e := expand hp i hi p
  simp_rw [ha] at e
  rw [show moment n (B n i) n = ∑ j : Fin n, B n i j.val * Filt (n+j.val) by
    simp only [moment,mul_comm]]
  rw [e]
  by_cases hn : i=n
  · subst i; rw [if_neg (by omega),hm,if_pos rfl]; decide
  · rw [if_pos (by omega),if_neg hn,add_zero]

lemma last {n : ℕ} (hn : 1 ≤ n) (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (q : ℕ → K) (hz : q n=0) (hnz : ∃ j < n, q j ≠ 0)
    (h : ∀ i, i+1<n → moment n q i=0) :
    (∀ i<n, moment n q i = if i+1=n then 1 else 0) ∧
    (∀ i≤n, B n i (n-1) = q i) := by
  have elt : moment n q (n-1) = 1 := by
    have eq : ∀ a : K, a=0 ∨ a=1 := by decide
    apply (eq _).resolve_left
    intro he
    obtain ⟨j,hj,hq⟩ := hnz
    apply hq
    apply nullity n hp _ _ j hj
    intro i hi
    by_cases heq : i=n-1
    · exact heq ▸ he
    · exact h i (by omega)
  have eq (i : ℕ) (hi : i<n) : moment n q i = if i+1=n then 1 else 0 := by
    split_ifs with e
    · rw [show i=n-1 by omega,elt]
    · exact h i (by omega)
  refine ⟨eq,fun i hi => ?_⟩
  have he := expand hp i hi q
  rw [Finset.sum_eq_single (⟨n-1,by omega⟩ : Fin n)] at he
  · dsimp only at he
    rw [elt,mul_one] at he
    rw [he]
    split_ifs with hlt
    · rfl
    · exact (show q i = 0 by rwa [show i=n by omega]).symm
  · intro j _ hj
    rw [h j.val (by have : j.val ≠ n-1 := fun e => hj (Fin.ext e); omega),mul_zero]
  · simp

lemma shifted {n : ℕ} (hn : 1 ≤ n) (a : ℕ → K) (r : ℕ) :
    moment n (fun j => if j=0 then 0 else a (j-1)) r + Filt (r+n)*a (n-1) =
    moment n a (r+1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [moment,Fin.sum_univ_succ,moment,Fin.sum_univ_castSucc]
    have e (j : Fin m) : r+(j.val+1)=r+1+j.val := by omega
    simp only [Fin.val_zero,if_pos,Fin.val_succ,Nat.add_one_ne_zero,if_false,
      mul_zero,zero_add,Nat.add_sub_cancel,Fin.val_castSucc,Fin.val_last,Nat.succ_sub_one,
      e,show r+(m+1)=r+1+m by omega]

end
end DiatomicInv

namespace DiatomicInv
open Matrix LUMoment DiatomicPair

lemma identity {n : ℕ} (hn : 1 ≤ n) (hp : (hankel DiatomicBinary.filt 1 n).det ≠ 0)
    (p q : ℕ → K) (hm : p n=1) (hz : q n=0) (hnz : ∃ j<n, q j ≠ 0)
    (ha : ∀ i<n, moment (n+1) p i=0) (hb : ∀ i, i+1<n → moment n q i=0)
    (i j : ℕ) (hi : i≤n) (hj : j≤n) :
    (if i=0 then 0 else B n (i-1) j) + (if j=0 then 0 else B n i (j-1)) =
      p i*q j+q i*p j := by
  obtain ⟨hq,hl⟩ := last hn hp q hz hnz hb
  by_cases hje : j=n
  · subst j
    have hh : B n (i-1) n = 0 := by simp [B]
    rw [hh,if_neg (show n≠0 by omega),hl i hi,hz,hm]
    simp
  let a := fun l => if i=0 then 0 else B n (i-1) l
  let b := fun l => if l=0 then 0 else B n i (l-1)
  have e₁ (r : ℕ) (hr : r<n) :
      moment n a r = if i=r+1 then 1 else 0 := by
    dsimp only [a]
    by_cases h : i=0
    · simp [h,moment]
    · simp only [if_neg h]
      rw [delta hp _ _ (by omega) hr]
      split_ifs <;> first | rfl | omega
  have e₂ (r : ℕ) (hr : r<n) :
      moment n b r + Filt (r+n) * q i =
        (if i=r+1 then 1 else 0) + (if r+1=n then p i else 0) := by
    rw [← hl i hi]
    change moment n (fun l => if l=0 then 0 else B n i (l-1)) r + _ = _
    rw [shifted hn]
    by_cases h : r+1=n
    · rw [h,border hp p hm ha i hi,if_pos rfl,add_comm]
    · rw [delta hp _ _ hi (by omega),if_neg h,add_zero]
  have e₃ (r : ℕ) (hr : r<n) : moment n p r = Filt (r+n) := by
    have he := ha r hr
    rw [moment,Fin.sum_univ_castSucc,Fin.val_last,hm,mul_one] at he
    change moment n p r + Filt (r+n)=0 at he
    exact (show ∀ a b : K, a+b=0 → a=b by decide) _ _ he
  let c := fun l => a l + b l + (p i*q l + q i*p l)
  suffices he : c j = 0 by
    exact (show ∀ a b : K, a+b=0 → a=b by decide) _ _ he
  apply nullity n hp c _ j (by omega)
  intro r hr
  have he : moment n c r = moment n a r+moment n b r+
      (p i * moment n q r + q i * moment n p r) := by
    simp only [c,moment,mul_add,Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    · apply Finset.sum_congr rfl; intro l _; ring
    · apply Finset.sum_congr rfl; intro l _; ring
  rw [he,e₁ r hr,e₃ r hr,hq r hr]
  have es := e₂ r hr
  have cancel (x : K) : x+x=0 := (show ∀ x : K, x+x=0 by decide) _
  by_cases hl : r+1=n
  · rw [if_pos hl] at es ⊢
    linear_combination es + cancel (if i=r+1 then 1 else 0) + cancel (p i)
  · rw [if_neg hl] at es ⊢
    linear_combination es + cancel (if i=r+1 then 1 else 0)

end DiatomicInv

theorem stern_diatomic_binary_inverse (k : ℕ) (hk : 1 ≤ k)
    (u v : List ℕ) (huv : DiatomicPair.Pair k u v) :
    let n := 4*k
    let B := (LUMoment.hankel DiatomicBinary.filt 1 n)⁻¹
    let b := fun i j : ℕ => if hi : i<n then
      if hj : j<n then B ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
    let p := fun i : ℕ => ((u.count i + v.count i : ℕ) : ZMod 2)
    let q := fun i : ℕ => if i=0 then (0 : ZMod 2) else (u.count (i-1) : ZMod 2)
    ∀ i j : ℕ, i≤n → j≤n →
      (if i=0 then 0 else b (i-1) j) + (if j=0 then 0 else b i (j-1)) =
        p i * q j + q i * p j := by
  obtain ⟨hp,hq,ht⟩ := DiatomicInv.monic hk huv
  have hA := DiatomicBinary.regular 0 k hk 1 (4*k) (by decide) (.inr (by simp))
  exact DiatomicInv.identity (by omega) hA (DiatomicInv.P u v) (DiatomicInv.Q u) hp hq
    ⟨4*k-3,by omega,by rw [ht]; decide⟩
    (DiatomicInv.orthP hk huv) (DiatomicInv.orthQ hk huv.1)
