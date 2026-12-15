import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainComponentFirstVariations
import AFTD.Kb.Physics.CradleInverseSinePartialSums
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# spring_chain_low_response_rows

Topic: classical_mechanics   Node: 6ac96ce1a67e

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take n≥1 and L with n+1≤2ᴸ≤2(n+1). Let V give free chain spectral data with nonnegative injective squared frequencies x starting at zero, masses m and springs k of ratios at most two each. Take g>0, T=(100ng)² and assume kᵢ≤2T mⱼ for all i,j. Put Fᵢⱼ=∑_{l≤i}mₗvₗⱼ. At every mode j with xⱼ≤T assume (jg)²≤xⱼ, n V.pⱼ mᵢ vᵢⱼ²≤64 for every site and n V.pⱼ xⱼ Fᵢⱼ²≤64 kᵢ for every spring. There are rows A indexed by natural numbers and modes j, zero on xⱼ>T. For 0≤i<n their absolute differences from V.pⱼ vᵢⱼ Fᵢⱼ sum over j to at most two. The squared norm of row zero is ≤10¹⁰, the squared distance between rows i≤l<2ᴸ is ≤10¹⁰(l−i)/2ᴸ and each row i<2ᴸ has sum of absolute values at most 10⁵(L+1).
-/

namespace CradleMetric
open Finset CradleCuts CradleScale
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}
    {T C : ℝ}

def dist (V : Spectral x m k) (i l : Fin n) (T : ℝ) :=
  (∑ j, V.p j*(F V l j-F V i j)^2)/m i.castSucc +
  T*∑ j, V.p j*(V.v l.castSucc j-V.v i.castSucc j)^2/x j

theorem add_site {n : ℕ} {x m : Vec (n+1)} {k : Fin (n+1) → ℝ}
    (V : Spectral x m k) (a : Fin n) (j) :
    F V a.succ j = F V a.castSucc j + m a.succ.castSucc*V.v a.succ.castSucc j := by
  have eq : pre a.succ.castSucc = insert a.succ.castSucc (pre a.castSucc.castSucc) := by
    ext l
    rw [CradleScale.mem,mem_insert,CradleScale.mem,Fin.le_def,Fin.ext_iff,Fin.le_def];simp only [Fin.val_succ,Fin.val_castSucc];omega
  unfold CradleScale.F
  rw [eq,sum_insert (by simp only [CradleScale.mem,Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega),add_comm]

theorem step {n : ℕ} {x m : Vec (n+1)} {k : Fin (n+1) → ℝ}
    (V : Spectral x m k) (x0 : ∀ j, x j=0 → j=0)
    (i : Fin (n+1)) (a : Fin n) (le : i ≤ a.castSucc) (T : ℝ) :
    dist V i a.succ T = dist V i a.castSucc T +
      m a.succ.castSucc/m i.castSucc + T/k a.castSucc := by
  let r := a.succ.castSucc
  let l := a.castSucc
  have lr : l.succ=r := rfl
  have ni : ¬r ≤ i.castSucc := by simp only [r,Fin.le_def,Fin.val_succ,Fin.val_castSucc]; have h : i.val ≤ a.val := le;omega
  have nl : ¬r ≤ l.castSucc := by simp [r,l,Fin.le_def]
  have ii : i.castSucc ≤ l.castSucc := Fin.castSucc_le_castSucc_iff.mpr le
  have U : (∑ j, V.p j*(F V a.succ j-F V i j)^2) =
      (∑ j, V.p j*(F V l j-F V i j)^2)+m r := by
    calc
      _ = (∑ j, V.p j*(F V l j-F V i j)^2) +
          2*m r*((∑ j, V.p j*V.v r j*F V l j)-(∑ j, V.p j*V.v r j*F V i j)) +
          (m r)^2*(∑ j, V.p j*V.v r j*V.v r j) := by
        rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [add_site];unfold l r;ring
      _ = _ := by
        rw [Fdot,Fdot,if_neg nl,if_neg ni,V.orth,if_pos rfl]
        field_simp [(V.hm r).ne']
        ring
  have D : (∑ j, V.p j*(V.v r j-V.v i.castSucc j)^2/x j) =
      (∑ j, V.p j*(V.v l.castSucc j-V.v i.castSucc j)^2/x j) + 1/k l := by
    have q := V.hk l
    apply mul_left_cancel₀ q.ne'
    rw [mul_add,mul_one_div,div_self q.ne']
    calc
      _ = k l*(∑ j, V.p j*(V.v l.castSucc j-V.v i.castSucc j)^2/x j) +
        (2*(∑ j, V.p j*V.v i.castSucc j*F V l j) -
          (∑ j, V.p j*V.v l.castSucc j*F V l j) -
          (∑ j, V.p j*V.v r j*F V l j)) := by
        rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases zj : x j=0
        · rw [x0 j zj];simp [V.dc];ring
        rw [←lr]
        field_simp
        linear_combination V.p j*(V.v l.castSucc j+V.v l.succ j-2*V.v i.castSucc j)*flux V l j
      _ = _ := by rw [Fdot,Fdot,Fdot,if_pos ii,if_pos le_rfl,if_neg nl];ring
  unfold dist
  rw [U,D];unfold l r;ring

theorem path (V : Spectral x m k) (x0 : ∀ j, x j=0 → j=0)
    (mm : ∀ i j, m i ≤ 2*m j) (kk : ∀ i, T ≤ 2*k i)
    (i l : Fin n) (il : i ≤ l) :
    dist V i l T ≤ 4*((l.val:ℝ)-i.val) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction l using Fin.induction with
    | zero =>
      have eq : i=0 := le_antisymm il (Fin.zero_le _)
      simp [eq,dist]
    | succ l ih =>
      by_cases e : i=l.succ
      · simp [e,dist]
      have a : i ≤ l.castSucc := by
        have w := lt_of_le_of_ne il e
        change i.val < l.val+1 at w
        exact Nat.le_of_lt_succ w
      have f : m l.succ.castSucc/m i.castSucc ≤ 2 :=
        (div_le_iff₀ (V.hm _)).mpr (mm _ _)
      have g : T/k l.castSucc ≤ 2 := (div_le_iff₀ (V.hk _)).mpr (kk _)
      rw [step V x0 i l a]
      have h := ih a
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      rw [Fin.val_castSucc] at h
      linarith only [h,f,g]

def response (V : Spectral x m k) (i : Fin n) (j) :=
  V.p j*V.v i.castSucc j*F V i j

theorem metric (V : Spectral x m k) (x0 : ∀ j, x j=0 → j=0)
    (px : ∀ j, 0 ≤ x j) (mm : ∀ i j, m i ≤ 2*m j) (kk : ∀ i j, k i ≤ 2*k j)
    (I : Finset (Fin (n+1)))
    (u : ∀ j ∈ I, ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64)
    (v : ∀ j ∈ I, ∀ i : Fin n, n*V.p j*x j*(F V i j)^2 ≤ 64*k i)
    (i l : Fin n) (il : i ≤ l) :
    (n:ℝ)*(∑ j ∈ I, (response V l j-response V i j)^2) ≤ 512*((l.val:ℝ)-i.val) := by
  let a := fun j => V.p j*(F V l j-F V i j)^2/m i.castSucc
  let b := fun j => k l*(V.p j*(V.v l.castSucc j-V.v i.castSucc j)^2/x j)
  have pm := V.hm i.castSucc
  have pk := V.hk l
  have step (j) (hj : j ∈ I) : (n:ℝ)*(response V l j-response V i j)^2 ≤ 128*(a j+b j) := by
    let p := V.p j*V.v i.castSucc j*(F V l j-F V i j)
    let q := V.p j*(V.v l.castSucc j-V.v i.castSucc j)*F V l j
    have h : response V l j-response V i j = p+q := by unfold p q response;ring
    have x1 : (n:ℝ)*p^2 ≤ 64*a j := by
      unfold p a
      rw [←mul_div_assoc,le_div_iff₀ pm]
      linarith only [mul_le_mul_of_nonneg_right (u _ hj i.castSucc)
        (mul_nonneg (V.pp j).le (sq_nonneg (F V l j-F V i j)))]
    have x2 : (n:ℝ)*q^2 ≤ 64*b j := by
      by_cases e : x j=0
      · have eq := x0 j e
        simp [q,b,eq,V.dc]
      unfold q b
      rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (lt_of_le_of_ne (px _) (Ne.symm e))]
      linarith only [mul_le_mul_of_nonneg_right (v _ hj l)
        (mul_nonneg (V.pp j).le (sq_nonneg (V.v l.castSucc j-V.v i.castSucc j)))]
    rw [h]
    linarith only [x1,x2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (p-q))]
  rw [mul_sum]
  have ext : ∑ j ∈ I, (a j+b j) ≤ ∑ j, (a j+b j) := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
    have pp := V.pp j
    have xx := px j
    unfold a b;positivity
  have bd := path V x0 mm (kk l) i l il
  have e : (∑ j, (a j+b j)) = dist V i l (k l) := by
    unfold dist a b
    rw [sum_add_distrib,sum_div,mul_sum]
  refine (sum_le_sum step).trans ?_
  rw [←mul_sum]
  linarith only [ext,e,bd]


theorem tail (V : Spectral x m k) (px : ∀ j, 0 ≤ x j) (pt : 0 < T)
    (cross : ∀ i j, k i ≤ 2*T*m j) (i : Fin n) :
    ∑ j ∈ univ.filter (fun j => T < x j), |response V i j| ≤ 2 := by
  let I := univ.filter (fun j => T < x j)
  have p := V.hm i.castSucc
  have h : ∑ j ∈ I, V.p j*(V.v i.castSucc j)^2 ≤ 1/m i.castSucc := by
    have b : E V.p (V.v i.castSucc) = 1/m i.castSucc := by
      simpa [E,pow_two,mul_assoc] using V.orth i.castSucc i.castSucc
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (V.pp j).le (sq_nonneg _))).trans_eq b
  have u : T*(∑ j ∈ I, V.p j*(F V i j)^2) ≤ k i := by
    rw [mul_sum,←CradleCompare.flux_sq V i]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro j hj
      linarith only [mul_le_mul_of_nonneg_right (mem_filter.mp hj).2.le
        (mul_nonneg (V.pp j).le (sq_nonneg (F V i j)))]
    intro j _ _
    exact mul_nonneg (mul_nonneg (V.pp j).le (px j)) (sq_nonneg _)
  have q : (∑ j ∈ I, V.p j*(F V i j)^2) ≤ 2*m i.castSucc := by
    apply le_of_mul_le_mul_left _ pt
    linarith only [u,cross i i.castSucc]
  have r : 2*m i.castSucc*(∑ j ∈ I, |response V i j|) ≤
      (m i.castSucc)^2*(∑ j ∈ I, V.p j*(V.v i.castSucc j)^2) + ∑ j ∈ I, V.p j*(F V i j)^2 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have g := mul_nonneg (V.pp j).le
      (sq_nonneg (m i.castSucc*|V.v i.castSucc j|-|F V i j|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at g
    rw [response,abs_mul,abs_mul,abs_of_pos (V.pp _)]
    linarith only [g]
  have l := mul_le_mul_of_nonneg_left h (sq_nonneg (m i.castSucc))
  rw [show m i.castSucc^2*(1/m i.castSucc)=m i.castSucc by field_simp] at l
  apply le_of_mul_le_mul_left _ p
  change m i.castSucc*(∑ j ∈ I, |response V i j|) ≤ _
  linarith only [l,r,q,p]

theorem entry (V : Spectral x m k) {g : ℝ} (pt : 0 < g)
    (cross : ∀ i j, k i ≤ 2*((n:ℝ)*100*g)^2*m j)
    (i : Fin n) (j : Fin (n+1)) (hj : 0 < j.val)
    (lo : ((j.val:ℝ)*g)^2 ≤ x j)
    (u : n*V.p j*m i.castSucc*(V.v i.castSucc j)^2 ≤ 64)
    (v : n*V.p j*x j*(F V i j)^2 ≤ 64*k i) :
    |response V i j| ≤ 10000*(1/(j.val:ℝ)) := by
  have pn : 0 < n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast pn
  have jp : (0:ℝ)<j.val := by exact_mod_cast hj
  have pp := V.pp j
  have pm := V.hm i.castSucc
  have nx := (sq_nonneg _).trans lo
  have h := mul_le_mul u v
    (show 0 ≤ (n:ℝ)*V.p j*x j*(F V i j)^2 by positivity) (by norm_num)
  have e : (j.val:ℝ)^2*(response V i j)^2 ≤ 10000^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2*g^2*m i.castSucc by positivity)
    have l := mul_le_mul_of_nonneg_right lo
      (show 0 ≤ (n:ℝ)^2*V.p j^2*m i.castSucc*(V.v i.castSucc j)^2*(F V i j)^2 by positivity)
    unfold response
    linarith only [l,h,cross i i.castSucc,show 0 < (n:ℝ)^2*g^2*m i.castSucc by positivity]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ jp]
  nlinarith only [e,show (|response V i j| *j.val)^2 = (j.val:ℝ)^2*response V i j^2 by rw [mul_pow,sq_abs,mul_comm]]

theorem dc (V : Spectral x m k) (i : Fin n) : |response V i 0| ≤ 1 := by
  have e := V.complete 0 0
  simp only [V.dc,one_mul,mul_one,if_true] at e
  have h : (∑ j ∈ pre i.castSucc, m j) ≤ ∑ j, m j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (V.hm j).le
  have q : response V i 0 = V.p 0*mass m i := by
    simp [response,CradleScale.F,V.dc,mass]
  rw [q,abs_of_pos (mul_pos (V.pp _) (mp V.hm _))]
  unfold mass
  linarith only [e,mul_le_mul_of_nonneg_left h (V.pp 0).le]

end
end CradleMetric

open Finset
set_option maxHeartbeats 2400000

theorem spring_chain_low_response_rows {n L : ℕ} (hn : 1 ≤ n)
    (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {g : ℝ}
    (V : CradleCuts.Spectral x m k)
    (x0 : x 0=0) (inj : Function.Injective x) (px : ∀ j, 0 ≤ x j)
    (mm : ∀ i j, m i ≤ 2*m j) (kk : ∀ i j, k i ≤ 2*k j)
    (pg : 0 < g) (cross : ∀ i j, k i ≤ 2*((n:ℝ)*100*g)^2*m j)
    (lower : ∀ j, x j ≤ ((n:ℝ)*100*g)^2 → ((j.val:ℝ)*g)^2 ≤ x j)
    (disp : ∀ j, x j ≤ ((n:ℝ)*100*g)^2 → ∀ i, n*V.p j*m i*(V.v i j)^2 ≤ 64)
    (flux : ∀ j, x j ≤ ((n:ℝ)*100*g)^2 → ∀ i : Fin n,
      n*V.p j*x j*(CradleScale.F V i j)^2 ≤ 64*k i) :
    ∃ A : ℕ → Fin (n+1) → ℝ,
      (∀ i, ∀ j, ((n:ℝ)*100*g)^2 < x j → A i j=0) ∧
      (∀ i : Fin n, ∑ j, |V.p j*V.v i.castSucc j*CradleScale.F V i j-A i.val j| ≤ 2) ∧
      (∑ j, (A 0 j)^2 ≤ (100000:ℝ)^2) ∧
      (∀ i l : ℕ, i ≤ l → l < 2^L →
        ∑ j, (A l j-A i j)^2 ≤ 100000^2*(((l:ℝ)-i)/2^L)) ∧
      ∀ i, i < 2^L → ∑ j, |A i j| ≤ 100000*((L:ℝ)+1) := by
  let idx : ℕ → Fin n := fun i => ⟨min i (n-1),by omega⟩
  let T := ((n:ℝ)*100*g)^2
  let I := univ.filter fun j => x j ≤ T
  let A := fun (i : ℕ) j => if x j ≤ T then CradleMetric.response V (idx i) j else 0
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pt : 0 < T := by unfold T;positivity
  have nz (j) (h : x j=0) : j=0 := inj (h.trans x0.symm)
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · intro i j hj
    exact if_neg (not_le.mpr hj)
  · intro i
    have eq : idx i.val=i := Fin.ext (by simp [idx];omega)
    refine le_trans (le_of_eq ?_) (CradleMetric.tail V px pt cross i)
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    unfold A
    rw [eq]
    by_cases h : x j ≤ T
    · rw [if_pos h,if_neg (not_lt.mpr h)];simp [CradleMetric.response]
    rw [if_neg h,if_pos (not_le.mp h),sub_zero];rfl
  · let i := idx 0
    have z : i.castSucc=0 := Fin.ext (by simp [i,idx])
    have f (j) : CradleScale.F V i j = m 0*V.v 0 j := by
      have e : CradleScale.pre (0:Fin (n+1)) = {0} := by ext;simp [CradleScale.mem]
      simp [CradleScale.F,z,e]
    let w := fun j => m 0*(V.p j*V.v 0 j*V.v 0 j)
    have pos (j) : 0 ≤ w j := by
      have p := V.pp j
      have c := V.hm 0
      unfold w;rw [mul_assoc (V.p j),←sq];positivity
    have s : ∑ j, w j = 1 := by
      unfold w
      rw [←mul_sum,V.orth,if_pos rfl]
      field_simp [(V.hm 0).ne']
    calc
      _ ≤ ∑ j, w j := by
        refine sum_le_sum fun j _ => ?_
        have h : w j ≤ 1 := (single_le_sum (fun k _ => pos k) (mem_univ j)).trans_eq s
        change (if x j ≤ T then CradleMetric.response V i j else 0)^2 ≤ _
        split
        · have e : CradleMetric.response V i j=w j := by
            unfold CradleMetric.response w;rw [f,z];ring
          rw [e]
          nlinarith only [h,pos j]
        simpa using pos j
      _ ≤ _ := by rw [s];norm_num
  · intro i l il hl
    have ul : idx i ≤ idx l := min_le_min il le_rfl
    have d : ((idx l).val:ℝ)-(idx i).val ≤ (l:ℝ)-i := by
      have y : (idx l).val + i ≤ l + (idx i).val := by simp [idx];omega
      have z : ((idx l).val:ℝ)+i ≤ l+((idx i).val:ℝ) := by exact_mod_cast y
      linarith only [z]
    have h := CradleMetric.metric V nz px mm kk I
      (fun j hj => disp j (mem_filter.mp hj).2) (fun j hj => flux j (mem_filter.mp hj).2)
      (idx i) (idx l) ul
    have eq : (∑ j, (A l j-A i j)^2) =
        ∑ j ∈ I, (CradleMetric.response V (idx l) j-CradleMetric.response V (idx i) j)^2 := by
      unfold I;rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      unfold A;split_ifs <;> simp
    rw [eq,←mul_div_assoc,le_div_iff₀ (by positivity)]
    have bound : (2:ℝ)^L ≤ 4*n := by exact_mod_cast (show 2^L ≤ 4*n by omega)
    have r := mul_le_mul_of_nonneg_left bound (show 0 ≤
      ∑ j ∈ I, (CradleMetric.response V (idx l) j-CradleMetric.response V (idx i) j)^2
      from sum_nonneg fun _ _ => sq_nonneg _)
    have e : (i:ℝ) ≤ l := by exact_mod_cast il
    linarith only [h,d,r,e]
  intro i _
  have lg : Real.log ((n:ℝ)+1) ≤ L := by
    have h := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ 2^L by exact_mod_cast lo)
    rw [Real.log_pow] at h
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) L)]
  let S := (univ : Finset (Fin (n+1))).erase 0
  have s : ∑ j ∈ S, 1/(j.val:ℝ) ≤ 1+Real.log ((n:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      CradleFast.invSum S Fin.val (fun j hj => ⟨Fin.pos_of_ne_zero (mem_erase.mp hj).1,j.isLt.le⟩)
        Fin.val_injective.injOn
  have z : |A i 0| ≤ 1 := by
    unfold A
    rw [if_pos (show x 0 ≤ T by linarith)]
    exact CradleMetric.dc V _
  rw [←add_sum_erase _ _ (mem_univ 0)]
  refine (add_le_add z (show ∑ j ∈ S, |A i j| ≤ ∑ j ∈ S, 10000*(1/(j.val:ℝ)) from ?_)).trans ?_
  swap
  · rw [←mul_sum];linarith only [s,lg,Nat.cast_nonneg (α:=ℝ) L]
  refine sum_le_sum fun j hj => ?_
  unfold A
  split
  · rename_i h
    exact CradleMetric.entry V pg cross _ _ (Fin.pos_of_ne_zero (mem_erase.mp hj).1)
      (lower j h) (disp j h _) (flux j h _)
  rw [abs_zero];positivity
