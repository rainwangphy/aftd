import AFTD.Prelude
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Deficit

/-!
# spring_chain_arithmetic_geometric_comparison

Topic: classical_mechanics   Node: df69ced8fadb

Provenance: helper lemma. AFTD argument for OP-3551, proposed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper gives the odd-gap inverse construction. Endpoint weights for persymmetric Jacobi matrices appear in arXiv:1110.6474 and arXiv:1605.00708. The comparison and the arithmetic/geometric criterion are used here to allow arbitrary lengths. A sufficient comparison between spectra for the weaker aggregate measure of component variation.

Suppose n≥1 and x and y are the strictly increasing squared frequencies starting at zero of a positive mirror-symmetric free chain (m,k) and of the free unit-mass unit-spring chain of the same size. If A,B>0, A y_i ≤ x_i ≤ B y_i, and x_i y_j ≤ x_j y_i whenever i<j, then the product of the (n+1)st power of the arithmetic mean mass and the nth power of the arithmetic mean reciprocal spring constant is at most (B/A)^n times the product of all masses and reciprocal spring constants.
-/

namespace CradleMean
open CradleCuts Finset

variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

noncomputable def tailP {r : ℕ} (f : Fin r → ℝ) (d : ℕ) :=
  ∏ i ∈ univ.filter (fun i : Fin r => d ≤ i.val), f i

theorem tail_split {r : ℕ} (f : Fin r → ℝ) (d : Fin r) :
    tailP f d.val = f d * tailP f (d.val+1) := by
  unfold tailP
  rw [show univ.filter (fun i : Fin r => d.val ≤ i.val) =
      insert d (univ.filter (fun i : Fin r => d.val+1 ≤ i.val)) by
    ext i; simp only [mem_filter,mem_univ,true_and,mem_insert]; omega]
  rw [prod_insert (by simp)]

noncomputable def F (V : Spectral x m k) (I : Finset (Fin (n+1))) (i : Fin (n+1)) :=
  ∑ j, V.p j * V.v i j * V.v (Fin.last n) j * factors x I j

theorem path_step (V : Spectral x m k) (i : Fin n) (I : Finset (Fin (n+1)))
    (hi : I.card+i.val+1=n) (a : Fin (n+1)) (ha : a ∉ I) :
    m i.castSucc * F V (insert a I) i.castSucc = k i * F V I i.succ := by
  have eq : m i.castSucc * F V (insert a I) i.castSucc =
      x a * (m i.castSucc * F V I i.castSucc) -
        ∑ t, spring_chain_stiffness k i.castSucc t * F V I t := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm (f := fun t j => spring_chain_stiffness k i.castSucc t *
      (V.p j * V.v t j * V.v (Fin.last n) j * factors x I j)),←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have p : factors x (insert a I) j = (x a-x j)*factors x I j :=
      prod_insert ha
    have q : (∑ t, spring_chain_stiffness k i.castSucc t *
        (V.p j * V.v t j * V.v (Fin.last n) j * factors x I j)) =
        (∑ t, spring_chain_stiffness k i.castSucc t * V.v t j) *
          (V.p j * V.v (Fin.last n) j * factors x I j) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [p,q,V.col j i.castSucc]
    ring
  have z (t : Fin (n+1)) (h : t.val ≤ i.val) : F V I t = 0 := annihilate V I t (by omega)
  rw [eq,z i.castSucc le_rfl,sum_eq_single i.succ]
  · rw [adj]; ring
  · intro t _ ne
    by_cases l : t.val ≤ i.val
    · rw [z t l,mul_zero]
    have v : t.val ≠ i.val+1 := fun q => ne (Fin.ext q)
    rw [far k i.castSucc t (by rw [Fin.val_castSucc]; omega),zero_mul]
  · simp

theorem path (V : Spectral x m k) (i : Fin (n+1)) :
    ∀ I : Finset (Fin (n+1)), I.card + i.val = n →
      F V I i * tailP m i.val = tailP k i.val := by
  induction i using Fin.reverseInduction with
  | last =>
    intro I h
    have hI : I = ∅ := card_eq_zero.mp (by rw [Fin.val_last] at h; omega)
    subst I
    have q : F V ∅ (Fin.last n) = 1/m (Fin.last n) := by
      simpa [F,factors] using V.orth (Fin.last n) (Fin.last n)
    rw [q,tail_split m (Fin.last n),Fin.val_last]
    have z {r : ℕ} (f : Fin r → ℝ) : tailP f r = 1 := by
      unfold tailP
      rw [filter_eq_empty_iff.mpr (fun i _ => not_le_of_gt i.isLt),prod_empty]
    rw [z,z,mul_one,one_div,inv_mul_cancel₀ (V.hm _).ne']
  | cast i ih =>
    intro I h
    rw [Fin.val_castSucc] at h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < I.card by omega)
    have e := path_step V i (I.erase a) (by rw [card_erase_of_mem ha]; omega) a (notMem_erase _ _)
    rw [insert_erase ha] at e
    have u := ih (I.erase a) (by rw [card_erase_of_mem ha,Fin.val_succ]; omega)
    rw [tail_split m i.castSucc,Fin.val_castSucc,tail_split k i]
    rw [←mul_assoc,mul_comm (F _ _ _),e,mul_assoc]
    exact congrArg (k i * ·) u

theorem determinant (V : Spectral x m k) (x0 : x 0 = 0) :
    (∑ i, m i)*(∏ i, k i) = (∏ i, m i) * ∏ j ∈ univ.erase 0, x j := by
  let I := (univ : Finset (Fin (n+1))).erase 0
  have h : F V I 0 = V.p 0 * ∏ j ∈ I, x j := by
    unfold F
    rw [sum_eq_single 0]
    · simp [V.dc,factors,x0]
    · intro j _ hj
      have u : j ∈ I := by simp [I,hj]
      rw [factors,prod_eq_zero u (by simp),mul_zero]
    · simp
  have e := path V 0 I (by simp [I,card_erase_of_mem])
  rw [h] at e
  simp only [Fin.val_zero,tailP,Nat.zero_le,filter_true] at e
  have a : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  rw [←e]
  change _ = _ * ∏ j ∈ I, x j
  linear_combination ((∏ i, m i) * ∏ j ∈ I, x j)*a

end CradleMean

namespace CradleMean
open CradleCuts CradleModes Finset
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem energy (k : Fin n → ℝ) (u v : Vec n) :
    E k u v = dotProduct v (Matrix.mulVec (spring_chain_stiffness k) u) := by
  have hdiff (w : Fin (n+1) → ℝ) (i : Fin n) :
      ∑ a : Fin (n+1), w a * (((if a = i.succ then 1 else 0) : ℝ) -
      (if a = i.castSucc then 1 else 0)) = w i.succ - w i.castSucc := by
    simp [mul_sub, Finset.sum_sub_distrib]
  calc
    E k u v = dotProduct v (Matrix.mulVec (spring_chain_stiffness k) u) := by
      simp only [dotProduct, Matrix.mulVec, spring_chain_stiffness, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul, E]
      symm
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdiff v i, ← hdiff u i, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring

noncomputable def ramp (k : Fin n → ℝ) (i : Fin (n+1)) :=
  ∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val), (k j)⁻¹

theorem test (V : Spectral x m k) (j : Fin (n+1)) :
    x j * (∑ i, ramp k i*m i*V.v i j) = V.v (Fin.last n) j - 1 := by
  let u := fun i => V.v i j
  have diff (i : Fin n) : ramp k i.succ - ramp k i.castSucc = (k i)⁻¹ := by
    unfold ramp
    rw [show univ.filter (fun j : Fin n => j.val < i.succ.val) =
        insert i (univ.filter (fun j : Fin n => j.val < i.castSucc.val)) by
      ext l; simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_succ,Fin.val_castSucc]; omega]
    rw [sum_insert (by simp),add_sub_cancel_right]
  calc
    _ = E k u (ramp k) := by
      rw [energy,dotProduct,Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change _ = ramp k i * ∑ l, spring_chain_stiffness k i l * V.v l j
      rw [V.col j i]; ring
    _ = ∑ i : Fin n, (u i.succ-u i.castSucc) := by
      refine sum_congr rfl fun i _ => ?_
      rw [diff, mul_right_comm, mul_inv_cancel₀ (V.hk i).ne',one_mul]
    _ = _ := by
      rw [sum_sub_distrib]
      have a := Fin.sum_univ_succ u
      have b := Fin.sum_univ_castSucc u
      have h : u 0 = 1 := V.init _
      change _ = u _ - 1
      linarith

theorem compliance (V : Spectral x m k) (hx : StrictMono x) (z : x 0 = 0) :
    (∑ i, m i)*(∑ i, (k i)⁻¹) =
      ∑ j, (V.p j/V.p 0)*(V.v (Fin.last n) j-1)^2 / x j := by
  let f := fun j => ∑ i, ramp k i*m i*V.v i j
  have h (a : Fin (n+1)) : (∑ j, V.p j * f j * V.v a j) = ramp k a := by
    calc
      _ = ∑ i, ramp k i * m i * (∑ j, V.p j * V.v i j * V.v a j) := by
        unfold f
        simp only [sum_mul,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp_rw [V.orth]
        rw [sum_eq_single a]
        · simp only [if_true]; field_simp [(V.hm a).ne']
        · intro i _ ne; simp [ne]
        · simp
  have r0 : ramp k 0 = 0 := by simp [ramp]
  have rn : ramp k (Fin.last n) = ∑ i, (k i)⁻¹ := by
    unfold ramp
    rw [filter_true_of_mem (fun i _ => i.isLt)]
  have a : (∑ i, m i)*V.p 0 = 1 := by simpa [V.dc] using V.complete 0 0
  apply mul_left_cancel₀ (V.pp 0).ne'
  rw [←mul_assoc,mul_comm (V.p 0),a,one_mul,←rn,←h,←sub_zero (∑ j, V.p j*f j*V.v (Fin.last n) j),
      ←r0,←h,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [V.init]
  by_cases e : j=0
  · subst j; simp [V.dc]
  have p : x j ≠ 0 := z ▸ hx.injective.ne e
  have u : x j*f j = V.v (Fin.last n) j - 1 := test V _
  field_simp [(V.pp 0).ne']
  linear_combination V.p j * (V.v (Fin.last n) j-1)*u

end CradleMean

namespace CradleMean
open CradleCuts Finset
variable {n : ℕ} {x y m b : Vec n} {k a : Fin n → ℝ}

theorem signed (V : Spectral x m k) (x0 : x 0 = 0) (mon : StrictMono x)
    (j : Fin (n+1)) (hj : j ≠ 0) :
    (V.p j / V.p 0)*V.v (Fin.last n) j = -(∏ l ∈ other j, x l / (x l-x j)) := by
  let I := other j
  have h : I.card+0 < n := by
    unfold I other
    rw [Finset.card_erase_of_mem (by simp [hj]),Finset.card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    have t : j.val ≠ 0 := fun e => hj (Fin.ext e)
    omega
  have e := annihilate V I 0 (by simpa)
  rw [← Finset.sum_erase_add _ _ (mem_univ 0),
      ← Finset.sum_erase_add _ _ (show j ∈ (univ : Finset (Fin (n+1))).erase 0 by simp [hj])] at e
  have z : ∑ l ∈ I, V.p l * V.v 0 l * V.v (Fin.last n) l * factors x I l = 0 := by
    refine sum_eq_zero fun i hi => ?_
    unfold factors
    rw [prod_eq_zero hi (by simp),mul_zero]
  erw [z,zero_add,V.init,V.init,mul_one,mul_one,V.dc,mul_one] at e
  have p : factors x I 0 = ∏ l ∈ I, x l := by simp [factors,x0]
  rw [p] at e
  rw [Finset.prod_div_distrib, div_mul_eq_mul_div, ←neg_div]
  change _ = -(∏ l ∈ I, x l) / factors x I j
  apply (div_eq_div_iff (V.pp 0).ne' (nz mon.injective
    (show j ∉ I by simp [I,other]))).mpr
  linarith

theorem same_sign (V : Spectral x m k) (W : Spectral y b a)
    (x0 : x 0 = 0) (hx : StrictMono x) (y0 : y 0 = 0) (hy : StrictMono y)
    (j : Fin (n+1)) (hj : j ≠ 0) :
    V.v (Fin.last n) j = W.v (Fin.last n) j := by
  have h : 0 < V.p j / V.p 0 * V.v (Fin.last n) j *
      (W.p j / W.p 0 * W.v (Fin.last n) j) := by
    rw [signed V x0 hx j hj,signed W y0 hy j hj,neg_mul_neg,←prod_mul_distrib]
    apply prod_pos
    intro i hi
    obtain ⟨ne,e⟩ := mem_erase.mp hi
    have nh := (mem_erase.mp e).1
    have px : 0 < x i := x0 ▸ hx (Fin.pos_of_ne_zero nh)
    have py : 0 < y i := y0 ▸ hy (Fin.pos_of_ne_zero nh)
    rw [div_mul_div_comm]
    apply div_pos (mul_pos px py)
    rcases lt_or_gt_of_ne ne with l|l
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx l)) (sub_neg.mpr (hy l))
    · exact mul_pos (sub_pos.mpr (hx l)) (sub_pos.mpr (hy l))
  have u := div_pos (V.pp j) (V.pp 0)
  have v := div_pos (W.pp j) (W.pp 0)
  rcases eq_or_eq_neg_of_abs_eq (V.last j) with h1|h1 <;>
    rcases eq_or_eq_neg_of_abs_eq (W.last j) with h2|h2 <;> rw [h1,h2] at h ⊢ <;>
    first | rfl | nlinarith [mul_pos u v]

theorem compare (V : Spectral x m k) (W : Spectral y b a)
    (x0 : x 0 = 0) (hx : StrictMono x) (y0 : y 0 = 0) (hy : StrictMono y)
    (mon : ∀ i j, i < j → x i * y j ≤ x j * y i)
    (j : Fin (n+1)) (hj : j ≠ 0) :
    V.p j/V.p 0 ≤ W.p j/W.p 0 := by
  rw [endpoint_product V x0 hx j hj,endpoint_product W y0 hy j hj]
  refine prod_le_prod (fun i _ => div_nonneg (x0 ▸ hx.monotone (Fin.zero_le i)) (abs_nonneg _)) ?_
  intro i hi
  have ne := (mem_erase.mp hi).1
  apply (div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (hx.injective.ne ne)))
    (abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne ne)))).mpr
  rcases lt_or_gt_of_ne ne with e|e
  · rw [abs_of_neg (sub_neg.mpr (hx e)),abs_of_neg (sub_neg.mpr (hy e))]
    linarith only [mon i j e]
  · rw [abs_of_pos (sub_pos.mpr (hx e)),abs_of_pos (sub_pos.mpr (hy e))]
    linarith only [mon j i e]

end CradleMean

namespace CradleMean
open CradleCuts Finset
variable {n : ℕ} {x y m b : Vec n} {k a : Fin n → ℝ}

theorem compliance_le (V : Spectral x m k) (W : Spectral y b a)
    (x0 : x 0 = 0) (hx : StrictMono x) (y0 : y 0 = 0) (hy : StrictMono y)
    (mon : ∀ i j, i < j → x i * y j ≤ x j * y i)
    (A : ℝ) (pa : 0 < A) (low : ∀ j, A * y j ≤ x j) :
    A*((∑ i, m i)*(∑ i, (k i)⁻¹)) ≤ (∑ i, b i)*(∑ i, (a i)⁻¹) := by
  rw [compliance V hx x0, compliance W hy y0, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst j; simp [x0,y0]
  have px : 0 < x j := x0 ▸ hx (Fin.pos_of_ne_zero hj)
  have py : 0 < y j := y0 ▸ hy (Fin.pos_of_ne_zero hj)
  rw [same_sign V W x0 hx y0 hy j hj,←mul_div_assoc,div_le_div_iff₀ px py]
  have c := compare V W x0 hx y0 hy mon j hj
  have l := mul_le_mul (mul_le_mul_of_nonneg_right c
    (sq_nonneg (W.v (Fin.last n) j-1))) (low j)
    (mul_pos pa py).le (mul_nonneg (div_pos (W.pp _) (W.pp _)).le (sq_nonneg _))
  linarith only [l]

theorem bound_product (hx : StrictMono x) (x0 : x 0 = 0)
    (B : ℝ) (up : ∀ j, x j ≤ B*y j) :
    ∏ j ∈ univ.erase 0, x j ≤ B^n * ∏ j ∈ univ.erase 0, y j := by
  have h := prod_le_prod (s := (univ : Finset (Fin (n+1))).erase 0) (f := x)
    (fun i _ => x0 ▸ hx.monotone (Fin.zero_le i)) (g := fun i => B*y i) (fun i _ => up i)
  rwa [prod_mul_distrib, prod_const,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,Nat.add_sub_cancel] at h

theorem deficit {S C P Q A B : ℝ} (hn : 0 < n) (ps : 0 < S) (pc : 0 < C)
    (pp : 0 < P) (pa : 0 < A) (pb : 0 < B)
    (ident : Q * P = S) (lo : A*(S*C) ≤ ((n:ℝ)+1)*n)
    (hi : P ≤ B^n*((n:ℝ)+1)) :
    (S/((n:ℝ)+1))^(n+1) * (C/n)^n ≤ (B/A)^n*Q := by
  let N := (n:ℝ)+1
  have e : S*C ≤ N*n/A := (le_div_iff₀ pa).mpr (by rwa [mul_comm])
  have p : 0 < N := by unfold N; positivity
  apply (mul_le_mul_iff_left₀ pp).mp
  calc
    _ = (S*C)^n*P*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change (S/N)^(n+1)*(C/n)^n*P = _
      rw [pow_succ,div_pow,mul_pow,div_pow,pow_succ]
      field_simp
    _ ≤ (N*n/A)^n*(B^n*N)*(S/(N^(n+1)*(n:ℝ)^n)) := by gcongr
    _ = _ := by
      rw [mul_assoc ((B/A)^n) Q P,ident,div_pow,div_pow,mul_pow,pow_succ]
      field_simp

end CradleMean

theorem spring_chain_arithmetic_geometric_comparison {n : ℕ} (hn : 1 ≤ n)
    (x y m : Fin (n+1) → ℝ) (k : Fin n → ℝ)
    (x0 : x 0 = 0) (hx : StrictMono x) (y0 : y 0 = 0) (hy : StrictMono y)
    (hm : ∀ i, 0 < m i) (hk : ∀ i, 0 < k i)
    (sm : ∀ i, m i.rev = m i) (sk : ∀ i, k i.rev = k i)
    (det : ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0)
    (ref : ∀ j, (spring_chain_stiffness (fun _ : Fin n => 1) -
        y j • Matrix.diagonal (fun _ : Fin (n+1) => (1:ℝ))).det = 0)
    (mon : ∀ i j, i < j → x i * y j ≤ x j * y i)
    (A B : ℝ) (pa : 0 < A) (pb : 0 < B) (low : ∀ i, A*y i ≤ x i) (up : ∀ i, x i ≤ B*y i) :
    ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
      (B/A)^n * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  obtain ⟨V⟩ := CradleCuts.makeSpectral x0 hx.injective hm hk sm sk det
  obtain ⟨W⟩ := CradleCuts.makeSpectral y0 hy.injective (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun _ => rfl) (fun _ => rfl) ref
  have Y : ∏ j ∈ Finset.univ.erase 0, y j = (n:ℝ)+1 := by
    simpa using (CradleMean.determinant W y0).symm
  have u := CradleMean.bound_product hx x0 B up
  rw [Y] at u
  have l := CradleMean.compliance_le V W x0 hx y0 hy mon A pa low
  simp only [inv_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_add,Nat.cast_one] at l
  have pk : 0 < ∏ i, k i := Finset.prod_pos (fun i _ => hk i)
  have : NeZero n := ⟨by omega⟩
  apply CradleMean.deficit hn (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => inv_pos.mpr (hk i)) Finset.univ_nonempty)
    (Finset.prod_pos (fun i hi => show 0 < x i from x0 ▸ hx
       (Fin.pos_of_ne_zero (Finset.mem_erase.mp hi).1))) pa pb _ l u
  rw [Finset.prod_inv_distrib,mul_right_comm,←CradleMean.determinant V x0,
    mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
