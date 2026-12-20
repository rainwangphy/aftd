import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDelayFiniteBlock
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C

/-!
# bonsai_leaf_chain_window

Topic: combinatorics   Node: 9c909e7f2610

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Campaign restriction on the large-subtree chain, IN-2280. Experiments 67457, 67459, 67498 and 67502.

For every natural number L there is a natural threshold M with the following property. For all natural n and m with M < m ≤ n and 2m > n, if two inclusive ancestor orders on Fin n each have at most L leaves and have equal scalar hook moments for every order from m to n inclusive, then for each order in that same range the numbers of vertices whose inclusive descendant set has that order are equal.
-/

namespace BonsaiWindow
open Polynomial Finset BonsaiLeaf BonsaiChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {n m l L s j : ℕ} {A B : Fin n → Fin n → Prop}

def mass (n : ℕ) (f : Base) : ℚ := ∑ i ∈ range (n+1), |(f.coeff i : ℚ)|

lemma positive (f : Base) : 0 ≤ mass n f := sum_nonneg fun _ _ => abs_nonneg _

lemma plus (n : ℕ) (f g : Base) : mass n (f+g) ≤ mass n f + mass n g := by
  simp only [mass,coeff_add,Int.cast_add,←sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

lemma minus (n : ℕ) (f g : Base) : mass n (f-g) ≤ mass n f + mass n g := by
  simp only [mass,coeff_sub,Int.cast_sub,←sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub _ _

lemma shiftMass (n : ℕ) (f : Base) : mass n (X*f) ≤ mass n f := by
  unfold mass
  rw [sum_range_succ',sum_range_succ _ n]
  simp only [coeff_X_mul,coeff_X_mul_zero,Int.cast_zero,abs_zero,add_zero]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma unitMass (n j : ℕ) : mass n (X^j) ≤ 1 := by
  unfold mass
  by_cases h : j ∈ range (n+1)
  · rw [sum_eq_single_of_mem j h]
    · simp
    intro i _ ne
    simp [coeff_X_pow,ne]
  rw [sum_eq_zero (fun i hi => by simp [coeff_X_pow,show i ≠ j from fun e => h (e ▸ hi)])]
  norm_num

def total (n m l : ℕ) (p : Plane) : ℚ :=
  ∑ s ∈ Icc m n, mass n (p.coeff (l+(s+1)))

lemma total_add (n m l : ℕ) (p q : Plane) :
    total n m l (p+q) ≤ total n m l p + total n m l q := by
  simp only [total,coeff_add,←sum_add_distrib]
  exact sum_le_sum fun _ _ => plus _ _ _

lemma total_sub (n m l : ℕ) (p q : Plane) :
    total n m l (p-q) ≤ total n m l p + total n m l q := by
  simp only [total,coeff_sub,←sum_add_distrib]
  exact sum_le_sum fun _ _ => minus _ _ _

lemma total_sparse {a k D : ℕ} {p : Plane} (h : Sparse a k D p) (n m l : ℕ) :
    total n m l p ≤ (2:ℚ)^a := by
  induction h with
  | atom i j _ _ =>
    unfold total
    by_cases hi : i-l-1 ∈ Icc m n
    case neg =>
      rw [sum_eq_zero]
      · norm_num
      intro s hs
      have t := mem_Icc.mp hs
      rw [mem_Icc] at hi
      rw [coeff_C_mul_X_pow,if_neg (by omega)]
      simp [mass]
    rw [sum_eq_single_of_mem (i-l-1) hi]
    · rw [coeff_C_mul_X_pow,pow_zero]
      split
      · exact unitMass n j
      simp [mass]
    · intro b _ ne
      rw [coeff_C_mul_X_pow,if_neg (by omega)]
      simp [mass]
  | add _ _ x y =>
    rw [pow_succ]
    exact (total_add _ _ _ _ _).trans (by linarith)
  | sub _ _ x y =>
    rw [pow_succ]
    exact (total_sub _ _ _ _ _).trans (by linarith)
  | relax _ h x => exact x.trans (pow_le_pow_right₀ (by norm_num) h)

lemma total_bands {a k u : ℕ} {p : Plane} (h : Bands a k u p) (n m l : ℕ) :
    total n m l p ≤ u*(2:ℚ)^a := by
  induction h with
  | zero => simp [total,mass]
  | single t => simpa using total_sparse t n m l
  | add _ _ x y =>
    rw [Nat.cast_add,add_mul]
    exact (total_add _ _ _ _ _).trans (add_le_add x y)
  | sub _ _ x y =>
    rw [Nat.cast_add,add_mul]
    exact (total_sub _ _ _ _ _).trans (add_le_add x y)
  | extra _ h x =>
    exact x.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

def formDiff (A B : Fin n → Fin n → Prop) : Plane := (X-1) * (H A univ - H B univ)

lemma total_tree (ha : is_bonsai_ancestor_order A) (p : (tips A univ).card ≤ L)
    (hm : 0 < m) : total n m L (BonsaiLeaf.delta^L * ((X-1)*H A univ)) ≤ L*(2:ℚ)^(4*L) := by
  obtain ⟨c,h⟩ := whole ha p
  refine le_trans (le_of_eq ?_) (total_bands h n m L)
  exact sum_congr rfl (fun s hs => congrArg (mass n) (project c _ L
    (hm.trans_le (mem_Icc.mp hs).1)).symm)

lemma total_diff (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p : (tips A univ).card ≤ L) (q : (tips B univ).card ≤ L) (hm : 0 < m) :
    total n m L (BonsaiLeaf.delta^L * formDiff A B) ≤ cost L := by
  rw [formDiff,mul_sub,mul_sub]
  refine (total_sub _ _ _ _ _).trans ((add_le_add (total_tree ha p hm) (total_tree hb q hm)).trans ?_)
  rw [cost,pow_succ]
  exact le_of_eq (by ring)

def row (P : Plane) (l s : ℕ) : Base := (BonsaiLeaf.delta^l * P).coeff (l+(s+1))

lemma recRow (P : Plane) (l s : ℕ) :
    row P (l+1) s = row P l s - X * row P l (s+1) := by
  rw [row,row,row,pow_succ',mul_assoc,BonsaiLeaf.delta,sub_mul,coeff_sub,
    show l+1+(s+1) = l+(s+1)+1 by omega,coeff_X_mul,coeff_C_mul]
  rfl

def triangular {n : ℕ} (P : Plane) := ∀ s i, n < s+i → (row P 0 s).coeff i = 0

lemma triangle {P : Plane} (h : triangular (n:=n) P) (l s i : ℕ) (b : n < s+i) :
    (row P l s).coeff i = 0 := by
  induction l generalizing s i with
  | zero => exact h s i b
  | succ l ih =>
    rw [recRow,coeff_sub,ih s i b]
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,ih (s+1) i (by omega),sub_zero]

lemma beyond {P : Plane} (h : triangular (n:=n) P) (l : ℕ) (b : n < s) :
    row P l s = 0 := by
  ext i
  rw [coeff_zero]
  exact triangle h l s i (by omega)

lemma firstSum {P : Plane} (h : triangular (n:=n) P) (l s : ℕ) :
    mass n (row P l s) ≤ ∑ t ∈ Icc s n, mass n (row P (l+1) t) := by
  suffices ∀ i s, n+1-s=i → mass n (row P l s) ≤
      ∑ t ∈ Icc s n, mass n (row P (l+1) t) from this _ s rfl
  intro i
  induction i with
  | zero =>
    intro s e
    simp [beyond h l (show n<s by omega),mass,Icc_eq_empty_of_lt (show n<s by omega)]
  | succ i ih =>
    intro s e
    have b := ih (s+1) (by omega)
    have t : Icc s n = insert s (Icc (s+1) n) := by
      ext z
      simp only [mem_insert,mem_Icc]
      omega
    rw [t,sum_insert (by simp)]
    calc
      _ = mass n (row P (l+1) s + X * row P l (s+1)) := by rw [recRow,sub_add_cancel]
      _ ≤ _ := (plus _ _ _).trans (add_le_add le_rfl ((shiftMass _ _).trans b))

lemma massBound {P : Plane} (h : triangular (n:=n) P) (big : n < 2*m)
    {R : ℚ} (r : 0 ≤ R) (tot : total n m L (BonsaiLeaf.delta^L*P) ≤ R)
    (j l s : ℕ) (e : l+(j+1) = L) (ms : m ≤ s) :
    mass n (row P l s) ≤ (m:ℚ)^j * R := by
  induction j generalizing l s with
  | zero =>
    rw [pow_zero,one_mul]
    apply (firstSum h l s).trans
    rw [e]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc ms le_rfl)
      (fun i _ _ => positive _)) tot
  | succ j ih =>
    apply (firstSum h l s).trans
    refine (sum_le_card_nsmul _ _ ((m:ℚ)^j*R) (fun t ht =>
      ih (l+1) t (by omega) (ms.trans (mem_Icc.mp ht).1))).trans ?_
    rw [nsmul_eq_mul,Nat.card_Icc,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1-s ≤ m by omega)) (by positivity)

lemma weightPow (hm : 0 < m) (j i : ℕ) (ok : m + (i+j) ≤ n) :
    weights n m ((X-1)^j * X^i) =
      (m:ℚ)^2 * j.factorial / ((n-(i+j)).ascFactorial (j+1) : ℚ) := by
  induction j generalizing i with
  | zero =>
    simp [Nat.ascFactorial,weighs,max_eq_right (show m ≤ n-i by omega)]
  | succ j ih =>
    have eq : (X-1:Base)^(j+1)*X^i = (X-1)^j * X^(i+1) - (X-1)^j * X^i := by ring
    rw [eq,map_sub,ih (i+1) (by omega),ih i (by omega)]
    let d := n-(i+(j+1))
    have dpos : 0 < d := by unfold d; omega
    rw [show n-(i+1+j)=d by unfold d; omega,show n-(i+j)=d.succ by unfold d; omega]
    change _ = _ / ((d.ascFactorial (j+2)):ℚ)
    have a : (0:ℚ) < d.ascFactorial (j+1) := by
      exact_mod_cast (lt_of_lt_of_le (pow_pos dpos _) (Nat.pow_succ_le_ascFactorial d (j+1)))
    have b : (0:ℚ) < d.succ.ascFactorial (j+1) := by
      exact_mod_cast (lt_of_lt_of_le (pow_pos (Nat.succ_pos d) _) (Nat.pow_succ_le_ascFactorial d.succ (j+1)))
    have c : (0:ℚ) < d.ascFactorial (j+2) := by
      exact_mod_cast (lt_of_lt_of_le (pow_pos dpos _) (Nat.pow_succ_le_ascFactorial d (j+2)))
    have r : (d.ascFactorial (j+2):ℚ) = (d:ℚ)*d.succ.ascFactorial (j+1) := by
      exact_mod_cast (Nat.ascFactorial_succ.trans (Nat.succ_ascFactorial d (j+1)).symm)
    have q : (d.ascFactorial (j+2):ℚ) = ((d:ℚ)+j+1)*d.ascFactorial (j+1) := by
      exact_mod_cast (show d.ascFactorial (j+2) = (d+j+1)*d.ascFactorial (j+1) by
        rw [Nat.ascFactorial_succ]; congr 1)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,eq_div_iff c.ne',
      sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
    conv_lhs =>
      lhs; rw [q,←mul_assoc, mul_div_cancel_right₀ _ a.ne']
    rw [r,←mul_assoc,mul_div_cancel_right₀ _ b.ne']
    ring

lemma cInt (a : ℤ) : (C a : Base) = a := by
  simpa only [Int.cast_id] using (C_eq_intCast (R:=ℤ) a)

lemma weightOne (hm : 0 < m) (j i : ℕ) (ok : m+(i+(j+1)) ≤ n) :
    |weights n m ((X-1)^(j+1) * X^i)| ≤ ((j+1).factorial:ℚ) / (m:ℚ)^j := by
  rw [weightPow hm _ _ ok,abs_of_nonneg (by positivity)]
  let d := n-(i+(j+1))
  have md : m ≤ d := by unfold d; omega
  have b : (m:ℚ)^(j+2) ≤ (d.ascFactorial (j+2):ℚ) := by
    exact_mod_cast (Nat.pow_succ_le_ascFactorial m (j+2)).trans (Nat.ascFactorial_le _ md)
  have t : (0:ℚ) < d.ascFactorial (j+2) := lt_of_lt_of_le (by positivity) b
  rw [div_le_div_iff₀ t (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b (by positivity))

lemma correction {P : Plane} (h : triangular (n:=n) P) (big : n < 2*m)
    {R : ℚ} (r : 0 ≤ R) (tot : total n m L (BonsaiLeaf.delta^L*P) ≤ R)
    (j l : ℕ) (e : l+(j+1) = L) :
    |weights n m ((X-1)^(j+1) * row P l (m+(j+1)))| ≤ ((j+1).factorial:ℚ) * R := by
  have hm : 0 < m := by omega
  let f := row P l (m+(j+1))
  have fn : f.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => triangle h _ _ i (by omega))
  let B := ((j+1).factorial:ℚ) / (m:ℚ)^j
  have hp : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ B * mass n f := by
      change |weights n m ((X-1)^(j+1) * f)| ≤ _
      conv_lhs => rw [as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le fn),Finset.mul_sum,map_sum]
      rw [mass,Finset.mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro i hi
      by_cases ok : m+(i+(j+1)) ≤ n
      · have eq : (X-1:Base)^(j+1) * (C (f.coeff i)*X^i) =
            f.coeff i • ((X-1)^(j+1) * X^i : Base) := by
          rw [zsmul_eq_mul,cInt]; ring
        rw [eq,map_zsmul,zsmul_eq_mul,abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (weightOne hm _ _ ok) (abs_nonneg _)
      have z : f.coeff i = 0 := triangle h _ _ i (by omega)
      simp [z]
    _ ≤ B * ((m:ℚ)^j * R) :=
      mul_le_mul_of_nonneg_left (massBound h big r tot j l _ e (by omega)) hp
    _ = _ := by rw [←mul_assoc,show B * (m:ℚ)^j = ((j+1).factorial:ℚ) from
      div_mul_cancel₀ _ (by positivity)]

def factor (L : ℕ) := ∑ i ∈ range L, (L.choose (i+1)) * (i+1).factorial

lemma expansion (P : Plane) (L m : ℕ) :
    ((X-1)^L * P).coeff (L+(m+1)) = row P L m +
      ∑ i ∈ range L, L.choose (i+1) •
        ((X-1)^(i+1) * row P (L-(i+1)) (m+(i+1))) := by
  rw [show (X-1:Plane)=C (X-1)+BonsaiLeaf.delta by
    rw [BonsaiLeaf.delta,map_sub,map_one]; ring, add_pow,Finset.sum_mul,finsetSum_coeff,
    sum_range_succ',add_comm]
  congr 1
  · simp [row]
  refine sum_congr rfl fun i hi => ?_
  have e : L+(m+1) = L-(i+1)+(m+(i+1)+1) := by have := mem_range.mp hi; omega
  rw [←map_pow,mul_right_comm _ _ P, mul_assoc (C _),coeff_mul_natCast,coeff_C_mul,e,row,
    nsmul_eq_mul,mul_comm _ (↑(L.choose (i+1)):Base)]

lemma discrepancy {P : Plane} (h : triangular (n:=n) P) (big : n < 2*m)
    {R : ℚ} (r : 0 ≤ R) (tot : total n m L (BonsaiLeaf.delta^L*P) ≤ R)
    (eq : weights n m (((X-1)^L * P).coeff (L+(m+1))) = 0) :
    |weights n m (row P L m)| ≤ (factor L:ℚ)*R := by
  rw [expansion,map_add,map_sum] at eq
  rw [eq_neg_of_add_eq_zero_left eq,abs_neg,factor,Nat.cast_sum,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have v := mem_range.mp hi
  rw [map_nsmul,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (correction h big r tot i _ (by omega)) (Nat.cast_nonneg _)

lemma readAt (ha : is_bonsai_ancestor_order A) {k : ℕ} (mk : m ≤ k) :
    weights n m (bonsai_hook_row A k) = (m:ℚ)^2 * bonsai_hook_moment A k := by
  rw [bonsai_hook_row,bonsai_hook_moment,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro S hS
  let P := univ.filter (fun x => ∀ y ∈ S, A x y)
  let R := univ.filter (fun x => ∀ y ∈ S, ¬ A x y)
  have h : {x | ∀ y ∈ S, A x y}.ncard = P.card := by rw [←Set.ncard_coe_finset]; congr 1; ext; simp [P]
  have g : {x | ∃ y ∈ S, A x y}.ncard = n - R.card := by
    have e : {x | ∃ y ∈ S, A x y} = ((Rᶜ : Finset (Fin n)) : Set (Fin n)) := by
      ext x; simp [R]
    rw [e,Set.ncard_coe_finset,card_compl,Fintype.card_fin]
  have t : S ⊆ Rᶜ := fun x hx => mem_compl.mpr (fun hr => (mem_filter.mp hr).2 x hx (ha.1 x))
  have d := card_le_card t
  rw [(mem_powersetCard.mp hS).2,card_compl,Fintype.card_fin] at d
  suffices t : weights n m (C (P.card:ℤ)*X^R.card) =
      (m:ℚ)^2 * ((P.card:ℚ) / ((n-R.card:ℕ):ℚ)) by
    rw [h,g,←t]
    unfold P R
    congr!
  rw [show C (P.card:ℤ)*X^R.card = P.card • (X^R.card:Base) by
    rw [nsmul_eq_mul,map_natCast],map_nsmul,weighs,max_eq_right (mk.trans d),nsmul_eq_mul]
  ring


lemma line (A : Fin n → Fin n → Prop) (L m : ℕ) :
    ((X-1)^L * ((X-1)*H A univ)).coeff (L+(m+1)) =
      ∑ i ∈ range (n+1), ((X-1:Base)^(L+(i+1))).coeff (L+(m+1)) •
        (if i=0 then 0 else bonsai_hook_row A i) := by
  rw [readH,Finset.mul_sum,Finset.mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_assoc (X-1),←pow_succ',←mul_assoc,←pow_add,coeff_mul_C]
  have u : (X-1:Plane)^(L+(i+1)) =
      ((X-1:Base)^(L+(i+1))).map (C : ℤ →+* Base) := by simp
  rw [u,coeff_map,cInt,zsmul_eq_mul]

lemma lineZero (L : ℕ) {i : ℕ} (hi : i < m) :
    ((X-1:Base)^(L+(i+1))).coeff (L+(m+1)) = 0 := by
  have e : (X-1:Base).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_pow,e,mul_one]
  omega

lemma hookZero (ha : is_bonsai_ancestor_order A) {k i : ℕ} (b : n < k+i) :
    (bonsai_hook_row A k).coeff i = 0 := by
  rw [bonsai_hook_row,finsetSum_coeff]
  refine sum_eq_zero fun S hS => ?_
  let R := univ.filter (fun x => ∀ y ∈ S, ¬ A x y)
  have t : S ⊆ Rᶜ := fun x hx => mem_compl.mpr (fun hr => (mem_filter.mp hr).2 x hx (ha.1 x))
  have d := card_le_card t
  rw [(mem_powersetCard.mp hS).2,card_compl,Fintype.card_fin] at d
  have v : k ≤ n := by simpa [(mem_powersetCard.mp hS).2] using card_le_univ S
  rw [coeff_C_mul_X_pow]
  split
  · next e =>
      have w : i = R.card := by rw [e]; unfold R; congr!
      have cap : R.card ≤ n := by simpa using card_le_univ R
      omega
  · rfl

lemma triangularH (ha : is_bonsai_ancestor_order A) :
    triangular (n:=n) ((X-1)*H A univ) := by
  intro s i b
  rw [row,show (BonsaiLeaf.delta^0)=(X-1:Plane)^0 by simp,line,finsetSum_coeff]
  refine sum_eq_zero fun k hk => ?_
  rw [coeff_smul]
  by_cases t : k < s
  · rw [lineZero 0 t,zero_smul]
  split
  · simp
  rw [hookZero ha (by omega),smul_zero]

lemma triangularDiff (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B) :
    triangular (n:=n) (formDiff A B) := by
  intro s i b
  have a := triangularH ha s i b
  have c := triangularH hb s i b
  unfold row at a c
  rw [formDiff,mul_sub,row,mul_sub,coeff_sub,coeff_sub,a,c,sub_zero]

lemma tied (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (eq : ∀ j, m ≤ j → j ≤ n → bonsai_hook_moment A j = bonsai_hook_moment B j) (L : ℕ) :
    weights n m (((X-1)^L * formDiff A B).coeff (L+(m+1))) = 0 := by
  rw [formDiff,mul_sub,mul_sub,coeff_sub,line,line,map_sub,map_sum,map_sum,sub_eq_zero]
  refine sum_congr rfl fun k hk => ?_
  by_cases t : k < m
  · rw [lineZero L t,zero_smul,zero_smul]
  have u := le_of_not_gt t
  rw [map_zsmul,map_zsmul]
  split
  · rfl
  rw [readAt ha u,readAt hb u,eq _ u (Nat.le_of_lt_succ (mem_range.mp hk))]

def threshold (L : ℕ) : ℕ := 2*(factor L+6*L)*(2^(4*L+1)*L)

lemma separate {a b t : ℕ} (mn : m ≤ n) (big : n < 2*m) (large : threshold L < m)
    (v : |(a:ℚ)*weights n m (X^t) - (b:ℚ)*weights n m (X^t)| ≤ ((factor L:ℚ)+6*L)*cost L) :
    a=b := by
  have hm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  let r := max m (n-t)
  have hp : (m:ℚ) ≤ r := by exact_mod_cast le_max_left m (n-t)
  have u : (r:ℚ) < 2*m := by exact_mod_cast (show r < 2*m by unfold r; omega)
  have g : (m:ℚ)/2 < weights n m (X^t) := by
    rw [weighs,lt_div_iff₀ (hm.trans_le hp)]
    nlinarith only [mul_lt_mul_of_pos_left u hm]
  have h : 2*((factor L:ℚ)+6*L)*cost L < m := by
    unfold threshold at large
    unfold cost
    exact_mod_cast large
  have lo : ((factor L:ℚ)+6*L)*cost L < weights n m (X^t) := by linarith
  have pos : 0 < weights n m (X^t) := by linarith only [g,hm]
  rcases lt_trichotomy a b with ab|eq|ba
  · have e : (a:ℚ)+1≤b := by exact_mod_cast ab
    linarith only [(abs_le.mp v).1,lo,mul_le_mul_of_nonneg_right e pos.le]
  · exact eq
  have e : (b:ℚ)+1≤a := by exact_mod_cast ba
  linarith only [(abs_le.mp v).2,lo,mul_le_mul_of_nonneg_right e pos.le]


lemma recover (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p : (tips A univ).card ≤ L) (q : (tips B univ).card ≤ L)
    (mn : m ≤ n) (big : n < 2*m) (large : threshold L < m)
    (earlier : ∀ j, m<j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j)
    (eq : ∀ j, m≤j → j≤n → bonsai_hook_moment A j = bonsai_hook_moment B j) :
    bonsai_fringe_count A m = bonsai_fringe_count B m := by
  have hm : 0 < m := by omega
  have e := estimate ha hm (valid n L hm) p
  have f := estimate hb hm (valid n L hm) q
  have v := discrepancy (triangularDiff ha hb) big (by unfold cost; positivity)
    (total_diff ha hb p q hm) (tied ha hb eq L)
  have g := (abs_add_le _ _).trans (add_le_add v ((abs_sub _ _).trans (add_le_add f e)))
  have t : weights n m (col L m (model A univ) - col L m (model B univ)) =
      weights n m (row (formDiff A B) L m) +
      (weights n m ((BonsaiLeaf.delta^L*((X-1)*(H B univ - model B univ))).coeff (L+(m+1))) -
       weights n m ((BonsaiLeaf.delta^L*((X-1)*(H A univ - model A univ))).coeff (L+(m+1)))) := by
    simp only [row,formDiff,col,map_sub,mul_sub,coeff_sub]
    ring
  rw [difference ha hb big mn earlier,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at t
  apply separate (t:=shiftAt A m) mn big large
  rw [t]
  exact g.trans (le_of_eq (by ring))

end
end BonsaiWindow

theorem bonsai_leaf_chain_window :
    ∀ L : ℕ, ∃ M : ℕ, ∀ n m : ℕ, M < m → m ≤ n → n < 2*m →
      ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      {x | ∀ y, A x y → x=y}.ncard ≤ L → {x | ∀ y, B x y → x=y}.ncard ≤ L →
      (∀ j, m ≤ j → j ≤ n → bonsai_hook_moment A j = bonsai_hook_moment B j) →
      ∀ j, m ≤ j → j ≤ n → bonsai_fringe_count A j = bonsai_fringe_count B j := by
  intro L
  refine ⟨BonsaiWindow.threshold L,?_⟩
  intro n m large mn big A B ha hb p q eq
  have t (A : Fin n → Fin n → Prop) :
      {x | ∀ y, A x y → x=y}.ncard = (BonsaiLeaf.tips A Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [BonsaiLeaf.tips]
  rw [t] at p q
  suffices u : ∀ i j, n-j = i → m≤j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j from
    fun j a b => u _ j rfl a b
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j e a b
    apply BonsaiWindow.recover ha hb p q b (by omega) (by omega)
    · intro k jk kn
      exact ih (n-k) (by omega) k rfl (by omega) kn
    exact fun k jk kn => eq k (a.trans jk) kn
