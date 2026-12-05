import AFTD.Prelude
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.TransversalBaseGtFiveEighths
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.MonomialMul
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.Support

/-!
# transversal_support_moment_table_lower_bound

Topic: combinatorics   Node: f782db261e89

Provenance: helper lemma. Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

For prime-coded monomials of weights between zero and one, any table of nonpositive correction rows gives a lower bound on the bias row by summing the negative-mass bounds on its columns.
-/

namespace TransversalMoments

/-- Evaluate a linear form with integer coefficients on a real moment sequence. -/
def value (v : ℕ → ℝ) (xs : List (ℕ × ℤ)) : ℝ :=
  (xs.map (fun p => (p.2:ℝ)*v p.1)).sum

theorem value_cons (v : ℕ → ℝ) (k : ℕ) (a : ℤ) (xs : List (ℕ × ℤ)) :
    value v ((k,a)::xs) = (a:ℝ)*v k + value v xs := by simp [value]

theorem value_append (v : ℕ → ℝ) (xs ys : List (ℕ × ℤ)) :
    value v (xs++ys) = value v xs + value v ys := by simp [value]

theorem value_perm {xs ys : List (ℕ × ℤ)} (v : ℕ → ℝ) (h : xs.Perm ys) :
    value v xs = value v ys := (h.map _).sum_eq

/-- Merge adjacent terms with the same moment identifier. -/
def collectAt (k : ℕ) (a : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [(k,a)]
  | (j,b)::ys => if k=j then collectAt k (a+b) ys else (k,a)::collectAt j b ys

theorem value_collectAt (v : ℕ → ℝ) (k : ℕ) (a : ℤ) (xs : List (ℕ × ℤ)) :
    value v (collectAt k a xs) = (a:ℝ)*v k + value v xs := by
  induction xs generalizing k a with
  | nil => simp [value,collectAt]
  | cons p ys ih =>
    obtain ⟨j,b⟩ := p
    by_cases h : k=j
    · subst j
      simp only [collectAt,if_true,ih,value_cons,Int.cast_add]
      ring
    · simp only [collectAt,if_neg h,value_cons,ih]

def radix : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::tail =>
    let xs := x::y::tail
    radix n (xs.filter (fun p => !p.1.testBit n)) ++ radix n (xs.filter (fun p => p.1.testBit n))

theorem value_partition (v : ℕ → ℝ) (b : ℕ × ℤ → Bool) (xs : List (ℕ × ℤ)) :
    value v (xs.filter (fun p => !b p)) + value v (xs.filter b) = value v xs := by
  induction xs with
  | nil => simp [value]
  | cons p xs ih =>
    obtain ⟨k,a⟩ := p
    cases h : b (k,a) <;> simp [h,value_cons] <;> linarith

theorem value_radix (v : ℕ → ℝ) (n : ℕ) (xs : List (ℕ × ℤ)) : value v (radix n xs) = value v xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rcases xs with _|⟨x,_|⟨y,tail⟩⟩
    · rfl
    · rfl
    · simp only [radix,value_append,ih]
      exact value_partition _ _ _

def collect (xs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  match radix ((xs.foldl (fun (m : ℕ) (t : ℕ × ℤ) => max m t.1) 0).log2+1) xs with
  | [] => []
  | (k,a)::ys => collectAt k a ys

theorem value_collect (v : ℕ → ℝ) (xs : List (ℕ × ℤ)) :
    value v (collect xs) = value v xs := by
  have h := value_radix v ((xs.foldl (fun (m : ℕ) (t : ℕ × ℤ) => max m t.1) 0).log2+1) xs
  unfold collect
  split <;> rename_i he
  · simpa only [he] using h
  · rw [value_collectAt]
    simpa only [he,value_cons] using h

def negativeMass (xs : List (ℕ × ℤ)) : ℤ := (xs.map (fun p => min 0 p.2)).sum

theorem value_lower (v : ℕ → ℝ) (hv : ∀ i, 0≤ v i ∧ v i≤ 1) (xs : List (ℕ × ℤ)) :
    (negativeMass xs : ℝ) ≤ value v xs := by
  induction xs with
  | nil => simp [negativeMass,value]
  | cons p xs ih =>
    obtain ⟨j,b⟩ := p
    have hb : ((min 0 b:ℤ):ℝ) ≤ (b:ℝ)*v j := by
      by_cases h : 0≤ b
      · rw [min_eq_left h,Int.cast_zero]
        exact mul_nonneg (by exact_mod_cast h) (hv j).1
      · rw [min_eq_right (by omega : b≤ 0)]
        nlinarith [mul_nonneg (show 0 ≤ -(b:ℝ) by exact_mod_cast (show 0≤ -b by omega)) (sub_nonneg.mpr (hv j).2)]
    simpa [negativeMass,value_cons] using add_le_add hb ih

theorem lower_from_collected (v : ℕ → ℝ) (hv : ∀ i, 0≤ v i ∧ v i≤ 1)
    (xs : List (ℕ × ℤ)) (baseline : ℤ) (lhs : ℝ)
    (h : lhs - baseline = value v xs) :
    ((baseline + negativeMass (collect xs) : ℤ):ℝ) ≤ lhs := by
  have bound := value_lower v hv (collect xs)
  rw [value_collect,← h] at bound
  push_cast
  linarith

theorem deficit_two_base_lt : (1-Real.exp (-1))^2 < (3996:ℝ)/10000 := by
  have h : Real.exp 1 < (27183:ℝ)/10000 := by linarith [Real.exp_one_lt_d9]
  have he := one_div_lt_one_div_of_lt (Real.exp_pos 1) h
  have h0 := Real.exp_pos (-1)
  have h1 : Real.exp (-1) ≤ 1 := (Real.exp_le_one_iff).2 (by norm_num)
  rw [Real.exp_neg,← one_div] at h0 h1 ⊢
  have hr : 1 - 1 / Real.exp 1 ≤ 1 - (1 / ((27183:ℝ)/10000)) := by linarith
  exact (pow_le_pow_left₀ (by linarith) hr 2).trans_lt (by norm_num)

end TransversalMoments

namespace TransversalMoments

def monomial (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else (n.primeFactorsList.map x).prod

theorem monomial_one (x : ℕ → ℝ) : monomial x 1 = 1 := by simp [monomial]
theorem monomial_prime (x : ℕ → ℝ) {p : ℕ} (h : p.Prime) : monomial x p = x p := by
  simp [monomial,h.ne_zero,Nat.primeFactorsList_prime h]
theorem monomial_mul (x : ℕ → ℝ) (a b : ℕ) : monomial x (a*b) = monomial x a * monomial x b := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [monomial]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [monomial]
  simp only [monomial,ha,hb,mul_ne_zero ha hb,if_false]
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map x).prod_eq

theorem monomial_range (x : ℕ → ℝ) (h : ∀ p, 0≤ x p ∧ x p≤ 1) (n : ℕ) :
    0≤ monomial x n ∧ monomial x n≤ 1 := by
  have hl (L : List ℕ) : 0≤(L.map x).prod ∧ (L.map x).prod≤ 1 := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.prod_cons]
      exact ⟨mul_nonneg (h i).1 ih.1, mul_le_one₀ (h i).2 ih.1 ih.2⟩
  by_cases hn : n=0
  · simp [monomial,hn]
  · simpa [monomial,hn] using hl n.primeFactorsList

abbrev Form := List (ℕ × ℤ)
def shift (k : ℕ) (a : ℤ) (terms : Form) : Form :=
  terms.map (fun p => (k*p.1,a*p.2))

theorem value_shift (x : ℕ → ℝ) (k : ℕ) (a : ℤ) (terms : Form) :
    value (monomial x) (shift k a terms) = (a:ℝ)*monomial x k*value (monomial x) terms := by
  induction terms with
  | nil => simp [value,shift]
  | cons p ys ih =>
    obtain ⟨j,b⟩ := p
    simp only [shift,List.map_cons,value_cons] at ih ⊢
    rw [ih,monomial_mul,Int.cast_mul]
    ring

def rowIdentity (row : List ℕ) : Form :=
  (1,1)::row.map (fun p => (p,-1))

theorem rowIdentity_vanishes (x : ℕ → ℝ) (row : List ℕ)
    (h : (row.map (monomial x)).sum = 1) : value (monomial x) (rowIdentity row) = 0 := by
  have aux (r : List ℕ) : value (monomial x) (r.map (fun p => (p,-1))) = -(r.map (monomial x)).sum := by
    induction r with
    | nil => simp [value]
    | cons p r ih =>
      simp only [List.map_cons,value_cons,List.sum_cons,Int.cast_neg,Int.cast_one,ih]
      ring
  simp [rowIdentity,value_cons,aux,h,monomial_one]

/-- The square of a linear polynomial in one variable, expanded at the monomial level. -/
def squareForm (p : ℕ) (a b : ℤ) : Form := [(1,a*a),(p,-2*a*b),(p*p,b*b)]

theorem squareForm_nonneg (x : ℕ → ℝ) (p : ℕ) (a b : ℤ) :
    0 ≤ value (monomial x) (squareForm p a b) := by
  have h : value (monomial x) (squareForm p a b) = ((a:ℝ)-(b:ℝ)*monomial x p)^2 := by
    simp [squareForm,value,monomial_one,monomial_mul]
    ring
  rw [h]
  positivity

def clean (xs : Form) : Form := (collect xs).filter (fun p => p.2 ≠ 0)
theorem value_clean (v : ℕ → ℝ) (xs : Form) : value v (clean xs) = value v xs := by
  have h (ys : Form) : value v (ys.filter (fun p => p.2 ≠ 0)) = value v ys := by
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨k,a⟩ := p
      by_cases ha : a=0 <;> simpa [ha,value_cons] using ih
  exact (h _).trans (value_collect _ _)

def discardZero (zeros : List ℕ) (xs : Form) : Form :=
  xs.filter (fun p => !(zeros.any (fun z => decide (z ∣ p.1))))

theorem value_discardZero (x : ℕ → ℝ) (zeros : List ℕ)
    (h : ∀ z ∈ zeros, monomial x z = 0) (xs : Form) :
    value (monomial x) (discardZero zeros xs) = value (monomial x) xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,a⟩ := p
    by_cases hd : ∃ z ∈ zeros, z ∣ k
    · obtain ⟨z,hz,t,rfl⟩ := hd
      have hit : zeros.any (fun z' => decide (z' ∣ z*t)) = true :=
        List.any_eq_true.mpr ⟨z,hz,by simp⟩
      simp [discardZero,hit,value_cons,monomial_mul,h _ hz,discardZero] at ih ⊢
      exact ih
    · have miss : zeros.any (fun z => decide (z ∣ k)) = false := by
        simpa using hd
      simp [discardZero,miss,value_cons,discardZero] at ih ⊢
      exact ih

end TransversalMoments

namespace TransversalMoments

inductive Move where
  | row (k i : ℕ) (a : ℤ)
  | square (k p : ℕ) (a b : ℤ) (coeff : ℕ)
deriving Repr, DecidableEq

def moveForm (rows : List (List ℕ)) : Move → Form
  | .row k i a => (rows[i]?.map (fun row => shift k a (rowIdentity row))).getD []
  | .square k p a b c => shift k (-(c:ℤ)) (squareForm p a b)

def correctRows (x : ℕ → ℝ) (rows : List (List ℕ)) : Prop :=
  ∀ r ∈ rows, (r.map (monomial x)).sum=1

theorem move_nonpos (x : ℕ → ℝ) (bound : ∀ p, 0≤ x p ∧ x p≤ 1)
    (rows : List (List ℕ)) (hr : correctRows x rows) (m : Move) :
    value (monomial x) (moveForm rows m) ≤ 0 := by
  cases m with
  | row k i a =>
    cases h : rows[i]? with
    | none => simp [moveForm,h,value]
    | some r =>
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : r ∈ rows := he ▸ List.getElem_mem hi
      simp [moveForm,h,value_shift,rowIdentity_vanishes _ r (hr r hmem)]
  | square k p a b c =>
    simp only [moveForm,value_shift,Int.cast_neg,Int.cast_natCast]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg c)) (monomial_range x bound k).1)
      (squareForm_nonneg x p a b)

def block (rows : List (List ℕ)) (ms : List Move) : Form := ms.flatMap (moveForm rows)
theorem block_nonpos (x : ℕ → ℝ) (bound : ∀ p, 0≤ x p ∧ x p≤ 1)
    (rows : List (List ℕ)) (hr : correctRows x rows) (ms : List Move) :
    value (monomial x) (block rows ms) ≤ 0 := by
  induction ms with
  | nil => simp [block,value]
  | cons m ms ih =>
    change value (monomial x) (moveForm rows m ++ block rows ms) ≤ 0
    rw [value_append]
    exact add_nonpos (move_nonpos x bound rows hr m) ih

def coverForm (ts : List (List ℕ)) : Form := ts.map (fun t => (t.prod,1))
def coverSum (x : ℕ → ℝ) (ts : List (List ℕ)) : ℝ :=
  (ts.map (fun t => (t.map x).prod)).sum

theorem monomial_list_prod (x : ℕ → ℝ) (t : List ℕ) :
    monomial x t.prod = (t.map (monomial x)).prod := by
  induction t with
  | nil => simp [monomial_one]
  | cons p t ih => simp [monomial_mul,ih]
theorem value_coverForm (x : ℕ → ℝ) (ts : List (List ℕ)) :
    value (monomial x) (coverForm ts) = coverSum (monomial x) ts := by
  induction ts with
  | nil => simp [coverForm,coverSum,value]
  | cons t ts ih =>
    simpa [coverForm,coverSum,value_cons,monomial_list_prod,coverForm,coverSum] using
      congrArg (fun z : ℝ => (t.map (monomial x)).prod + z) ih

theorem degree_two_from_table (x : ℕ → ℝ) (bound : ∀ p, 0≤ x p ∧ x p≤ 1)
    (obj bias corrections residual : Form) (base scale : ℤ)
    (hc : value (monomial x) corrections ≤ 0)
    (ho : value (monomial x) bias = (scale:ℝ)*value (monomial x) obj - base)
    (he : value (monomial x) residual = value (monomial x) bias + value (monomial x) corrections) :
    ((base+negativeMass residual:ℤ):ℝ) ≤ (scale:ℝ)*value (monomial x) obj := by
  have h := value_lower (monomial x) (monomial_range x bound) residual
  rw [he,ho] at h
  push_cast
  linarith

end TransversalMoments

namespace TransversalMoments

def column {n : ℕ} (rs : List (Fin n → Form)) (j : Fin n) : Form :=
  rs.flatMap (fun r => r j)

theorem value_flatten (v : ℕ → ℝ) (xs : List Form) :
    value v xs.flatten = (xs.map (value v)).sum := by
  induction xs with
  | nil => simp [value]
  | cons a as ih => simp [value_append,ih]

theorem row_total {n : ℕ} (v : ℕ → ℝ) (r : Fin n → Form) :
    value v (List.ofFn r).flatten = ∑ j, value v (r j) := by
  simp [value_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem column_total {n : ℕ} (v : ℕ → ℝ) (rs : List (Fin n → Form)) :
    (∑ j, value v (column rs j)) =
      (rs.map (fun r => value v (List.ofFn r).flatten)).sum := by
  induction rs with
  | nil => simp [column,value]
  | cons r rs ih =>
    simp only [column,List.flatMap_cons,value_append,Finset.sum_add_distrib,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,row_total]

theorem table_bound {n : ℕ} (x : ℕ → ℝ) (hx : ∀ p, 0≤ x p ∧ x p≤ 1)
    (bias : Fin n → Form) (cor : List (Fin n → Form)) (fixed : Fin n → ℤ)
    (hc : ∀ r ∈ cor, value (monomial x) (List.ofFn r).flatten ≤ 0)
    (hb : ∀ j, fixed j ≤ negativeMass (clean (column (bias::cor) j))) :
    ((∑ j, fixed j : ℤ):ℝ) ≤ value (monomial x) (List.ofFn bias).flatten := by
  have hcol (j) : (fixed j:ℝ) ≤ value (monomial x) (column (bias::cor) j) := by
    have h := value_lower (monomial x) (monomial_range x hx) (clean (column (bias::cor) j))
    rw [value_clean] at h
    exact (show (fixed j:ℝ) ≤ (negativeMass (clean (column (bias::cor) j)):ℝ) by exact_mod_cast hb j).trans h
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcol j)
  rw [column_total] at h
  have hn : (cor.map (fun r => value (monomial x) (List.ofFn r).flatten)).sum ≤ 0 := by
    have aux (L : List ℝ) (hl : ∀ a ∈ L, a ≤ 0) : L.sum ≤ 0 := by
      induction L with
      | nil => simp
      | cons a L ih =>
        exact add_nonpos (hl a (by simp)) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
    apply aux
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact hc r hr
  push_cast
  simp only [List.map_cons,List.sum_cons] at h
  linarith

theorem row_accepted {n : ℕ} (x : ℕ → ℝ) (hx : ∀ p, 0≤ x p ∧ x p≤ 1)
    (rows : List (List ℕ)) (hr : correctRows x rows) (zeros : List ℕ)
    (hz : ∀ z ∈ zeros, monomial x z=0) (moves : List Move) (r : Fin n → Form)
    (he : clean (discardZero zeros (block rows moves)) = (List.ofFn r).flatten) :
    value (monomial x) (List.ofFn r).flatten ≤ 0 := by
  rw [← he,value_clean,value_discardZero x zeros hz]
  exact block_nonpos x hx rows hr moves

end TransversalMoments

namespace TransversalMoments
open Finset
open scoped Classical
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The support polynomial of a subfamily J, with all support classes indexed in the original family. -/
noncomputable def psi (J : Finset R) (x : Finset R → ℝ) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset (Finset R))).filter (fun T =>
    ts1521_index_cover J id T ∧ ∀ U ⊂ T, ¬ ts1521_index_cover J id U),
      ∏ S ∈ T, x S

def erasureTest (J : Finset R) (T : Finset (Finset R)) : Bool :=
  let hit (U : Finset (Finset R)) := decide (J ⊆ U.biUnion id)
  hit T && decide (∀ S ∈ T, ¬ J ⊆ (T.erase S).biUnion id)

theorem erasure_correct (J : Finset R) (T : Finset (Finset R)) :
    erasureTest J T = true ↔ ts1521_index_cover J id T ∧ ∀ U ⊂ T, ¬ts1521_index_cover J id U := by
  classical
  have hit (U : Finset (Finset R)) : J ⊆ U.biUnion id ↔ ts1521_index_cover J id U := by
    simp [ts1521_index_cover,Finset.subset_iff]
  rw [support_cover_minimal_iff_single_erasures]
  simp [erasureTest,hit]

def selected {R : Type*} [DecidableEq R] (f : ℕ → Finset R) (t : List ℕ) : Finset (Finset R) :=
  (t.map f).toFinset

theorem certificate_le_psi (J : Finset R) (x : Finset R → ℝ) (hx : ∀ s, 0 ≤ x s)
    (f : ℕ → Finset R) (v : ℕ → ℝ) (ts : List (List ℕ))
    (hnd : (ts.map (selected f)).Nodup)
    (hm : ∀ t ∈ ts, (t.map f).Nodup ∧ erasureTest J (selected f t)=true)
    (hv : ∀ t ∈ ts, ∀ p ∈ t, v p = x (f p)) :
    coverSum v ts ≤ psi J x := by
  classical
  let w (T : Finset (Finset R)) := ∏ s ∈ T, x s
  have he (t : List ℕ) (ht : t ∈ ts) : (t.map v).prod = w (selected f t) := by
    dsimp [w,selected]
    rw [List.prod_toFinset x (hm t ht).1,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun p hp => hv t ht p hp))
  calc
    _ = (((ts.map (selected f)).map w).sum) := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left he)
    _ = ∑ T ∈ (ts.map (selected f)).toFinset, w T := (List.sum_toFinset _ hnd).symm
    _ ≤ _ := by
      unfold psi
      apply sum_le_sum_of_subset_of_nonneg
      · intro T hT
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
        exact mem_filter.mpr ⟨mem_univ _,(erasure_correct J _).mp (hm t ht).2⟩
      · intro T _ _
        exact prod_nonneg (fun s _ => hx s)

theorem exp_chord_five_eighths (z : ℝ) (hz : 0≤ z) (hz1 : z≤ 1) :
    (5:ℝ)/8*z ≤ 1-Real.exp (-z) := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
    (sub_nonneg.mpr hz1) hz (sub_add_cancel 1 z)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_neg_one,Real.exp_zero,mul_one] at h
  nlinarith [mul_le_mul_of_nonneg_right transversal_base_gt_five_eighths.le hz]

theorem triangle_transfer {z w v loW loV : ℝ} (hz : 0≤ z) (hz1 : z≤ 1)
    (hvw : v ≤ w) (hw : loW ≤ w) (hv : loV ≤ v)
    (cert : (3996:ℝ)/10000 ≤ (1-(5/8:ℝ)*z)*loV+(5/8:ℝ)*z*loW) :
    (1-Real.exp (-1))^2 < w+(v-w)*Real.exp (-z) := by
  have h1 := mul_le_mul_of_nonneg_left hv (show 0≤ 1-(5/8:ℝ)*z by linarith)
  have h2 := mul_le_mul_of_nonneg_left hw (show 0≤(5/8:ℝ)*z by positivity)
  have h3 := mul_le_mul_of_nonneg_right (exp_chord_five_eighths z hz hz1) (sub_nonneg.mpr hvw)
  exact deficit_two_base_lt.trans_le (by nlinarith only [cert,h1,h2,h3])

/-- A coarse triangle bound suffices when the augmented objective exceeds the original. -/
theorem triangle_base_polynomial (A B C a b c : ℝ)
    (hA : 0≤ A) (hB : 0≤ B) (hC : 0≤ C) (ha : 0≤ a) (hb : 0≤ b) (hc : 0≤ c)
    (h1 : A+a+b=1) (h2 : B+a+c=1) (h3 : C+b+c=1) :
    (5:ℝ)/12 ≤ A*B*C+a*C+b*B+c*A+a*b+a*c+b*c := by
  let s := a+b+c
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs' : s≤ 3/2 := by dsimp [s]; linarith
  have hsq : a*b+a*c+b*c ≤ s^2/3 := by
    dsimp [s]
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hbc : 1-A*B ≤ (1-A)+(1-B) := by
    nlinarith [mul_nonneg (show 0≤ 1-A by linarith) (show 0≤ 1-B by linarith)]
  have hab : A*B≤ 1 := mul_le_one₀ (by linarith) hB (by linarith)
  have hprod : 1-2*s ≤ A*B*C := by
    dsimp [s]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤ 1-C by linarith)]
  have he : a*C+b*B+c*A+a*b+a*c+b*c = s-(a*b+a*c+b*c) := by
    dsimp [s]
    linear_combination c*h1 + b*h2 + a*h3
  by_cases h : s≤ 1/2
  · have hss : s^2≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤ 1/2+s by linarith)]
    linarith
  · have hp := mul_nonneg (show 0 ≤ s-1/2 by linarith) (show 0≤ 5/2-s by linarith)
    nlinarith [mul_nonneg (mul_nonneg hA hB) hC]

theorem triangle_transfer_all {z w v loW loV : ℝ} (hz : 0≤ z) (hz1 : z≤ 1)
    (hw : loW ≤ w) (hv : loV ≤ v) (hbase : (5:ℝ)/12 ≤ loW)
    (cert : (3996:ℝ)/10000 ≤ (1-(5/8:ℝ)*z)*loV+(5/8:ℝ)*z*loW) :
    (1-Real.exp (-1))^2 < w+(v-w)*Real.exp (-z) := by
  by_cases h : v≤ w
  · exact triangle_transfer hz hz1 h hw hv cert
  · have hprod := mul_nonneg (show 0≤ v-w by linarith) (Real.exp_pos (-z)).le
    linarith [deficit_two_base_lt]

end TransversalMoments

namespace TransversalMoments
open Finset
open scoped Classical
variable {n : ℕ}

def columnSupport (n : ℕ) (rows : List (List ℕ)) (p : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => p∈rows[j.val]!)

def primeMass (codes : List ℕ) (f : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ) (p : ℕ) : ℝ :=
  if p ∈ codes then x (f p) else 0

theorem primeMass_range (codes : List ℕ) (f : ℕ → Finset (Fin n)) (x : Finset (Fin n) → ℝ)
    (hx : ∀ S, 0≤ x S ∧ x S≤ 1) (p : ℕ) :
    0 ≤ primeMass codes f x p ∧ primeMass codes f x p ≤ 1 := by
  by_cases hp : p∈codes <;> simp [primeMass,hp,hx]

theorem table_rows_correct (rows : List (List ℕ)) (codes : List ℕ) (f : ℕ → Finset (Fin n))
    (C : Finset (Finset (Fin n))) (x : Finset (Fin n) → ℝ)
    (hidx : ∀ r ∈ rows, ∃ i : Fin n,
       (r.map f).toFinset = C.filter (fun S => i∈S))
    (hrow : ∀ r ∈ rows, (r.map f).Nodup ∧ ∀ p ∈ r, p.Prime ∧ p ∈ codes)
    (hnorm : ∀ i : Fin n, ∑ S ∈ C.filter (fun S => i ∈ S), x S = 1) :
    correctRows (primeMass codes f x) rows := by
  intro r hr
  obtain ⟨i,hi⟩ := hidx r hr
  obtain ⟨hnd,hm⟩ := hrow r hr
  have he : r.map (monomial (primeMass codes f x)) = (r.map f).map x := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [monomial_prime _ (hm p hp).1,primeMass,(hm p hp).2]
  rw [he,← List.sum_toFinset x hnd,hi,hnorm]

theorem supported_table_lower (J : Finset (Fin n)) (x : Finset (Fin n) → ℝ)
    (hx : ∀ S, 0≤ x S) (codes : List ℕ) (f : ℕ → Finset (Fin n)) (ts : List (List ℕ))
    (C : Finset (Finset (Fin n))) (hnd : (ts.map (selected f)).Nodup)
    (hm : ∀ t ∈ ts, (t.map f).Nodup ∧ erasureTest J (selected f t)=true)
    (hp : ∀ t ∈ ts, ∀ p ∈ t, p.Prime ∧ p∈codes ∧ f p∈C) :
    coverSum (monomial (primeMass codes f x)) ts ≤ psi J (fun S => if S∈C then x S else 0) := by
  apply certificate_le_psi J _ (fun s => by split <;> first | exact hx _ | exact le_rfl) f _ ts hnd hm
  intro t ht p hp'
  obtain ⟨hprime,hcode,hclass⟩ := hp t ht p hp'
  simp [monomial_prime _ hprime,primeMass,hcode,hclass]

end TransversalMoments
open TransversalMoments

theorem transversal_support_moment_table_lower_bound {n : ℕ} (x : ℕ → ℝ) (hx : ∀ p, 0≤ x p ∧ x p≤ 1)
    (bias : Fin n → Form) (cor : List (Fin n → Form)) (fixed : Fin n → ℤ)
    (hc : ∀ r ∈ cor, value (monomial x) (List.ofFn r).flatten ≤ 0)
    (hb : ∀ j, fixed j ≤ negativeMass (clean (column (bias::cor) j))) :
    ((∑ j, fixed j : ℤ):ℝ) ≤ value (monomial x) (List.ofFn bias).flatten := by exact TransversalMoments.table_bound x hx bias cor fixed hc hb
