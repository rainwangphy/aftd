import AFTD.Prelude

/-!
# balanced_ef_one_one_submodular_pareto_obstruction

Topic: fair_division   Node: 37268ac9e7b5

Provenance: original. Related work: IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. See campaign note efficiency.md. Experiments 90505 and 90553. Compare constrained efficiency for additive values in arXiv:2608.06325, Theorem 1, its unconstrained lottery obstruction in Appendix D and the identical case without balance in arXiv:2607.17811, Observation 3.3.

For every natural n with 2 ≤ n let q = width(n) = 8n+1. Write v(x,y) = price(n,q,x,y) = x+y+(q+n+1)X+qY−XY as a real number for natural x and y, where X=min(x,q) and Y=min(y,q). Write pay(n,t) = v(t,q−t). For a vector a of n natural first-type counts, feasible means each a_i ≤ q and their sum is 9n. Fair means that for each i,j, there are natural x ≤ a_j, y ≤ q−a_j with x+y=8n and v(x,y) ≤ pay(n,a_i). The conclusion is the conjunction of all four claims below, including normalization and the marginal inequalities. (1) v(0,0) = 0. (2) For every x,y,u,w in the natural numbers with x ≤ u and y ≤ w, both 0 < v(u+1,w)−v(u,w) ≤ v(x+1,y)−v(x,y) and 0 < v(u,w+1)−v(u,w) ≤ v(x,y+1)−v(x,y). (3) The constant vector with every entry nine is feasible and fair. (4) For every feasible fair vector a there exists a feasible vector b with pay(n,a_i) < pay(n,b_i) for every i.
-/

namespace Sub3290

noncomputable def price (n q x y : ℕ) : ℝ :=
  (x : ℝ) + (y : ℝ) + ((q : ℝ) + n + 1) * ((min x q : ℕ) : ℝ) +
    (q : ℝ) * ((min y q : ℕ) : ℝ) -
    ((min x q : ℕ) : ℝ) * ((min y q : ℕ) : ℝ)

noncomputable def gain (q x y : ℕ) (a : ℝ) : ℝ :=
  if x < q then 1 + a - ((min y q : ℕ) : ℝ) else 1

lemma gain_left (n q x y : ℕ) :
    price n q (x + 1) y - price n q x y = gain q x y ((q : ℝ) + n + 1) := by
  unfold price gain
  by_cases hx : x < q
  · simp only [if_pos hx, min_eq_left (show x + 1 ≤ q by omega),
      min_eq_left hx.le, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [if_neg hx, min_eq_right (show q ≤ x + 1 by omega),
      min_eq_right (show q ≤ x by omega), Nat.cast_add, Nat.cast_one]
    ring

lemma gain_right (n q x y : ℕ) :
    price n q x (y + 1) - price n q x y = gain q y x (q : ℝ) := by
  unfold price gain
  by_cases hy : y < q
  · simp only [if_pos hy, min_eq_left (show y + 1 ≤ q by omega),
      min_eq_left hy.le, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [if_neg hy, min_eq_right (show q ≤ y + 1 by omega),
      min_eq_right (show q ≤ y by omega), Nat.cast_add, Nat.cast_one]
    ring

lemma gain_bounds (q x y u v : ℕ) (h : x ≤ u) (g : y ≤ v)
    (a : ℝ) (ha : (q : ℝ) ≤ a) :
    0 < gain q u v a ∧ gain q u v a ≤ gain q x y a := by
  have cap : ((min v q : ℕ) : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr (min_le_right v q)
  have mono : ((min y q : ℕ) : ℝ) ≤ ((min v q : ℕ) : ℝ) :=
    Nat.cast_le.mpr (min_le_min g le_rfl)
  unfold gain
  by_cases hu : u < q
  · rw [if_pos hu, if_pos (lt_of_le_of_lt h hu)]
    constructor <;> linarith
  · rw [if_neg hu]
    refine ⟨by norm_num, ?_⟩
    by_cases hx : x < q
    · rw [if_pos hx]
      linarith
    · simp only [if_neg hx, le_refl]

lemma marginals (n q x y u v : ℕ) (h : x ≤ u) (g : y ≤ v) :
    0 < price n q (u+1) v - price n q u v ∧
    price n q (u+1) v - price n q u v ≤ price n q (x+1) y - price n q x y ∧
    0 < price n q u (v+1) - price n q u v ∧
    price n q u (v+1) - price n q u v ≤ price n q x (y+1) - price n q x y := by
  rw [gain_left n q u v, gain_left n q x y, gain_right n q u v, gain_right n q x y]
  have hx := gain_bounds q x y u v h g ((q : ℝ) + n + 1) (by linarith)
  exact ⟨hx.1, hx.2, gain_bounds q y x v u g h (q : ℝ) le_rfl⟩

end Sub3290

namespace Sub3290

open Finset

lemma single {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℕ) (s : ∑ i, a i = 9*n) :
    ∃ h : Fin n, ∀ i, i ≠ h → a i ≤ 7*n-3 := by
  by_cases big : ∃ h, 7*n-3 < a h
  · obtain ⟨h, hh⟩ := big
    refine ⟨h, ?_⟩
    intro i hi
    have pair : a i + a h ≤ ∑ j, a j :=
      Finset.add_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (mem_univ i) (mem_univ h) hi
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro i _
    exact le_of_not_gt (fun hi => big ⟨i, hi⟩)

end Sub3290
open Finset
set_option maxHeartbeats 1200000
namespace Sub3290
abbrev width (n : ℕ) := 8*n+1
noncomputable def pay (n a : ℕ) : ℝ := price n (width n) a (width n-a)

def feasible {n : ℕ} (a : Fin n → ℕ) :=
  (∀ i, a i ≤ width n) ∧ ∑ i, a i = 9*n

def fair {n : ℕ} (a : Fin n → ℕ) :=
  ∀ i j, ∃ x y : ℕ, x ≤ a j ∧ y ≤ width n - a j ∧ x+y = 8*n ∧ price n (width n) x y ≤ pay n (a i)

variable {n : ℕ}

lemma formula (n a : ℕ) (le : a ≤ width n) :
    pay n a = (width n : ℝ)^2 + width n - (a : ℝ) * (7*n - a) := by
  unfold pay price
  rw [min_eq_left le,min_eq_left (Nat.sub_le _ _),Nat.cast_sub le]
  unfold width
  push_cast
  ring


noncomputable def base (n : ℕ) : ℝ := (width n : ℝ)^2 + width n

lemma delete {a : Fin n → ℕ} (ha : feasible a) (ef : fair a) (i j : Fin n) :
    ∃ x : ℕ, x ≤ a j ∧ a j ≤ x+1 ∧
      base n - (8*n+2) + (x : ℝ) * (x+1-7*n) ≤ pay n (a i) := by
  have le := ha.1 j
  obtain ⟨x,y,b,c,eq,ok⟩ := ef i j
  unfold width at c le
  refine ⟨x,b,by omega,?_⟩
  have calcPrice : price n (width n) x y = base n - (8*n+2) + (x : ℝ)*(x+1-7*n) := by
    unfold price base
    rw [min_eq_left (show x ≤ width n by unfold width; omega),
        min_eq_left (show y ≤ width n by unfold width; omega)]
    have hy : (x : ℝ) + y = 8*n := by exact_mod_cast eq
    rw [show (y : ℝ) = 8*n - x by linarith]
    unfold width
    push_cast
    ring
  rwa [← calcPrice]

lemma interior (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : feasible a) (ef : fair a)
    (h : Fin n) : ∃ i, i ≠ h ∧ 3 ≤ a i := by
  by_contra! bad
  have outside : ∑ i ∈ univ.erase h, a i ≤ (n-1)*2 := by
    calc ∑ i ∈ univ.erase h, a i
      _ ≤ ∑ _i ∈ univ.erase h, 2 := sum_le_sum fun i hi =>
        Nat.le_of_lt_succ (bad i (mem_erase.mp hi).1)
      _ = _ := by simp [card_erase_of_mem]
  have total := sum_erase_add univ a (mem_univ h)
  rw [ha.2] at total
  obtain ⟨i,ne⟩ : ∃ i : Fin n, i ≠ h := by
    by_cases hh : h = ⟨0,by omega⟩
    · refine ⟨⟨1,by omega⟩,?_⟩
      rw [hh]
      simp
    exact ⟨⟨0,by omega⟩,Ne.symm hh⟩
  obtain ⟨x,_,large,poor⟩ := delete ha ef i h
  have z : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have big : 7*(n : ℝ)+1 ≤ x := by exact_mod_cast (show 7*n+1 ≤ x by omega)
  have low : (a i : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (bad i ne)
  rw [formula n _ (ha.1 i)] at poor
  unfold base at poor
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (a i))
    (show 0 ≤ 7*(n : ℝ) - a i by linarith),
    mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x+1-7*(n : ℝ) by linarith)
    (Nat.cast_nonneg (α := ℝ) x)]

lemma limits (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : feasible a) (ef : fair a) :
    ∀ j, 2 ≤ a j ∧ a j < width n := by
  obtain ⟨h,cap⟩ := single hn a ha.2
  obtain ⟨i,ne,lo⟩ := interior hn ha ef h
  have z : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have x : (3 : ℝ) ≤ a i := by exact_mod_cast lo
  have y : (a i : ℝ)+3 ≤ 7*n := by
    have := cap i ne
    exact_mod_cast (show a i+3 ≤ 7*n by omega)
  have poor : pay n (a i) < base n - 15*n := by
    rw [formula n _ (ha.1 i)]
    unfold base
    nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
  intro j
  obtain ⟨u,le,ge,high⟩ := delete ha ef i j
  have b := ha.1 j
  constructor
  · by_contra! no
    have low : u ≤ 1 := by omega
    interval_cases u <;> norm_num at high <;> linarith
  by_contra! no
  unfold width at b no
  have t : 8*(n : ℝ) ≤ u := by exact_mod_cast (show 8*n ≤ u by omega)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) u)
    (show 0 ≤ (u : ℝ)+1-7*n by linarith)]


lemma dominate (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : feasible a) (ef : fair a) :
    ∃ b : Fin n → ℕ, feasible b ∧ ∀ i, pay n (a i) < pay n (b i) := by
  have lt := limits hn ha ef
  obtain ⟨h,cap⟩ := single hn a ha.2
  let b : Fin n → ℕ := fun i => if i = h then width n else 1
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · intro i
    unfold b width
    split <;> omega
  · rw [← sum_erase_add _ _ (mem_univ h)]
    have val : ∑ i ∈ univ.erase h, b i = n-1 := by
      calc ∑ i ∈ univ.erase h, b i
        _ = ∑ _i ∈ univ.erase h, 1 :=
          sum_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
        _ = n - 1 := by simp [card_erase_of_mem]
    rw [val]
    simp [b,width]
    omega
  intro i
  have z : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have x : (2 : ℝ) ≤ a i := by exact_mod_cast (lt i).1
  have y := (lt i).2
  rw [formula n _ (ha.1 i)]
  by_cases eq : i = h
  · simp only [b, if_pos eq, formula n (width n) le_rfl]
    unfold width at *
    have s : (a i : ℝ) ≤ 8*n := by exact_mod_cast (show a i ≤ 8*n by omega)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr s)
      (show 0 ≤ (n : ℝ) + a i by positivity)]
  simp only [b,if_neg eq]
  rw [formula n 1 (by unfold width; omega)]
  have u := cap i eq
  have r : (a i : ℝ)+2 ≤ 7*n := by exact_mod_cast (show a i+2 ≤ 7*n by omega)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr r)]

end Sub3290
open Sub3290

theorem balanced_ef_one_one_submodular_pareto_obstruction (n : ℕ) (hn : 2 ≤ n) :
    price n (width n) 0 0 = 0 ∧
    (∀ x y u v : ℕ, x ≤ u → y ≤ v →
      0 < price n (width n) (u+1) v - price n (width n) u v ∧
      price n (width n) (u+1) v - price n (width n) u v ≤
        price n (width n) (x+1) y - price n (width n) x y ∧
      0 < price n (width n) u (v+1) - price n (width n) u v ∧
      price n (width n) u (v+1) - price n (width n) u v ≤
        price n (width n) x (y+1) - price n (width n) x y) ∧
    (feasible (fun _ : Fin n => 9) ∧ fair (fun _ : Fin n => 9)) ∧
    ∀ a : Fin n → ℕ, feasible a → fair a →
      ∃ b : Fin n → ℕ, feasible b ∧ ∀ i, pay n (a i) < pay n (b i) := by
  refine ⟨by simp [price],marginals n (width n),⟨⟨fun _ => ?_,?_⟩,?_⟩,fun _ => dominate hn⟩
  · change 9 ≤ 8*n+1
    omega
  · simp [Nat.mul_comm]
  intro i j
  refine ⟨8,width n-9,show 8 ≤ 9 by decide,le_rfl,?_,?_⟩
  · unfold width
    omega
  have g := (marginals n (width n) 8 (width n-9) 8 (width n-9) le_rfl le_rfl).1
  exact (sub_pos.mp g).le
