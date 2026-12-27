import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_incremental_bid_obstruction

Topic: fair_division   Node: dd63c3c95de7

Provenance: helper lemma. OP-4106, IN-3104. Obstruction to the shared-budget induction for subadditive_half_mms_double_benchmark. Tests an incremental strengthening of mms_budget_class_law, motivated by Lemma 2 at https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf and the bids in arXiv:2612.31277 §3.1.

For every natural h there is a monotone self-dual rule on 3^h goods with the following property. Consider a finite lottery with weights p on pairs of winning sets S and nonnegative bids x. For any fixed deletion D and good g, say g is pivotal when S still wins after deleting D and loses after also deleting g. Suppose for every D, g and nonnegative t the probability of being pivotal with bid at most t on g is at most L times t, where L is nonnegative. Then 36^h is at most 2 times 33^h times (h+1) times L times the expected sum of the bids.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
namespace MmsIncrement
open Finset
open scoped Classical
noncomputable section

def pivotal {G : Type} (W : Set G → Prop) (A : Set G) (g : G) (D : Set G) : Prop :=
  W (A \ D) ∧ ¬ W ((A \ D) \ {g})

def level (h k : ℕ) : ℝ := (3:ℝ)^k * 2^(h-k)

structure Cert (h : ℕ) (G : Type) [Fintype G] (W : Set G → Prop)
    (a : Set G → G → ℝ) : Prop where
  size : Fintype.card G = 3^h
  levels : ∀ S g, a S g = 0 ∨ ∃ k ∈ range (h+1), a S g = level h k
  total : ∀ S, W S → ∑ g, a S g = (6:ℝ)^h
  test : ∀ {I : Type} [Fintype I] (S : I → Set G) (p : I → ℝ), (∀ i, 0 ≤ p i) →
    ∀ (g : G) (b : ℝ), (∀ D, (∑ i, if pivotal W (S i) g D then p i else 0) ≤ b) →
      ∑ i, p i * (a (S i) g)^2 ≤ (11:ℝ)^h * b
  zero : ∀ S, ¬ W S → ∀ g, a S g = 0
  mono : Monotone W
  dual : ∀ S, W Sᶜ ↔ ¬ W S
  empty : ¬ W ∅

def maj (P : Fin 3 → Prop) := (P 0 ∧ P 1) ∨ (P 1 ∧ P 2) ∨ (P 2 ∧ P 0)

lemma rotate (P : Fin 3 → Prop) (j : Fin 3) :
    maj P ↔ (P j ∧ P (j+1)) ∨ (P (j+1) ∧ P (j+2)) ∨ (P (j+2) ∧ P j) := by
  fin_cases j
  · rfl
  · change maj P ↔ (P 1 ∧ P 2) ∨ (P 2 ∧ P 0) ∨ (P 0 ∧ P 1)
    unfold maj; tauto
  · change maj P ↔ (P 2 ∧ P 0) ∨ (P 0 ∧ P 1) ∨ (P 1 ∧ P 2)
    unfold maj; tauto

def factor (P : Fin 3 → Prop) (j : Fin 3) : ℝ :=
  if P (j+1) ∧ P (j+2) then 2 else if P (j+1) ∨ P (j+2) then 3 else 0

lemma factors (P : Fin 3 → Prop) (win : maj P) :
    ∑ j, (if P j then factor P j else 0) = 6 := by
  rw [Fin.sum_univ_three]
  change (if P 0 then (if P 1 ∧ P 2 then (2:ℝ) else if P 1 ∨ P 2 then 3 else 0) else 0) +
    (if P 1 then (if P 2 ∧ P 0 then 2 else if P 2 ∨ P 0 then 3 else 0) else 0) +
    (if P 2 then (if P 0 ∧ P 1 then 2 else if P 0 ∨ P 1 then 3 else 0) else 0) = 6
  by_cases a : P 0 <;> by_cases b : P 1 <;> by_cases c : P 2 <;>
    simp_all [maj] <;> norm_num

variable {G : Type} {h : ℕ} {W : Set G → Prop} {a : Set G → G → ℝ}

def part (S : Set (Fin 3 × G)) (j : Fin 3) : Set G := {g | (j,g) ∈ S}
def acts (W : Set G → Prop) (S : Set (Fin 3 × G)) (j : Fin 3) := W (part S j)
def vote (W : Set G → Prop) (S : Set (Fin 3 × G)) := maj (acts W S)
def mass (W : Set G → Prop) (a : Set G → G → ℝ) (S : Set (Fin 3 × G)) (e : Fin 3 × G) :=
  factor (acts W S) e.1 * a (part S e.1) e.2

def cut (j k : Fin 3) (D : Set G) : Set (Fin 3 × G) :=
  {e | if e.1 = j then e.2 ∈ D else e.1 = k}

lemma lift (empty : ¬ W ∅) {S : Set (Fin 3 × G)} {j k : Fin 3} {g : G} {D : Set G}
    (p : pivotal W (part S j) g D)
    (one : (acts W S (j+1) ∧ j+1 ≠ k) ↔ ¬ (acts W S (j+2) ∧ j+2 ≠ k)) :
    pivotal (vote W) S (j,g) (cut j k D) := by
  have sides (u : Fin 3) (ne : u ≠ j) :
      acts W (S \ cut j k D) u ↔ acts W S u ∧ u ≠ k := by
    by_cases uk : u = k
    · subst k
      have e : part (S \ cut j u D) u = ∅ := by ext x; simp [part,cut,ne]
      simp [acts,e,empty]
    · have e : part (S \ cut j k D) u = part S u := by ext x; simp [part,cut,ne,uk]
      simp [acts,e,uk]
  have extra (u : Fin 3) (ne : u ≠ j) :
      acts W ((S \ cut j k D) \ {(j,g)}) u ↔ acts W S u ∧ u ≠ k := by
    have eq : part ((S \ cut j k D) \ {(j,g)}) u = part (S \ cut j k D) u := by
      ext x; simp [part,ne]
    unfold acts
    rw [eq]
    exact sides u ne
  have eq : part (S \ cut j k D) j = part S j \ D := by ext x; simp [part,cut]
  have eq' : part ((S \ cut j k D) \ {(j,g)}) j = (part S j \ D) \ {g} := by
    ext x; simp [part,cut]
  have wa : acts W (S \ cut j k D) j := by unfold acts; rw [eq]; exact p.1
  have wb : ¬ acts W ((S \ cut j k D) \ {(j,g)}) j := by unfold acts; rw [eq']; exact p.2
  have n1 : j+1 ≠ j := (by decide : ∀ t : Fin 3, t+1 ≠ t) j
  have n2 : j+2 ≠ j := (by decide : ∀ t : Fin 3, t+2 ≠ t) j
  unfold pivotal vote
  rw [rotate _ j,rotate _ j, sides _ n1, sides _ n2, extra _ n1, extra _ n2]
  tauto

lemma compare (empty : ¬ W ∅) (S : Set (Fin 3 × G)) (j : Fin 3) (g : G) (D : Set G)
    (u : ℝ) (u0 : 0 ≤ u) :
    (if pivotal W (part S j) g D then u * factor (acts W S) j ^ 2 else 0) ≤
    7 * (if pivotal (vote W) S (j,g) (cut j j D) then u else 0) +
    2 * (if pivotal (vote W) S (j,g) (cut j (j+1) D) then u else 0) +
    2 * (if pivotal (vote W) S (j,g) (cut j (j+2) D) then u else 0) := by
  have n1 : j+1 ≠ j := (by decide : ∀ t : Fin 3, t+1 ≠ t) j
  have n2 : j+2 ≠ j := (by decide : ∀ t : Fin 3, t+2 ≠ t) j
  have n3 : j+1 ≠ j+2 := (by decide : ∀ t : Fin 3, t+1 ≠ t+2) j
  let f (k : Fin 3) : ℝ := if pivotal (vote W) S (j,g) (cut j k D) then u else 0
  have z (k) : 0 ≤ f k := by unfold f; split <;> simp [u0]
  change _ ≤ 7 * f j + 2 * f (j+1) + 2 * f (j+2)
  split
  next p =>
    have hit (k) (o : (acts W S (j+1) ∧ j+1 ≠ k) ↔ ¬ (acts W S (j+2) ∧ j+2 ≠ k)) :
        f k = u := if_pos (lift empty p o)
    by_cases b : acts W S (j+1) <;> by_cases c : acts W S (j+2)
    · rw [hit (j+1) (by simp [b,c,n3.symm]), hit (j+2) (by simp [b,c,n3])]
      simp only [factor, if_pos (And.intro b c)]
      linarith [z j]
    · rw [hit j (by simp [b,c,n1]), hit (j+2) (by simp [b,c,n3])]
      simp [factor,b,c] ; linarith [z (j+1)]
    · rw [hit j (by simp [b,c,n2]), hit (j+1) (by simp [b,c,n3.symm])]
      simp [factor,b,c] ; linarith [z (j+2)]
    · simp [factor,b,c] ; linarith [z j,z (j+1),z (j+2)]
  next => linarith [z j,z (j+1),z (j+2)]


lemma build [Fintype G] (c : Cert h G W a) : Cert (h+1) (Fin 3 × G) (vote W) (mass W a) where
  size := by rw [Fintype.card_prod, Fintype.card_fin, c.size, pow_succ, Nat.mul_comm]
  levels := by
    rintro S ⟨j,g⟩
    change factor (acts W S) j * a (part S j) g = 0 ∨
      ∃ k ∈ range (h+1+1), factor (acts W S) j * a (part S j) g = level (h+1) k
    rcases c.levels (part S j) g with e|⟨k,hk,e⟩
    · left; rw [e,mul_zero]
    rw [e]
    rw [mem_range] at hk
    unfold factor
    split
    · right
      refine ⟨k, mem_range.mpr (by omega), ?_⟩
      unfold level
      rw [show h+1-k = h-k+1 by omega,pow_succ]
      ring
    split
    · right
      refine ⟨k+1, mem_range.mpr (by omega), ?_⟩
      unfold level
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    · left; rw [zero_mul]
  total := by
    intro S w
    rw [Fintype.sum_prod_type]
    have s (j : Fin 3) : ∑ g, mass W a S (j,g) =
        (if acts W S j then factor (acts W S) j else 0) * 6^h := by
      simp only [mass, ← mul_sum]
      by_cases b : acts W S j
      · rw [if_pos b, c.total _ b]
      · simp [c.zero _ b, b]
    simp_rw [s]
    rw [← sum_mul, factors _ w, pow_succ, mul_comm]
  test := by
    rintro I fi S p p0 ⟨j,g⟩ b hb
    let u (i : I) := p i * factor (acts W (S i)) j ^2
    have step : ∀ D, (∑ i, if pivotal W (part (S i) j) g D then u i else 0) ≤ 11*b := by
      intro D
      refine (sum_le_sum (s := univ) fun i _ => compare c.empty (S i) j g D (p i) (p0 i)).trans ?_
      simp only [sum_add_distrib, ← mul_sum]
      linarith only [hb (cut j j D), hb (cut j (j+1) D), hb (cut j (j+2) D)]
    rw [pow_succ, mul_assoc]
    refine le_trans ?_ (c.test (fun i => part (S i) j) u
      (fun i => mul_nonneg (p0 i) (sq_nonneg _)) g (11*b) step)
    exact le_of_eq (sum_congr rfl fun i _ => by simp only [mass, u, mul_pow, mul_assoc])
  zero := by
    rintro S w ⟨j,g⟩
    have lose : ¬ maj (acts W S) := w
    rw [rotate _ j] at lose
    by_cases v : acts W S j
    · have b : ¬ acts W S (j+1) := fun r => lose (.inl ⟨v,r⟩)
      have d : ¬ acts W S (j+2) := fun r => lose (.inr (.inr ⟨r,v⟩))
      simp [mass, factor,b,d]
    · simp [mass,c.zero _ v]
  mono := by
    intro S T sub
    have inc (j) : acts W S j → acts W T j := c.mono (show part S j ⊆ part T j from fun _ h => sub h)
    rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩)
    · exact Or.inl ⟨inc _ x,inc _ y⟩
    · exact Or.inr (.inl ⟨inc _ x,inc _ y⟩)
    · exact Or.inr (.inr ⟨inc _ x,inc _ y⟩)
  dual := by
    intro S
    have flip (j) : acts W Sᶜ j ↔ ¬ acts W S j := c.dual (part S j)
    simp only [vote,maj,flip]
    tauto
  empty := by
    have e (j : Fin 3) : ¬ acts W (∅ : Set (Fin 3 × G)) j := c.empty
    simp [vote,maj,e]

lemma start : Cert 0 Unit (fun S => () ∈ S) (fun S _ => if () ∈ S then 1 else 0) where
  size := by simp
  levels := by
    intro S g
    by_cases m : () ∈ S
    · exact .inr ⟨0, by simp, by simp [m,level]⟩
    · simp [m]
  total := by intro S m; simp [m]
  test := by
    intro I fi S p hp g b hb
    cases g
    simpa [pivotal,ite_pow,mul_ite] using hb ∅
  zero := by intro S e g; simp [e]
  mono := fun _ _ h => fun v => h v
  dual := fun _ => Iff.rfl
  empty := by simp

lemma system (h : ℕ) :
    ∃ (G : Type) (_ : Fintype G) (W : Set G → Prop) (a : Set G → G → ℝ), Cert h G W a := by
  induction h with
  | zero => exact ⟨_,_,_,_,start⟩
  | succ h ih =>
    obtain ⟨G,f,W,a,c⟩ := ih
    exact ⟨_,_,_,_,build c⟩
end
end MmsIncrement
namespace MmsIncrement
open Finset
open scoped Classical
noncomputable section

private lemma threshold_sq {I : Type} [Fintype I] (h : ℕ) (p v y : I → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ i, v i = 0 ∨ ∃ k ∈ range (h+1), v i = level h k)
    (B : ℝ) (test : ∀ j, (∑ i, (if y i ≤ y j then p i else 0) * (v i)^2) ≤ B * y j) :
    (∑ i, p i * v i)^2 ≤ ((h : ℝ)+1) * (2 * (B * ∑ j, p j * y j)) := by
  classical
  have idx : ∀ i, ∃ k ∈ range (h+1), v i = 0 ∨ v i = level h k := by
    intro i
    rcases hv i with e | ⟨k,hk,e⟩
    · exact ⟨0,by simp,Or.inl e⟩
    · exact ⟨k,hk,Or.inr e⟩
  choose K hK he using idx
  let U (k : ℕ) (i : I) := if k = K i then p i * v i else 0
  let T (i j : I) := ((if y i ≤ y j then p i else 0) * (v i)^2) * p j
  have t0 (i j : I) : 0 ≤ T i j := by
    unfold T
    exact mul_nonneg (mul_nonneg (by split <;> simp [hp]) (sq_nonneg _)) (hp _)
  have pair (i j : I) : (∑ k ∈ range (h+1), U k i * U k j) ≤ T i j + T j i := by
    rw [sum_eq_single_of_mem (K i) (hK i)]
    · by_cases e : K i = K j
      · simp only [U, if_pos e, if_pos rfl]
        rcases he i with a|a
        · rw [a,mul_zero,zero_mul]
          exact add_nonneg (t0 _ _) (t0 _ _)
        rcases he j with b|b
        · rw [b,mul_zero,mul_zero]
          exact add_nonneg (t0 _ _) (t0 _ _)
        have eq : v i = v j := by rw [a,b,e]
        rcases le_total (y i) (y j) with h1|h1
        · apply le_add_of_le_of_nonneg _ (t0 _ _)
          unfold T
          rw [if_pos h1,eq]
          exact le_of_eq (by ring)
        · apply le_add_of_nonneg_of_le (t0 _ _) _
          unfold T
          rw [if_pos h1,eq]
          exact le_of_eq (by ring)
      · have z : U (K i) j = 0 := if_neg e
        rw [z,mul_zero]
        exact add_nonneg (t0 _ _) (t0 _ _)
    · intro k _ nk
      have z : U k i = 0 := if_neg nk
      rw [z,zero_mul]
  have total : (∑ i, ∑ j, T i j) ≤ B * ∑ j, p j * y j := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    unfold T
    rw [← sum_mul]
    calc
      _ ≤ B * y j * p j := mul_le_mul_of_nonneg_right (test j) (hp j)
      _ = _ := by ring
  have bound : (∑ k ∈ range (h+1), (∑ i, U k i)^2) ≤ 2 * (B * ∑ j, p j * y j) := by
    calc
      _ = ∑ i, ∑ j, ∑ k ∈ range (h+1), U k i * U k j := by
        simp only [pow_two, Finset.sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ i, ∑ j, (T i j + T j i) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
      _ = 2 * ∑ i, ∑ j, T i j := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun i j => T j i),two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left total (by norm_num)
  have eq : (∑ k ∈ range (h+1), ∑ i, U k i) = ∑ i, p i * v i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp [U,hK i]
  rw [← eq]
  refine (sq_sum_le_card_mul_sum_sq (s := range (h+1)) (f := fun k => ∑ i, U k i)).trans ?_
  rw [card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

lemma estimate {h : ℕ} {G : Type} [Fintype G] {W : Set G → Prop} {a : Set G → G → ℝ}
    (C : Cert h G W a) {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (_hp1 : ∑ i, p i = 1) (x : I → G → ℝ) (hx : ∀ i g, 0 ≤ x i g)
    (S : I → Set G) (hs : ∀ i, W (S i)) (L : ℝ) (_hL : 0 ≤ L)
    (ht : ∀ (g : G) (D : Set G) (t : ℝ), 0 ≤ t →
      (∑ i, if pivotal W (S i) g D ∧ x i g ≤ t then p i else 0) ≤ L * t) :
    (36 : ℝ)^h ≤ 2 * (33 : ℝ)^h * ((h : ℝ)+1) * L * (∑ i, p i * ∑ g, x i g) := by
  classical
  let r (g : G) := ∑ i, p i * a (S i) g
  have one (g : G) : (r g)^2 ≤
      ((h : ℝ)+1) * (2 * ((11 : ℝ)^h * L * ∑ i, p i * x i g)) := by
    refine threshold_sq h p (fun i => a (S i) g) (fun i => x i g) hp
      (fun i => C.levels (S i) g) ((11 : ℝ)^h * L) ?_
    intro j
    rw [mul_assoc ((11 : ℝ)^h)]
    apply C.test S (fun i => if x i g ≤ x j g then p i else 0)
      (by intro i; split <;> simp [hp]) g (L * x j g)
    intro D
    refine le_trans ?_ (ht g D (x j g) (hx j g))
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    by_cases hD : pivotal W (S i) g D <;> simp [hD]
  have mass : (∑ g, r g) = (6 : ℝ)^h := by
    unfold r
    rw [sum_comm]
    simp_rw [← mul_sum, fun i => C.total (S i) (hs i)]
    rw [← sum_mul, _hp1, one_mul]
  have cost : (∑ g, ∑ i, p i * x i g) = ∑ i, p i * ∑ g, x i g := by
    rw [sum_comm]
    simp only [mul_sum]
  calc
    (36 : ℝ)^h = (∑ g, r g)^2 := by
      rw [mass, ← pow_mul, Nat.mul_comm h, pow_mul]
      norm_num
    _ ≤ ((univ : Finset G).card : ℝ) * ∑ g, (r g)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ ((univ : Finset G).card : ℝ) *
        ∑ g, ((h : ℝ)+1) * (2 * ((11 : ℝ)^h * L * ∑ i, p i * x i g)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => one g) (by positivity)
    _ = _ := by
      rw [card_univ, C.size, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, ← mul_sum,
        ← mul_sum, cost, show (33 : ℝ)^h = (3 : ℝ)^h * 11^h by rw [← mul_pow]; norm_num]
      ring

end
end MmsIncrement

open Finset in
open scoped Classical in
theorem mms_incremental_bid_obstruction (h : ℕ) :
    ∃ (G : Type) (_ : Fintype G) (W : Set G → Prop),
      Fintype.card G = 3^h ∧ Monotone W ∧ (∀ S, W Sᶜ ↔ ¬ W S) ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ (x : I → G → ℝ), (∀ i g, 0 ≤ x i g) →
      ∀ (S : I → Set G), (∀ i, W (S i)) →
      ∀ (L : ℝ), 0 ≤ L →
      (∀ (g : G) (D : Set G) (t : ℝ), 0 ≤ t →
        (∑ i, if W (S i \ D) ∧ ¬ W ((S i \ D) \ {g}) ∧ x i g ≤ t then p i else 0) ≤ L * t) →
      (36 : ℝ)^h ≤ 2 * (33 : ℝ)^h * ((h : ℝ)+1) * L * (∑ i, p i * ∑ g, x i g) := by
  obtain ⟨G,fg,W,a,C⟩ := MmsIncrement.system h
  refine ⟨G,fg,W,C.size,C.mono,C.dual,?_⟩
  intro I fi p hp p1 x hx S hs L hL ht
  apply MmsIncrement.estimate C p hp p1 x hx S hs L hL
  intro g D t h0
  simpa only [MmsIncrement.pivotal, and_assoc] using ht g D t h0
