import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_reverse_window_invariant

Topic: social_choice   Node: 606b1af5e5a0

Provenance: helper lemma. OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare the unfiltered reverse rule in Proposition 2 of https://www.cse.unsw.edu.au/~haziz/invseqpav.pdf and arXiv:2609.35331. Experiments 97796, 97809 and 97816. See state/campaigns/ejr_committee_monotone_chain_exists/backward.md.

Let q be a positive integer and r=40q. In each of r rows a group H of 10q voters approves 2q candidates together with one leaf voter, and one further link together with a common center of two voters. The center has another 4q candidates each shared with its own six voters. These are all approvals. The electorate N is r(10q+1)+24q+2 and there are m=r(2q+1)+4q candidates. Use counts p per row from 0 to 2q for the leaf candidates, b per row from 0 to 1 for the links and d from 0 to 4q for the other center candidates. The center has h=d+sum b hits. Size s sums all counts and inclusion compares them coordinatewise. Removing a present candidate loses 10q/(p+b)+1/p in its row for a leaf candidate, 10q/(p+b)+2/h for a link and 6+2/h for an extra center candidate, exactly its harmonic score loss. A reverse run F has the full committee at m, a valid count vector of size k at every k from zero through m and passes to the next smaller size by deleting a minimum loss candidate, with arbitrary ties. For every reverse run and every size r≤s≤m all the following hold. If any links remain all leaf and extra center candidates remain. If d is positive each p is at least q. Every p is positive and s(10q+1)<(p+1)N. If d<4q then 6s<N. If d=0 then 8s<N.
-/

open Finset

namespace EJRBackward

def rows (q : ℕ) := 40 * q
def voters (q : ℕ) := rows q * (10*q+1) + 24*q+2
def seats (q : ℕ) := rows q * (2*q+1) + 4*q

structure State (q : ℕ) where
  p : Fin (rows q) → ℕ
  b : Fin (rows q) → ℕ
  d : ℕ

variable {q : ℕ}

def hub (x : State q) := x.d + ∑ i, x.b i
def count (x : State q) := hub x + ∑ i, x.p i

def capacity (x : State q) :=
  x.d ≤ 4*q ∧ (∀ i, x.p i ≤ 2*q) ∧ (∀ i, x.b i ≤ 1)

def below (x y : State q) :=
  x.d ≤ y.d ∧ x.p ≤ y.p ∧ x.b ≤ y.b

def priceP (x : State q) (i : Fin (rows q)) : ℚ :=
  10 * q / (↑(x.p i) + ↑(x.b i)) + 1 / (x.p i : ℚ)
def priceB (x : State q) (i : Fin (rows q)) : ℚ :=
  10 * q / (↑(x.p i) + ↑(x.b i)) + 2 / (hub x : ℚ)
def priceD (x : State q) : ℚ := 6 + 2 / (hub x : ℚ)

def minimumCost (x : State q) (v : ℚ) :=
  (∀ i, 0 < x.p i → v ≤ priceP x i) ∧
  (∀ i, 0 < x.b i → v ≤ priceB x i) ∧
  (0 < x.d → v ≤ priceD x)

def move (x y : State q) :=
  (∃ i, y.p i < x.p i ∧ minimumCost x (priceP x i)) ∨
  (∃ i, y.b i < x.b i ∧ minimumCost x (priceB x i)) ∨
  y.d < x.d ∧ minimumCost x (priceD x)

def full (x : State q) := (∀ i, x.p i = 2*q) ∧ (∀ i, x.b i = 1) ∧ x.d = 4*q

def run (F : ℕ → State q) :=
  full (F (seats q)) ∧
  (∀ k ≤ seats q, capacity (F k) ∧ count (F k) = k) ∧
  ∀ k < seats q, below (F k) (F (k+1)) ∧ move (F (k+1)) (F k)

def safe (x : State q) :=
  (hub x ≠ x.d → (∀ i, x.p i = 2*q) ∧ x.d = 4*q) ∧
  (0 < x.d → ∀ i, q ≤ x.p i) ∧
  (∀ i, 1 ≤ x.p i) ∧
  (∀ i, count x * (10*q+1) < (x.p i+1) * voters q) ∧
  (x.d < 4*q → count x * 6 < voters q) ∧ (x.d = 0 → count x * 8 < voters q)

end EJRBackward
open EJRBackward

namespace EJRBackward
variable {q : ℕ} {x y : State q}

theorem hitLe (x : State q) (i : Fin (rows q)) : x.b i ≤ ∑ j, x.b j :=
  single_le_sum (f := x.b) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem absent (x : State q) (h : hub x = x.d) (i : Fin (rows q)) : x.b i = 0 := by
  have := hitLe x i
  unfold hub at h
  omega

theorem sumBound (f : Fin (rows q) → ℕ) (n : ℕ) (h : ∀ i, f i ≤ n) :
    ∑ i, f i ≤ rows q * n := by
  simpa using (sum_le_sum (s := univ) (f := f) (g := fun _ => n) (fun i _ => h i))

theorem down (h : below y x) : hub y ≤ hub x :=
  Nat.add_le_add h.1 (sum_le_sum fun i _ => h.2.2 i)

theorem oneStep (h : below y x) (hc : count x = count y + 1) :
    (∀ i, y.p i < x.p i → x.p i = y.p i + 1 ∧ y.d = x.d ∧ hub x = hub y) ∧
    (hub y < hub x → y.p = x.p) ∧
    (∀ i, y.b i < x.b i → y.d = x.d ∧ y.p = x.p) ∧
    (y.d < x.d → x.d = y.d + 1 ∧ y.p = x.p) := by
  have hs := down h
  have hp : ∑ i, y.p i ≤ ∑ i, x.p i := sum_le_sum fun i _ => h.2.1 i
  have hb : ∑ i, y.b i ≤ ∑ i, x.b i := sum_le_sum fun i _ => h.2.2 i
  have hd := h.1
  unfold count hub at hc
  have eq (hh : hub y < hub x) : y.p = x.p := by
    unfold hub at hh
    have e : ∑ i, x.p i = ∑ i, y.p i := by omega
    funext i
    exact (sum_eq_sum_iff_of_le (s := univ) (f := y.p) (g := x.p)
      (fun j _ => h.2.1 j)).mp e.symm i (mem_univ _)
  refine ⟨?_, eq, ?_, ?_⟩
  · intro i hi
    have hg := sum_le_sum (s := univ.erase i) (f := y.p) (g := x.p) fun j _ => h.2.1 j
    have e := add_sum_erase univ y.p (mem_univ i)
    have f := add_sum_erase univ x.p (mem_univ i)
    unfold hub
    omega
  · intro i hi
    have ht : ∑ j, y.b j < ∑ j, x.b j :=
      sum_lt_sum (fun j _ => h.2.2 j) ⟨i, mem_univ _, hi⟩
    exact ⟨by omega, eq (by unfold hub; omega)⟩
  · intro hd'
    exact ⟨by omega, eq (by unfold hub; omega)⟩

theorem linked (hq : 0 < q) (cx : capacity x) (hx : safe x)
    (hb : hub x ≠ x.d) (i : Fin (rows q)) (hi : 0 < x.b i) :
    priceB x i < priceD x ∧ ∀ j, priceB x i < priceP x j := by
  obtain ⟨hp, hd⟩ := hx.1 hb
  have he : x.b i = 1 := le_antisymm (cx.2.2 i) hi
  have H : 4*q < hub x := by
    have u := hitLe x i
    unfold hub
    omega
  have pos : 0 < (q : ℚ) := by exact_mod_cast hq
  have z : 4 * (q : ℚ) < hub x := by exact_mod_cast H
  have zh : 0 < (hub x : ℚ) := by linarith
  have h₁ : (10:ℚ) * q / (2*q+1) < 6 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h₂ : (2:ℚ) / hub x < 1 / (2*q) := by
    rw [div_lt_div_iff₀ zh (by positivity)]
    linarith
  unfold priceB priceD priceP
  simp only [hp, he, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨add_lt_add_left h₁ _, fun j => add_lt_add_of_le_of_lt ?_ h₂⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add le_rfl (by exact_mod_cast cx.2.2 j))

theorem pvalue (he : hub x = x.d) (i : Fin (rows q)) :
    priceP x i = ((10:ℚ)*q+1) / x.p i := by
  simp [priceP, absent _ he i, add_div]

theorem highP (he : hub x = x.d) (i : Fin (rows q)) (hi : 0 < x.p i)
    (hm : minimumCost x (priceP x i)) : ∀ j, x.p j ≤ x.p i := by
  intro j
  by_contra! h
  have u := hm.1 j (by omega)
  rw [pvalue he, pvalue he] at u
  have a : (0 : ℚ) < x.p i := by exact_mod_cast hi
  have b : (x.p i : ℚ) < x.p j := by exact_mod_cast h
  exact (not_lt.mpr u) (div_lt_div_of_pos_left (by positivity) a b)

theorem pBudget (cx : capacity x) (he : hub x = x.d) (i : Fin (rows q)) (hi : 0 < x.p i)
    (hm : minimumCost x (priceP x i)) :
    count x * (10*q+1) ≤ x.p i * voters q ∧ (0 < x.d → q < x.p i) := by
  have bound : x.d * (10*q+1) ≤ x.p i * (6*x.d+2) := by
    by_cases hd : 0 < x.d
    · have h := hm.2.2 hd
      rw [pvalue he, priceD, he] at h
      have p : (0:ℚ) < x.p i := by exact_mod_cast hi
      have d : (0:ℚ) < x.d := by exact_mod_cast hd
      have ht : (x.d : ℚ) * (10*q+1) ≤ x.p i * (6*x.d+2) := by
        field_simp at h
        linarith
      exact_mod_cast ht
    · rw [show x.d = 0 by omega, zero_mul]
      exact Nat.zero_le _
  constructor
  · unfold count voters
    rw [he, add_mul]
    have a := Nat.mul_le_mul_right (10*q+1) (sumBound _ _ (highP he i hi hm))
    have b := bound.trans (Nat.mul_le_mul_left (x.p i)
      (show 6*x.d+2 ≤ 24*q+2 by have := cx.1; omega))
    nlinarith only [a, b]
  · intro hd
    by_contra! e
    have b := Nat.mul_le_mul_right (6*x.d+2) e
    have hq : 0 < q := by omega
    nlinarith only [bound, b, Nat.mul_le_mul_left q hd, hq]

theorem dBudget (cx : capacity x) (he : hub x = x.d) (hd : 0 < x.d)
    (hm : minimumCost x (priceD x)) : count x * 6 ≤ voters q := by
  have h : ∀ i, x.p i * 6 ≤ 10*q+1 := by
    intro i
    by_cases hi : 0 < x.p i
    · have u := hm.1 i hi
      rw [pvalue he, priceD, he] at u
      have hu : (6:ℚ) ≤ (10*q+1) / x.p i := le_trans (le_add_of_nonneg_right (by positivity)) u
      rw [le_div_iff₀ (by positivity)] at hu
      rw [mul_comm]
      exact_mod_cast hu
    · omega
  have ht : (∑ i, x.p i) * 6 ≤ rows q * (10*q+1) := by
    rw [sum_mul]
    exact sumBound _ _ h
  unfold count voters
  rw [he, add_mul]
  have := cx.1
  omega

theorem endBudget (hq : 0 < q) (he : hub x = x.d) (hd : x.d = 1)
    (hm : minimumCost x (priceD x)) : count x * 8 ≤ voters q := by
  have h : ∀ i, x.p i * 8 ≤ 10*q+1 := by
    intro i
    by_cases hi : 0 < x.p i
    · have u := hm.1 i hi
      rw [pvalue he, priceD, he] at u
      have hu : (8:ℚ) ≤ (10*q+1) / x.p i := le_trans (by rw [hd]; norm_num) u
      rw [le_div_iff₀ (by positivity)] at hu
      rw [mul_comm]
      exact_mod_cast hu
    · omega
  have ht : (∑ i, x.p i) * 8 ≤ rows q * (10*q+1) := by
    rw [sum_mul]
    exact sumBound _ _ h
  unfold count voters
  rw [he, add_mul]
  have := hd
  omega

theorem safeStart (hq : 0 < q) (hf : full x) (hc : count x = seats q) : safe x := by
  refine ⟨fun _ => ⟨hf.1, hf.2.2⟩, fun _ i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hf.1 i]
    omega
  · rw [hf.1 i]
    omega
  · rw [hc, hf.1 i]
    unfold voters seats rows
    nlinarith
  · rw [hf.2.2]
    exact fun h => (lt_irrefl _ h).elim

  · rw [hf.2.2]
    omega

theorem keepP (hx : safe x) (hc : count x = count y + 1) (hp : y.p = x.p) :
    (∀ i, 1 ≤ y.p i) ∧ ∀ i, count y * (10*q+1) < (y.p i + 1) * voters q := by
  rw [hp]
  exact ⟨hx.2.2.1, fun i => lt_of_le_of_lt (Nat.mul_le_mul_right _
    (show count y ≤ count x by omega)) (hx.2.2.2.1 i)⟩

theorem keepD (hx : safe x) (hc : count x = count y + 1) (hd : y.d = x.d) :
    (y.d < 4*q → count y * 6 < voters q) ∧ (y.d = 0 → count y * 8 < voters q) := by
  rw [hd]
  constructor
  · intro h
    have := hx.2.2.2.2.1 h
    omega
  · intro h
    have := hx.2.2.2.2.2 h
    omega

theorem keepNoB (he : hub x = x.d) (hy : below y x) : hub y = y.d := by
  have h : ∀ i, y.b i = 0 := fun i => Nat.eq_zero_of_le_zero ((hy.2.2 i).trans
    (le_of_eq (absent _ he i)))
  simp [hub, h]

theorem safeStep (hq : 0 < q) (cx : capacity x) (hx : safe x)
    (hy : below y x) (hc : count x = count y + 1) (hy' : rows q ≤ count y)
    (hm : move x y) : safe y := by
  obtain ⟨sp, _, sb, sd⟩ := oneStep hy hc
  by_cases he : hub x = x.d
  · have hey := keepNoB he hy
    rcases hm with ⟨i, hi, hm⟩ | ⟨i, hi, _⟩ | ⟨hd, hm⟩
    · obtain ⟨e, hd, _⟩ := sp i hi
      have hi' : 0 < x.p i := by omega
      obtain ⟨hcost, hq'⟩ := pBudget cx he i hi' hm
      have hj (j) (hne : j ≠ i) : y.p j = x.p j := by
        have f : ∑ t ∈ univ.erase i, y.p t = ∑ t ∈ univ.erase i, x.p t := by
          have a := add_sum_erase univ y.p (mem_univ i)
          have b := add_sum_erase univ x.p (mem_univ i)
          unfold count at hc
          omega
        exact (sum_eq_sum_iff_of_le (s := univ.erase i) (f := y.p) (g := x.p)
          (fun t _ => hy.2.1 t)).mp f j (mem_erase.mpr ⟨hne, mem_univ _⟩)
      refine ⟨fun h => (h hey).elim, ?_, ?_, ?_, keepD hx hc hd⟩
      · intro d j
        by_cases hij : j = i
        · subst j
          have := hq' (by omega)
          omega
        rw [hj j hij]
        exact hx.2.1 (by omega) j
      · intro j
        by_cases hij : j = i
        · subst j
          by_contra! hn
          have dz : x.d = 0 := by
            by_contra! h
            have := hq' (by omega)
            omega
          have f := sumBound _ _ (highP he i hi' hm)
          rw [show x.p i = 1 by omega, mul_one] at f
          unfold count at hc hy'
          omega
        rw [hj j hij]
        exact hx.2.2.1 j
      · intro j
        by_cases hij : j = i
        · subst j
          rw [← e]
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) hcost
        rw [hj j hij]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show count y ≤ count x by omega))
          (hx.2.2.2.1 j)
    · rw [absent _ he i] at hi
      omega
    · have hp := (sd hd).2
      have u := keepP hx hc hp
      refine ⟨fun h => (h hey).elim, ?_, u.1, u.2, fun _ => ?_, ?_⟩
      · rw [hp]
        exact fun _ => hx.2.1 (by omega)
      · have := dBudget cx he (by omega) hm
        omega
      · intro hh
        have e := (sd hd).1
        have := endBudget hq he (by omega) hm
        omega
  · obtain ⟨i, hi⟩ : ∃ i, 0 < x.b i := by
      by_contra! h
      have h' : ∀ i, x.b i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
      exact he (by simp [hub, h'])
    obtain ⟨ltD, ltP⟩ := linked hq cx hx he i hi
    rcases hm with ⟨j, hj, hm⟩ | ⟨j, hj, _⟩ | ⟨hd, hm⟩
    · exact ((ltP j).not_ge (hm.2.1 i hi)).elim
    · obtain ⟨hd,hp⟩ := sb j hj
      have u := keepP hx hc hp
      exact ⟨fun _ => by rw [hp,hd]; exact hx.1 he, by rw [hp,hd]; exact hx.2.1,
        u.1, u.2, keepD hx hc hd⟩
    · exact (ltD.not_ge (hm.2.1 i hi)).elim

end EJRBackward

theorem ejr_reverse_window_invariant {q : ℕ} (hq : 0 < q)
    (F : ℕ → EJRBackward.State q) (hF : EJRBackward.run F)
    (k : ℕ) (hk : EJRBackward.rows q ≤ k) (hm : k ≤ EJRBackward.seats q) :
    EJRBackward.safe (F k) := by
  induction hm using Nat.decreasingInduction with
  | self => exact safeStart hq hF.1 (hF.2.1 _ le_rfl).2
  | of_succ k h ih =>
    obtain ⟨hb, hl⟩ := hF.2.2 k h
    obtain ⟨cx, hc⟩ := hF.2.1 (k+1) h
    have cy := (hF.2.1 k h.le).2
    exact safeStep hq cx (ih (by omega)) hb (by omega) (by omega) hl
