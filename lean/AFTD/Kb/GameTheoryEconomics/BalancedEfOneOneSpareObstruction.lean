import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedPairSpareLimit

/-!
# balanced_ef_one_one_spare_obstruction

Topic: fair_division   Node: e6851d9c7651

Provenance: original. Related work: IN-3145, OP-3985, Balanced Fair Division, arXiv:2612.29275, Theorems 2 and 3, §7, Appendix B. The paper gives balanced EF[1,1] for identical valuations and for prime-power populations. This tests matching leftover items to cores, as detailed in the campaign note packets.md.

For every natural number n at least four, let the item type be the right-associated disjoint sum of three copies of Fin n, denoting their elements by a_i, b_i, c_i respectively. There exists a symmetric score function v on ordered pairs of these items with natural number values at most 5, including on the diagonal. For all i,j the minimum of v(a_j,b_j), v(a_j,c_j), v(b_j,c_j) is at most v(a_i,b_i). Nevertheless for every permutation p of the item type there exist indices i,j,d in Fin n such that v(p(a_i),p(b_i)) is strictly smaller than the minimum of v(p(a_j),p(b_j)), v(p(a_j),p(c_d)) and v(p(b_j),p(c_d)). Thus the designated triples work, but no choice of n fixed own pairs works with all assignments of leftover items.
-/

open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Spare3145
abbrev T := Fin 5
abbrev Items (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def w : T → T → ℕ := ![![0,0,0,0,0], ![0,4,1,3,4], ![0,1,5,5,2],
  ![0,3,5,5,3], ![0,4,2,3,4]]
def floor3 (x y h : T) := min (w x y) (min (w x h) (w y h))
abbrev compatible (r : ℕ) (h x y : T) := r ≤ w x y ∧ floor3 x y h ≤ r
def hit (a x : T) : ℕ := if x = a then 1 else 0
def red (x : T) := hit 1 x + hit 4 x

lemma bounded : ∀ x y, w x y ≤ 5 := by decide +kernel
lemma sym : ∀ x y, w x y = w y x := by decide +kernel
lemma cold : ∀ h x y, h ≠ 0 → compatible 0 h x y →
    1 ≤ hit 0 x + hit 0 y := by decide +kernel
lemma full : ∀ x y, 0 < w x y → hit 0 x + hit 0 y = 0 := by decide +kernel
lemma lowRed : ∀ h x y, (h = 1 ∨ h = 4) →
    (compatible 1 h x y ∨ compatible 2 h x y) → 1 ≤ hit 2 x + hit 2 y := by decide +kernel
lemma lowBlue : ∀ h x y, (h = 2 ∨ h = 3) →
    compatible 1 h x y → 1 ≤ hit 1 x + hit 1 y := by decide +kernel
lemma midRed : ∀ h x y, (h = 1 ∨ h = 4) → compatible 3 h x y →
    red x + red y ≤ hit 3 x + hit 3 y := by decide +kernel
lemma parity : ∀ h x y, (h = 1 ∨ h = 4) → compatible 4 h x y →
    (red x + red y) % 2 = 0 := by decide +kernel
lemma midBlue : ∀ h x y, (h = 2 ∨ h = 3) →
    (compatible 2 h x y ∨ compatible 3 h x y ∨ compatible 4 h x y) →
    hit 2 x + hit 2 y ≤ hit 4 x + hit 4 y := by decide +kernel
lemma maxOnly : ∀ x y, 5 ≤ w x y → hit 1 x + hit 1 y = 0 := by decide +kernel

variable {n : ℕ}

def pairCount (x y : Fin n → T) (f : T → ℕ) := ∑ i, (f (x i) + f (y i))
def stock (n : ℕ) (f : T → ℕ) :=
  ((n-1)*f 1 + f 3) + ((n-1)*f 2 + f 4) +
  ((n-1)*f 0 + f (if n%2 = 0 then 3 else 4))

lemma cost (x y : Fin n → T) (f : T → ℕ) (h : ∀ i, 1 ≤ f (x i) + f (y i)) :
    n ≤ pairCount x y f := by
  simpa [pairCount] using (sum_le_sum (s := univ) (fun i _ => h i))

lemma impossible (hn : 4 ≤ n) (x y : Fin n → T) (h : T)
    (hh : h ≠ 0) (count : ∀ f, f 0 = 0 → pairCount x y f + f h = stock n f)
    (r : ℕ) (easy : 0 < r) (le : r ≤ 5) (fits : ∀ i, compatible r h (x i) (y i)) : False := by
  have A := count (hit 1) (by decide)
  have B := count (hit 2) (by decide)
  have C := count (hit 3) (by decide)
  have D := count (hit 4) (by decide)
  have R := count red (by decide)
  have sA : stock n (hit 1) = n-1 := by unfold stock; split <;> simp [hit]
  have sB : stock n (hit 2) = n-1 := by unfold stock; split <;> simp [hit]
  have sC : stock n (hit 3) ≤ 2 := by unfold stock; split <;> simp [hit]
  have sD : stock n (hit 4) < n-2 := by
    unfold stock
    split <;> simp [hit] <;> omega
  have sR : stock n red = n + n%2 := by
    unfold stock
    split <;> simp [red,hit] <;> omega
  have small : ∀ a, hit a h ≤ 1 := by intro a; unfold hit; split <;> decide
  have high : r ≠ 5 := by
    rintro rfl
    have hA : pairCount x y (hit 1) = 0 := sum_eq_zero (fun i _ => maxOnly _ _ (fits i).1)
    have := small 1
    omega
  have splitColor := (show ∀ z : Fin 5, z ≠ 0 → (z = 1 ∨ z = 4) ∨ (z = 2 ∨ z = 3) by decide) h hh
  rcases splitColor with hR|hB
  · have redOne : red h = 1 := by rcases hR with rfl|rfl <;> decide
    by_cases lo : r ≤ 2
    · have z := cost x y (hit 2) fun i => lowRed _ _ _ hR (by
        rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
        · exact .inl (fits i)
        exact .inr (fits i))
      omega
    by_cases three : r = 3
    · subst r
      have z : pairCount x y red ≤ pairCount x y (hit 3) :=
        sum_le_sum fun i _ => midRed _ _ _ hR (fits i)
      omega
    have four : r = 4 := by omega
    subst r
    have even : pairCount x y red = 2 * ∑ i, ((red (x i) + red (y i))/2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have := parity _ _ _ hR (fits i)
      omega
    omega
  by_cases one : r = 1
  · subst r
    have z := cost x y (hit 1) fun i => lowBlue _ _ _ hB (fits i)
    omega
  have z : pairCount x y (hit 2) ≤ pairCount x y (hit 4) := by
    refine sum_le_sum fun i _ => midBlue _ _ _ hB ?_
    rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl
    · exact .inl (fits i)
    · exact .inr (.inl (fits i))
    exact .inr (.inr (fits i))
  have := small 2
  omega

lemma failure (hn : 4 ≤ n) (x y z : Fin n → T)
    (count : ∀ f, pairCount x y f + ∑ i, f (z i) = stock n f) :
    ∃ i j d, w (x i) (y i) < floor3 (x j) (y j) (z d) := by
  classical
  by_contra! ok
  have cnt := count (hit 0)
  have s0 : stock n (hit 0) = n-1 := by unfold stock; split <;> simp [hit]
  have nz : ∃ d, z d ≠ 0 := by
    by_contra! bad
    have tot : (∑ i, hit 0 (z i)) = n := by simp [bad,hit]
    omega
  obtain ⟨d,hd⟩ := nz
  have pos (i) : 0 < w (x i) (y i) := by
    by_contra! bad
    have z0 := cost x y (hit 0) (fun j => cold (z d) _ _ hd
      ⟨Nat.zero_le _,(ok i j d).trans bad⟩)
    omega
  have no : pairCount x y (hit 0) = 0 := sum_eq_zero fun i _ => full _ _ (pos i)
  have rest (i) (hi : i ≠ d) : z i = 0 := by
    by_contra h
    have sd : (∑ j ∈ univ.erase d, hit 0 (z j)) = n-1 := by
      have step := sum_erase_add univ (fun j => hit 0 (z j)) (mem_univ d)
      have p : hit 0 (z d) = 0 := if_neg hd
      omega
    have lt := sum_lt_sum (s := univ.erase d) (g := fun _ => (1 : ℕ))
      (f := fun j => hit 0 (z j)) (fun j _ => by unfold hit; split <;> decide)
      ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,by simp [hit,h]⟩
    rw [sd] at lt
    simp at lt
  have total (f : T → ℕ) : pairCount x y f + f (z d) + (n-1)*f 0 = stock n f := by
    have sd : (∑ i ∈ univ.erase d, f (z i)) = (n-1)*f 0 := by
      rw [sum_congr (s₂ := univ.erase d) (g := fun _ => f 0) rfl
        (fun i hi => by rw [rest i (mem_erase.mp hi).1])]
      simp
    have step := sum_erase_add univ (fun i => f (z i)) (mem_univ d)
    rw [sd] at step
    have := count f
    omega
  obtain ⟨u,_,mn⟩ := exists_min_image univ (fun i => w (x i) (y i))
    ⟨d,mem_univ _⟩
  refine impossible hn x y (z d) hd ?_ (w (x u) (y u)) (pos u) (bounded _ _)
    (fun i => ⟨mn i (mem_univ _),ok u i d⟩)
  intro f f0
  simpa only [f0,mul_zero,add_zero] using total f

def colors (a b : Fin n) : Items n → T :=
  Sum.elim (fun i => if i = a then 3 else 1)
    (Sum.elim (fun i => if i = a then 4 else 2)
      (fun i => if i = b then (if n%2 = 0 then 3 else 4) else 0))

lemma oneChange (a : Fin n) (x y : T) (f : T → ℕ) :
    (∑ i, f (if i = a then x else y)) = (n-1)*f y + f x := by
  rw [← sum_erase_add _ _ (mem_univ a)]
  have s : (∑ i ∈ univ.erase a, f (if i = a then x else y)) =
      ∑ _i ∈ univ.erase a, f y := by
    exact sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
  rw [s]
  simp

lemma permuted (a b : Fin n) (p : Equiv.Perm (Items n)) (f : T → ℕ) :
    pairCount (fun i => colors a b (p (.inl i))) (fun i => colors a b (p (.inr (.inl i)))) f +
    ∑ i, f (colors a b (p (.inr (.inr i)))) = stock n f := by
  have h := Equiv.sum_comp p (fun g => f (colors a b g))
  simp only [Fintype.sum_sum_type] at h
  rw [pairCount,sum_add_distrib,add_assoc,h]
  simp only [colors,Sum.elim_inl,Sum.elim_inr,oneChange,stock,add_assoc]
end Spare3145
open Spare3145

theorem balanced_ef_one_one_spare_obstruction (n : ℕ) (hn : 4 ≤ n) :
    ∃ v : (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → ℕ,
      (∀ x y, v x y = v y x ∧ v x y ≤ 5) ∧
      (∀ i j : Fin n,
        min (v (.inl j) (.inr (.inl j)))
          (min (v (.inl j) (.inr (.inr j))) (v (.inr (.inl j)) (.inr (.inr j)))) ≤
        v (.inl i) (.inr (.inl i))) ∧
      ∀ p : Equiv.Perm (Fin n ⊕ Fin n ⊕ Fin n), ∃ i j d : Fin n,
        v (p (.inl i)) (p (.inr (.inl i))) <
        min (v (p (.inl j)) (p (.inr (.inl j))))
          (min (v (p (.inl j)) (p (.inr (.inr d)))) (v (p (.inr (.inl j))) (p (.inr (.inr d))))) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  refine ⟨fun x y => w (colors a b x) (colors a b y),fun x y => ⟨sym _ _,bounded _ _⟩,?_,?_⟩
  · intro i j
    simp only [colors,Sum.elim_inl,Sum.elim_inr]
    split_ifs <;> first | contradiction | decide | grind
  intro p
  exact failure hn (fun i => colors a b (p (.inl i)))
    (fun i => colors a b (p (.inr (.inl i))))
    (fun i => colors a b (p (.inr (.inr i)))) (permuted a b p)
