import AFTD.Prelude

/-!
# ejr_independent_dates_trap

Topic: social_choice   Node: 898a65f69f1d

Provenance: helper lemma. OP-22, IN-3737. Limits of independent extension in ejr_global_order_suffices. Experiments 97951, 97953 and 97961. The order itself avoids this history.

Use types 0 through 6 of weights 1,2,8,1,4,21,9 and pairs 04,05,12,13,36,46,56 of capacities 1,3,1,1,2,3,3 in that order. A count vector gives each endpoint one hit per purchase. It pays at size k when its count sum plus all deficits below the floors of k times each weight divided by 46 is at most k. It covers k when also within capacities with each pair having an endpoint with at least the floor of k times pair mass divided by 46 many hits capped at capacity. Buy successively 05,05,04,05 at sizes 2,4,4,5. After each of these four purchases the counts pay and can separately be increased to cover every integer size at or above its size. But there is no nested pair of extensions of the fourth count vector covering sizes five and six.
-/

namespace EJRTwoDates
abbrev Vec := Fin 7 → ℕ
def cap : Vec := ![1,3,1,1,2,3,3]
def left : Fin 7 → Fin 7 := ![0,0,1,1,3,4,5]
def right : Fin 7 → Fin 7 := ![4,5,2,3,6,6,6]
def mass : Vec := ![5,22,10,3,10,13,30]
def hit (x : Vec) : Vec :=
  ![x 0 + x 1, x 2 + x 3, x 2, x 3 + x 4, x 0 + x 5, x 1 + x 6, x 4 + x 5 + x 6]
def used (x : Vec) := x 0+x 1+x 2+x 3+x 4+x 5+x 6
def pays (x : Vec) (k : ℕ) : Prop :=
  used x + (k/46-hit x 0) + (2*k/46-hit x 1) + (8*k/46-hit x 2) +
    (k/46-hit x 3) + (4*k/46-hit x 4) + (21*k/46-hit x 5) + (9*k/46-hit x 6) ≤ k
def covers (x : Vec) (k : ℕ) : Prop :=
  (∀ i, x i ≤ cap i) ∧ pays x k ∧
    ∀ i, min (cap i) (k * mass i / 46) ≤ max (hit x (left i)) (hit x (right i))
def early (i : Fin 4) : Vec :=
  ![![0,1,0,0,0,0,0], ![0,2,0,0,0,0,0], ![1,2,0,0,0,0,0], ![1,3,0,0,0,0,0]] i
def date : Fin 4 → ℕ := ![2,4,4,5]
def later (k : ℕ) : Vec :=
  if k < 4 then early 0 else if k < 5 then early 2 else
  if k < 6 then ![1,3,0,1,0,0,0] else if k < 8 then ![1,3,1,0,0,0,1]
    else ![1,3,1,0,0,0,3]

def whole : Vec := ![1,3,1,0,0,0,3]

theorem lateGood (k : ℕ) (hk : 14 ≤ k) :
    covers whole k ∧ ∀ i, pays (early i) k := by
  have capOK : ∀ i, whole i ≤ cap i ∧ cap i ≤ max (hit whole (left i)) (hit whole (right i)) := by decide
  refine ⟨⟨fun i => (capOK i).1, ?_, fun i => (min_le_left _ _).trans (capOK i).2⟩, ?_⟩
  · change 8 + (k/46-4) + (2*k/46-1) + (8*k/46-1) + (k/46-0) +
      (4*k/46-1) + (21*k/46-6) + (9*k/46-3) ≤ k
    have a : k/46-4 ≤ k/46 := Nat.sub_le _ _
    have b : 2*k/46-1 ≤ 2*k/46 := Nat.sub_le _ _
    have c : 8*k/46-1 ≤ 8*k/46 := Nat.sub_le _ _
    have d : 4*k/46-1 ≤ 4*k/46 := Nat.sub_le _ _
    have e : 9*k/46-3 + 2 ≤ 9*k/46 := by omega
    omega
  · intro i
    have z : ∀ j, used (early j) = hit (early j) 4 + hit (early j) 5 ∧
        hit (early j) 4 ≤ 1 ∧ hit (early j) 5 ≤ 3 := by decide
    obtain ⟨e,a,b⟩ := z i
    unfold pays
    have h0 := Nat.sub_le (k/46) (hit (early i) 0)
    have h1 := Nat.sub_le (2*k/46) (hit (early i) 1)
    have h2 := Nat.sub_le (8*k/46) (hit (early i) 2)
    have h3 := Nat.sub_le (k/46) (hit (early i) 3)
    have h6 := Nat.sub_le (9*k/46) (hit (early i) 6)
    omega

theorem separate (i : Fin 4) (k : ℕ) (hk : date i ≤ k) :
    pays (early i) k ∧ (∀ a, early i a ≤ later k a) ∧ covers (later k) k := by
  by_cases h : k < 14
  · have ok : ∀ j : Fin 4, ∀ v : Fin 14, date j ≤ v.val →
        pays (early j) v.val ∧ (∀ a, early j a ≤ later v.val a) ∧ covers (later v.val) v.val := by
      unfold covers pays
      decide +kernel
    exact ok i ⟨k,h⟩ hk
  have e : later k = whole := by
    unfold later
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rfl
  rw [e]
  have h₁ := lateGood k (by omega)
  have h₂ : ∀ j a, early j a ≤ whole a := by decide
  exact ⟨h₁.2 i, h₂ i, h₁.1⟩

theorem conflict (a b : Vec) (ha : covers a 5) (hb : covers b 6)
    (hx : ∀ i, early 3 i ≤ a i) (hab : ∀ i, a i ≤ b i) : False := by
  have a0 : 1 ≤ a 0 := hx 0
  have a1 : 3 ≤ a 1 := hx 1
  have need2 : 1 ≤ max (a 2 + a 3) (a 2) := ha.2.2 2
  have need4 : 1 ≤ max (a 3 + a 4) (a 4 + a 5 + a 6) := ha.2.2 4
  have paya := ha.2.1
  unfold pays used at paya
  have e : 1 ≤ a 3 := by omega
  have b0 := a0.trans (hab 0)
  have b1 := a1.trans (hab 1)
  have b3 := e.trans (hab 3)
  have payb := hb.2.1
  unfold pays used at payb
  have e₂ : hit b 2 = b 2 := rfl
  have e₆ : hit b 6 = b 4 + b 5 + b 6 := rfl
  have u : 1 ≤ b 2 + (8*6/46-hit b 2) := by omega
  have v : 1 ≤ b 4 + b 5 + b 6 + (9*6/46-hit b 6) := by omega
  omega
end EJRTwoDates
open EJRTwoDates

theorem ejr_independent_dates_trap :
    (∀ i : Fin 4, ∀ k ≥ EJRTwoDates.date i, pays (early i) k ∧
        ∃ z, (∀ a, early i a ≤ z a) ∧ covers z k) ∧
    ¬ ∃ a b, covers a 5 ∧ covers b 6 ∧ (∀ i, early 3 i ≤ a i) ∧ ∀ i, a i ≤ b i := by
  constructor
  · intro i k hk
    obtain ⟨h₁,h₂,h₃⟩ := separate i k hk
    exact ⟨h₁, _, h₂, h₃⟩
  · rintro ⟨a,b,u,v,h,g⟩
    exact conflict a b u v h g
