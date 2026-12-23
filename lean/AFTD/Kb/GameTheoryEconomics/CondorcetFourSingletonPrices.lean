import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonTable
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedInterpolate

/-!
# condorcet_four_singleton_prices

Topic: social_choice   Node: 930d62d181ea

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

There are four prices on integer counts from zero to 4800000, followed by a zero price. The first is the count of failed marks, each vanishes at 4800000 and changes by at most four per step, and the four charges for the first kept input among at most four slots sum to 2494848.
-/

set_option maxHeartbeats 3500000
namespace FoldCharge

noncomputable def price (p : ℕ → ℕ) (k : ℕ) : ℝ :=
  let i := k / 100000
  let s := ((k % 100000 : ℕ) : ℝ) / 100000
  (1-s) * (p i : ℝ) + s * (p (i+1) : ℝ)

lemma formula (p : ℕ → ℕ) (i j : ℕ) (h : j ≤ 100000) :
    price p (100000*i+j) =
      (1-(j:ℝ)/100000) * (p i : ℝ) + (j:ℝ)/100000 * (p (i+1) : ℝ) := by
  unfold price
  by_cases hj : j=100000
  · rw [hj,show (100000*i+100000)/100000 = i+1 by omega,
        show (100000*i+100000)%100000 = 0 by omega]
    norm_num
  rw [show (100000*i+j)/100000 = i by omega,
      show (100000*i+j)%100000 = j by omega]

lemma cell (k : ℕ) (hk : k ≤ 4800000) :
    ∃ i j : ℕ, i < 48 ∧ j ≤ 100000 ∧ k = 100000*i+j := by
  by_cases ht : k=4800000
  · exact ⟨47,100000,by decide,le_rfl,by omega⟩
  exact ⟨k/100000,k%100000,by omega,by omega,by omega⟩

lemma variation (p : ℕ → ℕ)
    (hp : ∀ i : ℕ, i < 48 → p (i+1) ≤ p i + 400000 ∧ p i ≤ p (i+1) + 400000)
    (k : ℕ) (hk : k < 4800000) : |price p (k+1) - price p k| ≤ 4 := by
  let i := k/100000
  let j := k%100000
  have hi : i < 48 := by unfold i; omega
  have hj : j < 100000 := by unfold j; omega
  have e : k = 100000*i+j := by unfold i j; omega
  have u : (p (i+1) : ℝ) ≤ (p i : ℝ) + 400000 := by exact_mod_cast (hp i hi).1
  have v : (p i : ℝ) ≤ (p (i+1) : ℝ) + 400000 := by exact_mod_cast (hp i hi).2
  rw [e,Nat.add_assoc,formula p i (j+1) hj,formula p i j hj.le,Nat.cast_add,Nat.cast_one]
  apply abs_le.mpr
  constructor <;> linarith

def D (p : ℕ → ℕ) (i : ℕ) :=
  4*i*p i + max (p (i-1)-p i) (p i-p (min 48 (i+1)))

lemma allowance (p : ℕ → ℕ) (i : ℕ) (hi : i < 48) :
    let a := (i:ℝ)/48
    let b := ((i:ℝ)+1)/48
    let c := max 0 ((b-a)*((p i:ℝ)-(p (i+1):ℝ)))/4
    a*(p i:ℝ)+c ≤ (D p i:ℝ)/192 ∧
      b*(p (i+1):ℝ)+c ≤ (D p (i+1):ℝ)/192 := by
  let d := p i - p (i+1)
  have hd : (p i : ℝ) ≤ (p (i+1) : ℝ) + (d:ℝ) := by
    exact_mod_cast (show p i ≤ p (i+1)+d by unfold d; omega)
  have h1 : 4*i*p i + d ≤ D p i := by
    unfold D d
    rw [min_eq_right hi]
    exact Nat.add_le_add_left (le_max_right _ _) _
  have h2 : 4*(i+1)*p (i+1)+d ≤ D p (i+1) := by
    unfold D d
    rw [Nat.add_sub_cancel]
    exact Nat.add_le_add_left (le_max_left _ _) _
  have h3 : (4:ℝ)*i*p i + d ≤ D p i := by exact_mod_cast h1
  have h4 : (4:ℝ)*(i+1)*p (i+1) + d ≤ D p (i+1) := by exact_mod_cast h2
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  dsimp only
  rcases le_total 0 ((((i:ℝ)+1)/48-(i:ℝ)/48)*((p i:ℝ)-(p (i+1):ℝ))) with h|h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

lemma grid (w : ℕ → ℕ) (a i d q b : ℕ) (L R : ℝ)
    (ha : a ≤ 48) (hi : i ≤ 48)
    (later : ∀ u : ℕ, u ≤ 48 → (u:ℝ)/48 * L - R ≤ w u)
    (h : let u := a*(48-i)/48
         let v := a*(48-i)%48
         48^2*(4*b + q) ≥ a*d + 4*48*((48-v)*w u+v*w (min 48 (u+1)))) :
    (a:ℝ)/48 * ((d:ℝ)/192) + (a:ℝ)/48 * (1-(i:ℝ)/48) * L - R - (q:ℝ)/4 ≤ b := by
  let u := a*(48-i)/48
  let v := a*(48-i)%48
  let t := min 48 (u+1)
  have hmax : a*(48-i) ≤ 48*48 := Nat.mul_le_mul ha (Nat.sub_le _ _)
  have hu : u ≤ 48 := by unfold u; omega
  have hv : v < 48 := by unfold v; omega
  have he : (48-v)*u+v*t = a*(48-i) := by
    by_cases top : u=48
    · have z : v=0 := by unfold u at top; unfold v; omega
      rw [z,zero_mul]
      unfold u at *
      omega
    have e : t=u+1 := min_eq_right (by omega)
    rw [e,Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have hle : v*u ≤ 48*u := Nat.mul_le_mul_right _ hv.le
    have e' : 48*u+v = a*(48-i) := by unfold u v;omega
    omega
  have re : ((48:ℝ)-v)*u+(v:ℝ)*t = (a:ℝ)*(48-i) := by
    have hh := congrArg (fun x : ℕ => (x:ℝ)) he
    push_cast [Nat.cast_sub hv.le, Nat.cast_sub hi] at hh
    exact hh
  have hh : (a:ℝ)*d + 4*48*((48-(v:ℝ))*w u+(v:ℝ)*w t) ≤ (48:ℝ)^2*(4*b + q) := by
    change a*d + 4*48*((48-v)*w u+v*w t) ≤ 48^2*(4*b+q) at h
    have cast := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast [Nat.cast_sub hv.le] at cast
    norm_num
    exact cast
  have hv' : 0 ≤ (48:ℝ)-v := sub_nonneg.mpr (by exact_mod_cast hv.le)
  have ht := later t (min_le_left _ _)
  have hu' := later u hu
  linear_combination hh/9216 + ((48-(v:ℝ))/48)*hu' + ((v:ℝ)/48)*ht - (L/2304)*re

lemma one (p q w : ℕ → ℕ) (a b k : ℕ) (L R : ℝ)
    (ha : a ≤ 48) (hk : k ≤ 4800000)
    (later : ∀ u : ℕ, u ≤ 48 → (u:ℝ)/48 * L - R ≤ w u)
    (bound : ∀ i : ℕ, i ≤ 48 →
      let u := a*(48-i)/48
      let v := a*(48-i)%48
      48^2*(4*b + q i) ≥ a*D p i + 4*48*((48-v)*w u+v*w (min 48 (u+1)))) :
    (a:ℝ)/48 * ((k:ℝ)/4800000 * price p k + (1-(k:ℝ)/4800000)*L)
      - (price q k/4 + R) ≤ b := by
  obtain ⟨i,j,hi,hj,rfl⟩ := cell k hk
  have zero : 0 ≤ (j:ℝ)/100000 := by positivity
  have lim : (j:ℝ)/100000 ≤ 1 := by
    have h : (j:ℝ) ≤ 100000 := by exact_mod_cast hj
    linarith
  have h1 := grid w a i (D p i) (q i) b L R ha hi.le later (bound i hi.le)
  have h2 := grid w a (i+1) (D p (i+1)) (q (i+1)) b L R ha hi later (bound (i+1) hi)
  rw [Nat.cast_add, Nat.cast_one] at h2
  have H := condorcet_pruned_interpolate ((i:ℝ)/48) (((i:ℝ)+1)/48) (p i) (p (i+1))
    ((D p i:ℝ)/192) ((D p (i+1):ℝ)/192) ((q i:ℝ)/4) ((q (i+1):ℝ)/4)
    ((j:ℝ)/100000) ((a:ℝ)/48) L R b zero lim (by positivity)
    (allowance p i hi).1 (allowance p i hi).2 h1 h2
  dsimp only at H
  rw [formula p i j hj,formula q i j hj]
  push_cast
  linear_combination H

noncomputable def gate (p : ℕ → ℝ) (k : ℕ) (v : ℝ) :=
  (k:ℝ)/4800000 * p k + (1-(k:ℝ)/4800000)*v

lemma run (p q : ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (bound : ∀ r a i : ℕ, r < 4 → a ≤ 48 → i ≤ 48 →
      let u := a*(48-i)/48
      let v := a*(48-i)%48
      48^2*(4*w r a + q i) ≥ a*D p i + 4*48*((48-v)*w (r+1) u+v*w (r+1) (min 48 (u+1))))
    (x : List ℕ) (r : ℕ) (hlen : r + x.length ≤ 4)
    (hx : ∀ k ∈ x, k ≤ 4800000) (a : ℕ) (ha : a ≤ 48) :
    (a:ℝ)/48 * x.foldr (gate (price p)) 0 - (x.map (price q)).sum / 4 ≤ w r a := by
  induction x generalizing r a with
  | nil => simp
  | cons k x ih =>
    simp only [List.length_cons] at hlen
    have prev := ih (r+1) (by omega) (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    have step := one p q (w (r+1)) a (w r a) k (x.foldr (gate (price p)) 0)
      ((x.map (price q)).sum/4) ha (hx k (by simp)) prev
      (fun i hi => bound r a i (by omega) ha hi)
    simp only [List.foldr_cons,List.map_cons,List.sum_cons,gate]
    linear_combination step

end FoldCharge
open FoldCharge

theorem condorcet_four_singleton_prices :
    ∃ (p : ℕ → ℕ → ℝ) (c : ℕ → ℕ),
      (∀ k : ℕ, k ≤ 4800000 → p 0 k = 4800000 - k ∧ p 4 k = 0) ∧
      (∀ l : ℕ, l < 4 → p l 4800000 = 0 ∧
        ∀ k : ℕ, k < 4800000 → |p l (k+1) - p l k| ≤ 4) ∧
      c 0 + c 1 + c 2 + c 3 = 2494848 ∧
      (∀ l : ℕ, l < 4 → ∀ x : List ℕ, x.length ≤ 4 → (∀ k ∈ x, k ≤ 4800000) →
        x.foldr (fun (k : ℕ) (v : ℝ) => (k:ℝ)/4800000 * p l k + (1-(k:ℝ)/4800000)*v) 0 ≤
          (c l:ℝ) + (x.map (p (l+1))).sum / 4) := by
  obtain ⟨P,W,base,slopes,_,total,steps⟩ := condorcet_four_singleton_table
  refine ⟨fun l => price (P l), fun l => W l 0 48, ?_, ?_, total, ?_⟩
  · intro k hk
    obtain ⟨i,j,hi,hj,rfl⟩ := cell k hk
    dsimp only
    rw [formula (P 0) i j hj,formula (P 4) i j hj,
        (base i hi.le).1,(base (i+1) hi).1,(base i hi.le).2,(base (i+1) hi).2]
    push_cast [Nat.cast_sub hi.le,Nat.cast_sub hi,Nat.cast_sub (show i ≤ 47 by omega)]
    constructor <;> ring
  · intro l hl
    refine ⟨?_,variation _ (slopes l hl).2⟩
    norm_num [price,(slopes l hl).1]
  · intro l hl x hlen hx
    have h := run (P l) (P (l+1)) (W l) (fun r a i => steps l r a i hl)
      x 0 (by omega) hx 48 le_rfl
    change x.foldr (gate (price (P l))) 0 ≤ (W l 0 48:ℝ) + (x.map (price (P (l+1)))).sum/4
    norm_num at h
    linarith
