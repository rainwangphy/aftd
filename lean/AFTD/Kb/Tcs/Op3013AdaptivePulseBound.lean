import AFTD.Prelude

/-!
# op_3013_adaptive_pulse_bound

Topic: automata   Node: 3b9b729e40df

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. IN-3219, adaptive.md. Single-site shared waits toward op_3013_late_marker_cover. Experiments 86878 and 86923.

Let any gate have at most c states including its stopped states, arbitrary transitions on blanks and each of a finite nonempty set of marks. Pay a reward in [0,1] at release depending on the number of pulse allowances left from n. A pulse when none are left kills an active path. Draw a letters with pulse rate p then b letters with rate q. Each pulse uses an independent uniform mark. The expected reward, computed by iterating the one-letter kernel, is at most the reward in a rate-independent blank-cycle reference process plus 4c(p+q+a p²+b q²). The reference process samples a uniform phase in the eventual blank cycle before each mark. A stopped gate pays without consuming another allowance.
-/

namespace GateWidth.Orbit

structure Clock (σ : Type) (α : Type) where
  blank : σ → σ
  pulse : σ → α → σ
  stop : σ → Bool
  frozen : ∀ x, stop x = true → blank x = x

lemma cycle {σ : Type} [Fintype σ] (f : σ → σ) (x : σ) {c : ℕ}
    (hc : Fintype.card σ ≤ c) :
    ∃ p, 0 < p ∧ p ≤ c ∧ ∀ i j, c ≤ i → c ≤ j → i%p=j%p →
      (f^[i]) x=(f^[j]) x := by
  have hit : ∃ a b : ℕ, a < b ∧ b ≤ c ∧ (f^[a]) x = (f^[b]) x := by
    by_contra no
    let u : Fin (c+1) → σ := fun i => (f^[i.val]) x
    have inj : Function.Injective u := by
      intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt | same | gt
      · exact False.elim (no ⟨i.val,j.val,lt,Nat.le_of_lt_succ j.isLt,eq⟩)
      · exact same
      · exact False.elim (no ⟨j.val,i.val,gt,Nat.le_of_lt_succ i.isLt,eq.symm⟩)
    have card := Fintype.card_le_of_injective u inj
    rw [Fintype.card_fin] at card
    omega
  obtain ⟨a,b,lt,bc,eq⟩ := hit
  let p := b-a
  have fixed (i : ℕ) (ci : c ≤ i) : (f^[p]) ((f^[i]) x) = (f^[i]) x := by
    calc
      _ = (f^[p+i]) x := (Function.iterate_add_apply f p i x).symm
      _ = (f^[(i-a)+b]) x := by rw [show p+i = (i-a)+b by unfold p; omega]
      _ = (f^[i-a]) ((f^[b]) x) := Function.iterate_add_apply f _ _ _
      _ = (f^[i-a]) ((f^[a]) x) := by rw [eq]
      _ = (f^[(i-a)+a]) x := (Function.iterate_add_apply f _ _ _).symm
      _ = (f^[i]) x := by rw [Nat.sub_add_cancel (show a ≤ i by omega)]
  have rep (i k : ℕ) (ci : c ≤ i) : (f^[i+p*k]) x = (f^[i]) x := by
    rw [Nat.add_comm i, Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed (fixed i ci) k
  refine ⟨p,by unfold p; omega,by unfold p; omega,?_⟩
  intro i j ci cj residue
  have align : i+p*(j/p) = j+p*(i/p) := by
    have hi := Nat.mod_add_div i p
    have hj := Nat.mod_add_div j p
    omega
  calc
    _ = (f^[i+p*(j/p)]) x := (rep i (j/p) ci).symm
    _ = (f^[j+p*(i/p)]) x := by rw [align]
    _ = _ := rep j (i/p) cj

lemma finiteBlank {σ α : Type} [Fintype σ] (g : Clock σ α) (x : σ) {c n : ℕ}
    (hc : Fintype.card σ ≤ c) (hn : c ≤ n)
    (stop : g.stop ((g.blank^[n]) x) = true) :
    g.stop ((g.blank^[c]) x) = true := by
  obtain ⟨p,hp,_,period⟩ := cycle g.blank x hc
  have late : n ≤ c+p*n := by
    have := Nat.mul_le_mul_right n (show 1 ≤ p by omega)
    omega
  have same := period c (c+p*n) le_rfl (hn.trans late)
    (by rw [Nat.add_mul_mod_self_left])
  rw [same, show c+p*n = (c+p*n-n)+n by omega, Function.iterate_add_apply,
    Function.iterate_fixed (g.frozen _ stop)]
  exact stop

end GateWidth.Orbit
namespace GateWidth.Orbit

noncomputable def mean (n : ℕ) (f : ℕ → ℝ) :=
  (∑ k ∈ Finset.range n, f k) / n

noncomputable def view {σ : Type} (c : ℕ) (f : σ → σ) (v : σ → ℝ) (x : σ) :=
  mean c.factorial (fun k => v ((f^[c+k]) x))

lemma view_step {σ : Type} [Fintype σ] {c : ℕ} (hc : Fintype.card σ ≤ c)
    (f : σ → σ) (v : σ → ℝ) (x : σ) : view c f v (f x) = view c f v x := by
  obtain ⟨p,hp,pc,per⟩ := cycle f x hc
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hp pc
  have loop : (f^[c+c.factorial]) x = (f^[c]) x := by
    refine per _ _ (by omega) le_rfl ?_
    rw [hm, Nat.add_mul_mod_self_left]
  let u (i : ℕ) := v ((f^[c+i]) x)
  have endEq : u c.factorial = u 0 := by
    unfold u
    rw [loop, Nat.add_zero]
  have both := (Finset.sum_range_succ' u c.factorial).symm.trans
    (Finset.sum_range_succ u c.factorial)
  rw [endEq] at both
  have shift : (∑ k ∈ Finset.range c.factorial, u (k+1)) =
      ∑ k ∈ Finset.range c.factorial, u k := add_right_cancel both
  unfold view mean
  apply congrArg (fun z : ℝ => z / c.factorial)
  refine Eq.trans ?_ shift
  apply Finset.sum_congr rfl
  intro k _
  unfold u
  rw [← Nat.add_assoc]; rfl

private lemma orbitAbsSum (a : ℕ → ℝ) (bound : ∀ i, |a i| ≤ 1) (n : ℕ) :
    |∑ i ∈ Finset.range n, a i| ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

private lemma orbitRemainder (a : ℕ → ℝ) {c p : ℕ} (hp : 0 < p) (pc : p ≤ c)
    (per : ∀ m i, a (p*m+i) = a i) (bound : ∀ i, |a i| ≤ 1)
    (vanish : (∑ k ∈ Finset.range c.factorial, a k) = 0) (j : ℕ) :
    |∑ k ∈ Finset.range j, a k| ≤ (c : ℝ) := by
  have split (m n : ℕ) : (∑ k ∈ Finset.range (p*m+n), a k) =
      (∑ k ∈ Finset.range (p*m), a k) + ∑ k ∈ Finset.range n, a k := by
    rw [Finset.sum_range_add]
    simp only [per]
  have mul (m : ℕ) : (∑ k ∈ Finset.range (p*m), a k) =
      (m : ℝ) * ∑ k ∈ Finset.range p, a k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, split, ih, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨t,ht⟩ := Nat.dvd_factorial hp pc
  have tp : t ≠ 0 := by
    intro he
    have pos := Nat.factorial_pos c
    rw [ht, he, Nat.mul_zero] at pos
    omega
  rw [ht, mul] at vanish
  have z := (mul_eq_zero.mp vanish).resolve_left (by exact_mod_cast tp)
  have dec : p*(j/p)+j%p = j := by rw [Nat.add_comm, Nat.mod_add_div]
  have last := split (j/p) (j%p)
  rw [dec, mul, z, mul_zero, zero_add] at last
  rw [last]
  exact (orbitAbsSum a bound _).trans
    (by exact_mod_cast (Nat.mod_lt j hp).le.trans pc)

lemma correction {σ : Type} [Fintype σ] {c : ℕ} (hc : Fintype.card σ ≤ c)
    (f : σ → σ) (v : σ → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    ∃ w : σ → ℝ, (∀ x, |w x| ≤ 2*(c:ℝ)) ∧
      ∀ x, w x - w (f x) = v x - view c f v x := by
  have pos : (0 : ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  let a (x : σ) (i : ℕ) := v ((f^[i]) x) - view c f v x
  let s (x : σ) (j : ℕ) := ∑ i ∈ Finset.range (c+j), a x i
  have zero (x : σ) : (∑ k ∈ Finset.range c.factorial, a x (c+k)) = 0 := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold view mean
    rw [mul_div_cancel₀ _ pos.ne', sub_self]
  have bound (x : σ) (i : ℕ) : |a x i| ≤ 1 := by
    have lower : 0 ≤ view c f v x := by
      unfold view mean
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => (hv _).1)) pos.le
    have upper : view c f v x ≤ 1 := by
      unfold view mean
      apply (div_le_iff₀ pos).mpr
      calc
        _ ≤ ∑ _k ∈ Finset.range c.factorial, (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => (hv _).2)
        _ = _ := by simp
    have h := hv ((f^[i]) x)
    unfold a
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have size (x : σ) (j : ℕ) : |s x j| ≤ 2*(c : ℝ) := by
    obtain ⟨p,hp,pc,per⟩ := cycle f x hc
    have step (m i : ℕ) : a x (c+(p*m+i)) = a x (c+i) := by
      have same : (f^[c+(p*m+i)]) x = (f^[c+i]) x := by
        refine per _ _ (by omega) (by omega) ?_
        rw [show c+(p*m+i) = c+i+p*m by omega, Nat.add_mul_mod_self_left]
      unfold a
      rw [same]
    have rem := orbitRemainder (fun i => a x (c+i)) hp pc step
      (fun i => bound x (c+i)) (zero x) j
    unfold s
    rw [Finset.sum_range_add]
    exact (abs_add_le _ _).trans ((add_le_add (orbitAbsSum _ (bound x) c) rem).trans
      (by rw [two_mul]))
  refine ⟨fun x => mean c.factorial (s x), ?_, ?_⟩
  · intro x
    change |mean c.factorial (s x)| ≤ _
    rw [mean, abs_div, abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ ∑ k ∈ Finset.range c.factorial, |s x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range c.factorial, 2*(c : ℝ) :=
        Finset.sum_le_sum (fun k _ => size x k)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  · intro x
    have first (k : ℕ) : a (f x) k = a x (k+1) := by
      unfold a
      rw [view_step hc f v x]; rfl
    have diff (j : ℕ) : s x j - s (f x) j = a x 0 - a x (c+j) := by
      unfold s
      rw [← Finset.sum_sub_distrib]
      simp only [first]
      exact Finset.sum_range_sub' (a x) (c+j)
    change mean c.factorial (s x) - mean c.factorial (s (f x)) = a x 0
    unfold mean
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [diff, Finset.sum_sub_distrib, zero x, sub_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    exact (div_eq_iff pos.ne').mpr (mul_comm _ _)

end GateWidth.Orbit
namespace GateWidth.Orbit
noncomputable section
open Finset
set_option maxHeartbeats 1200000
variable {σ α : Type} [Fintype σ] [Fintype α] [Nonempty α]
variable {c : ℕ}

omit [Fintype σ] in
lemma constView (c : ℕ) (f : σ → σ) (x : σ) {v : σ → ℝ} (h : f x = x) :
    view c f v x = v x := by
  have z : (c.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos c).ne'
  simp only [view, mean, Function.iterate_fixed h, sum_const, card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ z

omit [Fintype σ] in
lemma viewLE (c : ℕ) (f : σ → σ) (x : σ) {v : σ → ℝ} {b : ℝ} (h : ∀ z, v z ≤ b) :
    view c f v x ≤ b := by
  have z : 0 < (c.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos c
  unfold view mean
  rw [div_le_iff₀ z]
  exact (sum_le_sum (fun i (_ : i ∈ range c.factorial) => h ((f^[c+i]) x))).trans
    (by simp [mul_comm])

omit [Fintype σ] in
lemma viewGE (c : ℕ) (f : σ → σ) (x : σ) {v : σ → ℝ} {b : ℝ} (h : ∀ z, b ≤ v z) :
    b ≤ view c f v x := by
  have z : 0 < (c.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos c
  unfold view mean
  rw [le_div_iff₀ z]
  exact le_trans (by simp [mul_comm])
    (sum_le_sum (fun i (_ : i ∈ range c.factorial) => h ((f^[c+i]) x)))

def draw (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

lemma drawLE {f : α → ℝ} {b : ℝ} (h : ∀ a, f a ≤ b) : draw f ≤ b := by
  have z : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [draw,div_le_iff₀ z]
  exact (sum_le_sum (fun i (_ : i ∈ univ) => h i)).trans (by simp [mul_comm])

lemma drawGE {f : α → ℝ} {b : ℝ} (h : ∀ a, b ≤ f a) : b ≤ draw f := by
  have z : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [draw,le_div_iff₀ z]
  exact le_trans (by simp [mul_comm]) (sum_le_sum (fun i (_ : i ∈ univ) => h i))

lemma drawDiff {f g : α → ℝ} {b : ℝ} (h : ∀ a, f a ≤ g a+b) : draw f ≤ draw g+b := by
  have t := drawLE (f:=fun i => f i - g i) (b:=b) (fun i => sub_le_iff_le_add'.mpr (h i))
  rw [draw,sum_sub_distrib,sub_div] at t
  exact sub_le_iff_le_add'.mp t

namespace Clock
variable (g : Clock σ α) (r : ℕ → ℝ)

/-- The argument n is the number of pulses still allowed. A pulse after the
last allowance kills a path that has not already stopped. -/
def feed (w : ℝ) (v : σ → ℝ) (x : σ) :=
  if g.stop x then w else draw fun a => v (g.pulse x a)

def before (V : ℕ → σ → ℝ) : ℕ → σ → ℝ
  | 0 => fun _ => 0
  | n+1 => V n

/-- On a blank cycle, sample a uniformly distributed phase before taking
the next pulse. Stopped states are fixed under the blank transition. -/
def ref (c : ℕ) : ℕ → σ → ℝ
  | 0 => view c g.blank (g.feed (r 0) (fun _ => 0))
  | n+1 => view c g.blank (g.feed (r (n+1)) (ref c n))

def offer (v : ℕ → σ → ℝ) (n : ℕ) := g.feed (r n) (before v n)

omit [Fintype σ] [Nonempty α] in
lemma viewRef (c n : ℕ) : g.ref r c n = view c g.blank (g.offer r (g.ref r c) n) := by
  cases n <;> rw [ref] <;> rfl

omit [Nonempty α] in
lemma hold (hc : Fintype.card σ ≤ c) (n : ℕ) (x : σ) :
    g.ref r c n (g.blank x) = g.ref r c n x := by
  rw [g.viewRef r c n]
  exact view_step hc _ _ _

omit [Fintype σ] [Nonempty α] in
lemma paid (c n : ℕ) (x : σ) (endState : g.stop x = true) :
    g.ref r c n x = r n := by
  rw [g.viewRef r c n,constView c g.blank x (g.frozen x endState)]
  simp [offer,feed,endState]

omit [Fintype σ] in
lemma unitFeed {w : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) {v : σ → ℝ}
    (h : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (x : σ) :
    0 ≤ g.feed w v x ∧ g.feed w v x ≤ 1 := by
  unfold feed
  split
  · exact hw
  exact ⟨drawGE (fun _ => (h _).1),drawLE (fun _ => (h _).2)⟩

omit [Fintype σ] in
lemma unitRef (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (c n : ℕ) (x : σ) :
    0 ≤ g.ref r c n x ∧ g.ref r c n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rw [ref]
    have u := g.unitFeed (hr 0) (v:=fun _ => 0) (fun _ => by norm_num)
    exact ⟨viewGE _ _ _ (fun z => (u z).1),viewLE _ _ _ (fun z => (u z).2)⟩
  | succ n ih =>
    rw [ref]
    have u := g.unitFeed (hr (n+1)) ih
    exact ⟨viewGE _ _ _ (fun z => (u z).1),viewLE _ _ _ (fun z => (u z).2)⟩

omit [Fintype σ] in
lemma unitOffer (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (c n : ℕ) (x : σ) :
    0 ≤ g.offer r (g.ref r c) n x ∧ g.offer r (g.ref r c) n x ≤ 1 := by
  apply g.unitFeed (hr n)
  cases n with
  | zero => simp [before]
  | succ n => exact g.unitRef r hr c n

omit [Fintype σ] in
lemma partition {ι : Type} [Fintype ι] (u : ι → ℕ → ℝ)
    (h : ∀ n, ∑ i, u i n ≤ 1) (c n : ℕ) (x : σ) :
    ∑ i, g.ref (u i) c n x ≤ 1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have step (z : σ) : ∑ i, g.offer (u i) (g.ref (u i) c) n z ≤ 1 := by
      by_cases stopped : g.stop z = true
      · simpa [offer,feed,stopped] using h n
      simp only [offer,feed,if_neg stopped,draw,← sum_div]
      rw [sum_comm]
      apply drawLE (f:=fun a => ∑ i, before (g.ref (u i) c) n (g.pulse z a))
      intro a
      cases n with
      | zero => simp [before]
      | succ n => exact ih n (by omega) _
    have eq (i : ι) : g.ref (u i) c n x = view c g.blank (g.offer (u i) (g.ref (u i) c) n) x :=
      congrFun (g.viewRef _ _ _) x
    rw [sum_congr rfl (fun i _ => eq i)]
    unfold view mean
    rw [← sum_div,sum_comm]
    exact viewLE c g.blank x (v:=fun z => ∑ i, g.offer (u i) (g.ref (u i) c) n z) step

/-- At rate p a step either takes the blank transition or reads a uniform pulse. -/
def kernel (p : ℝ) (v : ℕ → σ → ℝ) (n : ℕ) (x : σ) :=
  (1-p) * v n (g.blank x) + p * g.offer r v n x

def reward (n : ℕ) (x : σ) := if g.stop x then r n else 0

omit [Fintype σ] in
lemma compareOffer {v z : ℕ → σ → ℝ} {B : ℝ} (bp : 0 ≤ B)
    (h : ∀ n x, v n x ≤ z n x + B) (n : ℕ) (x : σ) :
    g.offer r v n x ≤ g.offer r z n x + B := by
  unfold offer feed
  split
  · linarith
  apply drawDiff
  intro a
  cases n with
  | zero => simp [before,bp]
  | succ n => exact h n _

lemma compensation (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (hc : Fintype.card σ ≤ c) :
    ∃ w : ℕ → σ → ℝ, (∀ n x, |w n x| ≤ 2*(c:ℝ)) ∧
      ∀ n x, w n x - w n (g.blank x) =
        g.offer r (g.ref r c) n x - g.ref r c n x := by
  choose w b e using fun n =>
    correction hc g.blank (g.offer r (g.ref r c) n) (g.unitOffer r hr c n)
  exact ⟨w,b,fun n x => by rw [e n x,← g.viewRef r c n]⟩

lemma block (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1) (hc : Fintype.card σ ≤ c)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (h : ℕ) {v : ℕ → σ → ℝ} {B : ℝ} (bp : 0 ≤ B)
    (initial : ∀ n x, v n x ≤ g.ref r c n x+B) (n : ℕ) (x : σ) :
    ((g.kernel r p)^[h] v) n x ≤ g.ref r c n x + (B+4*(c:ℝ)*(p+h*p^2)) := by
  obtain ⟨w,bw,rel⟩ := g.compensation r hr hc
  have inv (i : ℕ) (k : ℕ) (y : σ) :
      ((g.kernel r p)^[i] v) k y ≤ g.ref r c k y + p*w k y +
        (B+2*c*p+4*c*i*p^2) := by
    induction i generalizing k y with
    | zero =>
      simp only [Function.iterate_zero_apply,Nat.cast_zero,mul_zero,zero_mul]
      have q := mul_le_mul_of_nonneg_left (abs_le.mp (bw k y)).1 lo
      linarith [initial k y]
    | succ i ih =>
      rw [Function.iterate_succ_apply',kernel]
      have unif (j : ℕ) (a : σ) : ((g.kernel r p)^[i] v) j a ≤ g.ref r c j a +
          (B+4*c*p+4*c*i*p^2) := by
        have q := mul_le_mul_of_nonneg_left (abs_le.mp (bw j a)).2 lo
        linarith [ih j a]
      have M := g.compareOffer r (z:=g.ref r c) (B:=B+4*c*p+4*c*i*p^2) (by positivity) unif k y
      have Q := ih k (g.blank y)
      rw [g.hold r hc] at Q
      have left := mul_le_mul_of_nonneg_left Q (show 0 ≤ 1-p by linarith)
      have right := mul_le_mul_of_nonneg_left M lo
      have neg := mul_le_mul_of_nonneg_left (abs_le.mp (bw k (g.blank y))).1 (sq_nonneg p)
      have correction' := congrArg (fun z : ℝ => p*z) (rel k y)
      push_cast
      linarith only [correction',left,right,neg]
  have q := mul_le_mul_of_nonneg_left (abs_le.mp (bw n x)).2 lo
  linarith [inv h n x]

end Clock
end
end GateWidth.Orbit

open GateWidth.Orbit in
theorem op_3013_adaptive_pulse_bound {σ α : Type} [Fintype σ] [Fintype α] [Nonempty α]
    (g : Clock σ α) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n ≤ 1)
    (c : ℕ) (hc : Fintype.card σ ≤ c) (p q : ℝ) (p₀ : 0 ≤ p) (p₁ : p ≤ 1)
    (q₀ : 0 ≤ q) (q₁ : q ≤ 1) (a b n : ℕ) (x : σ) :
    ((g.kernel r p)^[a] ((g.kernel r q)^[b] (g.reward r))) n x ≤
      g.ref r c n x + 4*c*(p+q + a*p^2 + b*q^2) := by
  have h (j : ℕ) (y : σ) : g.reward r j y ≤ g.ref r c j y+0 := by
    unfold Clock.reward
    split
    · rw [g.paid r c j y (by assumption)]; simp
    simp only [add_zero]
    exact (g.unitRef r hr c j y).1
  have first := g.block r hr hc q₀ q₁ b (B:=0) le_rfl h
  have second := g.block r hr hc p₀ p₁ a (B:=0+4*(c:ℝ)*(q+b*q^2)) (by positivity) first n x
  linarith
