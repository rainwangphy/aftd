import AFTD.Prelude

/-!
# op_3013_post_jump_packing

Topic: automata   Node: 2ac2239d6994

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Limits of the post-jump ordinal clock toward op_3013_late_marker_cover. Experiments 86152 and 86154, backward.md.

For positive K and E=16K·4^m there is an indexed family of binary streams with excess in [E,2E) requiring at least m·4^m probes of the following kind. Take any first gate in a common initial range of 4K·2^m positions, wait for a chosen bit, jump any positive length, and use the same gate on the second visit, permitting any distinction of the two wait lengths. At any later gate require the target among the first K matches of either polarity. The stated necessary condition even allows skipping any set without K matches spaced by two. This is a restriction on the specified probe family only.
-/

namespace GateWidth.PulsePacking
set_option maxHeartbeats 1800000

def width (K m : ℕ) := 4*K*2^m
def scale (K m : ℕ) := 16*K*2^(2*m)

def pulse (K m e h z : ℕ) : Prop :=
  width K m ≤ z ∧ z%2=1 ∧ (z+8*K ≤ e ∨ e+h ≤ z)

structure Probe where
  A : ℕ
  W : ℕ
  δ : ℕ
  pol : Bool

def first (K m : ℕ) (g : Probe) := if g.pol then width K m + 1 else g.A
def returns (K m : ℕ) (g : Probe) := first K m g + g.δ

/-- First match on a scan starting at u. -/
def scan (F : ℕ → Prop) (u v : ℕ) :=
  u ≤ v ∧ F v ∧ ∀ x, u ≤ x → x < v → ¬F x

/-- A necessary condition for being among the first K matches, even
allowing all choices of the final polarity. No K occurrences spaced
two apart can be wholly skipped. -/
def permitted (F : ℕ → Prop) (K u T : ℕ) :=
  ∀ l, u ≤ l → l+2*K ≤ T+1 → (∀ j < K, F (l+2*j) ↔ F T) → False

/-- Ideal clocks choose an arbitrary disambiguation of the two waits,
subject only to different waiting times. The second match at R cannot
already be too late to reach the final gate W at time W+e. -/
def serves (K m e h : ℕ) (g : Probe) : Prop :=
  let B := pulse K m e h
  let F := fun z => (B z ↔ g.pol=true)
  g.A < width K m ∧ g.A < g.W ∧ 0 < g.δ ∧
    scan F g.A (first K m g) ∧
    ∃ R, scan F (returns K m g) R ∧ R-returns K m g ≠ first K m g-g.A ∧
      R ≤ g.A+e ∧ permitted B K (R+(g.W-g.A)) (g.W+e)

variable {m K e h i j : ℕ} {g : Probe}

lemma second (ok : serves K m e h g) (_kp : 0 < K)
    (_big : width K m + 16*K ≤ e) (hi : width K m ≤ h) :
    ∃ R, returns K m g ≤ R ∧ R ≤ returns K m g+1 ∧ R+8*K ≤ e+1 ∧
      permitted (pulse K m e h) K (R+(g.W-g.A)) (g.W+e) := by
  obtain ⟨small,_,pos,_,R,⟨low,yes,prior⟩,diff,top,last⟩ := ok
  refine ⟨R,low,?_,?_,last⟩
  · by_cases b : g.pol=true
    · have y : pulse K m e h R := yes.mpr b
      have l : width K m < returns K m g := by
        unfold returns first
        rw [if_pos b]; omega
      unfold pulse at y
      by_contra! far
      let q := returns K m g + (1-returns K m g%2)
      have q1 : returns K m g ≤ q ∧ q < R ∧ q%2=1 := by unfold q; omega
      exact prior q q1.1 q1.2.1 ⟨fun _ => b,fun _ => ⟨by omega,q1.2.2,by omega⟩⟩
    · by_contra! far
      let q := returns K m g + (returns K m g%2)
      have q1 : returns K m g ≤ q ∧ q < R ∧ q%2=0 := by unfold q; omega
      exact prior q q1.1 q1.2.1 ⟨fun h => False.elim (by unfold pulse at h; omega),
        fun h => False.elim (b h)⟩
  · by_cases b : g.pol=true
    · have y : pulse K m e h R := yes.mpr b
      unfold pulse at y
      omega
    · have p : first K m g=g.A := if_neg b
      have no : pulse K m e h (R-1) := by
        by_contra bad
        exact prior (R-1) (by omega) (by omega) ⟨fun x => False.elim (bad x),
          fun x => False.elim (b x)⟩
      unfold pulse at no
      omega

lemma bounds (ok : serves K m e h g) (kp : 0 < K)
    (big : width K m + 16*K ≤ e) (hi : width K m ≤ h) :
    h ≤ g.W ∧ g.W < h+2*K ∧ returns K m g ≤ e ∧
      e < returns K m g+g.W+10*K+2 := by
  obtain ⟨R,low,high,earlier,last⟩ := second ok kp big hi
  have aw := ok.2.1
  have pulseT : pulse K m e h (g.W+e) := by
    by_contra miss
    let l := g.W+e-2*K+(g.W+e)%2
    have pl : g.W+e-2*K ≤ l ∧ l ≤ g.W+e-2*K+1 ∧ l%2=0 := by unfold l; omega
    apply last l (by omega) (by omega)
    intro u hu
    unfold pulse at *
    omega
  have hit := pulseT
  unfold pulse at hit
  have upper : g.W < h+2*K := by
    by_contra! too
    apply last (g.W+e-2*K) (by omega) (by omega)
    intro u hu
    exact ⟨fun _ => pulseT,fun _ => ⟨by omega,by omega,by omega⟩⟩
  refine ⟨by omega,upper,by omega,?_⟩
  by_contra! far
  let l := e-10*K+(1-e%2)
  have pl : e-10*K ≤ l ∧ l ≤ e-10*K+1 ∧ l%2=1 := by unfold l; omega
  apply last l (by omega) (by omega)
  intro u hu
  exact ⟨fun _ => pulseT,fun _ => ⟨by omega,by omega,by omega⟩⟩

abbrev Index (m : ℕ) := (i : Fin m) × Fin (2^(m+i.val)) × Fin (2^(m-i.val))

def unit (K m i : ℕ) := 4*K*2^(m+i)
def age (K m : ℕ) (a : Index m) := unit K m a.1.val+4*K*a.2.1.val
def excess (K m : ℕ) (a : Index m) := scale K m + 4*unit K m a.1.val*a.2.2.val

lemma num : Fintype.card (Index m) = m*2^(2*m) := by
  simp only [Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  have mul (x : Fin m) : 2^(m+x.val)*2^(m-x.val)=2^(2*m) := by
    rw [← pow_add,show m+x.val+(m-x.val)=2*m by omega]
  simp [mul]

lemma grow (K m : ℕ) (le : i ≤ j) : unit K m i ≤ unit K m j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

lemma reserve (_kp : 0 < K) (mp : 0 < m) :
    width K m+16*K ≤ scale K m := by
  have h : 2 ≤ 2^m := Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ m by omega)
  have l : 2^m ≤ 2^(2*m) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have a := Nat.mul_le_mul_left K h
  have b := Nat.mul_le_mul_left K l
  unfold width scale
  ring_nf at *
  omega

lemma box (kp : 0 < K) (a : Index m) :
    width K m ≤ unit K m a.1.val ∧ unit K m a.1.val ≤ age K m a ∧
    age K m a + 4*K ≤ 2*unit K m a.1.val ∧ 8*K ≤ unit K m a.1.val ∧
    scale K m ≤ excess K m a ∧ excess K m a < 2*scale K m := by
  have h0 : width K m ≤ unit K m a.1.val := by
    simpa [unit,width] using grow K m (Nat.zero_le a.1.val)
  have h1 : 2 ≤ 2^m := Nat.pow_le_pow_right Nat.zero_lt_two (by have := a.1.isLt; omega : 1 ≤ m)
  have h2 := Nat.mul_le_mul_left (4*K) h1
  have h3 := Nat.mul_le_mul_left (4*K) a.2.1.isLt
  have h4 : 4*unit K m a.1.val*a.2.2.val < scale K m := by
    have mul : 4*unit K m a.1.val*2^(m-a.1.val)=scale K m := by
      unfold unit scale
      rw [← Nat.mul_assoc, Nat.mul_assoc (4*(4*K)),← pow_add,
        show m+a.1.val+(m-a.1.val)=2*m by omega]
      ring
    rw [← mul]
    exact Nat.mul_lt_mul_of_pos_left a.2.2.isLt (by unfold unit; positivity)
  unfold age excess
  unfold width at h0
  refine ⟨h0,by omega,?_,by omega,by omega,by omega⟩
  unfold unit
  rw [Nat.mul_succ] at h3
  omega

lemma distinct (kp : 0 < K) {a b : Index m}
    (ok1 : serves K m (excess K m a) (age K m a) g)
    (ok2 : serves K m (excess K m b) (age K m b) g) : a=b := by
  have bound (x : Index m) (ok : serves K m (excess K m x) (age K m x) g) :=
    bounds ok kp (le_trans (reserve kp (by have := x.1.isLt; omega)) (box kp x).2.2.2.2.1)
      ((box kp x).1.trans (box kp x).2.1)
  have lo (x y : Index m) (xx : serves K m (excess K m x) (age K m x) g)
      (yy : serves K m (excess K m y) (age K m y) g) : y.1.val ≤ x.1.val := by
    by_contra! lt
    have gu := grow K m (show x.1.val+1 ≤ y.1.val by omega)
    rw [show unit K m (x.1.val+1) = 2*unit K m x.1.val by
      unfold unit; rw [← Nat.add_assoc,pow_succ]; ring] at gu
    have := box kp x
    have := box kp y
    have := bound x xx
    have := bound y yy
    omega
  have eq : a.1.val=b.1.val := le_antisymm (lo b a ok2 ok1) (lo a b ok1 ok2)
  have h₁ := bound a ok1
  have h₂ := bound b ok2
  have z := box kp a
  have y := box kp b
  rcases a with ⟨i,x,u⟩
  rcases b with ⟨j,v,w⟩
  dsimp only at eq
  have : j=i := Fin.ext eq.symm
  subst j
  dsimp only [age,excess] at h₁ h₂ z y
  have same {s t L : ℕ} (_lp : 0 < L) (st : L*s < L*t+L) (ts : L*t < L*s+L) : s=t := by
    rw [← Nat.mul_succ] at st ts
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left st))
      (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ts))
  have eqx : x=v := Fin.ext (same (show 0 < 4*K by omega) (by omega) (by omega))
  have equ : u=w := Fin.ext (same (show 0 < 4*unit K m i.val by omega) (by omega) (by omega))
  rw [eqx,equ]

end GateWidth.PulsePacking

open GateWidth.PulsePacking in
theorem op_3013_post_jump_packing (m K : ℕ) (kp : 0 < K) :
    (∀ a : Index m, scale K m ≤ excess K m a ∧ excess K m a < 2*scale K m ∧
      width K m ≤ age K m a) ∧
    ∀ S : Finset Probe, (∀ a : Index m, ∃ g ∈ S, serves K m (excess K m a) (age K m a) g) →
      m*2^(2*m) ≤ S.card := by
  constructor
  · intro a
    have := box kp a
    omega
  intro S cover
  choose g h ok using cover
  let emb : Index m → ↥S := fun i => ⟨g i,h i⟩
  have inj : Function.Injective emb := by
    intro i j eq
    have same : g i=g j := congrArg Subtype.val eq
    exact distinct kp (ok i) (same.symm ▸ ok j)
  rw [← num]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb inj
