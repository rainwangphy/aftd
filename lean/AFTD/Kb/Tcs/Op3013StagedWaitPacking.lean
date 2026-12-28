import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013PostJumpPacking

/-!
# op_3013_staged_wait_packing

Topic: automata   Node: 6fabdb0829d2

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiments 87284, 87286 and 87287. Extends the pulse packing of op_3013_post_jump_packing to arbitrary later binary wait profiles by using a single isolated pulse.

For E=32 times 4^m, a family of abstract binary streams with target delays in [E,2E) needs at least m times 4^m clocks of the following kind. Start at any A below 4 times 2^m, search for a prescribed bit, jump any positive distance and search for that bit again, requiring only that the two waits be distinguishable by length. Through any chosen endpoint W allow an arbitrary fixed binary release predicate at every subsequent site. This concerns the specified local timing model.
-/

namespace GateWidth.Staged
open PulsePacking
set_option maxHeartbeats 2000000

def mark (m e h z : ℕ) : Prop :=
  (width 1 m ≤ z ∧ z%2=1 ∧ z+8 ≤ e) ∨ z=e+h

structure Design extends Probe where
  accept : ℕ → Prop → Prop

def run (m e h : ℕ) (g : Design) : Prop :=
  let B := mark m e h
  let F := fun z => (B z ↔ g.pol=true)
  let u := returns 1 m g.toProbe
  g.A < width 1 m ∧ g.A ≤ g.W ∧ 0 < g.δ ∧
    scan F g.A (first 1 m g.toProbe) ∧
    ∃ l : ℕ → ℕ, scan F u (g.A+l g.A) ∧
      g.A+l g.A-u ≠ first 1 m g.toProbe-g.A ∧
      (∀ i, g.A < i → i ≤ g.W →
        scan (fun z => g.accept i (B z)) (i+l (i-1)) (i+l i)) ∧
      l g.W=e

variable {m e h : ℕ} {g : Design}

lemma tests (u z : ℕ) (p : Prop → Prop) (sc : scan (fun q => p (mark m e h q)) u z)
    (v : ℕ) (lower : u ≤ v) (wide : width 1 m ≤ v) (top : v+9 ≤ e) : z ≤ v+1 := by
  obtain ⟨_,yes,no⟩ := sc
  by_contra! far
  by_cases hit : mark m e h z
  · let q := v + (1-v%2)
    have hit' : mark m e h q := Or.inl (by unfold q; omega)
    have bad := no q (by unfold q; omega) (by unfold q; omega)
    simp only [hit,hit'] at yes bad
    exact bad yes
  let q := v + v%2
  have miss : ¬ mark m e h q := by unfold mark q; omega
  have bad := no q (by unfold q; omega) (by unfold q; omega)
  simp only [hit,miss] at yes bad
  exact bad yes

lemma signature (ok : run m e h g) (big : width 1 m+16 ≤ e) (hi : width 1 m ≤ h) :
    (¬g.accept h False ∧ (∀ i, h < i → i ≤ g.W → g.accept i False) ∧ h ≤ g.W) ∧
    g.δ ≤ e ∧ e < g.δ + width 1 m + 2*h + 10 := by
  obtain ⟨small,aw,pos,_,l,⟨above,pol,pre⟩,diff,steps,finish⟩ := ok
  have ha : g.A < h := by omega
  have jump : g.δ ≤ l g.A := by
    unfold returns first at above
    split at above <;> omega
  have ordered (i j : ℕ) (lo : g.A ≤ i) (order : i ≤ j) (up : j ≤ g.W) : l i ≤ l j := by
    induction j,order using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have z := (steps (j+1) (by omega) up).1
      rw [Nat.add_sub_cancel] at z
      exact le_trans (ih (by omega)) (Nat.le_of_add_le_add_left z)
  have cap (i : ℕ) (lo : g.A ≤ i) (up : i ≤ g.W) : l i ≤ e :=
    (ordered i g.W lo up le_rfl).trans finish.le
  have start : l g.A+2 ≤ e := by
    have la := cap g.A le_rfl aw
    by_cases b : g.pol=true
    · have p : mark m e h (g.A+l g.A) := pol.mpr b
      unfold mark at p
      omega
    have f : first 1 m g.toProbe=g.A := if_neg b
    rw [f] at diff
    have z : mark m e h (g.A+l g.A-1) := by
      by_contra no
      exact pre _ (by omega) (by omega) ⟨fun yes => False.elim (no yes), fun y => False.elim (b y)⟩
    unfold mark at z
    omega
  have exclude (i z : ℕ) (lo : g.A < i) (up : i ≤ g.W) (a : i+l (i-1) ≤ z)
      (b : z < i+l i) (neg : ¬mark m e h z) (miss : ¬mark m e h (i+l i)) : False := by
    obtain ⟨_,yes,no⟩ := steps i lo up
    have bad := no z a b
    simp only [neg,miss] at yes bad
    exact bad yes
  have untilH (i : ℕ) (lo : g.A ≤ i) (up : i ≤ g.W) (ih : i < h) : l i+2 ≤ e := by
    induction i,lo using Nat.le_induction with
    | base => exact start
    | succ i ai ind =>
      have old := ind (by omega) (by omega)
      have ce := cap (i+1) (by omega) up
      by_contra! high
      exact exclude (i+1) (i+e-1) (by omega) up (by rw [Nat.add_sub_cancel]; omega)
        (by omega) (by unfold mark; omega) (by unfold mark; omega)
  have hw : h ≤ g.W := by
    by_contra! lt
    have := untilH _ aw le_rfl lt
    omega
  have old := untilH (h-1) (by omega) (by omega) (by omega)
  have lh : l h=e := by
    have ch := cap h (by omega) hw
    by_contra ne
    have gap : l h+2 ≤ e := by
      by_contra! large
      exact exclude h (h+e-2) ha hw (by omega) (by omega) (by unfold mark; omega)
        (by unfold mark; omega)
    have later (i : ℕ) (low : h ≤ i) (up : i ≤ g.W) : l i < e := by
      induction i,low using Nat.le_induction with
      | base => omega
      | succ i hi ind =>
        have last := ind (by omega)
        have lim := cap (i+1) (by omega) up
        by_contra! high
        by_cases same : i=h
        · subst i
          exact exclude (h+1) (h+e-1) (by omega) up (by rw [Nat.add_sub_cancel]; omega)
            (by omega) (by unfold mark; omega) (by unfold mark; omega)
        exact exclude (i+1) (i+e) (by omega) up (by rw [Nat.add_sub_cancel]; omega)
          (by omega) (by unfold mark; omega) (by unfold mark; omega)
    have := later _ hw le_rfl
    omega
  have atH : ¬g.accept h False := by
    have miss : ¬ mark m e h (h+l h-1) := by unfold mark; omega
    have neg := (steps h ha hw).2.2 (h+l h-1) (by omega) (by omega)
    simpa only [miss] using neg
  have afterH (i : ℕ) (lo : h < i) (up : i ≤ g.W) : g.accept i False := by
    have := ordered h i ha.le lo.le up
    have yes := (steps i (by omega) up).2.1
    have miss : ¬ mark m e h (i+l i) := by unfold mark; omega
    simpa only [miss] using yes
  refine ⟨⟨atH,afterH,hw⟩,by omega,?_⟩
  by_contra! short
  have fast (i : ℕ) (lo : g.A ≤ i) (up : i ≤ h) : i+l i ≤ g.δ+width 1 m+2+2*(i-g.A) := by
    induction i,lo using Nat.le_induction with
    | base =>
      have low : returns 1 m g.toProbe ≤ g.δ+width 1 m+1 := by
        unfold returns first; split <;> omega
      have := tests (h:=h) (m:=m) _ (g.A+l g.A) (fun x => (x ↔ g.pol=true)) ⟨above,pol,pre⟩ _ low (by omega) (by omega : g.δ+width 1 m+1+9 ≤ e)
      omega
    | succ i ai ind =>
      have ii := ind (by omega)
      have sc := steps (i+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at sc
      have := tests _ _ (g.accept (i+1)) sc (g.δ+width 1 m+3+2*(i-g.A))
        (by omega) (by omega) (by omega)
      omega
  have := fast h ha.le le_rfl
  omega

lemma unique {a b : Index m}
    (ok1 : run m (2*excess 1 m a) (age 1 m a) g)
    (ok2 : run m (2*excess 1 m b) (age 1 m b) g) : a=b := by
  have bound (x : Index m) (ok : run m (2*excess 1 m x) (age 1 m x) g) :=
    signature ok (by
      have := reserve (show 0 < 1 by omega) (show 0 < m by have := x.1.isLt; omega)
      have := box (show 0 < 1 by omega) x
      omega)
      ((box (by omega : 0 < 1) x).1.trans (box (by omega : 0 < 1) x).2.1)
  have h₁ := bound a ok1
  have h₂ := bound b ok2
  have tie : age 1 m a=age 1 m b := by
    rcases lt_trichotomy (age 1 m a) (age 1 m b) with l|eq|l
    · exact False.elim (h₂.1.1 (h₁.1.2.1 _ l h₂.1.2.2))
    · exact eq
    exact False.elim (h₁.1.1 (h₂.1.2.1 _ l h₁.1.2.2))
  have lo (x y : Index m) (same : age 1 m x=age 1 m y) : y.1.val ≤ x.1.val := by
    by_contra! lt
    have gu := grow 1 m (show x.1.val+1 ≤ y.1.val by omega)
    rw [show unit 1 m (x.1.val+1) = 2*unit 1 m x.1.val by
      unfold unit; rw [← Nat.add_assoc,pow_succ]; ring] at gu
    have := box (by omega : 0 < 1) x
    have := box (by omega : 0 < 1) y
    omega
  have eq : a.1.val=b.1.val := le_antisymm (lo b a tie.symm) (lo a b tie)
  have z := box (by omega : 0 < 1) a
  have y := box (by omega : 0 < 1) b
  rcases a with ⟨i,x,u⟩
  rcases b with ⟨j,v,w⟩
  dsimp only at eq
  have : j=i := Fin.ext eq.symm
  subst j
  dsimp only [age,excess] at h₁ h₂ z y tie
  have same {s t L : ℕ} (_lp : 0 < L) (st : L*s < L*t+L) (ts : L*t < L*s+L) : s=t := by
    rw [← Nat.mul_succ] at st ts
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left st))
      (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ts))
  have eqx : x=v := Fin.ext (by omega)
  have equ : u=w := Fin.ext (same (show 0 < 4*unit 1 m i.val by omega) (by omega) (by omega))
  rw [eqx,equ]

end GateWidth.Staged

open GateWidth.PulsePacking GateWidth.Staged in

theorem op_3013_staged_wait_packing (m : ℕ) :
    (∀ a : Index m, 2*scale 1 m ≤ 2*excess 1 m a ∧ 2*excess 1 m a < 4*scale 1 m ∧
      width 1 m ≤ age 1 m a) ∧
    ∀ S : Finset Design, (∀ a : Index m, ∃ g ∈ S, run m (2*excess 1 m a) (age 1 m a) g) →
      m*2^(2*m) ≤ S.card := by
  constructor
  · intro a
    have := box (by omega : 0 < 1) a
    omega
  intro S cover
  choose g h ok using cover
  let emb : Index m → ↥S := fun i => ⟨g i,h i⟩
  have inj : Function.Injective emb := by
    intro i j eq
    have same : g i=g j := congrArg Subtype.val eq
    exact GateWidth.Staged.unique (ok i) (same.symm ▸ ok j)
  rw [← num]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb inj
