import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013PostJumpPacking

/-!
# op_3013_spread_launch_packing

Topic: automata   Node: ac926e4f1119

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, mobile.md, experiment 86725.

Let B be any finite set of allowed launch positions. Write k=K(|B|+1), E=128K(|B|+1)² times 4^m. The specified binary stream family at excesses in [E,2E) requires |B| times the number of two-visit probes to be at least m times 4^m. The probes may use any A in B and W>A, either polarity for the first gate, an arbitrary jump and arbitrary distinction of unequal waiting times, then an ordinal choice at W under the relaxed K condition. This only limits these probes.
-/

namespace GateWidth.Spread
open GateWidth.PulsePacking
set_option maxHeartbeats 1800000

def lit (B : Finset ℕ) (e h z : ℕ) :=
  z%2=1 ∧ z ∉ B ∧ ∀ b ∈ B, z+h ≤ b+e ∨ b+e+h ≤ z

def usable (B : Finset ℕ) (K e h : ℕ) (g : Probe) :=
  let F := fun z => (lit B e h z ↔ g.pol=true)
  g.A ∈ B ∧ g.A < g.W ∧ 0 < g.δ ∧
  ∃ P R, scan F g.A P ∧ scan F (P+g.δ) R ∧ R-(P+g.δ) ≠ P-g.A ∧
    R ≤ g.A+e ∧ permitted (lit B e h) K (R+(g.W-g.A)) (g.W+e)

def span (B : Finset ℕ) (K : ℕ) := K*(B.card+1)
def wide (B : Finset ℕ) (h : ℕ) := 4*h*(B.card+1)
def mult (B : Finset ℕ) := 8*(B.card+1)

variable {B : Finset ℕ} {K e h m : ℕ} {g : Probe}

lemma free (B : Finset ℕ) (bad : ℕ → ℕ → Prop)
    (sep : ∀ i j b, i < j → bad i b → bad j b → False) :
    ∃ i ≤ B.card, ∀ b ∈ B, ¬bad i b := by
  classical
  by_contra! all
  have pick (i : Fin (B.card+1)) : ∃ b : ↥B, bad i b := by
    obtain ⟨b,hb,no⟩ := all i (by omega)
    exact ⟨⟨b,hb⟩,no⟩
  choose f good using pick
  have inj : Function.Injective f := by
    intro i j eq
    have hij := good i
    rw [eq] at hij
    by_contra no
    rcases lt_or_gt_of_ne no with ij | ji
    · exact sep _ _ _ ij hij (good j)
    exact sep _ _ _ ji (good j) hij
  have := Fintype.card_le_of_injective f inj
  simp at this

lemma block (B : Finset ℕ) (K e h u : ℕ)
    (clear : ∀ z, u ≤ z → z < u+2*span B K →
      ∀ b ∈ B, z+h ≤ b+e ∨ b+e+h ≤ z) :
    ∃ l, u ≤ l ∧ l+2*K ≤ u+2*span B K+1 ∧ ∀ j<K, lit B e h (l+2*j) := by
  let bad := fun i b => u+2*K*i ≤ b ∧ b < u+2*K*i+2*K
  have sep : ∀ i j b, i < j → bad i b → bad j b → False := by
    intro i j b ij
    have z := Nat.mul_le_mul_left (2*K) ij
    rw [Nat.mul_succ] at z
    unfold bad; omega
  obtain ⟨i,le,ok⟩ := free B bad sep
  let q := u+2*K*i
  have cap : q+2*K ≤ u+2*span B K := by
    have z := Nat.mul_le_mul_left (2*K) le
    unfold q span
    rw [← Nat.mul_assoc, Nat.mul_succ]
    omega
  have uq : u ≤ q := Nat.le_add_right _ _
  let l := q+(1-q%2)
  have := show q ≤ l ∧ l ≤ q+1 ∧ l%2=1 by unfold l; omega
  refine ⟨l,by omega,by omega,?_⟩
  intro j hj
  refine ⟨by omega,?_,clear _ (by omega) (by omega)⟩
  exact fun mem => ok _ mem (show q ≤ _ ∧ _ < q+2*K by omega)

lemma thick (e u : ℕ) (big : 2*span B K ≤ h) :
    ∃ l, u ≤ l ∧ l+2*K ≤ u+wide B h+1 ∧ ∀ j<K, lit B e h (l+2*j) := by
  let q := fun i => u+4*h*i
  let bad := fun i b => q i < b+e+h ∧ b+e < q i+2*span B K+h
  have sep : ∀ i j b, i < j → bad i b → bad j b → False := by
    intro i j b ij
    have z := Nat.mul_le_mul_left (4*h) ij
    rw [Nat.mul_succ] at z
    unfold bad q; omega
  obtain ⟨i,le,ok⟩ := free B bad sep
  have clear : ∀ z, q i ≤ z → z < q i+2*span B K →
      ∀ b ∈ B, z+h ≤ b+e ∨ b+e+h ≤ z := by
    intro z lo hi b hb
    have := ok b hb
    unfold bad at this
    omega
  obtain ⟨l,lo,hi,hits⟩ := block B K e h (q i) clear
  have cap : q i+2*span B K ≤ u+wide B h := by
    have := Nat.mul_le_mul_left (4*h) le
    unfold q wide
    rw [Nat.mul_succ]
    omega
  have uq : u ≤ q i := Nat.le_add_right _ _
  exact ⟨l,by omega,by omega,hits⟩

lemma stops {u v : ℕ} {b : Bool} (kp : 0 < K) (big : 2*span B K ≤ h)
    (ok : scan (fun z => (lit B e h z ↔ b=true)) u v) : v ≤ u+wide B h := by
  by_contra! far
  by_cases pol : b=true
  · obtain ⟨l,lo,hi,hits⟩ := thick e u big
    apply ok.2.2 l lo (by omega)
    exact ⟨fun _ => pol,fun _ => by simpa using hits 0 kp⟩
  have sz : K ≤ span B K := by unfold span; rw [Nat.mul_succ]; omega
  have wh : 4*h ≤ wide B h := by unfold wide; rw [Nat.mul_succ]; omega
  apply ok.2.2 (u+u%2) (by omega) (by omega)
  exact ⟨fun on => False.elim (by unfold lit at on; omega),fun yes => False.elim (pol yes)⟩

lemma key (ok : usable B K e h g) (kp : 0 < K) (big : 8*span B K ≤ h) :
    (∃ b ∈ B, b+h ≤ g.W ∧ g.W < b+h+2*span B K) ∧
    g.δ ≤ e ∧ e < g.δ + 2*mult B*h := by
  obtain ⟨mem,aw,_,P,R,hp,hr,diff,top,last⟩ := ok
  have ap := hp.1
  have pr := hr.1
  have sz : K ≤ span B K := by unfold span; rw [Nat.mul_succ]; omega
  have early : R+h ≤ g.A+e+1 := by
    by_cases pol : g.pol=true
    · have : lit B e h R := hr.2.1.mpr pol
      have := this.2.2 g.A mem
      omega
    have eq : P=g.A := by
      by_contra ne
      apply hp.2.2 g.A le_rfl (by omega)
      exact ⟨fun on => False.elim (on.2.1 mem),fun yes => False.elim (pol yes)⟩
    have on : lit B e h (R-1) := by
      by_contra no
      apply hr.2.2 (R-1) (by omega) (by omega)
      exact ⟨fun t => False.elim (no t),fun yes => False.elim (pol yes)⟩
    have := on.2.2 g.A mem
    omega
  have goal : lit B e h (g.W+e) := by
    by_contra miss
    let l := g.W+e-2*K+(g.W+e)%2
    have pl : g.W+e-2*K ≤ l ∧ l ≤ g.W+e-2*K+1 ∧ l%2=0 := by unfold l; omega
    apply last l (by omega) (by omega)
    intro u hu
    exact ⟨fun on => False.elim (by unfold lit at on; omega),fun yes => False.elim (miss yes)⟩
  refine ⟨?_,by omega,?_⟩
  · by_contra! none
    let u := g.W+e-2*span B K
    have clear : ∀ z, u ≤ z → z < u+2*span B K →
        ∀ b ∈ B, z+h ≤ b+e ∨ b+e+h ≤ z := by
      intro z lo hi b hb
      have := goal.2.2 b hb
      have := none b hb
      unfold u at *
      omega
    obtain ⟨l,lo,hi,hits⟩ := block B K e h u clear
    apply last l (by unfold u at *; omega) (by unfold u at *; omega)
    exact fun j hj => ⟨fun _ => goal,fun _ => hits j hj⟩
  have t₁ := stops kp (by omega : 2*span B K ≤ h) hp
  have t₂ := stops kp (by omega : 2*span B K ≤ h) hr
  have wh : 4*h ≤ wide B h := by unfold wide; rw [Nat.mul_succ]; omega
  have cap : 2*mult B*h=4*wide B h := by unfold mult wide; ring
  by_contra! far
  obtain ⟨l,lo,hi,hits⟩ := thick e (R+(g.W-g.A)) (by omega : 2*span B K ≤ h)
  apply last l lo (by omega)
  exact fun j hj => ⟨fun _ => goal,fun _ => hits j hj⟩

def pin (k L : ℕ) (a : Index m) (g : Probe) (b : ℕ) :=
  b+age k m a ≤ g.W ∧ g.W < b+age k m a+2*k ∧
    g.δ ≤ L*excess k m a ∧ L*excess k m a < g.δ+2*L*age k m a

lemma precise {k L b : ℕ} (kp : 0 < k) {x y : Index m}
    (a : pin k L x g b) (c : pin k L y g b) :
    excess k m x < excess k m y + 4*unit k m x.1.val := by
  obtain ⟨_,_,_,up⟩ := a
  have lt : L*excess k m x < L*(excess k m y+2*age k m x) := by
    rw [Nat.mul_add,show L*(2*age k m x)=2*L*age k m x by ring]
    have := c.2.2.1
    omega
  have := Nat.lt_of_mul_lt_mul_left lt
  have := box kp x
  omega

lemma unique {k L b : ℕ} (kp : 0 < k) {x y : Index m}
    (a : pin k L x g b) (c : pin k L y g b) : x=y := by
  have lo (u v : Index m) (aa : pin k L u g b) (cc : pin k L v g b) :
      v.1.val ≤ u.1.val := by
    by_contra! lt
    have gu := grow k m (show u.1.val+1 ≤ v.1.val by omega)
    rw [show unit k m (u.1.val+1) = 2*unit k m u.1.val by
      unfold unit; rw [← Nat.add_assoc,pow_succ]; ring] at gu
    have := box kp u
    have := box kp v
    unfold pin at aa cc
    omega
  have eq : x.1.val=y.1.val := le_antisymm (lo y x c a) (lo x y a c)
  have h₁ := precise kp a c
  have h₂ := precise kp c a
  rcases x with ⟨i,p,q⟩
  rcases y with ⟨j,r,s⟩
  dsimp only at eq
  have : j=i := Fin.ext eq.symm
  subst j
  dsimp only [pin,age,excess] at a c h₁ h₂
  have same {v w D : ℕ} (vw : D*v < D*w+D) (wv : D*w < D*v+D) : v=w := by
    rw [← Nat.mul_succ] at vw wv
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left vw))
      (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left wv))
  have eqp : p=r := Fin.ext (same (D:=4*k) (by omega) (by omega))
  have eqq : q=s := Fin.ext (same (D:=4*unit k m i.val) (by omega) (by omega))
  rw [eqp,eqq]
end GateWidth.Spread

open GateWidth.PulsePacking GateWidth.Spread in
theorem op_3013_spread_launch_packing (m K : ℕ) (kp : 0 < K) (B : Finset ℕ) :
    let k := span B K
    let E := mult B * scale k m
    (∀ a : Index m, E ≤ mult B * excess k m a ∧ mult B * excess k m a < 2*E) ∧
    ∀ S : Finset Probe, (∀ a : Index m, ∃ g ∈ S,
      usable B K (mult B * excess k m a) (age k m a) g) → m*2^(2*m) ≤ S.card*B.card := by
  intro k E
  have pos : 0 < k := by unfold k span; positivity
  constructor
  · intro a
    have h := box pos a
    have h₁ := Nat.mul_le_mul_left (mult B) h.2.2.2.2.1
    have h₂ := Nat.mul_lt_mul_of_pos_left h.2.2.2.2.2 (by unfold mult; positivity : 0 < mult B)
    unfold E
    rw [show mult B * (2*scale k m)=2*(mult B * scale k m) by ring] at h₂
    exact ⟨h₁,h₂⟩
  intro S cover
  have get (a : Index m) : ∃ z : ↥S × ↥B, pin k (mult B) a z.1 z.2 := by
    obtain ⟨g,hg,ok⟩ := cover a
    have h := box pos a
    obtain ⟨⟨b,hb,lo,hi⟩,x,y⟩ := key ok kp (show 8*k ≤ age k m a by omega)
    exact ⟨(⟨g,hg⟩,⟨b,hb⟩),lo,hi,x,y⟩
  choose f yes using get
  have inj : Function.Injective f := by
    intro a b eq
    have := yes a
    rw [eq] at this
    exact unique pos this (yes b)
  simpa only [num,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj
