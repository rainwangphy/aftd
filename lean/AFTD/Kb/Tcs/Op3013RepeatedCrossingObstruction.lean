import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013PostJumpPacking

/-!
# op_3013_repeated_crossing_obstruction

Topic: automata   Node: ef8b7257c6d0

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See backward.md and experiments 86275, 86277.

For every D≥2·4^m there are D streams with m distinct excesses in [16D,18D] per stream for which the last crossing of the denominator-two ramp always has the same later nominal gate W on that stream. Even allowing arbitrary one-output maps on each stream requires at least Dm probes if both W and this crossing target are prescribed. Moving the nominal gate later permits a common spacing 2D on all of these examples.
-/

namespace GateWidth.RepeatTarget
open GateWidth.PulsePacking
set_option maxHeartbeats 1800000

def site (D j : ℕ) := 128*D-2*j
def lead (D j : ℕ) := site D j+8*D
def base (D j : ℕ) := lead D j+8*D+j
def seq (D j i : ℕ) := base D j+2*4^i
def lag (D j i : ℕ) := seq D j (i+1)-site D j

def pulseAt (D j : ℕ) (z : ℕ) :=
  z+D ≤ site D j ∨ z=lead D j ∨ (∃ k, z=seq D j k) ∨ base D j+D ≤ z

def early (D e : ℕ) (F : ℕ → Prop) (z : ℕ) :=
  ∃ p, scan F (z-e) p ∧ z < p+(144*D-(z-e))/2

def lastPair (D j i : ℕ) :=
  let W := site D j
  let p := lead D j
  let F := pulseAt D j
  let e := lag D j i
  let s := seq D j i
  let t := seq D j (i+1)
  16*D ≤ e ∧ e ≤ 18*D ∧ W+e=t ∧ s < t ∧ F s ∧ scan F (s+1) t ∧
    scan F (s-e) p ∧ scan F (t-e) p ∧ early D e F s ∧
    ∀ z, s < z → F z → ¬ early D e F z

/-- A single later placement of the final wait for this excess, with
spacing 2D, jump prescribed by the new site and a strict first wait. -/
def later (D j i : ℕ) :=
  let F := pulseAt D j
  let e := lag D j i
  let p := lead D j
  let u := base D j+2+2*D
  let V := u-e
  let A := V-2*D
  let δ := (144*D-V)/2
  site D j < V ∧ A+2*D=V ∧ V+e=u ∧ 0 < δ ∧ δ+1 ≤ A ∧
    A < p ∧ scan F A p ∧ scan F (p+δ) (base D j+2) ∧
    scan F (base D j+2+2*D) u

variable {D j i k m : ℕ}

lemma jump {x z : ℕ} (_hj : j<D) (h : site D j < x+D)
    (hp : x ≤ lead D j) (h' : z = lead D j) : scan (pulseAt D j) x z := by
  subst z
  refine ⟨hp,Or.inr (Or.inl rfl),?_⟩
  rintro y xy yp (lo|hi|⟨a,ha⟩|top)
  · omega
  · omega
  · unfold seq base at ha; omega
  · unfold base at top; omega

lemma next (_hj : j<D) (sz : 2*4^(i+1) ≤ D) :
    scan (pulseAt D j) (seq D j i+1) (seq D j (i+1)) := by
  have step : 0 < 4^i := by positivity
  rw [pow_succ] at sz
  refine ⟨by unfold seq; rw [pow_succ]; omega,Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)),?_⟩
  rintro y low high (h|h|⟨b,h⟩|h)
  · unfold seq base lead at low; omega
  · unfold seq base at low; omega
  · unfold seq at low high h
    rcases le_or_gt b i with bi | ib
    · have := Nat.pow_le_pow_right (show 0 < 4 by decide) bi; omega
    · have := Nat.pow_le_pow_right (show 0 < 4 by decide) (show i+1 ≤ b from ib); omega
  · unfold seq at high
    rw [pow_succ] at high
    omega

lemma upper (hj : j<D) (sz : 2*4^(i+1) ≤ D) (z : ℕ)
    (after : seq D j (i+1) ≤ z) : ¬early D (lag D j i) (pulseAt D j) z := by
  rintro ⟨p,⟨low,_,before⟩,eager⟩
  have lt (b : ℕ) (hb : pulseAt D j b) (hi : z-lag D j i ≤ b) : p ≤ b :=
    le_of_not_gt fun gt => before b hi gt hb
  have step : 0 < 4^i := by positivity
  by_cases small : z-lag D j i ≤ lead D j
  · have le := lt _ (Or.inr (Or.inl rfl)) small
    simp only [lag, seq, base, lead, site] at eager le after
    omega
  by_cases mid : z-lag D j i ≤ base D j+D
  · have le := lt _ (Or.inr (Or.inr (Or.inr le_rfl))) mid
    simp only [lag, seq, base, lead, site] at eager le after small
    omega
  have le := lt _ (Or.inr (Or.inr (Or.inr (le_of_not_ge mid)))) le_rfl
  simp only [lag, seq, base, lead, site] at eager le after mid
  omega

lemma crossed (hj : j<D) (sz : 2*4^(i+1) ≤ D) : lastPair D j i := by
  have step : 0 < 4^i := by positivity
  have f := next hj sz
  have prev : scan (pulseAt D j) (seq D j i-lag D j i) (lead D j) := by
    apply jump hj _ _ rfl <;> unfold lag seq base lead site <;> omega
  have final : scan (pulseAt D j) (seq D j (i+1)-lag D j i) (lead D j) := by
    apply jump hj _ _ rfl <;> unfold lag seq base lead site <;> omega
  refine ⟨?_,?_,?_,f.1,Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)),f,prev,final,⟨_,prev,?_⟩,?_⟩
  · unfold lag seq base lead site; omega
  · unfold lag seq base lead site; omega
  · unfold lag seq base lead site; omega
  · unfold lag seq base lead site; rw [pow_succ]; omega
  intro z hz bit
  exact upper hj sz z (le_of_not_gt fun lt => f.2.2 z hz lt bit)

lemma escape (hj : j<D) (sz : 2*4^(i+1) ≤ D) : later D j i := by
  have step : 0 < 4^i := by positivity
  have sm : 8 ≤ D := by rw [pow_succ] at sz; omega
  let V := base D j+2+2*D-lag D j i
  let δ := (144*D-V)/2
  have ar : site D j < V ∧ 2*D ≤ V ∧ V+lag D j i=base D j+2+2*D ∧
      0 < δ ∧ δ+1 ≤ V-2*D ∧ V-2*D < lead D j ∧
      site D j < V-2*D+D ∧ lead D j+δ ≤ base D j := by
    unfold δ V lag seq base lead site
    rw [pow_succ] at sz ⊢
    omega
  refine ⟨ar.1,by change V-2*D+2*D=V; omega,ar.2.2.1,ar.2.2.2.1,ar.2.2.2.2.1,
    ar.2.2.2.2.2.1,jump hj ar.2.2.2.2.2.2.1 ar.2.2.2.2.2.1.le rfl,?_,?_⟩
  · change scan (pulseAt D j) (lead D j+δ) (base D j+2)
    refine ⟨by omega,Or.inr (Or.inr (Or.inl ⟨0,by simp [seq]⟩)),?_⟩
    rintro y ly yh (h|h|⟨b,h⟩|h)
    · unfold lead at ly; omega
    · omega
    · have pp : 0 < 4^b := by positivity
      unfold seq at h; omega
    · omega
  · exact ⟨le_rfl,Or.inr (Or.inr (Or.inr (by omega))),by intros; omega⟩
end GateWidth.RepeatTarget

open GateWidth.RepeatTarget in
theorem op_3013_repeated_crossing_obstruction (m D : ℕ) (cap : 2*4^m ≤ D) :
    (∀ j < D, ∀ i < m, lastPair D j i ∧ later D j i) ∧
    ∀ (ι : Type) (S : Finset ι) (W : ι → ℕ) (out : ι → (ℕ → Prop) → ℕ),
      (∀ j < D, ∀ i < m, ∃ g ∈ S, W g = site D j ∧ out g (pulseAt D j) = seq D j (i+1)) →
      D*m ≤ S.card := by
  constructor
  · intro j hj i hi
    have bd := le_trans (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide : 0 < 4) (show i+1 ≤ m from hi))) cap
    exact ⟨crossed hj bd,escape hj bd⟩
  intro ι S W out cover
  have haveProbe (x : Fin D × Fin m) :
      ∃ g : ↥S, W g = site D x.1 ∧ out g (pulseAt D x.1) = seq D x.1 (x.2.val+1) := by
    obtain ⟨g,hg,ok⟩ := cover x.1 x.1.isLt x.2 x.2.isLt
    exact ⟨⟨g,hg⟩,ok⟩
  choose g h using haveProbe
  let emb : Fin D × Fin m → ↥S := g
  have inj : Function.Injective emb := by
    rintro ⟨j,i⟩ ⟨j',i'⟩ same
    change g (j,i)=g (j',i') at same
    obtain ⟨a,b⟩ := h (j,i)
    obtain ⟨a',b'⟩ := h (j',i')
    rw [same] at a b
    dsimp only at a b a' b'
    have jj : j=j' := by unfold site at a a'; apply Fin.ext; omega
    subst j'
    have u : seq D j (i.val+1)=seq D j (i'.val+1) := b.symm.trans b'
    unfold seq at u
    have pp : 4^(i.val+1)=4^(i'.val+1) := by omega
    have eq := (pow_right_strictMono₀ (by decide : (1:ℕ)<4)).injective pp
    rw [show i=i' from Fin.ext (by omega)]
  simpa using Fintype.card_le_of_injective emb inj
