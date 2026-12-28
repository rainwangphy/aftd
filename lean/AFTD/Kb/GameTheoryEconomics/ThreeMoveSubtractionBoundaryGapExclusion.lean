import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionLongGapSeed
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionBoundaryOrientation
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionPhaseSuccessor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# three_move_subtraction_boundary_gap_exclusion

Topic: combinatorial_games   Node: f0544cd222be

Provenance: helper lemma. OP-4360, strict excess preperiod question following arXiv:2612.36820, Section 9

If x divides y+z and the boundary configuration of a disagreement occurs at a, a losing t=a+y-x cannot be followed by winning positions at all the next (y+z)/x-1 steps along its x-class.
-/

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma window {n : ℤ} (hn : 0 ≤ n) (d : (x:ℤ) ∣ (y:ℤ)+z) :
    ∃ u, u ≤ n ∧ n < u+y+z ∧ f u = 0 ∧ (x:ℤ) ∣ n-u := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  suffices ∀ k : ℕ, ∀ m : ℤ, 0 ≤ m → m < k →
      ∃ u, u ≤ m ∧ m < u+y+z ∧ f u = 0 ∧ (x:ℤ) ∣ m-u from
    this (n.toNat+1) _ hn (by omega)
  intro k
  induction k with
  | zero => intro m h l; omega
  | succ k ih =>
    intro m h l
    by_cases w : m < x
    · exact ⟨m,le_rfl,by omega,R.small _ h w,by simp⟩
    obtain ⟨u,l1,l2,e,dv⟩ := ih (m-x) (by omega) (by omega)
    have dv' : (x:ℤ) ∣ m-u := by
      rw [show m-u = (m-x-u)+x by omega]
      exact dvd_add dv (dvd_refl _)
    by_cases b : m < u+y+z
    · exact ⟨u,by omega,b,e,dv'⟩
    have eq : m = u+y+z := by
      by_contra! ne
      have := Int.le_of_dvd (show 0 < m-u-(y+z) by omega) (dvd_sub dv' d)
      omega
    rcases R.step _ e with c|c
    · exact ⟨_,by omega,by omega,c,by rw [show m-(u+y+z-x) = x by omega]⟩
    · exact ⟨_,by omega,by omega,c,by rw [eq]; simp⟩

end TriGame.Rules

namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma fourW {t : ℤ} (h1 : f (t+x) ≠ 0) (h2 : f (t+2*x) ≠ 0)
    (h3 : f (t+3*x) ≠ 0) (h4 : f (t+4*x) ≠ 0) : Gap x f t (t+4*x) := by
  have hx := R.hx
  intro i l b d
  obtain ⟨k,hk⟩ := d
  have : 1 ≤ k ∧ k ≤ 4 := by
    constructor
    · by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x:ℤ) by omega) (show k ≤ 0 by omega)
      omega
    · by_contra! h
      have := mul_lt_mul_of_pos_left h (show 0 < (x:ℤ) by omega)
      omega
  obtain ⟨hlo,hhi⟩ := this
  interval_cases k <;> first | (convert h1 using 2; omega) | (convert h2 using 2; omega) |
    (convert h3 using 2; omega) | (convert h4 using 2; omega)

def Wide (x y z : ℕ) (a : ℤ) :=
  (y:ℤ)+z = 6*x ∧ (y:ℤ) ≤ a % x + 2*x ∧ (z:ℤ) ≤ a % x + 3*x

lemma wide_shift {t a : ℤ} (ht : f t = 0) (h : Gap x f t (t+4*x))
    (eq : (y:ℤ)+z = 6*x) (dv : (x:ℤ) ∣ a-t) : Wide x y z a := by
  have d : (x:ℤ) ∣ (y:ℤ)+z := ⟨6, by omega⟩
  rw [show t+4*(x:ℤ) = t+y+z-2*x by omega] at h
  have e : t % (x:ℤ) = a % x := Int.modEq_iff_dvd.mpr dv
  have g := three_move_subtraction_long_gap_seed R ht h eq.ge d
  rw [e] at g
  exact ⟨eq,g⟩

lemma nonadj {a : ℤ} (h : Wide x y z a) (g : Wide x y z (a+y)) : False := by
  have hx := R.hx
  unfold Wide at h g
  have lo := Int.emod_nonneg a (show (x:ℤ) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos a (show 0 < (x:ℤ) by omega)
  have e : (a+y) % (x:ℤ) = a % x + y - 3*x := by
    have eq : (a+y) % (x:ℤ) = (a % x + y - 3*x) % x := by
      apply Int.modEq_iff_dvd.mpr
      have dv : (x:ℤ) ∣ a-a%x := Int.dvd_self_sub_emod
      rw [show a%(x:ℤ)+y-3*x-(a+y) = -(a-a%x)-3*x by omega]
      exact dvd_sub (dvd_neg.mpr dv) ⟨3,by ring⟩
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma shapes {a : ℤ} (h : f a = 3) (g : f (a+x) = 2)
    (d : (x:ℤ) ∣ (y:ℤ)+z) (e : (y:ℤ)+z ≤ 4*x ∨ (y:ℤ)+z = 6*x) :
    f (a-x) = 1 ∨
    (f (a-2*x) = 3 ∧ f (a-2*x+x) = 2 ∧ f (a-2*x-x) = 1) ∨
    (Wide x y z a ∧ f (a-3*x) = 0) := by
  have hx := R.hx
  have ha : 0 ≤ a := R.nn (by omega)
  have b := R.high a (.inr h)
  by_cases c : f (a-x) = 1
  · exact Or.inl c
  have h2 : f (a-x) = 2 := by omega
  have d2 := R.high (a-x) (.inl h2)
  rw [show a-(x:ℤ)-x = a-2*x by omega] at d2
  obtain ⟨u,l1,l2,hu,k,hk⟩ := R.window (show 0 ≤ a+x by omega) d
  have lk : 0 ≤ k ∧ k < 6 := by
    constructor
    · by_contra! hn
      have := mul_neg_of_pos_of_neg (show 0 < (x:ℤ) by omega) hn
      omega
    · by_contra! hn
      have := mul_le_mul_of_nonneg_left hn (show 0 ≤ (x:ℤ) by omega)
      omega
  have cases : u = a-3*x ∨ u = a-4*x := by
    have u0 : u ≠ a := fun q => by rw [q] at hu; omega
    have u1 : u ≠ a+x := fun q => by rw [q] at hu; omega
    have u2 : u ≠ a-x := fun q => by rw [q] at hu; omega
    have u3 : u ≠ a-2*x := fun q => by rw [q] at hu; omega
    obtain ⟨hlo,hhi⟩ := lk
    interval_cases k <;> omega
  rcases cases with e3|e4
  · subst u
    right; right
    refine ⟨R.wide_shift hu (R.fourW ?_ ?_ ?_ ?_) (by omega) ⟨3,by ring⟩,hu⟩
    · rw [show a-3*(x:ℤ)+x = a-2*x by omega]; omega
    · rw [show a-3*(x:ℤ)+2*x = a-x by omega]; omega
    · rw [sub_add_cancel]; omega
    · rw [show a-3*(x:ℤ)+4*x = a+x by omega]; omega
  · subst u
    have q := R.pair (a-2*x-x)
    rw [show a-2*(x:ℤ)-x-x = a-4*x by omega] at q
    have p := R.pair (a-2*x)
    rw [show a-2*(x:ℤ)+x = a-x by omega]
    omega

lemma startImpossible (d : (x:ℤ) ∣ (y:ℤ)+z) (e : (y:ℤ)+z ≤ 4*x ∨ (y:ℤ)+z = 6*x)
    (a : ℤ) (h : f a = 3) (g : f (a+x) = 2) (l : f (a-x) = 1) : False := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  suffices ∀ k : ℕ, ∀ b : ℤ, b < k → f b = 3 → f (b+x) = 2 → f (b-x) = 1 → False from
    this (a.toNat+1) a (by omega) h g l
  intro k
  induction k with
  | zero =>
    intro b hb ht
    have : 0 ≤ b := R.nn (by omega)
    omega
  | succ k ih =>
    intro b hb ht hg hl
    have q := R.high b (.inr ht)
    have r := q.2.2.2 ht
    have ph := (three_move_subtraction_phase_successor R b).2 ht
    have hy : f (b-y) = 2 := by omega
    have t := R.longY b (.inr ht) (.inl hy)
    let m := b-y-x
    have hm : f m = 3 := t.2.2.1.trans ht
    have hm' : f (m+x) = 2 := by simpa [m] using hy
    rcases R.shapes hm hm' d e with h1|⟨h1,h2,h3⟩|⟨wide,h3⟩
    · exact ih m (by dsimp [m]; omega) hm hm' h1
    · exact ih _ (by dsimp [m]; omega) h1 h2 h3
    have eq := wide.1
    have p := (R.pair _).mp t.2.2.2.2
    rw [show b-(y:ℤ)-z-x = b-7*x by omega] at p
    have p2 := (R.pair _).mp hl
    rw [show b-(x:ℤ)-x = b-2*x by omega] at p2
    have w6 : f (b-6*x) ≠ 0 := by
      intro u
      have j := (R.avoid (b-6*x) (R.nn (by omega))).1
      rw [show b-6*(x:ℤ)-x = b-7*x by omega] at j
      omega
    have w5 : f (b-5*x) ≠ 0 := by
      intro u
      have j := R.step _ u
      rw [show b-5*(x:ℤ)+y+z-x = b by omega, show b-5*(x:ℤ)+y+z = b+x by omega] at j
      omega
    have w4 : f (b-4*x) ≠ 0 := by
      intro u
      have j := (R.avoid (b-4*x) (R.nn (by omega))).2.1
      rw [show b-4*(x:ℤ)-y = m-3*x by dsimp [m]; omega] at j
      omega
    have w3 := (R.avoid (b-2*x) (R.nn (by omega))).1
    apply R.nonadj wide
    apply R.wide_shift p _ eq ⟨6,by dsimp [m]; ring⟩
    apply R.fourW
    · rwa [show b-7*(x:ℤ)+x = b-6*x by omega]
    · rwa [show b-7*(x:ℤ)+2*x = b-5*x by omega]
    · rwa [show b-7*(x:ℤ)+3*x = b-4*x by omega]
    · rw [show b-7*(x:ℤ)+4*x = b-2*x-x by omega]
      omega

end TriGame.Rules

namespace TriGame

lemma five {P E : ℤ → Prop} {x y z a : ℤ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (he : y+z=5*x)
    (matchP : ∀ i, a < i → (P i ↔ E i))
    (zero : ∀ i, a < i → (P i ↔ ¬P (i-x) ∧ ¬P (i-y) ∧ ¬P (i-z)))
    (forward : ∀ i, a-12*x ≤ i → (E i ↔ ¬E (i-x) ∧ ¬E (i-y) ∧ ¬E (i-z)))
    (back : ∀ i, a-12*x ≤ i → (E i ↔ ¬E (i+x) ∧ ¬E (i+y) ∧ ¬E (i+z)))
    (hE : E a) (hP : ¬P a) (hF : P (a+z) ∨ P (a+x+z))
    (ht : P (a+y-x))
    (gap : ∀ k : ℤ, 1 ≤ k → k ≤ 4 → ¬P (a+y-x+k*x)) : False := by
  classical
  -- The three moves in these coordinates are (1,0), (1,1) and (4,-1).
  let c (i j : ℤ) := a + i*x + j*(y-x)
  let L (i j : ℤ) := E (c i j)
  have bd (i j : ℤ) (h : (-10 ≤ i ∧ -1 ≤ j) ∨ (0 ≤ i ∧ -2 ≤ j)) :
      a - 12*x ≤ c i j := by
    unfold c
    rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
      linarith only [hx, hyz, he, mul_le_mul_of_nonneg_right hi hx.le,
        mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hxy.le)]
  have fw (i j : ℤ) (h : -10 ≤ i ∧ -1 ≤ j) :
      L i j ↔ ¬L (i-1) j ∧ ¬L (i-1) (j-1) ∧ ¬L (i-4) (j+1) := by
    unfold L
    rw [forward _ (bd i j (.inl h)),
      show c i j - x = c (i-1) j by unfold c; ring,
      show c i j - y = c (i-1) (j-1) by unfold c; ring,
      show c i j - z = c (i-4) (j+1) by unfold c; linarith only [he]]
  have bw (i j : ℤ) (h : (-10 ≤ i ∧ -1 ≤ j) ∨ (0 ≤ i ∧ -2 ≤ j)) :
      L i j ↔ ¬L (i+1) j ∧ ¬L (i+1) (j+1) ∧ ¬L (i+4) (j-1) := by
    unfold L
    rw [back _ (bd i j h),
      show c i j + x = c (i+1) j by unfold c; ring,
      show c i j + y = c (i+1) (j+1) by unfold c; ring,
      show c i j + z = c (i+4) (j-1) by unfold c; linarith only [he]]
  have adv (i j : ℤ) (lo : -10 ≤ i ∧ -1 ≤ j) (h : L i j) :
      L (i+4) j ∨ L (i+5) j := by
    by_cases h4 : L (i+4) j
    · exact .inl h4
    have b := (bw i j (.inl lo)).mp h
    right
    apply (fw (i+5) j (by omega)).mpr
    rw [show i+5-1 = i+4 by omega, show i+5-4 = i+1 by omega]
    exact ⟨h4, b.2.2, b.2.1⟩
  have prev (i j : ℤ) (lo : -5 ≤ i ∧ -1 ≤ j) (h : L i j) :
      L (i-4) j ∨ L (i-5) j := by
    by_cases h4 : L (i-4) j
    · exact .inl h4
    have f := (fw i j (by omega)).mp h
    right
    apply (bw (i-5) j (.inl (by omega))).mpr
    rw [show i-5+1 = i-4 by omega, show i-5+4 = i-1 by omega]
    exact ⟨h4, f.2.2, f.2.1⟩
  have e00 : L 0 0 := by simpa [L, c] using hE
  have e01 : L 0 1 := by
    unfold L
    rw [show c 0 1 = a+y-x by unfold c; ring]
    exact (matchP _ (by omega)).mp ht
  have w (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 4) : ¬L k 1 := by
    unfold L
    rw [show c k 1 = a+y-x+k*x by unfold c; ring]
    have hpos := mul_pos (show 0 < k by omega) hx
    exact fun h => gap k hk.1 hk.2 ((matchP _ (by omega)).mpr h)
  have eN21 : L (-2) 2 := by
    by_contra hh
    exact w 2 (by decide) ((fw 2 1 (by decide)).mpr
      ⟨w 1 (by decide), ((bw 0 0 (by decide)).mp e00).1, hh⟩)
  have e20 : L 2 0 := by
    by_contra hh
    exact w 3 (by decide) ((fw 3 1 (by decide)).mpr
      ⟨w 2 (by decide), hh, ((bw (-2) 2 (by decide)).mp eN21).1⟩)
  have e02 : L 0 2 := by
    by_contra hh
    exact w 4 (by decide) ((fw 4 1 (by decide)).mpr
      ⟨w 3 (by decide), ((bw 2 0 (by decide)).mp e20).1, hh⟩)
  -- The actual losing position below a propagates to a+x+z, so the
  -- extension must contain its four-step or its five-step predecessor.
  have wz : ¬P (a+z) := fun h =>
    ((back a (by omega)).mp hE).2.2 ((matchP _ (by omega)).mp h)
  have e5m : L 5 (-1) := by
    unfold L
    rw [show c 5 (-1) = a+x+z by unfold c; linarith only [he]]
    exact (matchP _ (by omega)).mp (hF.resolve_left wz)
  have e0m : L 0 (-1) :=
    (prev 5 (-1) (by decide) e5m).resolve_left (((fw 2 0 (by decide)).mp e20).2.1)
  have wN41 : ¬L (-4) 1 := ((fw 0 0 (by decide)).mp e00).2.2
  have wN40 : ¬L (-4) 0 := ((fw 0 (-1) (by decide)).mp e0m).2.2
  have eN51 : L (-5) 1 := (prev 0 1 (by decide) e01).resolve_left wN41
  have eN50 : L (-5) 0 := (prev 0 0 (by decide) e00).resolve_left wN40
  have eN101 : L (-10) 1 := (prev (-5) 1 (by decide) eN51).resolve_left
    (((fw (-5) 0 (by decide)).mp eN50).2.2)
  have eN52 : L (-5) 2 := (prev 0 2 (by decide) e02).resolve_left
    (((fw 0 1 (by decide)).mp e01).2.2)
  have eN102 : L (-10) 2 := (prev (-5) 2 (by decide) eN52).resolve_left
    (((bw (-10) 1 (by decide)).mp eN101).2.1)
  -- Propagate toward the given gap to rule out two earlier positions.
  have wN31 : ¬L (-3) 1 := fun h =>
    (adv (-3) 1 (by decide) h).elim (w 1 (by decide)) (w 2 (by decide))
  have wN21 : ¬L (-2) 1 := fun h =>
    (adv (-2) 1 (by decide) h).elim (w 2 (by decide)) (w 3 (by decide))
  have wN81 : ¬L (-8) 1 := fun h =>
    (adv (-8) 1 (by decide) h).elim wN41 wN31
  have wN71 : ¬L (-7) 1 := fun h =>
    (adv (-7) 1 (by decide) h).elim wN31 wN21
  have eN80 : L (-8) 0 := by
    by_contra hh
    exact wN71 ((fw (-7) 1 (by decide)).mpr
      ⟨wN81, hh, ((fw (-10) 2 (by decide)).mp eN102).1⟩)
  have eN30 : L (-3) 0 := (adv (-8) 0 (by decide) eN80).resolve_left wN40
  -- Three uses of reverse recurrence force the two remaining blockers.
  have eN3m : L (-3) (-1) := by
    by_contra hh
    exact ((bw (-8) 0 (by decide)).mp eN80).1 ((bw (-7) 0 (by decide)).mpr
      ⟨((fw (-5) 0 (by decide)).mp eN50).1, ((fw (-5) 1 (by decide)).mp eN51).1, hh⟩)
  have e2m : L 2 (-1) := by
    by_contra hh
    have v := ((bw (-3) 0 (by decide)).mp eN30).1
    rw [show (-3:ℤ)+1 = -2 by decide] at v
    exact v ((bw (-2) 0 (by decide)).mpr
      ⟨(by convert ((fw 0 0 (by decide)).mp e00).1 using 2; norm_num), (by convert ((fw 0 1 (by decide)).mp e01).1 using 2 <;> norm_num), (by convert hh using 2 <;> norm_num)⟩)
  have e2mm : L 2 (-2) := by
    by_contra hh
    exact ((bw (-3) (-1) (by decide)).mp eN3m).1 ((bw (-2) (-1) (by decide)).mpr
      ⟨(by convert ((fw 0 (-1) (by decide)).mp e0m).1 using 2; norm_num), (by convert ((fw 0 0 (by decide)).mp e00).1 using 2 <;> norm_num), (by convert hh using 2 <;> norm_num)⟩)
  have w3m : ¬L 3 (-1) := ((bw 2 (-1) (by decide)).mp e2m).1
  have w3mm : ¬L 3 (-2) := ((bw 2 (-2) (by decide)).mp e2mm).1
  apply wz
  apply (zero _ (by omega)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply w3m
    unfold L
    rw [show c 3 (-1) = a+z-x by unfold c; linarith only [he]]
    exact (matchP _ (by omega)).mp h
  · intro h
    apply w3mm
    unfold L
    rw [show c 3 (-2) = a+z-y by unfold c; linarith only [he]]
    exact (matchP _ (by omega)).mp h
  · simpa using hP

end TriGame


namespace TriGame.Rules
variable {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
include R

lemma ruleBack {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0)) (n : ℤ) (hn : μ ≤ n) :
    f n = 0 ↔ f (n+x) ≠ 0 ∧ f (n+y) ≠ 0 ∧ f (n+z) ≠ 0 := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  have b := TriGame.reverse hx hxy hyz R.zero hp per n hn
  have l := (R.avoid (n+x) (by omega)).1
  have m := (R.avoid (n+y) (by omega)).2.1
  have h := (R.avoid (n+z) (by omega)).2.2
  simp only [add_sub_cancel_right] at l m h
  omega

lemma fiveBad {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0))
    (a : ℤ) (u : a+1 = μ) (az : f (a+p) = 0) (w : f a = 3)
    (h0 : f (a+x-y) = 0) (t : f (a+y-x) = 0)
    (eq : (y:ℤ)+z = 5*x) (gap : Gap x f (a+y-x) (a+y-x+4*x)) : False := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  let D : ℤ := (↑((12*x)*p):ℤ) + p
  have big : 12*(x:ℤ)+1 ≤ D := by
    have b := Nat.le_mul_of_pos_right (12*x) hp
    dsimp [D]
    exact_mod_cast (show 12*x+1 ≤ 12*x*p+p by omega)
  have ext (i : ℤ) (hi : μ ≤ i) (k : ℕ) : f (i+↑(k*p)) = 0 ↔ f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.cast_add,← add_assoc]
      exact (per _ (by omega)).trans ih
  have e (i : ℤ) (hi : a ≤ i) : f (i+D) = 0 ↔ f (i+p) = 0 := by
    rw [show i+D = i+p+↑((12*x)*p) by dsimp [D]; omega]
    exact ext _ (by omega) _
  have s := R.step _ h0
  rw [show a+(x:ℤ)-y+y+z-x = a+z by omega,
    show a+(x:ℤ)-y+y+z = a+x+z by omega] at s
  refine TriGame.five (P := fun i => f i = 0) (E := fun i => f (i+D) = 0)
    (x := x) (y := y) (z := z) (a := a) (by omega) (by omega) (by omega) eq
    (fun i hi => ((e i hi.le).trans (per i (by omega))).symm)
    (fun i hi => R.zero i (by omega)) ?_ ?_ ((e a le_rfl).mpr az) (by omega) s t ?_
  · intro i hi
    rw [R.zero (i+D) (by omega)]
    rw [show i+D-x = i-x+D by omega,show i+D-y = i-y+D by omega,
      show i+D-z = i-z+D by omega]
  · intro i hi
    rw [R.ruleBack hp per (i+D) (by omega)]
    rw [show i+D+x = i+x+D by omega,show i+D+y = i+y+D by omega,
      show i+D+z = i+z+D by omega]
  · intro k hk hk'
    have pos := mul_pos (show 0 < k by omega) (show 0 < (x:ℤ) by omega)
    have le := mul_le_mul_of_nonneg_right hk' (show 0 ≤ (x:ℤ) by omega)
    exact gap _ (by omega) (by omega) ⟨k,by ring⟩

end TriGame.Rules

open TriGame TriGame.Rules in
theorem three_move_subtraction_boundary_gap_exclusion {x y z : ℕ} {f : ℤ → ℕ} (R : Rules x y z f)
    {p μ : ℕ} (hp : 0 < p)
    (per : ∀ i : ℤ, μ ≤ i → (f (i+p) = 0 ↔ f i = 0))
    (a : ℤ) (u : a+1 = μ) (az : f (a+p) = 0) (w : f a = 3)
    (v : f (a+x) = 2) (h0 : f (a+x-y) = 0) (t : f (a+y-x) = 0)
    (d : (x:ℤ) ∣ (y:ℤ)+z)
    (gap : Gap x f (a+y-x) (a+y-x+(y+z)-x)) : False := by
  have hx := R.hx
  have hxy := R.hxy
  have hyz := R.hyz
  have big (l : 6*(x:ℤ) ≤ y+z) :
      (y:ℤ) ≤ (a+y)%x+2*x ∧ (z:ℤ) ≤ (a+y)%x+3*x := by
    have sub : Gap x f (a+y-x) (a+y-x+y+z-2*x) :=
      fun i h h' => gap i h (by omega)
    have g := three_move_subtraction_long_gap_seed R t sub l d
    rwa [Int.sub_emod_right] at g
  have lim : (y:ℤ)+z < 7*x := by
    by_contra! h
    have := big (by omega)
    have l := Int.emod_lt_of_pos (a+y) (show 0 < (x:ℤ) by omega)
    omega
  have cases : (y:ℤ)+z ≤ 4*x ∨ (y:ℤ)+z = 5*x ∨ (y:ℤ)+z = 6*x := by
    obtain ⟨k,hk⟩ := d
    have l : 0 < k := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (x:ℤ) by omega) h
      omega
    have b : k < 7 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ (x:ℤ) by omega)
      omega
    interval_cases k <;> omega
  by_cases e5 : (y:ℤ)+z = 5*x
  · rw [show a+(y:ℤ)-x+(y+z)-x = a+y-x+4*x by omega] at gap
    exact R.fiveBad hp per a u az w h0 t e5 gap
  have e : (y:ℤ)+z ≤ 4*x ∨ (y:ℤ)+z = 6*x := by omega
  rcases R.shapes w v d e with h|⟨h1,h2,h3⟩|⟨h,_⟩
  · exact R.startImpossible d e _ w v h
  · exact R.startImpossible d e _ h1 h2 h3
  · exact R.nonadj h ⟨h.1,big h.1.ge⟩
