import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix

/-!
# condorcet_clock_terminal_six

Topic: social_choice   Node: 91fee0d44512

Provenance: helper lemma. OP-4157, IN-2719. The six terminal tests of state/campaigns/condorcet_four_tools/clock_joint.md. Experiments 77459, 77489 and 77496.

Fix the mean v and squared spread t of the three other normalized inputs. Compare a nonnegative multiple of the scaled variance-corrected loss with any affine function of survival x and inactive mass b. On the region under b=x and above three segments connecting (f,c),(k,d),(u,.58),(1,1) in this order, the four lower tests together with (f,.58) and (f,f) suffice.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open ClockMean
namespace ClockCorner
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def center (x b v : ℝ) := (x / sc b + 3*v)/4
def good (v t C D E A x b : ℝ) : Prop :=
  A*(sc b * varianceLoss v t (center x b v)) ≤ C+D*x+E*b

variable {v t C D E A x y z b c d r : ℝ}

lemma limits (lv : L ≤ v) (uv : v ≤ 1) (lx : L ≤ x) (ux : x ≤ 1) (bx : b ≤ x) :
    L ≤ center x b v ∧ center x b v ≤ 1 := by
  unfold center
  constructor
  · linarith only [scale_lo lx bx,lv]
  · linarith only [scale_hi (c:=b) ux,uv]

lemma combine (lv : L ≤ v) (uv : v ≤ 1) (ap : 0 ≤ A)
    (lx : L ≤ x) (ux : x ≤ 1) (bx : b ≤ x)
    (ly : L ≤ y) (uy : y ≤ 1) (cy : c ≤ y)
    (rp : 0 ≤ r) (ru : r ≤ 1)
    (ez : z = (1-r)*x+r*y) (ed : d = (1-r)*b+r*c)
    (side : (b ≤ L ∧ c ≤ L) ∨ (L ≤ b ∧ L ≤ c))
    (hx : good v t C D E A x b) (hy : good v t C D E A y c) :
    good v t C D E A z d := by
  have mix {a b c f : ℝ} (ac : a ≤ c) (bf : b ≤ f) :
      (1-r)*a+r*b ≤ (1-r)*c+r*f := add_le_add
    (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr ru)) (mul_le_mul_of_nonneg_left bf rp)
  have ld : d ≤ z := by rw [ed,ez]; exact mix bx cy
  have lz : L ≤ z := by linarith only [ez,mix lx ly]
  have uz : z ≤ 1 := by linarith only [ez,mix ux uy]
  have eq : sc d = (1-r)*sc b+r*sc c := by
    have lp : 0 < L := by norm_num [L]
    unfold sc
    rcases side with ⟨h,k⟩|⟨h,k⟩
    · have j : d ≤ L := by linarith only [ed,mix h k]
      rw [max_eq_left ((div_le_one lp).mpr j),max_eq_left ((div_le_one lp).mpr h),
        max_eq_left ((div_le_one lp).mpr k)]
      ring
    · have j : L ≤ d := by linarith only [ed,mix h k]
      rw [max_eq_right ((one_le_div lp).mpr j),max_eq_right ((one_le_div lp).mpr h),
        max_eq_right ((one_le_div lp).mpr k),ed]
      ring
  have cf (x b : ℝ) : sc b * center x b v = (x+sc b*(3*v))/4 := by
    unfold center
    rw [← mul_div_assoc,mul_add,mul_div_cancel₀ _ (scale_pos b).ne']
  have e : sc d*center z d v = (1-r)*(sc b*center x b v)+r*(sc c*center y c v) := by
    rw [cf,cf,cf,ez,eq]
    ring
  obtain ⟨s1,s2⟩ := limits lv uv lx ux bx
  obtain ⟨u1,u2⟩ := limits lv uv ly uy cy
  obtain ⟨w1,w2⟩ := limits lv uv lz uz ld
  have g := mul_le_mul_of_nonneg_left
    (condorcet_clock_spread_perspective t s1 s2 u1 u2 w1 w2 lv
     (scale_pos b).le (scale_pos c).le rp ru eq e) ap
  unfold good at hx hy ⊢
  refine g.trans ?_
  rw [ez,ed]
  linarith only [mix hx hy]

lemma vertical (lv : L ≤ v) (uv : v ≤ 1) (ap : 0 ≤ A)
    (lx : L ≤ x) (ux : x ≤ 1) (bd : b ≤ d) (dx : d ≤ x)
    (low : good v t C D E A x b) (up : good v t C D E A x x)
    (mid : b ≤ L → good v t C D E A x L) :
    good v t C D E A x d := by
  have vert {a c : ℝ} (ac : a ≤ d) (dc : d ≤ c) (cx : c ≤ x)
      (side : (a ≤ L ∧ c ≤ L) ∨ (L ≤ a ∧ L ≤ c))
      (g : good v t C D E A x a) (h : good v t C D E A x c) :
      good v t C D E A x d := by
    obtain ⟨r,rp,ru,eq⟩ := ClockMean.lin ac dc
    exact combine lv uv ap lx ux (ac.trans dx) lx ux cx rp ru (by ring) eq side g h
  rcases le_total L b with h|h
  · exact vert bd dx le_rfl (.inr ⟨h,lx⟩) low up
  rcases le_total d L with u|u
  · exact vert bd u lx (.inl ⟨h,le_rfl⟩) low (mid h)
  · exact vert u dx le_rfl (.inr ⟨le_rfl,lx⟩) (mid h) up
end
end ClockCorner

open ClockMean ClockCorner
set_option maxHeartbeats 4000000

theorem condorcet_clock_terminal_six
    (v t C D E A f k u c d x b : ℝ) (lv : L ≤ v) (uv : v ≤ 1) (ap : 0 ≤ A)
    (lf : L ≤ f) (fk : f ≤ k) (ku : k ≤ u) (u1 : u ≤ 1)
    (cl : c ≤ L) (dl : d ≤ L) (fx : f ≤ x) (x1 : x ≤ 1) (bx : b ≤ x)
    (edge :
      (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = (1-r)*f+r*k ∧ (1-r)*c+r*d ≤ b) ∨
      (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = (1-r)*k+r*u ∧ (1-r)*d+r*L ≤ b) ∨
      (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = (1-r)*u+r*1 ∧ (1-r)*L+r*1 ≤ b))
    (p : good v t C D E A f c) (q : good v t C D E A f L)
    (s : good v t C D E A f f) (z : good v t C D E A k d)
    (w : good v t C D E A u L) (j : good v t C D E A 1 1) :
    good v t C D E A x b := by
  have lx := lf.trans fx
  have lk := lf.trans fk
  have lu := lk.trans ku
  have k1 := ku.trans u1
  have f1 := fk.trans k1
  have up : good v t C D E A x x := by
    obtain ⟨r,h,g,e⟩ := ClockMean.lin fx x1
    exact combine lv uv ap lf f1 le_rfl (lu.trans u1) le_rfl le_rfl h g e e
      (.inr ⟨lf,lu.trans u1⟩) s j
  have mid (xu : x ≤ u) : good v t C D E A x L := by
    obtain ⟨r,h,g,e⟩ := ClockMean.lin fx xu
    exact combine lv uv ap lf f1 lf lu u1 lu h g e (by ring) (.inl ⟨le_rfl,le_rfl⟩) q w
  rcases edge with ⟨r,h,g,e,l⟩|⟨r,h,g,e,l⟩|⟨r,h,g,e,l⟩
  · have xu : x ≤ u := by
      linarith only [e,ku,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr fk)]
    exact vertical lv uv ap lx x1 l bx
      (combine lv uv ap lf f1 (cl.trans lf) lk k1 (dl.trans lk) h g e rfl
      (.inl ⟨cl,dl⟩) p z) up (fun _ => mid xu)
  · have xu : x ≤ u := by
      linarith only [e,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr ku)]
    exact vertical lv uv ap lx x1 l bx
      (combine lv uv ap lk k1 (dl.trans lk) lu u1 lu h g e rfl
      (.inl ⟨dl,le_rfl⟩) z w) up (fun _ => mid xu)
  · have a := combine lv uv ap lu u1 lu (lu.trans u1) le_rfl le_rfl h g e rfl
      (.inr ⟨le_rfl,lu.trans u1⟩) w j
    apply vertical lv uv ap lx x1 l bx a up
    intro aL
    have low : L ≤ (1-r)*L+r*1 := by
      linarith only [mul_nonneg h (sub_nonneg.mpr (lu.trans u1))]
    rwa [le_antisymm aL low] at a
