import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetSeededClockConvergence
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSaturationBand
import AFTD.Kb.GameTheoryEconomics.CondorcetSeededClockSaturation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrimitiveControl

/-!
# condorcet_clock_support_limit

Topic: social_choice   Node: 1cabdeaf7745

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

Suppose a family of nondecreasing unit-valued functions on (0,1) is closed under pointwise limits and seeded mixtures of the unary and four-copy clock gates. Suppose it contains H with H(c)=0 and with increments above c at least one twelfth of length. Write G(x)=A x+B(1−(1−x)⁴), P(x)=G(x)/x extended continuously and S=G′. Assume that some w in the unit interval satisfies c S(w)<1 and either w=0 or c P(w)>1. For any R in the unit interval with c P(R(t)) and t S(R(t)) at most one, with one tight or R(t)=0, the family contains a member zero at c and agreeing with R above c.
-/

open Set Filter Topology ClockSaturation
set_option maxHeartbeats 4500000
set_option maxRecDepth 2800
namespace ClockSupport

structure Family (Q : Set (ℝ → ℝ)) : Prop where
  valid : ∀ f ∈ Q, MonotoneOn f (Set.Ioo 0 1) ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ∈ Set.Icc (0:ℝ) 1
  closed : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n ∈ Q) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ l : ℝ, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds l)) →
      ∃ L ∈ Q, ∀ t ∈ Set.Ioo (0:ℝ) 1, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds (L t))
  act : ∀ H ∈ Q, ∀ F ∈ Q, ∀ a b e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ e → a+b+e=1 →
      ∃ Y ∈ Q,
        let V := fun x => a*F x + b*(1-(1-F x)^4)
        (∀ x ∈ Set.Ioo (0:ℝ) 1, Y x ≤ e*H x+x*V x) ∧
        (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x ≤ y →
          e*(H y-H x)+x*(V y-V x) ≤ Y y-Y x ∧ Y y-Y x ≤ e*(H y-H x)+y*(V y-V x))
variable {Q : Set (ℝ → ℝ)} {c a b e w : ℝ} {H : ℝ → ℝ}

lemma slopes (ha : 0 ≤ a) (hb : 0 < b)
    (u x y : ℝ) (hu : 0 ≤ u) (ux : u ≤ x) (xy : x ≤ y) (hy : y ≤ 1) :
    S a b y*(y-x) ≤ G a b y - G a b x ∧ G a b y - G a b x ≤ S a b u*(y-x) := by
  refine ⟨tangent a b _ _ hb.le xy hy,?_⟩
  have anti (v : ℝ) (uv : u ≤ v) (v1 : v ≤ 1) : S a b v ≤ S a b u := by
    rcases uv.eq_or_lt with h|h
    · rw [h]
    exact (antiS a hb h v1).le
  have d := mul_le_mul_of_nonneg_right
    (show 3*S a b x+S a b y ≤ 4*S a b u by linarith only [anti x ux (xy.trans hy),anti y (ux.trans xy) hy])
    (sub_nonneg.mpr xy)
  have r : 4*(G a b y - G a b x) ≤ (3*S a b x+S a b y)*(y-x) :=
    ClockBand.secant _ _ _ _ hb.le xy hy
  linarith only [d,r]

lemma spos (ha : 0 ≤ a) (hb : 0 < b) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ S a b v := by
  have hv1 := sub_nonneg.mpr hv.2
  unfold S
  positivity

lemma gmono (ha : 0 ≤ a) (hb : 0 < b) : MonotoneOn (G a b) (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  exact sub_nonneg.mp ((mul_nonneg (spos ha hb y hy) (sub_nonneg.mpr h)).trans
    (tangent a b x y hb.le h hy.2))

lemma grow (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 < b)
    (hw : w ∈ Icc (0:ℝ) 1) (wt : w = 0 ∨ 1 ≤ c*P a b w)
    (v : ℕ → ℝ) (h : ℝ) (hpos : 0 < h)
    (bd : ∀ n, v n ∈ Icc (0:ℝ) 1) (step : ∀ n, h+c*G a b (v n) ≤ v (n+1)) :
    ∃ k, ∀ n ≥ k, w ≤ v n := by
  rcases wt with eq|l
  · exact ⟨0,fun n _ => eq.trans_le (bd n).1⟩
  have aux (n : ℕ) : min w (n*h) ≤ v n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact (min_le_right _ _).trans (bd 0).1
    | succ n ih =>
      have hstep := step n
      rcases le_or_gt w (v n) with ge|lt
      · have t := mul_le_mul_of_nonneg_left (gmono ha hb hw (bd n) ge) hc.le
        rw [factor _ _ w] at t
        exact (min_le_left _ _).trans (by linarith only [t,hstep,hpos,mul_le_mul_of_nonneg_left l hw.1])
      have last := (min_le_iff.mp ih).resolve_left (not_le.mpr lt)
      have le : 1 ≤ c*P a b (v n) :=
        l.trans (mul_le_mul_of_nonneg_left (antiP a hb lt hw.2).le hc.le)
      rw [factor] at hstep
      refine (min_le_right _ _).trans ?_
      push_cast
      linarith only [last,hstep,mul_le_mul_of_nonneg_left le (bd n).1]
  obtain ⟨k,hk⟩ := exists_nat_gt (w/h)
  refine ⟨k,fun n hn => ?_⟩
  have nle : w ≤ n*h := ((div_lt_iff₀ hpos).1 hk).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hpos.le)
  simpa only [min_eq_left nle] using aux n

lemma Family.zero (D : Family Q) (hc : 0 < c) (hc' : c < 1)
    {f : ℝ → ℝ} (hf : f ∈ Q) (hz : f c = 0)
    (t) (ht : t ∈ Ioo (0:ℝ) 1) (le : t ≤ c) : f t = 0 :=
  le_antisymm (((D.valid _ hf).1 ht ⟨hc,hc'⟩ le).trans_eq hz) ((D.valid _ hf).2 t ht).1

lemma Family.stationary (D : Family Q) (hc : 0 < c) (hc' : c < 1)
    (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < e) (sum : a+b+e=1)
    (hw : w ∈ Icc (0:ℝ) 1) (ws : c*S a b w < 1) (wt : w = 0 ∨ 1 ≤ c*P a b w)
    (hq : H ∈ Q) (hz : H c = 0)
    (seed : ∀ x ∈ Ioo c 1, ∀ y ∈ Ioo c 1, x < y → (y-x)/12 ≤ H y-H x) :
    ∃ L ∈ Q, L c = 0 ∧
      (∀ x ∈ Ioo c 1, e*H x+c*G a b (L x) ≤ L x ∧ L x ≤ e*H x+x*G a b (L x)) ∧
      (∀ x ∈ Ioo c 1, ∀ y ∈ Ioo c 1, x ≤ y →
        e*(H y-H x)+x*(G a b (L y)-G a b (L x)) ≤ L y-L x ∧
        L y-L x ≤ e*(H y-H x)+y*(G a b (L y)-G a b (L x))) := by
  classical
  let Y (f : Q) := D.act H hq f.val f.property a b e ha hb.le he.le sum
  let op (f : Q) : Q := ⟨(Y f).choose,(Y f).choose_spec.1⟩
  let Z (n : ℕ) := op^[n] (⟨H,hq⟩ : Q)
  let F (n : ℕ) := (Z n).val
  have fq (n) : F n ∈ Q := (Z n).property
  have ok (n) := D.valid _ (fq n)
  have hc0 : c ∈ Ioo (0:ℝ) 1 := ⟨hc,hc'⟩
  have imp (x) (hx : x ∈ Ioo c 1) : x ∈ Ioo (0:ℝ) 1 := ⟨hc.trans hx.1,hx.2⟩
  have bd (n x) (hx : x ∈ Ioo c 1) := (ok n).2 x (imp x hx)
  have step (n : ℕ) :
      (∀ x ∈ Ioo (0:ℝ) 1, F (n+1) x ≤ e*H x+x*G a b (F n x)) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x ≤ y →
        e*(H y-H x)+x*(G a b (F n y)-G a b (F n x)) ≤ F (n+1) y-F (n+1) x ∧
        F (n+1) y-F (n+1) x ≤ e*(H y-H x)+y*(G a b (F n y)-G a b (F n x))) := by
    have r : F (n+1) = (op (Z n)).val := by
      unfold F Z
      rw [Function.iterate_succ_apply']
    rw [r]
    exact (Y (Z n)).choose_spec.2
  have zero (n) : F n c = 0 := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      have u := (step n).1 c hc0
      rw [ih,hz] at u
      exact le_antisymm (by simpa [G] using u) ((ok _).2 _ hc0).1
  have low (n x) (hx : x ∈ Ioo c 1) : e*H x+c*G a b (F n x) ≤ F (n+1) x := by
    have h := ((step n).2 c hc0 x (imp x hx) hx.1.le).1
    rw [zero n,zero (n+1),hz,show G a b 0 = 0 by simp [G]] at h
    simpa using h
  let I (n : ℕ) (x : ℝ) := e*H x+x*G a b (F n x)-F (n+1) x
  have range (n x) (hx : x ∈ Ioo c 1) : 0 ≤ I n x ∧ I n x ≤ x-c := by
    have ub : G a b (F n x) ≤ G a b 1 :=
      gmono ha hb (bd _ _ hx) ⟨zero_le_one,le_rfl⟩ (bd _ _ hx).2
    rw [show G a b 1 = a+b by simp [G]] at ub
    have e' := mul_le_mul_of_nonneg_left (show G a b (F n x) ≤ 1 by linarith) (sub_nonneg.mpr hx.1.le)
    exact ⟨sub_nonneg.mpr ((step n).1 x (imp x hx)),by unfold I; linarith only [e',low n x hx]⟩
  have sand (n x) (hx : x ∈ Ioo c 1) (y) (hy : y ∈ Ioo c 1) (xy : x ≤ y) :
      (y-x)*G a b (F n x) ≤ I n y-I n x ∧ I n y-I n x ≤ (y-x)*G a b (F n y) := by
    obtain ⟨l,r⟩ := (step n).2 x (imp x hx) y (imp y hy) xy
    unfold I
    constructor <;> linarith only [l,r]
  have conv : ∀ t ∈ Ioo c 1, ∃ l, Tendsto (fun n => F n t) atTop (𝓝 l) := by
    refine condorcet_seeded_clock_convergence c hc.le hc' (G a b) (S a b) (fun x => e*H x)
      F I ?_ (spos ha hb) (slopes ha hb) ?_ bd ?_ ?_
      (fun n x hx y hy le => (sand n x hx y hy le).2) ?_ ?_ ⟨w,hw,ws,?_⟩
    · unfold G
      fun_prop
    · intro T ht
      obtain ⟨p,cp,pt⟩ := exists_between ht.1
      refine ⟨p,e/12,cp,pt,by positivity,?_⟩
      intro x y px xy yt
      have sx : x ∈ Ioo c 1 := ⟨cp.trans_le px,xy.trans (yt.trans ht.2)⟩
      have sy : y ∈ Ioo c 1 := ⟨sx.1.trans xy,yt.trans ht.2⟩
      linarith only [mul_le_mul_of_nonneg_left (seed x sx y sy xy) he.le]
    · exact fun n => (ok n).1.mono (fun {x} h => imp x h)
    · intro n t ht
      unfold I
      ring
    · intro n m x hx
      rw [abs_le]
      constructor <;> linarith only [range n x hx,range m x hx]
    · intro n m x hx y hy xy M _ h
      have inn (t) (ht : t ∈ Icc x y) : t ∈ Ioo c 1 := ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
      have gm (k) : MonotoneOn (fun t => G a b (F k t)) (Icc x y) := by
        intro u hu v hv hle
        exact gmono ha hb (bd k u (inn u hu)) (bd k v (inn v hv))
          ((ok k).1 (imp u (inn u hu)) (imp v (inn v hv)) hle)
      rw [show I n y-I m y-(I n x-I m x) = I n y-I n x-(I m y-I m x) by ring]
      exact condorcet_clock_primitive_control x y M xy _ _ (I n) (I m) (gm n) (gm m)
        (fun u hu v hv => sand n u (inn u hu) v (inn v hv))
        (fun u hu v hv => sand m u (inn u hu) v (inn v hv)) h
    · intro x hx
      obtain ⟨y,cy,yx⟩ := exists_between hx.1
      have hy : y ∈ Ioo c 1 := ⟨cy,yx.trans hx.2⟩
      have positive : 0 < H x := by
        linarith only [((D.valid H hq).2 y (imp y hy)).1,seed y hy x hx yx,yx]
      exact grow hc ha hb hw wt (fun n => F n x) _ (mul_pos he positive)
        (fun n => bd n x hx) (fun n => low n x hx)
  have allconv (x) (hx : x ∈ Ioo (0:ℝ) 1) : ∃ l, Tendsto (fun n => F n x) atTop (𝓝 l) := by
    rcases lt_or_ge c x with h|h
    · exact conv x ⟨h,hx.2⟩
    exact ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (D.zero hc hc' (fq n) (zero n) x hx h).symm)⟩
  obtain ⟨L,hL,hlim⟩ := D.closed F fq allconv
  have z : L c = 0 := tendsto_nhds_unique (hlim c hc0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (zero n).symm))
  have gl (x) (hx : x ∈ Ioo c 1) :
      Tendsto (fun n => G a b (F n x)) atTop (𝓝 (G a b (L x))) := by
    have hcont : Continuous (G a b) := by unfold G; fun_prop
    exact hcont.continuousAt.tendsto.comp (hlim x (imp x hx))
  have shift (x) (hx : x ∈ Ioo c 1) :
      Tendsto (fun n => F (n+1) x) atTop (𝓝 (L x)) :=
    (hlim x (imp x hx)).comp (tendsto_add_atTop_nat 1)
  refine ⟨L,hL,z,?_,?_⟩
  · intro x hx
    exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.add ((gl x hx).const_mul c))
        (shift x hx) (fun n => low n x hx),
      le_of_tendsto_of_tendsto' (shift x hx)
        (tendsto_const_nhds.add ((gl x hx).const_mul x)) (fun n => (step n).1 x (imp x hx))⟩
  · intro x hx y hy xy
    have ds := (shift y hy).sub (shift x hx)
    have gs := (gl y hy).sub (gl x hx)
    exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (gs.const_mul x)) ds
        (fun n => ((step n).2 x (imp x hx) y (imp y hy) xy).1),
      le_of_tendsto_of_tendsto' ds (tendsto_const_nhds.add (gs.const_mul y))
        (fun n => ((step n).2 x (imp x hx) y (imp y hy) xy).2)⟩
end ClockSupport
open ClockSupport

theorem condorcet_clock_support_limit
    (Q : Set (ℝ → ℝ))
    (valid : ∀ f ∈ Q, MonotoneOn f (Set.Ioo 0 1) ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ∈ Set.Icc (0:ℝ) 1)
    (closed : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n ∈ Q) →
      (∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ l : ℝ, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds l)) →
      ∃ L ∈ Q, ∀ t ∈ Set.Ioo (0:ℝ) 1, Filter.Tendsto (fun n => f n t) Filter.atTop (nhds (L t)))
    (act : ∀ H ∈ Q, ∀ F ∈ Q, ∀ a b e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ e → a+b+e=1 →
      ∃ Y ∈ Q,
        let V := fun x => a*F x + b*(1-(1-F x)^4)
        (∀ x ∈ Set.Ioo (0:ℝ) 1, Y x ≤ e*H x+x*V x) ∧
        (∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y ∈ Set.Ioo (0:ℝ) 1, x ≤ y →
          e*(H y-H x)+x*(V y-V x) ≤ Y y-Y x ∧ Y y-Y x ≤ e*(H y-H x)+y*(V y-V x)))
    (c A B w : ℝ) (hc : 0 < c) (hc' : c < 1) (ha : 0 ≤ A) (hb : 0 < B) (sum : A+B=1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (ws : c*(A+4*B*(1-w)^3) < 1)
    (wp : w = 0 ∨ 1 < c*(A+B*(1+(1-w)+(1-w)^2+(1-w)^3)))
    (H : ℝ → ℝ) (hq : H ∈ Q) (zero : H c = 0)
    (seed : ∀ x ∈ Set.Ioo c 1, ∀ y ∈ Set.Ioo c 1, x < y → (y-x)/12 ≤ H y-H x)
    (R : ℝ → ℝ) (shape : ∀ t ∈ Set.Ioo c 1,
      R t ∈ Set.Icc (0:ℝ) 1 ∧
      c*(A+B*(1+(1-R t)+(1-R t)^2+(1-R t)^3)) ≤ 1 ∧
      t*(A+4*B*(1-R t)^3) ≤ 1 ∧
      (R t = 0 ∨ c*(A+B*(1+(1-R t)+(1-R t)^2+(1-R t)^3)) = 1 ∨
        t*(A+4*B*(1-R t)^3) = 1)) :
    ∃ L ∈ Q, L c = 0 ∧ ∀ t ∈ Set.Ioo c 1, L t = R t := by
  classical
  let D : Family Q := ⟨valid,closed,act⟩
  change c*S A B w < 1 at ws
  change w = 0 ∨ 1 < c*P A B w at wp
  have p0 : 0 < P A B w := by
    have := sub_nonneg.mpr hw.2
    unfold P
    positivity
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (w = 0 ∨ 1 ≤ (1-δ)*(c*P A B w)) := by
    rcases wp with eq|lt
    · exact ⟨1/2,by norm_num,by norm_num,Or.inl eq⟩
    let z := c*P A B w
    have zp := mul_pos hc p0
    refine ⟨(z-1)/(2*z),div_pos (sub_pos.mpr lt) (by unfold z; positivity),?_,Or.inr ?_⟩
    · rw [div_lt_iff₀ (by unfold z; positivity)]
      unfold z
      linarith
    · have h : (z-1)/(2*z)*(2*z) = z-1 := div_mul_cancel₀ _ (by unfold z; positivity)
      unfold z at *
      linarith only [h,lt]
  obtain ⟨δ,dp,d1,dw⟩ := hδ
  let e (n : ℕ) := δ*(1/((n:ℝ)+1))
  have ez : Tendsto e atTop (𝓝 0) := by
    simpa [e] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have ep (n) : 0 < e n := by unfold e; positivity
  have ed (n) : e n ≤ δ := by
    unfold e
    exact mul_le_of_le_one_right dp.le
      ((div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr (by simp))
  have en (n) : e n ∈ Icc (0:ℝ) 1 := ⟨(ep n).le,(ed n).trans d1.le⟩
  have l1 (n) : 0 < 1-e n := sub_pos.mpr ((ed n).trans_lt d1)
  let a (n) := (1-e n)*A
  let b (n) := (1-e n)*B
  have all (n : ℕ) : ∃ L ∈ Q, L c = 0 ∧
      (∀ x ∈ Ioo c 1, e n*H x+c*G (a n) (b n) (L x) ≤ L x ∧
          L x ≤ e n*H x+x*G (a n) (b n) (L x)) ∧
      (∀ x ∈ Ioo c 1, ∀ y ∈ Ioo c 1, x ≤ y →
        e n*(H y-H x)+x*(G (a n) (b n) (L y)-G (a n) (b n) (L x)) ≤ L y-L x ∧
        L y-L x ≤ e n*(H y-H x)+y*(G (a n) (b n) (L y)-G (a n) (b n) (L x))) := by
    refine D.stationary hc hc' (mul_nonneg (l1 n).le ha) (mul_pos (l1 n) hb) (ep n)
      ?_ hw ?_ ?_ hq zero seed
    · rw [←mul_add,sum]
      ring
    · have h := mul_nonneg (mul_nonneg hc.le (ep n).le) (spos ha hb w hw)
      unfold S at h ws ⊢
      linarith only [h,ws]
    · rcases dw with eq|h
      · exact Or.inl eq
      refine Or.inr ?_
      have bound := h.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (ed n) (1:ℝ)) (mul_pos hc p0).le)
      unfold P at bound ⊢
      linarith only [bound]
  choose F fq fz lo jump using all
  have seedpos (x) (hx : x ∈ Ioo c 1) : 0 < H x := by
    obtain ⟨y,cy,yx⟩ := exists_between hx.1
    have hy : y ∈ Ioo c 1 := ⟨cy,yx.trans hx.2⟩
    linarith only [((valid H hq).2 y ⟨hc.trans cy,hy.2⟩).1,seed y hy x hx yx,yx]
  have limit (t) (ht : t ∈ Ioo c 1) : Tendsto (fun n => F n t) atTop (𝓝 (R t)) := by
    obtain ⟨hr,cp,ts,tight⟩ := shape t ht
    have inn (x) (hx : x ∈ Ioc c t) : x ∈ Ioo c 1 := ⟨hx.1,hx.2.trans_lt ht.2⟩
    have sub : Ioc c t ⊆ Ioo (0:ℝ) 1 :=
      fun x hx => ⟨hc.trans hx.1,hx.2.trans_lt ht.2⟩
    have bd (n) (x) (hx : x ∈ Ioc c t) := (valid _ (fq n)).2 x (sub hx)
    have g0 (n) (x) (hx : x ∈ Ioc c t) : 0 ≤ G (a n) (b n) (F n x) := by
      have l := gmono (mul_nonneg (l1 n).le ha) (mul_pos (l1 n) hb)
        ⟨le_rfl,zero_le_one⟩ (bd n x hx) (bd n x hx).1
      simpa [G,a,b] using l
    have feq (n x) : (1-e n)*(A*x+B*(1-(1-x)^4)) = G (a n) (b n) x := by
      unfold a b G
      ring
    refine condorcet_seeded_clock_saturation A B c t (R t) ha hb hc ht.1 hr cp ts tight
      F (fun n x => e n*H x) e en ez ?_ ?_ (fun n => ((valid _ (fq n)).1.mono sub)) ?_ ?_ ?_
    · intro n x hx
      exact ⟨lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos (ep n) (seedpos _ (inn _ hx)))
        (mul_nonneg hc.le (g0 n x hx))) (lo n x (inn _ hx)).1,(bd n x hx).2⟩
    · intro n x hx
      obtain ⟨h0,h1⟩ := (valid H hq).2 x (sub hx)
      exact ⟨mul_nonneg (ep n).le h0,mul_le_of_le_one_right (ep n).le h1⟩
    · intro n x hx y hy h
      exact mul_lt_mul_of_pos_left (by linarith only [seed x (inn _ hx) y (inn _ hy) h,h]) (ep n)
    · intro n x hx
      dsimp only
      rw [feq]
      have l := lo n x (inn x hx)
      have xpos := hc.trans hx.1
      have sp := mul_pos (ep n) (seedpos x (inn x hx))
      have ub := mul_le_of_le_one_right (ep n).le ((valid H hq).2 x (sub hx)).2
      constructor <;> linarith only [l.1,l.2,sp,ub]
    · intro n x hx y hy xy
      dsimp only
      rw [feq,feq,←mul_sub]
      exact jump n x (inn _ hx) y (inn _ hy) xy
  have cv (t) (ht : t ∈ Ioo (0:ℝ) 1) : ∃ l, Tendsto (fun n => F n t) atTop (𝓝 l) := by
    rcases lt_or_ge c t with h|h
    · exact ⟨_,limit t ⟨h,ht.2⟩⟩
    exact ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (D.zero hc hc' (fq n) (fz n) t ht h).symm)⟩
  obtain ⟨L,hL,lim⟩ := closed F fq cv
  exact ⟨L,hL,tendsto_nhds_unique (lim c ⟨hc,hc'⟩)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (fz n).symm)),
    fun t ht => tendsto_nhds_unique (lim t ⟨hc.trans ht.1,ht.2⟩) (limit t ht)⟩
