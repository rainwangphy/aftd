import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSupportLimit
import AFTD.Kb.GameTheoryEconomics.CondorcetSeededClockSaturation

/-!
# condorcet_clock_floor_forcing

Topic: social_choice   Node: e36be70d8d2b

Provenance: helper lemma. OP-4157, IN-2587. Obstruction to the particular fold certificate for the election problem in https://hexagonmath.org/pdf/2611.00898v1. The mixture in 74479 and the cumulative arithmetic in 74506 are described in state/campaigns/condorcet_four_tools/floor_laws.md.

A pointwise sequentially closed family of nondecreasing functions valued in [0,1] on (0,1), containing the regular clock and closed under seeded gate mixtures, contains a clock distribution with a specified earliest arrival a between one quarter and one. Its value is zero at a. Above a its survival is the smaller of q and the critical survival (4t) to the power −1/3, where a(1+q)(1+q²)=1.
-/

open Set Filter Topology ClockSaturation ClockSupport
set_option maxHeartbeats 4100000
set_option maxRecDepth 2800
namespace FloorClock

lemma chooseShape (c A B : ℝ) (hc : 0 < c) (hc' : c < 1) (ha : 0 ≤ A) (hb : 0 < B)
    (sum : A+B = 1) :
    ∃ R : ℝ → ℝ, ∀ t ∈ Ioo c 1, R t ∈ Icc (0:ℝ) 1 ∧ c*P A B (R t) ≤ 1 ∧
      t*S A B (R t) ≤ 1 ∧ (R t = 0 ∨ c*P A B (R t) = 1 ∨ t*S A B (R t) = 1) := by
  classical
  have ex (t : ℝ) : ∃ r : ℝ, t ∈ Ioo c 1 → r ∈ Icc (0:ℝ) 1 ∧ c*P A B r ≤ 1 ∧
      t*S A B r ≤ 1 ∧ (r = 0 ∨ c*P A B r = 1 ∨ t*S A B r = 1) := by
    by_cases ht : t ∈ Ioo c 1
    · let f (u : ℝ) := max (c*P A B u) (t*S A B u)
      rcases le_or_gt (f 0) 1 with h|h
      · obtain ⟨a,b⟩ := max_le_iff.mp h
        exact ⟨0,fun _ => ⟨⟨le_rfl,zero_le_one⟩,a,b,Or.inl rfl⟩⟩
      have cu : ContinuousOn f (Icc (0:ℝ) 1) := by unfold f P S; fun_prop
      have endpt : f 1 ≤ 1 := by
        have tp := hc.trans ht.1
        have z := mul_pos tp hb
        simp only [f,P,S,sub_self,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
          add_zero,mul_one,mul_zero,sum]
        exact max_le hc'.le (by nlinarith [ht.2])
      obtain ⟨r,hr,he⟩ := intermediate_value_Icc' zero_le_one cu (show (1:ℝ) ∈ Icc (f 1) (f 0) from
        ⟨endpt,h.le⟩)
      have a : c*P A B r ≤ 1 := (le_max_left _ _).trans_eq he
      have b : t*S A B r ≤ 1 := (le_max_right _ _).trans_eq he
      refine ⟨r,fun _ => ⟨hr,a,b,Or.inr ?_⟩⟩
      unfold f at he
      rcases le_total (c*P A B r) (t*S A B r) with e|e
      · exact Or.inr ((max_eq_right e).symm.trans he)
      · exact Or.inl ((max_eq_left e).symm.trans he)
    exact ⟨0,fun h => (ht h).elim⟩
  choose R h using ex
  exact ⟨R,h⟩

lemma density {a A B : ℝ} {H : ℝ → ℝ} (ha : 0 < a) (hb : 0 ≤ B) (hb' : B ≤ 1)
    (mon : MonotoneOn H (Ioo 0 1)) (bd : ∀ t ∈ Ioo (0:ℝ) 1, H t ∈ Icc (0:ℝ) 1)
    (eq : ∀ t ∈ Ioo a 1, t*S A B (H t) = 1) :
    ∀ x ∈ Ioo a 1, ∀ y ∈ Ioo a 1, x < y → (y-x)/12 ≤ H y-H x := by
  intro x hx y hy xy
  have ux : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2⟩
  have uy : y ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hy.1,hy.2⟩
  let u := 1-H x
  let v := 1-H y
  have h := mon ux uy xy.le
  have uu : 0 ≤ u := sub_nonneg.mpr (bd x ux).2
  have vu : 0 ≤ v := sub_nonneg.mpr (bd y uy).2
  have ul : u ≤ 1 := sub_le_self _ (bd x ux).1
  have vl : v ≤ 1 := sub_le_self _ (bd y uy).1
  have c : u^2+u*v+v^2 ≤ 3 := by
    have t1 := mul_le_mul ul ul uu zero_le_one
    have t2 := mul_le_mul ul vl vu zero_le_one
    have t3 := mul_le_mul vl vl vu zero_le_one
    nlinarith only [t1,t2,t3]
  have a1 := mul_le_mul ux.2.le uy.2.le uy.1.le zero_le_one
  have a2 : x*y*B ≤ 1 := (mul_le_mul a1 hb' hb (by norm_num)).trans (by norm_num)
  have e1 := mul_le_mul a2 c (by positivity) zero_le_one
  have e2 := mul_le_mul_of_nonneg_right e1 (sub_nonneg.mpr h)
  have e3 := congrArg (fun z => y*z) (eq x hx)
  have e4 := congrArg (fun z => x*z) (eq y hy)
  dsimp only [S] at e3 e4
  unfold u v at e2
  linarith only [e2,e3,e4]

lemma second (q a : ℝ) (qp : 0 < q) (qu : q < 1) (ap : 0 < a)
    (eq : a*(1+q)*(1+q^2) = 1) :
    ∃ w ∈ Icc (0:ℝ) 1, a*S 0 1 w < 1 ∧ 1 < a*P 0 1 w := by
  have qt := mul_lt_mul_of_pos_right qu qp
  have q2 : q^2 < q := by nlinarith
  have q3 : q^3 < q^2 := by nlinarith [mul_lt_mul_of_pos_right q2 qp]
  have low : a*S 0 1 (1-q) < 1 := by
    have r : 4*q^3 < (1+q)*(1+q^2) := by linarith
    unfold S
    linarith only [mul_lt_mul_of_pos_left r ap,eq]
  have pc : a*P 0 1 (1-q) = 1 := by unfold P; linarith only [eq]
  have cont : Continuous (fun v => a*S 0 1 v) := by unfold S; fun_prop
  have inner : ∀ᶠ v in 𝓝[<] (1-q), a*S 0 1 v < 1 :=
    (cont.continuousAt.tendsto.eventually (gt_mem_nhds low)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ v in 𝓝[<] (1-q), 0 < v :=
    (lt_mem_nhds (sub_pos.mpr qu) : ∀ᶠ v in 𝓝 (1-q), 0 < v).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,⟨h,hw⟩,lt⟩ := ((inner.and pos).and self_mem_nhdsWithin).exists
  change w < 1-q at lt
  have l : 1-q ≤ 1 := sub_le_self _ qp.le
  exact ⟨w,⟨hw.le,lt.le.trans l⟩,h,pc.symm.trans_lt
    (mul_lt_mul_of_pos_left (antiP 0 zero_lt_one lt l) ap)⟩

end FloorClock

theorem condorcet_clock_floor_forcing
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
    (H : ℝ → ℝ) (hq : H ∈ Q) (zero : H (1/4) = 0)
    (reg : ∀ t ∈ Set.Ioo (1/4:ℝ) 1, 4*t*(1-H t)^3=1)
    (q a : ℝ) (qp : 0 < q) (qu : q < 1) (ap : 1/4 < a) (au : a < 1)
    (eq : a*(1+q)*(1+q^2) = 1) :
    ∃ L ∈ Q, L a = 0 ∧ ∀ t ∈ Set.Ioo a 1,
      1-q ≤ L t ∧ 4*t*(1-L t)^3 ≤ 1 ∧ (L t = 1-q ∨ 4*t*(1-L t)^3=1) := by
  have pos : 0 < a := by linarith
  let B := (1-a)/(3*a)
  let A := 1-B
  have bp : 0 < B := div_pos (sub_pos.mpr au) (by positivity)
  have bu : B < 1 := (div_lt_iff₀ (by positivity : 0 < 3*a)).mpr (by linarith)
  have ha : 0 ≤ A := sub_nonneg.mpr bu.le
  have sum : A+B = 1 := sub_add_cancel _ _
  have at0 : a*S A B 0 = 1 := by
    have h : B*(3*a) = 1-a := div_mul_cancel₀ _ (by positivity)
    unfold S A
    linarith only [h]
  have s0 : (1/4)*S A B 0 < 1 := by
    unfold S A
    linarith only [bu]
  have p0 : (1/4)*P A B 0 < 1 := by
    unfold P A
    linarith only [bu]
  have seed := FloorClock.density (a:=1/4) (A:=0) (B:=1) (by norm_num) zero_le_one le_rfl
    (valid _ hq).1 (valid _ hq).2 (fun t ht => by unfold S; linarith only [reg t ht])
  obtain ⟨R,hR⟩ := FloorClock.chooseShape (1/4) A B (by norm_num) (by norm_num) ha bp sum
  obtain ⟨K,hk,_,k⟩ := condorcet_clock_support_limit Q valid closed act (1/4) A B 0
    (by norm_num) (by norm_num) ha bp sum ⟨le_rfl,zero_le_one⟩ s0 (Or.inl rfl) H hq zero seed R hR
  have dich (t) (ht : t ∈ Ioo (1/4:ℝ) 1) :
      t*S A B (K t) ≤ 1 ∧ (K t = 0 ∨ t*S A B (K t) = 1) := by
    rw [k t ht]
    obtain ⟨hr,_,l,z⟩ := hR t ht
    refine ⟨l,z.imp_right ?_⟩
    rintro (e|e)
    · have lt : (1/4)*P A B (R t) < 1 := by
        rcases hr.1.eq_or_lt with h|h
        · rw [←h]
          exact p0
        exact lt_trans (mul_lt_mul_of_pos_left (antiP A bp h hr.2) (by norm_num)) p0
      exact (lt.ne e).elim
    exact e
  have ka : K a = 0 := by
    rcases (dich a ⟨ap,au⟩).2 with z|e
    · exact z
    have b := (valid _ hk).2 a ⟨pos,au⟩
    by_contra h
    have l := mul_lt_mul_of_pos_left (antiS A bp (lt_of_le_of_ne b.1 (Ne.symm h)) b.2) pos
    linarith
  have dens : ∀ t ∈ Ioo a 1, t*S A B (K t)=1 := by
    intro t ht
    obtain ⟨l,z⟩ := dich t ⟨ap.trans ht.1,ht.2⟩
    rcases z with e|e
    · rw [e] at l
      have h : 0 < S A B 0 := by unfold S; linarith
      linarith only [l,at0,mul_lt_mul_of_pos_right ht.1 h]
    exact e
  have seed2 := FloorClock.density pos bp.le bu.le (valid _ hk).1 (valid _ hk).2 dens
  obtain ⟨w,hw,ws,wp⟩ := FloorClock.second q a qp qu pos eq
  obtain ⟨T,hT⟩ := FloorClock.chooseShape a 0 1 pos au le_rfl zero_lt_one (by norm_num)
  obtain ⟨L,hl,z,k2⟩ := condorcet_clock_support_limit Q valid closed act a 0 1 w pos au
    le_rfl zero_lt_one (by norm_num) hw ws (Or.inr wp) K hk ka seed2 T hT
  refine ⟨L,hl,z,?_⟩
  intro t ht
  rw [k2 t ht]
  obtain ⟨v,b,s,d⟩ := hT t ht
  have pq : a*P 0 1 (1-q) = 1 := by unfold P; linarith only [eq]
  have l : 1-q ≤ T t := by
    by_contra! h
    have p := mul_lt_mul_of_pos_left (antiP 0 zero_lt_one h (sub_le_self _ qp.le)) pos
    linarith
  refine ⟨l,by unfold S at s; linarith only [s],?_⟩
  rcases d with e|e|e
  · exact (by linarith : False).elim
  · left
    by_contra h
    have p := mul_lt_mul_of_pos_left (antiP 0 zero_lt_one (lt_of_le_of_ne l (Ne.symm h)) v.2) pos
    linarith
  right
  unfold S at e
  linarith only [e]
