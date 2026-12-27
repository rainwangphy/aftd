import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificate
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeSafeFallback
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCoverSound
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameToProtocol
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree

/-!
# cake_protocol_of_common_certificate

Topic: fair_division   Node: 769226371786

Provenance: helper lemma. step towards cake_common_query_curve

From cake_common_certificate n T ε, with n ≥ 2 and ε > 0, construct one deterministic RwCakeProtocol n that on every cake profile and every legal run produces a complete finite allocation with additive envy at most ε, and that on every profile where all measures μ i are equal uses at most T queries.
-/

noncomputable section
namespace CakeRun
open Finset MeasureTheory CakeGrid
open TwoIntervals (val splitval)
open scoped Classical
set_option maxHeartbeats 1200000

variable {n m : ℕ}

variable {μ : Fin n → Measure ℝ} {g : ℕ → ℝ}

def amounts (μ : Fin n → Measure ℝ) (g : ℕ → ℝ) (i : Fin n) (M : ℝ) (l : Fin m) : ℝ :=
  M * val μ i (g l,g (l.val+1))

lemma amounts_total (hm : is_cake_profile μ) (mon : Monotone g) (i : Fin n)
    (M : ℝ) {b : ℕ} (hb : b ≤ m) :
    total (m:=m) (amounts μ g i M) b = M * val μ i (g 0,g b) := by
  rw [CakeMassCompile.prefixVal hm mon,←CakeMassCompile.sumBefore _ _ hb,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [amounts,mul_ite,mul_zero]

lemma amounts_part (hm : is_cake_profile μ) (mon : Monotone g) (i : Fin n)
    (M : ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    part (m:=m) (amounts μ g i M) a b = M * val μ i (g a,g b) := by
  rw [part_diff _ hab,amounts_total hm mon i M hb,amounts_total hm mon i M (hab.trans hb),
    ←mul_sub,←splitval hm i (mon (Nat.zero_le a)) (mon hab),add_sub_cancel_left]

lemma amounts_diff (μ : Fin n → Measure ℝ) (g : ℕ → ℝ) (i j : Fin n)
    (o : Fin m → Fin n) (M : ℝ) :
    (∑ l : Fin m, amounts μ g i M l *
       (((if o l = j then 1 else 0) - (if o l = i then 1 else 0) : ℤ) : ℝ)) =
      M * (cake_piece_value μ m g o i j - cake_piece_value μ m g o i i) := by
  rw [cake_piece_value,cake_piece_value,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> norm_num [amounts,TwoIntervals.val]

variable {t r : ℕ} {ε : ℝ} {P : Rows n → Prop}

def Same (μ : Rows n) := ∀ i j, μ i = μ j

def charge (t r : ℕ) (μ : Rows n) (q : ℕ) := Same μ → q+r ≤ t

def Safe (n : ℕ) (ε : ℝ) := Win ε (fun _ : Rows n => True) (fun _ _ => True)

lemma orRestart (hs : Safe n ε) (C : Rows n → ℕ → Prop)
    (noCost : ∀ μ, ¬ Same μ → ∀ q, C μ q)
    (h : ∀ ν, is_cake_profile ν → P ν → Same ν → Win ε P C) : Win ε P C := by
  by_cases live : ∃ ν, is_cake_profile ν ∧ P ν ∧ Same ν
  · obtain ⟨ν,hν,q,eq⟩ := live
    exact h ν hν q eq
  apply Win.relax hs (fun _ _ _ => trivial)
  intro μ hm hp q _
  exact noCost μ (fun e => live ⟨μ,hm,hp,e⟩) q

structure Plan (n m t : ℕ) where
  owner : Fin m → Fin n
  w : Fin m → ℕ
  who : Fin t → Fin n
  lo : Fin t → ℕ
  hi : Fin t → ℕ

namespace Plan
variable (p : Plan n m t)
def mass (l : Fin m) := (p.w l : ℝ)
def M : ℝ := ∑ l, p.mass l
def rank (j : ℕ) := total p.mass j
def price (a : Fin t) := part p.mass (p.lo a) (p.hi a)

def Known (r j : ℕ) := j = 0 ∨ j = m ∨ ∃ a : Fin t, a.val < r ∧ p.hi a = j

structure Rules (ε : ℝ) : Prop where
  positive : 0 < p.M
  query : ∀ a, p.lo a < p.hi a ∧ p.hi a ≤ m ∧ p.Known a.val (p.lo a) ∧
    (¬ p.Known a.val (p.hi a) →
      cake_interval_cover p.who p.lo p.hi p.w (p.who a) a.val
        (fun l => if l.val < p.lo a then 1 else 0) (p.M - p.price a))
  final : ∀ i j, cake_interval_cover p.who p.lo p.hi p.w i t
    (fun l => (if p.owner l = j then 1 else 0) - (if p.owner l = i then 1 else 0))
    (ε*p.M)

structure Board (g : ℕ → ℝ) : Prop where
  zero : g 0 = 0
  one : g m = 1
  order : ∀ a b, p.rank a ≤ p.rank b → g a ≤ g b

structure Live (r : ℕ) (g : ℕ → ℝ) (μ : Rows n) : Prop where
  past : ∀ a : Fin t, a.val < r →
    p.M * (μ (p.who a)).real (Set.Icc (g (p.lo a)) (g (p.hi a))) = p.price a
  common : Same μ → ∀ i j, p.Known r j → p.M * data μ i (g j) = p.rank j

lemma rankMono : Monotone p.rank := total_mono (fun _l => Nat.cast_nonneg _)
lemma r0 : p.rank 0 = 0 := total_zero _
lemma rm : p.rank m = p.M := total_end _

variable {p}
lemma Board.mono (b : p.Board g) : Monotone g := fun i j h => b.order i j (p.rankMono h)
lemma Board.left (b : p.Board g) (i) : 0 ≤ g i := b.zero.symm.trans_le (b.mono (Nat.zero_le _))
lemma Board.right (b : p.Board g) {i} (hi : i ≤ m) : g i ≤ 1 := (b.mono hi).trans_eq b.one

lemma Known.weaken {i s : ℕ} (k : p.Known r i) (rs : r ≤ s) : p.Known s i := by
  rcases k with k|k|⟨a,h,e⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · exact Or.inr (Or.inr ⟨a,h.trans_le rs,e⟩)

lemma Rules.price_eq (h : p.Rules ε) (a : Fin t) :
    p.price a = p.rank (p.hi a) - p.rank (p.lo a) :=
  part_diff _ (h.query a).1.le

lemma Live.bound (h : p.Rules ε) (b : p.Board g) (hm : is_cake_profile μ)
    (w : p.Live r g μ) {i : Fin n} {d : Fin m → ℤ} {u : ℝ}
    (cov : cake_interval_cover p.who p.lo p.hi p.w i r d u) :
    ∑ l : Fin m, amounts μ g i p.M l * (d l : ℝ) ≤ u := by
  refine cake_interval_cover_sound cov (amounts μ g i p.M)
    (fun _ => mul_nonneg h.positive.le measureReal_nonneg) ?_ ?_
  · change ∑ l : Fin m, amounts μ g i p.M l = p.M
    rw [←total_end,amounts_total hm b.mono i p.M le_rfl,b.zero,b.one]
    change p.M * data μ i 1 = p.M
    rw [(bounded hm i).2.2.2.1,mul_one]
  intro a ha hi
  subst i
  change part (m:=m) (amounts μ g (p.who a) p.M) (p.lo a) (p.hi a) = p.price a
  rw [amounts_part hm b.mono _ p.M (h.query a).1.le (h.query a).2.1]
  exact w.past a ha

lemma Ready (h : p.Rules ε) (b : p.Board g) (a : Fin t)
    (fresh : ¬ p.Known a.val (p.hi a)) (hm : is_cake_profile μ)
    (w : p.Live a.val g μ) :
    0 ≤ p.price a / p.M ∧
      p.price a / p.M ≤ (μ (p.who a)).real (Set.Icc (g (p.lo a)) 1) := by
  have pos := h.positive
  have q := h.query a
  have le := q.1.le.trans q.2.1
  refine ⟨div_nonneg (by rw [h.price_eq]; exact sub_nonneg.mpr (p.rankMono q.1.le)) pos.le,?_⟩
  have hs := Live.bound h b hm w (q.2.2.2 fresh)
  change (∑ l : Fin m, amounts μ g (p.who a) p.M l *
    ((if l.val < p.lo a then 1 else 0 : ℤ) : ℝ)) ≤ _ at hs
  have e : total (m:=m) (amounts μ g (p.who a) p.M) (p.lo a) ≤ p.M - p.price a := by
    convert hs using 1
    unfold total
    apply sum_congr rfl
    intro l _
    split <;> simp
  rw [amounts_total hm b.mono _ _ le,b.zero] at e
  have hspl := TwoIntervals.splitval hm (p.who a) (b.left (p.lo a)) (b.right le)
  change val μ _ (0,g (p.lo a)) + val μ _ (g (p.lo a),1) = data μ (p.who a) 1 at hspl
  rw [(bounded hm (p.who a)).2.2.2.1] at hspl
  rw [div_le_iff₀ pos,mul_comm]
  change p.price a ≤ p.M * val μ (p.who a) (g (p.lo a),1)
  rw [eq_sub_of_add_eq' hspl,mul_sub,mul_one]
  linarith only [e]

lemma finish (h : p.Rules ε) (b : p.Board g) :
    Win ε (p.Live t g) (charge t t) := by
  refine ⟨.leaf m g p.owner,fun μ hm w => ?_⟩
  rw [cake_budget_guarantee]
  refine ⟨fun _ => by omega,b.zero,b.one,fun j _ => b.mono (Nat.le_succ _),
    fun _ => le_top,fun i j => ?_⟩
  have hs := Live.bound h b hm w (h.final i j)
  rw [amounts_diff,mul_comm ε] at hs
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left hs h.positive)

lemma entry (hm : is_cake_profile μ) (i : Fin n) (M : ℝ) {x y : ℝ} (xy : x ≤ y) :
    M * (μ i).real (Set.Icc x y) = M * data μ i y - M * data μ i x := by
  change M * val μ i (x,y) = _
  rw [real_val hm,see,max_eq_right (sub_nonneg.mpr ((bounded hm i).2.2.2.2.1 xy)),mul_sub]

lemma extend (h : p.Rules ε) (a : Fin t) (hm : is_cake_profile μ)
    (w : p.Live a.val g μ) {f : ℕ → ℝ} (b : p.Board f)
    (old : ∀ j, p.Known a.val j → f j = g j)
    (ok : p.M * (μ (p.who a)).real (Set.Icc (f (p.lo a)) (f (p.hi a))) = p.price a) :
    p.Live (a.val+1) f μ := by
  constructor
  · intro c hc
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hc|hc
    · rw [old _ ((h.query c).2.2.1.weaken hc.le),old _ (Or.inr (Or.inr ⟨c,hc,rfl⟩))]
      exact w.past c hc
    rw [show c = a from Fin.ext hc]
    exact ok
  intro eq i j k
  by_cases hk : p.Known a.val j
  · rw [old _ hk]
    exact w.common eq i j hk
  have je : j = p.hi a := by
    rcases k with k|k|⟨c,hc,e⟩
    · exact (hk (Or.inl k)).elim
    · exact (hk (Or.inr (Or.inl k))).elim
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hc|hc
    · exact (hk (Or.inr (Or.inr ⟨c,hc,e⟩))).elim
    rw [show c = a from Fin.ext hc] at e
    exact e.symm
  subst j
  rw [entry hm _ _ (b.mono (h.query a).1.le),old _ (h.query a).2.2.1,
    w.common eq _ _ (h.query a).2.2.1,h.price_eq] at ok
  have ev := sub_left_inj.mp ok
  simpa only [data,eq i (p.who a)] using ev

lemma adjust (b : p.Board g) (y : ℝ) (k : ℕ) (r : ℕ)
    (before : ∀ j, p.Known r j → p.rank j < p.rank k → g j ≤ y)
    (after : ∀ j, p.Known r j → p.rank k < p.rank j → y ≤ g j)
    (ne : ∀ j, p.Known r j → p.rank j ≠ p.rank k) :
    ∃ f : ℕ → ℝ, p.Board f ∧ f k = y ∧ ∀ j, p.Known r j → f j = g j := by
  let f (j : ℕ) := if p.rank j < p.rank k then min (g j) y
    else if p.rank k < p.rank j then max (g j) y else y
  have old (j : ℕ) (h : p.Known r j) : f j = g j := by
    unfold f
    rcases lt_or_gt_of_ne (ne j h) with l|u
    · rw [if_pos l,min_eq_left (before j h l)]
    rw [if_neg u.not_gt,if_pos u,max_eq_left (after j h u)]
  refine ⟨f,⟨(old 0 (Or.inl rfl)).trans b.zero,(old m (Or.inr (Or.inl rfl))).trans b.one,?_⟩,
    by simp [f],old⟩
  intro s t st
  unfold f
  by_cases h : p.rank t < p.rank k
  · rw [if_pos (st.trans_lt h),if_pos h]
    exact min_le_min (b.order _ _ st) le_rfl
  rw [if_neg h]
  by_cases v : p.rank k < p.rank s
  · rw [if_neg v.not_gt,if_pos v,if_pos (v.trans_le st)]
    exact max_le_max (b.order _ _ st) le_rfl
  rw [if_neg v]
  exact le_trans (b:=y) (by split <;> simp) (by split <;> simp)

end Plan
end CakeRun
end

noncomputable section
namespace CakeRun.Plan
open Finset MeasureTheory CakeGrid
open scoped Classical
set_option maxHeartbeats 1200000

variable {n m t : ℕ} {ε : ℝ} {p : Plan n m t} {g : ℕ → ℝ}

lemma step (hs : Safe n ε) (h : p.Rules ε) (b : p.Board g) (a : Fin t)
    (ih : ∀ f : ℕ → ℝ, p.Board f → Win ε (p.Live (a.val+1) f) (charge t (a.val+1))) :
    Win ε (p.Live a.val g) (charge t a.val) := by
  have next (P : Rows n → Prop) (f : ℕ → ℝ) (bf : p.Board f)
      (old : ∀ j, p.Known a.val j → f j = g j)
      (go : ∀ μ, is_cake_profile μ → P μ → p.Live a.val g μ ∧
        p.M * (μ (p.who a)).real (Set.Icc (f (p.lo a)) (f (p.hi a))) = p.price a) :
      Win ε P (fun μ q => charge t a.val μ (q+1)) := by
    apply (ih f bf).relax
    · intro μ hm u
      obtain ⟨w,x⟩ := go μ hm u
      exact extend h a hm w bf old x
    intro μ _ _ q u eq
    have := u eq
    omega
  obtain ⟨ab,am,klo,_⟩ := h.query a
  by_cases tie : ∃ j, p.Known a.val j ∧ p.rank j = p.rank (p.hi a)
  · obtain ⟨j,hj,eq⟩ := tie
    apply ask (p.who a) (g (p.lo a)) (g (p.hi a))
    intro r
    apply orRestart hs _ (fun _ ne _ e => (ne e).elim)
    rintro ν hv ⟨w,answer⟩ same
    have eg := le_antisymm (b.order _ _ eq.le) (b.order _ _ eq.ge)
    have v : p.M * r = p.price a := by
      rw [←answer,entry hv _ _ (b.mono ab.le),←eg,w.common same _ _ hj,
        w.common same _ _ klo,eq,h.price_eq]
    apply next _ g b (fun _ _ => rfl)
    rintro μ _ ⟨w,e⟩
    exact ⟨w,by rw [e,v]⟩
  have no : ¬ p.Known a.val (p.hi a) := fun e => tie ⟨_,e,rfl⟩
  apply mark (p.who a) (g (p.lo a)) (p.price a / p.M) (b.left _)
    (b.right (ab.le.trans am)) (fun _ => Ready h b a no)
  intro y
  apply orRestart hs _ (fun _ ne _ e => (ne e).elim)
  rintro ν hv ⟨w,l,_,answer⟩ same
  have calcY : p.M * data ν (p.who a) y = p.rank (p.hi a) := by
    have pay := (eq_div_iff h.positive.ne').mp answer
    rw [mul_comm,entry hv _ _ l,w.common same _ _ klo,h.price_eq] at pay
    exact sub_left_inj.mp pay
  have inc : Monotone (fun x => p.M * data ν (p.who a) x) :=
    fun _ _ q => mul_le_mul_of_nonneg_left ((bounded hv _).2.2.2.2.1 q) h.positive.le
  have before (j) (known : p.Known a.val j) (lt : p.rank j < p.rank (p.hi a)) : g j ≤ y := by
    by_contra! bad
    exact lt.not_ge (calcY.symm.trans_le ((inc bad.le).trans_eq (w.common same _ _ known)))
  have after (j) (known : p.Known a.val j) (lt : p.rank (p.hi a) < p.rank j) : y ≤ g j := by
    by_contra! bad
    exact lt.not_ge ((w.common same _ _ known).symm.trans_le ((inc bad.le).trans_eq calcY))
  obtain ⟨f,bf,fy,old⟩ := adjust b y (p.hi a) a.val before after
    (fun j k eq => tie ⟨j,k,eq⟩)
  apply next _ f bf old
  rintro μ _ ⟨hμ,_,_,e⟩
  exact ⟨hμ,by rw [old _ klo,fy,e,mul_div_cancel₀ _ h.positive.ne']⟩

lemma compile (hs : Safe n ε) (h : p.Rules ε) (r : ℕ) (hr : r ≤ t) (g : ℕ → ℝ)
    (b : p.Board g) : Win ε (p.Live r g) (charge t r) := by
  induction hr using Nat.decreasingInduction generalizing g with
  | self => exact finish h b
  | of_succ j hj ih => exact step hs h b ⟨j,hj⟩ ih

lemma start (hs : Safe n ε) (h : p.Rules ε) :
    Win ε (fun _ : Rows n => True) (charge t 0) := by
  let g (j : ℕ) := p.rank j / p.M
  have b : p.Board g := ⟨by simp [g,p.r0],by simp [g,p.rm,h.positive.ne'],
    fun a b e => div_le_div_of_nonneg_right e h.positive.le⟩
  apply (compile hs h 0 (Nat.zero_le _) g b).sub
  intro μ hm _
  refine ⟨fun a ha => by omega,?_⟩
  intro _ i j hj
  rcases hj with rfl|rfl|⟨a,ha,_⟩
  · rw [b.zero,(bounded hm i).2.2.1,p.r0,mul_zero]
  · rw [b.one,(bounded hm i).2.2.2.1,p.rm,mul_one]
  omega

end CakeRun.Plan
end

/-- Reverse half: an integer common certificate yields one protocol with the common-profile query bound. -/
theorem cake_protocol_of_common_certificate (n T : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (he : 0 < ε)
    (h : cake_common_certificate n T ε) :
    ∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p
        (fun q _ => (∀ i j, μ i = μ j) → q ≤ T) := by
  obtain ⟨t,m,ht,_,_,o,w,who,lo,hi,hw,_,_,hq,hf⟩ := h
  let p : CakeRun.Plan n m t := ⟨o,w,who,lo,hi⟩
  have wm : p.M = ((∑ l, w l : ℕ) : ℝ) := by simp [CakeRun.Plan.M,CakeRun.Plan.mass,p]
  have ok : p.Rules ε := by
    constructor
    · rw [wm]
      exact_mod_cast (show 0 < ∑ l, w l from hw)
    · intro a
      obtain ⟨a₁,a₂,a₃,a₄⟩ := hq a
      refine ⟨a₁,a₂,a₃,fun h => ?_⟩
      rw [wm]
      exact a₄ h
    · intro i j
      rw [wm]
      exact hf i j
  obtain ⟨u,hu⟩ := cake_safe_fallback n hn ε he
  have hs : CakeRun.Safe n ε := ⟨u,fun μ hm _ => hu μ hm⟩
  obtain ⟨v,hv⟩ := CakeRun.Plan.start hs ok
  refine ⟨v,fun μ hm => CakeRun.remap v (hv μ hm trivial) ?_⟩
  intro q _ h e
  exact (h e).trans ht
