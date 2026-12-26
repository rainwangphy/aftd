import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2AnchorNaeIff
import AFTD.Kb.Tcs.Ks2RealRowReduction
import AFTD.Kb.Tcs.Ks2DistinctLanguage
import AFTD.Kb.Tcs.Ks2DistinctOuterLanguage
import AFTD.Kb.Tcs.Ks2RotationUniformLoss
import AFTD.Kb.Tcs.Ks2InstanceCode

/-!
# ks2_anchor_code_equivalence

Topic: np_completeness   Node: 38a4c41103ac

Provenance: helper lemma. Helper for OP-2182, arXiv:2611.27740, Problem 1.1 and Section 4. Direct two-sparse construction for the decision threshold with variable rational norm bound.

For each indexed set family of edge sizes from two to D and vertex degrees at most D, and parameters satisfying ks2_anchor_bounds with α at least one and threshold c√α, the explicitly encoded anchor frame belongs to either distinct language exactly when the family has a proper two-coloring. This holds in any coordinate order and complete repetition-free row order.
-/

open Finset
open scoped BigOperators

abbrev KsaRow {V E : Type} (H : E → Finset V) :=
  (V ⊕ (Σ e, ↥(H e))) × Bool

def ksaW {V E : Type} [Fintype E] [DecidableEq V] (H : E → Finset V) (v : V) : ℚ :=
  ∑ e, if v ∈ H e then 1/((H e).card:ℚ) else 0

def ksaWeight {V E : Type} [Fintype E] [DecidableEq V] (H : E → Finset V) (ρ a : ℚ) :
    KsaRow H → ℚ
  | (.inl v, b) => if b then a else 1-a-ksaW H v*ρ^2
  | (.inr ⟨e,_⟩, _) => 1/(2*((H e).card:ℚ))

def ksaVec {V E : Type} [DecidableEq V] [DecidableEq E] (H : E → Finset V) (ρ : ℚ) :
    KsaRow H → (V ⊕ E) → ℚ
  | (.inl v,_), .inl w => if w=v then 1 else 0
  | (.inl _,_), .inr _ => 0
  | (.inr ⟨_,v⟩,_), .inl w => if w=v.val then ρ else 0
  | (.inr ⟨e,_⟩, b), .inr f => if f=e then (if b then 1 else -1) else 0

def ksaGood {V E : Type} [Fintype E] [DecidableEq V] (H : E → Finset V) (D : ℕ) : Prop :=
  (∀ e, 2 ≤ (H e).card) ∧ (∀ e, (H e).card ≤ D) ∧
  ∀ v, (univ.filter (fun e => v ∈ H e)).card ≤ D

theorem ksaFill {V E : Type} [Fintype E] [DecidableEq V] {H : E → Finset V}
    {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D) (v : V) :
    0 < 1-a-ksaW H v*ρ^2 ∧ 1-a-ksaW H v*ρ^2 < a ∧ ρ^2 < 1-a-ksaW H v*ρ^2 := by
  apply ks2_anchor_filler B
  · unfold ksaW
    exact sum_nonneg fun i _ => by split <;> positivity
  · unfold ksaW
    rw [← sum_filter]
    apply le_trans (b := ∑ _e ∈ univ.filter (fun e => v ∈ H e), (1 : ℚ))
    · refine sum_le_sum fun e _ => ?_
      have he : (1:ℚ) ≤ (H e).card := by exact_mod_cast (show 1 ≤ (H e).card from le_trans (by decide) (G.1 e))
      exact one_div_le_one_div_of_le zero_lt_one he |>.trans (by norm_num)
    · simpa using (show (((univ.filter fun e => v ∈ H e).card : ℕ):ℚ) ≤ D by exact_mod_cast G.2.2 v)

theorem ksaWeightPos {V E : Type} [Fintype E] [DecidableEq V] {H : E → Finset V}
    {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D)
    (i : KsaRow H) : 0 < ksaWeight H ρ a i := by
  rcases i with ⟨v | ⟨e,u⟩,b⟩
  · cases b
    · exact (ksaFill B G v).1
    · exact lt_trans (by norm_num) B.anchor_gt
  · exact (ks2_anchor_weight B _ (G.1 e) (G.2.1 e)).1

theorem ksaEnergy {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D)
    (i : KsaRow H) :
    (∑ j, ksaWeight H ρ a i * ksaVec H ρ i j * ksaVec H ρ i j) ≤ 1 := by
  refine le_trans ?_ B.anchor_lt.le
  rcases i with ⟨v | ⟨e,u⟩,b⟩
  · cases b
    · simpa [Fintype.sum_sum_type,ksaVec,ksaWeight,mul_ite,ite_mul] using (ksaFill B G v).2.1.le
    · simp [Fintype.sum_sum_type,ksaVec,ksaWeight,mul_ite,ite_mul]
  · have h := (ks2_anchor_weight B _ (G.1 e) (G.2.1 e)).2.1.le
    cases b <;> simpa [Fintype.sum_sum_type,ksaVec,ksaWeight,mul_ite,ite_mul,pow_two,mul_add,← mul_assoc] using h

theorem ksaInj {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D) :
    Function.Injective (fun i => fun j k => ksaWeight H ρ a i * ksaVec H ρ i j * ksaVec H ρ i k) := by
  have pair (i : KsaRow H) (e : E) (u : ↥(H e)) (b : Bool)
      (h : ∀ j k, ksaWeight H ρ a i * ksaVec H ρ i j * ksaVec H ρ i k =
        ksaWeight H ρ a (.inr ⟨e,u⟩,b) * ksaVec H ρ (.inr ⟨e,u⟩,b) j * ksaVec H ρ (.inr ⟨e,u⟩,b) k) :
      i = (.inr ⟨e,u⟩,b) := by
    have t := h (.inl u.val) (.inr e)
    have pos := (ks2_anchor_weight B _ (G.1 e) (G.2.1 e)).1
    have hr := B.rho_pos
    have nz : 1/(2*((H e).card:ℚ))*ρ*(if b then 1 else -1) ≠ 0 := by
      exact mul_ne_zero (mul_pos pos hr).ne' (by split <;> norm_num)
    simp only [ksaVec,ksaWeight,if_true] at t
    rcases i with ⟨v | ⟨f,w⟩,c⟩
    · simp only [ksaVec,mul_zero] at t
      exact (nz t.symm).elim
    · by_cases ef : e=f
      · subst f
        by_cases uw : u.val=w.val
        · have := Subtype.ext uw
          subst w
          simp only [ksaVec,ksaWeight,if_true] at t
          have pm := mul_pos pos hr
          cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,mul_neg,mul_one] at t <;> first | rfl | linarith only [pm,t]
        · simp only [ksaVec,if_neg uw,mul_zero,zero_mul] at t
          exact (nz t.symm).elim
      · simp only [ksaVec,if_neg ef,mul_zero] at t
        exact (nz t.symm).elim
  intro i j h
  have eq := fun x y => congrFun (congrFun h x) y
  rcases i with ⟨v | ⟨e,u⟩,b⟩
  · rcases j with ⟨w | ⟨e,u⟩,c⟩
    · have t := eq (.inl v) (.inl v)
      have p := ksaWeightPos B G (.inl v,b)
      by_cases vw : v=w
      · subst w
        have lt := (ksaFill B G v).2.1
        cases b <;> cases c <;> simp [ksaVec,ksaWeight] at t ⊢ <;> linarith
      · simp only [ksaVec,if_neg vw,if_true,mul_one,mul_zero] at t
        exact (p.ne' t).elim
    · exact pair _ e u c eq
  · exact (pair _ e u b fun x y => (eq x y).symm).symm

def ksaCoeff {V E : Type} (H : E → Finset V) (r g : V → ℝ) : KsaRow H → ℝ
  | (.inl v,b) => if b then r v else g v
  | (.inr ⟨_,u⟩,_) => g u.val

noncomputable def ksaValue {V E : Type} (H : E → Finset V) (a : ℚ) (r g : V → ℝ) : V ⊕ E → ℝ
  | .inl v => r v*a+g v*(1-(a:ℝ))
  | .inr e => (∑ v ∈ H e, g v) / (H e).card

theorem ksaSum {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (ρ a : ℚ) (r g : V → ℝ) (j k : V ⊕ E) :
    (∑ i, ksaCoeff H r g i * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i j * ksaVec H ρ i k) =
      if j=k then ksaValue H a r g j else 0 := by
  have h (e : E) (v : V) :
      (∑ u : ↥(H e), if v=u.val then g u.val * (1/((H e).card:ℝ)) * (ρ:ℝ)^2 else 0) =
      g v * (if v ∈ H e then 1/((H e).card:ℝ) else 0) * (ρ:ℝ)^2 := by
    by_cases hv : v∈H e
    · rw [Fintype.sum_eq_single (⟨v,hv⟩ : ↥(H e)) (fun i hi => if_neg (fun eq => hi (Subtype.ext eq.symm)))]
      simp [hv]
    · simp [hv,show ∀ u : ↥(H e), v≠u.val from fun u eq => hv (eq.symm ▸ u.property)]
  have cancel (x y : ℝ) (n : ℕ) :
      x * ((1 / (2 * (n:ℚ)) : ℚ):ℝ) * y * y +
        x * ((1 / (2 * (n:ℚ)) : ℚ):ℝ) * y * y =
        x * (1 / (n:ℝ)) * y^2 := by
    push_cast
    rw [div_mul_eq_div_div]
    ring
  let z := fun i : KsaRow H =>
    ksaCoeff H r g i * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i j * ksaVec H ρ i k
  have block (e : E) (u : ↥(H e)) :
      (∑ b, z (.inr ⟨e,u⟩,b)) =
        if j=k then Sum.elim
          (fun v => if v=u.val then g u.val * (1/((H e).card:ℝ)) * (ρ:ℝ)^2 else 0)
          (fun f => if f=e then g u.val / ((H e).card:ℝ) else 0) j else 0 := by
    dsimp only [z]
    rcases j with v|f <;> rcases k with w|d
    · by_cases vu : v=u.val
      · subst v
        by_cases wu : w=u.val
        · subst w; simpa [Fintype.sum_bool,ksaCoeff,ksaVec,ksaWeight,two_mul] using cancel (g u.val) ρ (H e).card
        · simp [Fintype.sum_bool,ksaCoeff,ksaVec,wu,Ne.symm wu]
      · simp [Fintype.sum_bool,ksaCoeff,ksaVec,vu]
    · by_cases de : d=e <;> simp [Fintype.sum_bool,ksaCoeff,ksaWeight,ksaVec,de]
    · by_cases fe : f=e <;> simp [Fintype.sum_bool,ksaCoeff,ksaWeight,ksaVec,fe]
    · by_cases fe : f=e
      · subst f
        by_cases de : d=e
        · subst d
          simpa [Fintype.sum_bool,ksaCoeff,ksaVec,ksaWeight,div_eq_mul_inv] using cancel (g u.val) 1 (H e).card
        · simp [Fintype.sum_bool,ksaCoeff,ksaVec,de,Ne.symm de]
      · simp [Fintype.sum_bool,ksaCoeff,ksaVec,fe]
  have axis (u : V) :
      (∑ b, z (.inl u,b)) =
        if j=k then Sum.elim
          (fun v => if v=u then r u*(a:ℝ)+g u*(1-(a:ℝ)-(ksaW H u:ℝ)*(ρ:ℝ)^2) else 0)
          (fun _ => 0) j else 0 := by
    dsimp only [z]
    rcases j with v|e <;> rcases k with w|f
    · by_cases vu : v=u
      · subst v
        by_cases wu : w=u
        · subst w; simp [Fintype.sum_bool,ksaCoeff,ksaVec,ksaWeight,add_comm]
        · simp [Fintype.sum_bool,ksaVec,wu,Ne.symm wu]
      · simp [Fintype.sum_bool,ksaVec,vu]
    · simp [ksaVec]
    · simp [ksaVec]
    · simp [ksaVec]
  change (∑ i,z i) = _
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [axis,block]
  by_cases jk : j=k
  · subst k
    simp only [if_true]
    cases j with
    | inl v =>
      simp only [Sum.elim_inl,h,ksaValue]
      rw [Fintype.sum_eq_single v (fun i hi => if_neg (Ne.symm hi)),if_pos rfl]
      rw [← Finset.sum_mul,← Finset.mul_sum]
      have cast : (ksaW H v:ℝ) = ∑ e, if v ∈ H e then 1/((H e).card:ℝ) else 0 := by
        rw [ksaW,Rat.cast_sum]; apply sum_congr rfl
        intro i _; split <;> simp
      rw [cast]
      ring
    | inr e =>
      simp only [Sum.elim_inr,sum_const_zero,zero_add,ksaValue]
      rw [Fintype.sum_eq_single e (fun i hi => by simp [Ne.symm hi])]
      simp only [if_true,← Finset.sum_div]
      rw [Finset.sum_coe_sort]
  · simp [jk]

theorem ksaTight {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} (G : ksaGood H D) (ρ a : ℚ) (j k : V ⊕ E) :
    (∑ i, ksaWeight H ρ a i * ksaVec H ρ i j * ksaVec H ρ i k) = if j=k then 1 else 0 := by
  have h := ksaSum H ρ a (fun _ => 1) (fun _ => 1) j k
  have one (i : KsaRow H) : ksaCoeff H (fun _ => 1) (fun _ => 1) i = 1 := by
    rcases i with ⟨v|⟨e,u⟩,b⟩ <;> simp [ksaCoeff]
  have value : ksaValue H a (fun _ => 1) (fun _ => 1) j = 1 := by
    cases j with
    | inl v => simp [ksaValue]
    | inr e =>
      have hpos : 0 < (H e).card := lt_of_lt_of_le (by decide) (G.1 e)
      simp [ksaValue,hpos.ne']
  simp only [one,one_mul,value] at h
  apply Rat.cast_injective (α := ℝ)
  simpa [apply_ite] using h

def ksaColor {V E : Type} (H : E → Finset V) : Prop :=
  ∃ g : V → Bool, ∀ e, ¬ ∃ b : Bool, ∀ v ∈ H e, g v = b

theorem ksaYes {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D)
    (h : ksaColor H) :
    ∃ s : KsaRow H → Bool, ∀ j k,
      let z := ∑ i, ks2_sign (s i) * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i j * ksaVec H ρ i k
      (j ≠ k → z=0) ∧ |z| ≤ t := by
  obtain ⟨g,hg⟩ := h
  let s : KsaRow H → Bool := fun i => Sum.elim (fun v => if i.2 then !(g v) else g v)
    (fun z => g z.2.val) i.1
  let f := fun v => ks2_sign (g v)
  have hcoef (i : KsaRow H) : ks2_sign (s i) = ksaCoeff H (fun v => -f v) f i := by
    rcases i with ⟨v|⟨e,u⟩,b⟩
    · cases b <;> cases h : g v <;> simp [s,f,ksaCoeff,ks2_sign,h]
    · rfl
  refine ⟨s,fun j k => ?_⟩
  simp only [hcoef,ksaSum]
  by_cases hj : j=k
  · subst k
    simp only [if_true,ne_eq,not_true_eq_false,false_implies,true_and]
    cases j with
    | inl v =>
      have h1 : (1:ℝ)/2 < (a:ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr B.anchor_gt
      cases h : g v <;> simp [ksaValue,f,ks2_sign,h] <;> rw [abs_le] <;> constructor <;> linarith [B.lower]
    | inr e =>
      simpa [ksaValue,f,abs_div] using (ks2_anchor_nae_iff B (H e) (G.1 e) (G.2.1 e) g).mpr (hg e)
  · simp [hj, show 0 ≤ t by linarith [B.half]]

theorem ksaNo {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} {t : ℝ} {ρ a : ℚ} (B : ks2_anchor_bounds D t ρ a) (G : ksaGood H D)
    (s : KsaRow H → Bool) (hs : ∀ j,
      |∑ i, ks2_sign (s i) * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i j * ksaVec H ρ i j| ≤ t) :
    ksaColor H := by
  let g := fun v => !(s (.inl v,true))
  have force (e : E) (u : ↥(H e)) (b : Bool) : s (.inr ⟨e,u⟩,b) = g u.val := by
    let j : V ⊕ E := .inl u.val
    let w := fun i => ((ksaWeight H ρ a i * ksaVec H ρ i j * ksaVec H ρ i j : ℚ):ℝ)
    have nonneg (i : KsaRow H) : 0 ≤ w i := by
      dsimp [w]
      rw [mul_assoc,← pow_two]
      exact_mod_cast mul_nonneg (ksaWeightPos B G i).le (sq_nonneg _)
    have tight : ∑ i, w i = 1 := by
      dsimp [w]
      rw [← Rat.cast_sum,ksaTight G,if_pos rfl,Rat.cast_one]
    have mag : |∑ i, ks2_sign (s i) * w i| ≤ t := by
      simpa [w,mul_assoc] using hs j
    have gap : t < 2*w (.inl u.val,true)-1+2*w (.inr ⟨e,u⟩,b) := by
      simpa [w,j,ksaWeight,ksaVec,pow_two,mul_assoc] using (ks2_anchor_weight B _ (G.1 e) (G.2.1 e)).2.2
    have ne := ks2_anchor_forced w s t nonneg tight mag _ _ (by simp) gap
    exact Bool.eq_not_of_ne ne
  refine ⟨g,fun e => (ks2_anchor_nae_iff B (H e) (G.1 e) (G.2.1 e) g).mp ?_⟩
  have hx := hs (.inr e)
  let f := fun v => ks2_sign (g v)
  have heq (i : KsaRow H) :
      ks2_sign (s i) * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i (.inr e) * ksaVec H ρ i (.inr e) =
      ksaCoeff H f f i * (ksaWeight H ρ a i:ℝ) * ksaVec H ρ i (.inr e) * ksaVec H ρ i (.inr e) := by
    rcases i with ⟨v|⟨d,u⟩,b⟩
    · simp [ksaVec]
    · rw [force]; rfl
  simp only [heq,ksaSum,if_true,ksaValue] at hx
  simpa [abs_div,f] using hx

theorem ks2_anchor_code_equivalence {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : E → Finset V} {D : ℕ} {c : ℝ} {α ρ a : ℚ} (hc : 0 < c) (ha : 1 ≤ α)
    (B : ks2_anchor_bounds D (c*Real.sqrt (α:ℝ)) ρ a) (G : ksaGood H D) {d : ℕ}
    (o : (V ⊕ E) ≃ Fin d) (l : List (KsaRow H)) (hl : l.Nodup) (hv : ∀ i, i∈l) :
    let w := ks2_instance_code α d (l.map fun i => ks2_real_row o (ksaWeight H ρ a i) (ksaVec H ρ i))
    (w ∈ ks2_distinct_language c ↔ ksaColor H) ∧ (w ∈ ks2_distinct_outer_language c ↔ ksaColor H) :=
  ks2_real_row_reduction o l _ _ α c (ksaColor H) hl hv (by linarith) hc.le (ksaWeightPos B G)
    (fun i => (ksaEnergy B G i).trans ha) (ksaInj B G) (ksaTight G ρ a) (ksaYes B G) (ksaNo B G)
