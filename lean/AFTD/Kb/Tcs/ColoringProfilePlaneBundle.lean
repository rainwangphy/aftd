import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfilePlaneCell
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ColoringProfileFactorDual

/-!
# coloring_profile_plane_bundle

Topic: information   Node: 6a6bb854f3b1

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4 and c in the allowed range, a checked rational radius with a full chain of pair certificates gives the factor test whenever 4/3<M≤tcz and z satisfies the core inequalities.
-/

set_option maxHeartbeats 3000000
namespace ColoringWindow

def clears {K : Type} [Field K] [LinearOrder K] (t : ℕ) (T x : K) : Prop :=
  t*(1+(x-T)/t)^t < x

instance (t : ℕ) (T x : ℚ) : Decidable (clears t T x) := by unfold clears; infer_instance

def residual (t c : ℕ) : Bool :=
  match c with
  | 3 => decide (6 ≤ t)
  | 4 => decide (t = 4 ∨ 36 ≤ t)
  | 5 => decide (t ≤ 17 ∨ 142 ≤ t)
  | 6 => decide (6 ≤ t ∧ t ≤ 33)
  | 7 => decide (12 ≤ t ∧ t ≤ 86)
  | 8 => decide (t = 4 ∨ (36 ≤ t ∧ t ≤ 210))
  | 9 => decide ((6 ≤ t ∧ t ≤ 9) ∨ 73 ≤ t)
  | 10 => decide ((10 ≤ t ∧ t ≤ 17) ∨ 142 ≤ t)
  | 11 => decide (16 ≤ t ∧ t ≤ 26)
  | _ => false

def allowed (t c : ℕ) : Prop := 3 ≤ c ∧ (12 ≤ c ∨ residual t c = false)
instance (t c : ℕ) : Decidable (allowed t c) := by unfold allowed; infer_instance
lemma large {c : ℕ} (t : ℕ) (hc : 12 ≤ c) : allowed t c := ⟨by omega,Or.inl hc⟩

def fits (t : ℕ) (R X : ℚ) : Prop :=
  let T := t*R
  let a := X-T/38
  let b := a+T/19
  0 < R ∧ R < 1 ∧ 0 < a ∧ b < T ∧ clears t T a ∧ clears t T b ∧
    ((List.range 19).all fun c => decide (¬allowed t c) ||
      ((List.range c).any fun j => decide (clears t T (j*T/c)))) = true
instance (t : ℕ) (R X : ℚ) : Decidable (fits t R X) := by unfold fits; infer_instance

lemma width {t : ℕ} {T a b x : ℝ} (ht : 0 < (t:ℝ)) (hT : T < t) (ha : 0 < a)
    (hl : a ≤ x) (hu : x ≤ b) (h1 : clears t T a) (h2 : clears t T b) :
    clears t T x := by
  rcases hu.eq_or_lt with e|e
  · rwa [e]
  have he : 0 < b-a := by linarith
  let u := (b-x)/(b-a)
  have hu0 : 0 < u := div_pos (by linarith) he
  have hv0 : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one he).mpr (by linarith))
  have hx : u*a+(1-u)*b=x := by unfold u; field_simp; ring
  have hc : u*(1+(a-T)/t)+(1-u)*(1+(b-T)/t) = 1+(x-T)/t := by
    field_simp
    linarith only [hx]
  have hn (v : ℝ) (hv : 0 < v) : 0 ≤ 1+(v-T)/t := by
    have h' : -1 ≤ (v-T)/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith
  have cv := (convexOn_pow (𝕜:=ℝ) t).2 (Set.mem_Ici.mpr (hn _ ha))
    (Set.mem_Ici.mpr (hn b (by linarith))) hu0.le hv0 (by ring)
  simp only [smul_eq_mul,hc] at cv
  unfold clears at *
  linarith only [hx,mul_le_mul_of_nonneg_left cv ht.le,mul_lt_mul_of_pos_left h1 hu0,
    mul_le_mul_of_nonneg_left h2.le hv0]

lemma choose {t c : ℕ} {R X : ℚ} (ht : 4 ≤ t) (hc : allowed t c) (h : fits t R X) :
    ∃ j : ℕ, j < c ∧ clears t (t*(R:ℝ)) (j*(t*(R:ℝ))/c) := by
  obtain ⟨hr,hr',ha,hb,h1,h2,h3⟩ := h
  rcases lt_or_ge c 19 with hu|hu
  · have hp := List.all_eq_true.mp h3 c (List.mem_range.mpr hu)
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range] at hp
    obtain ⟨j,hj,hj'⟩ := hp.resolve_left (not_not.mpr hc)
    exact ⟨j,hj,by unfold clears at *; simpa using (Rat.cast_lt (K:=ℝ)).mpr hj'⟩
  let T := (t:ℝ)*R
  let a := (X:ℝ)-T/38
  let b := a+T/19
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hc' : (19:ℝ) ≤ c := by exact_mod_cast hu
  have hc0 : 0 < (c:ℝ) := by linarith
  have hT : 0 < T := mul_pos ht0 (by exact_mod_cast hr)
  have hT' : T < t := mul_lt_of_lt_one_right ht0 (by exact_mod_cast hr')
  have ha' : 0 < a := by simpa [a,T] using (Rat.cast_lt (K:=ℝ)).mpr ha
  have hb' : b < T := by simpa [b,a,T] using (Rat.cast_lt (K:=ℝ)).mpr hb
  let j := ⌈a*c/T⌉₊
  have hj : a*c/T ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) < a*c/T+1 := Nat.ceil_lt_add_one (by positivity)
  have hl : a ≤ j*T/c := (le_div_iff₀ hc0).mpr ((div_le_iff₀ hT).mp hj)
  have hu' : j*T/c ≤ b := by
    have h4 := mul_lt_mul_of_pos_right hj' hT
    rw [add_mul,div_mul_cancel₀ _ hT.ne'] at h4
    rw [div_le_iff₀ hc0]
    unfold b
    linarith only [h4,mul_le_mul_of_nonneg_left hc' hT.le]
  have hjc : (j:ℝ)<c := lt_of_mul_lt_mul_right (show (j:ℝ)*T < c*T by
    rw [mul_comm (c:ℝ)]
    exact (div_lt_iff₀ hc0).mp (hu'.trans_lt hb')) hT.le
  refine ⟨j,by exact_mod_cast hjc,width ht0 hT' ha' hl hu' ?_ ?_⟩
  · unfold clears at *
    simpa [a,T] using (Rat.cast_lt (K:=ℝ)).mpr h1
  unfold clears at *
  simpa [b,a,T] using (Rat.cast_lt (K:=ℝ)).mpr h2
end ColoringWindow

theorem coloring_profile_calibrated {t c : ℕ} {R X : ℚ} {z : ℝ}
    (ht : 4 ≤ t) (hc : ColoringWindow.allowed t c) (h : ColoringWindow.fits t R X)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t) :
    (c:ℝ)*z ≤ R := by
  obtain ⟨j,hj,hj'⟩ := ColoringWindow.choose ht hc h
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hjc : (j:ℝ)<c := by exact_mod_cast hj
  by_contra! he
  have hz' : (R:ℝ)/c < z := (div_lt_iff₀ hc0).mpr (by linarith)
  have hq : 0 ≤ 1-((c:ℝ)-j)*z := by
    linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hz.le]
  have hq' : 1-((c:ℝ)-j)*z ≤ 1+(j*(t*(R:ℝ))/c-t*R)/t := by
    rw [show 1+(j*(t*(R:ℝ))/c-t*R)/t=1-((c:ℝ)-j)*(R/c) by field_simp; ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hz'.le (sub_nonneg.mpr hjc.le)) _
  have h1 := mul_le_mul_of_nonneg_left ((hcore j hj).trans (pow_le_pow_left₀ hq hq' t)) ht0.le
  unfold ColoringWindow.clears at hj'
  have h2 := h1.trans_lt hj'
  rw [lt_div_iff₀ hc0] at h2
  linarith only [h2,mul_le_mul_of_nonneg_left he.le
    (show 0 ≤ t*(j:ℝ) by positivity)]

set_option maxHeartbeats 2000000
namespace ColoringPlane

def covers (t : ℕ) (R lo : ℚ) : List Row → Bool
  | [] => decide (t*R ≤ lo)
  | z::zs => decide (cell t R lo z) && covers t R z.hi zs

lemma entire {t : ℕ} {R lo : ℚ} {zs : List Row} {M : ℝ}
    (ht : 4 ≤ t) (hr : R < 1) (h : covers t R lo zs = true)
    (hm : (lo:ℝ) < M) (hm' : M ≤ t*(R:ℝ)) :
    coloring_profile_factor_limit t R M := by
  induction zs generalizing lo with
  | nil =>
    simp only [covers,decide_eq_true_eq] at h
    have he : (t:ℝ)*R ≤ lo := by exact_mod_cast h
    exact False.elim ((hm'.trans he).not_gt hm)
  | cons z zs ih =>
    rw [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt M (z.hi:ℝ) with h1|h1
    · exact coloring_profile_plane_cell ht hr h.1 hm.le h1
    exact ih h.2 h1

def bundle (t : ℕ) (R X : ℚ) (zs : List Row) : Prop :=
  4 ≤ t ∧ ColoringWindow.fits t R X ∧ covers t R (4/3) zs = true
instance (t : ℕ) (R X : ℚ) (zs : List Row) : Decidable (bundle t R X zs) := by
  unfold bundle; infer_instance

end ColoringPlane

theorem coloring_profile_plane_bundle {t c : ℕ} {R X : ℚ} {zs : List ColoringPlane.Row}
    (h : ColoringPlane.bundle t R X zs) {z M : ℝ}
    (hc : ColoringWindow.allowed t c) (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hm : 4/3 < M) (hm' : M ≤ t*(c*z)) :
    coloring_profile_factor_test t c z M := by
  obtain ⟨ht,hf,hh⟩ := h
  have hr := coloring_profile_calibrated ht hc hf hz hcz hcore
  refine coloring_profile_factor_of_limit hz hr (by exact_mod_cast hf.2.1)
    (ColoringPlane.entire ht hf.2.1 hh ?_ (hm'.trans
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))))
  push_cast
  exact hm
