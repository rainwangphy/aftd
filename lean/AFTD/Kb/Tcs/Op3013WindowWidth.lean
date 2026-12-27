import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013AlphabetSensitiveWidth
import AFTD.Kb.Tcs.Op3013GridReflectionWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover
import AFTD.Kb.Tcs.Op3013WindowScale
import AFTD.Kb.Tcs.LanguageMemSingleton

/-!
# op_3013_window_width

Topic: automata   Node: f795c909d6e3

Provenance: original. Related work: OP-3013. Partial bound beyond arXiv:2612.05989, Theorem 4.1. Dyadic windows, clipped maxima and an early reset with a separate accepting sink. The window construction was tested in experiment 82270.

For any finite composite language over a finite alphabet of arbitrary size, the intersection width is at most 100004931 times the index N times the cube of the binary digit count of N.
-/

namespace GateWidth

variable {α : Type}

def whot (E z u i : ℕ) : Prop :=
  (i ≤ E ∧ E+1 < i+2*u) ∨ (i ≤ z ∧ z+1 < i+2*u)

def wread (t : α → ℕ) (d u lo top : ℕ) (a : α) :=
  if t a ≤ d then min top (t a / u - lo) else 0

noncomputable def wstep (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) (q : ℕ × ℕ) (a : α) : ℕ × ℕ := by
  classical
  let (i,v) := q
  let lo := R/u+k-1
  let V := max v (wread t d u lo (H/u+2) a)
  let y := (lo+V-k)*u
  exact if n < i then (n+1,0)
    else if i < d then if f i a = i+1 then (i+1,0) else (n+1,0)
    else if i = d then (d+1,0)
    else if i = j ∧ ¬(R ≤ t a ∧ t a ≤ d) then (i,v)
    else if i = z ∧ (lo+V).testBit b = c then (i+1-16*H,0)
    else if i = n-S then if y+S ≤ d then (y,0) else (n+1,0)
    else (i+1,if whot (n-S) z u (i+1) then V else 0)

def wlang (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) : Language α :=
  {w : List α | (w.foldl (wstep f t n d u H k R S j z b c) (0,0)).1 ≠ d}

end GateWidth

namespace GateWidth
variable {α : Type}

def wl (t : α → ℕ) (d : ℕ) (w : List α) (i : ℕ) : ℕ :=
  if hi : i < w.length then if t w[i] ≤ d then t w[i] else 0 else 0

def wpeak (t : α → ℕ) (d : ℕ) (w : List α) (e l : ℕ) :=
  (Finset.Ico (e+1-l) (e+1)).sup (wl t d w)

end GateWidth

namespace GateWidth
variable {α : Type}

lemma wsegment (w : List α) (g : ℕ × ℕ → α → ℕ × ℕ) (r : ℕ → ℕ × ℕ) (u v : ℕ)
    (hu : (w.take u).foldl g (0,0) = r u) (huv : u ≤ v) (hv : v ≤ w.length)
    (h : ∀ i, u ≤ i → i < v → ∀ hi : i < w.length, g (r i) w[i] = r (i+1)) :
    (w.take v).foldl g (0,0) = r v := by
  induction v, huv using Nat.le_induction with
  | base => exact hu
  | succ v huv ih =>
    rw [List.take_succ_eq_append_getElem (by omega : v < w.length), List.foldl_append,
      ih (by omega) (fun i hu' hv' => h i hu' (by omega))]
    exact h v huv (by omega) _

def wclip (lo top v : ℕ) := min top (v-lo)
def wpast (t : α → ℕ) (d : ℕ) (w : List α) (u lo top a i : ℕ) :=
  wclip lo top (((Finset.Ico a i).sup (wl t d w))/u)

lemma wpast_next (t : α → ℕ) (d : ℕ) (w : List α) (u lo top a i : ℕ) (h : a ≤ i)
    (hi : i < w.length) :
    max (wpast t d w u lo top a i) (wread t d u lo top w[i]) =
    wpast t d w u lo top a (i+1) := by
  have he : wread t d u lo top w[i] = wclip lo top (wl t d w i / u) := by
    simp only [wread,wl,dif_pos hi,wclip]
    split <;> simp
  rw [he]
  simp only [wpast, ← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sup_insert,
    wclip]
  rcases le_total (wl t d w i) ((Finset.Ico a i).sup (wl t d w)) with h'|h'
  · rw [max_eq_right h']
    have := Nat.div_le_div_right (c:=u) h'
    omega
  · rw [max_eq_left h']
    have := Nat.div_le_div_right (c:=u) h'
    omega

lemma wpast_zero (t : α → ℕ) (d : ℕ) (w : List α) (u lo top a i : ℕ)
    (h : ∀ l, a ≤ l → l < i → wl t d w l / u ≤ lo) :
    wpast t d w u lo top a i = 0 := by
  have he : (Finset.Ico a i).sup (wl t d w) / u ≤ lo := by
    by_cases ne : (Finset.Ico a i).Nonempty
    · obtain ⟨l,hl,he⟩ := Finset.exists_mem_eq_sup _ ne (wl t d w)
      rw [he]
      exact h _ (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp
  unfold wpast wclip
  omega

def wvalue (t : α → ℕ) (d : ℕ) (w : List α) (u H k R L : ℕ) :=
  let lo := R/u+k-1
  lo + wclip lo (H/u+2) (wpeak t d w L (2*u) / u)

def wpoint (n d u H k S z b : ℕ) (c : Bool) (i V : ℕ) : ℕ × ℕ :=
  if i = z ∧ V.testBit b = c then (i+1-16*H,0)
  else if i = n-S then if (V-k)*u+S ≤ d then ((V-k)*u,0) else (n+1,0)
  else (i+1,0)

lemma wscan (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) (w : List α) (A L P : ℕ)
    (hu : 0 < u) (hA : d < A) (hAL : A ≤ L) (hL : L ≤ n-S)
    (hend : L = n-S ∨ L = z) (hzn : z ≤ n-S) (hz : z < A ∨ L ≤ z)
    (hsep : L = n-S ∨ L+2*u ≤ n-S)
    (hlen : L+P < w.length) (hj : j ≤ A)
    (hfire : j = A → ∀ hi : A+P < w.length, R ≤ t w[A+P] ∧ t w[A+P] ≤ d)
    (he : ∀ i, L+P+1-2*u ≤ i → i < A+P → wl t d w i / u ≤ R/u+k-1)
    (start : (w.take (A+P)).foldl (wstep f t n d u H k R S j z b c) (0,0) = (A,0)) :
    (w.take (L+P+1)).foldl (wstep f t n d u H k R S j z b c) (0,0) =
      wpoint n d u H k S z b c L (wvalue t d w u H k R (L+P)) := by
  classical
  let lo := R/u+k-1
  let base := L+P+1-2*u
  let acc := wpast t d w u lo (H/u+2) base
  let g := wstep f t n d u H k R S j z b c
  have no_wait (i : ℕ) (hi : i < w.length) (ha : A+P ≤ i) :
      ¬ (i-P = j ∧ ¬ (R ≤ t w[i] ∧ t w[i] ≤ d)) := by
    rintro ⟨h₁,h₂⟩
    have eq : i = A+P := by omega
    subst i
    exact h₂ (hfire (by omega) hi)
  have scan : (w.take (L+P)).foldl g (0,0) = (L,acc (L+P)) := by
    have h0 : acc (A+P) = 0 := wpast_zero _ _ _ _ _ _ _ _ he
    have run := wsegment w g (fun i => (i-P,acc i)) (A+P) (L+P)
      (by rw [h0,Nat.add_sub_cancel]; exact start) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at run
    apply run
    intro i ha hi hiw
    have hot : whot (n-S) z u (i-P+1) ↔ base ≤ i := by
      unfold whot base
      omega
    have mem : (if whot (n-S) z u (i-P+1) then
        max (acc i) (wread t d u lo (H/u+2) w[i]) else 0) = acc (i+1) := by
      split
      next hh => exact wpast_next _ _ _ _ _ _ _ _ (hot.mp hh) hiw
      next hh =>
        have hb := mt hot.mpr hh
        exact (wpast_zero _ _ _ _ _ _ _ _ (by intro l h1 h2; omega)).symm
    change wstep f t n d u H k R S j z b c (i-P,acc i) w[i] = (i+1-P,acc (i+1))
    simp only [wstep, if_neg (show ¬ n < i-P by omega), if_neg (show ¬ i-P < d by omega),
      if_neg (show i-P ≠ d by omega), if_neg (no_wait i hiw ha),
      show i-P ≠ z by omega, false_and, if_false, if_neg (show i-P ≠ n-S by omega)]
    rw [show i+1-P=i-P+1 by omega]
    exact congrArg (fun v => (i-P+1,v)) mem
  have hw := no_wait _ hlen (by omega)
  rw [Nat.add_sub_cancel] at hw
  have hv : max (acc (L+P)) (wread t d u lo (H/u+2) w[L+P]) = acc (L+P+1) :=
    wpast_next _ _ _ _ _ _ _ _ (by unfold base; omega) hlen
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, scan,
    List.foldl_cons, List.foldl_nil]
  have hhot : ¬ whot (n-S) z u (L+1) := by unfold whot; omega
  change wstep f t n d u H k R S j z b c (L,acc (L+P)) w[L+P] =
    wpoint n d u H k S z b c L (lo + acc (L+P+1))
  unfold lo at hv
  simp only [wstep,if_neg (show ¬ n < L by omega),if_neg (show ¬ L < d by omega),
    if_neg (show L ≠ d by omega),if_neg hw,hv,if_neg hhot]
  rfl

end GateWidth

namespace GateWidth
variable {α : Type}

/-- The second coordinate can be nonzero only inside one of the two windows. -/
private def wsShape (n u H S z : ℕ) (q : ℕ × ℕ) : Prop :=
  (q.1 = n+1 ∧ q.2 = 0) ∨ (q.1 ≤ n-S ∧
    (q.2 = 0 ∨ (whot (n-S) z u q.1 ∧ q.2 ≤ H/u+2)))

private lemma ws_envelope (n u H S z : ℕ) (hu : 0 < u) (hus : u ≤ H)
    (hS : 12*H ≤ S) (hn : S ≤ n) :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ n+1 ∧ ∀ q, wsShape n u H S z q → q ∈ Q := by
  let B := (Finset.range (n-S+1)).image (fun i => (i, (0 : ℕ)))
  let I (a : ℕ) := Finset.Icc (a+2-2*u) a
  let W := I (n-S) ∪ I z
  let X := W ×ˢ Finset.Ioc 0 (H/u+2)
  refine ⟨insert (n+1,0) (B ∪ X), ?_, ?_⟩
  · have hB : B.card ≤ n-S+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i : ℕ => (i, (0 : ℕ))) (s := Finset.range (n-S+1)))
    have hI (a : ℕ) : (I a).card ≤ 2*u-1 := by
      simp only [I, Nat.card_Icc]
      omega
    have hW : W.card ≤ 4*u-2 :=
      (Finset.card_union_le (I (n-S)) (I z)).trans
        ((Nat.add_le_add (hI (n-S)) (hI z)).trans (by omega))
    have hX : X.card ≤ 12*H-1 := by
      have hmul : (4*u-2)*(H/u+2) + 2*(H/u+2) = 4*(u*(H/u))+8*u := by
        rw [← Nat.add_mul, show 4*u-2+2 = 4*u by omega]
        ring
      have hdiv := Nat.mul_div_le H u
      simp only [X, Finset.card_product, Nat.card_Ioc, Nat.sub_zero]
      apply (Nat.mul_le_mul_right (H/u+2) hW).trans
      generalize H/u = a at *
      omega
    have hU := Finset.card_union_le B X
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro ⟨i,v⟩ h
    dsimp only [wsShape] at h
    rcases h with ⟨hn', hv⟩ | ⟨hi, hv⟩
    · subst i
      subst v
      exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases hv0 : v = 0
    · exact Or.inl (Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (by omega), by rw [hv0]⟩)
    · obtain ⟨hw,hv'⟩ := hv.resolve_left hv0
      have hiW : i ∈ W := by
        apply Finset.mem_union.mpr
        rcases hw with ha | ha
        · exact Or.inl (Finset.mem_Icc.mpr ⟨by omega, ha.1⟩)
        · exact Or.inr (Finset.mem_Icc.mpr ⟨by omega, ha.1⟩)
      exact Or.inr (Finset.mem_product.mpr ⟨hiW, Finset.mem_Ioc.mpr ⟨by omega,hv'⟩⟩)

private lemma ws_shape_step (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) (hu : 0 < u) (hus : u ≤ H)
    (hE : d < n-S) (q : ℕ × ℕ) (a : α) (hq : wsShape n u H S z q) :
    wsShape n u H S z (wstep f t n d u H k R S j z b c q a) := by
  classical
  rcases q with ⟨i,v⟩
  have sink : wsShape n u H S z (n+1,0) := Or.inl ⟨rfl,rfl⟩
  have base (l : ℕ) (hl : l ≤ n-S) : wsShape n u H S z (l,0) :=
    Or.inr ⟨hl, Or.inl rfl⟩
  have hs := hq
  dsimp only [wsShape] at hs
  dsimp only [wstep]
  by_cases hb : n < i
  · rw [if_pos hb]
    exact sink
  rw [if_neg hb]
  have hi : i ≤ n-S := by omega
  have hv : v ≤ H/u+2 := by
    rcases hs with ⟨_,hv⟩|⟨_,hv|⟨_,hv⟩⟩ <;> first | exact hv | rw [hv]; exact Nat.zero_le _
  split
  · split
    · exact base _ (by omega)
    · exact sink
  split
  · exact base _ (by omega)
  split
  · exact hq
  split
  · exact base _ (by omega)
  split
  · split
    · exact base _ (by omega)
    · exact sink
  have hr : wread t d u (R/u+k-1) (H/u+2) a ≤ H/u+2 := by
    unfold wread
    split <;> omega
  by_cases hhot : whot (n-S) z u (i+1)
  · rw [if_pos hhot]
    exact Or.inr ⟨by omega, Or.inr ⟨hhot,max_le hv hr⟩⟩
  · rw [if_neg hhot]
    exact base _ (by omega)

/-- A low counter value either agrees with the actual run or follows a
return so late that reaching d will require more than n original steps. -/
private def wsTracks (n d i r : ℕ) : Prop :=
  n < i ∨ (i ≤ d ∧ (i = r ∨ i+n+1 ≤ r+d)) ∨ (d < i ∧ i ≤ r)

private lemma ws_tracks_step (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) (hf : ∀ q a, q+1 ≤ f q a)
    (hE : d < n-S) (hz : z = 0 ∨ d+16*H < z) (q : ℕ × ℕ) (r : ℕ)
    (a : α) (hq : wsTracks n d q.1 r) :
    wsTracks n d (wstep f t n d u H k R S j z b c q a).1 (f r a) := by
  classical
  rcases q with ⟨i,v⟩
  have hg := hf r a
  dsimp only [wsTracks] at hq
  dsimp only [wstep]
  by_cases hb : n < i
  · rw [if_pos hb]
    exact Or.inl (Nat.lt_succ_self n)
  rw [if_neg hb]
  by_cases hl : i < d
  · rw [if_pos hl]
    by_cases he : f i a = i+1
    · rw [if_pos he]
      change wsTracks n d (i+1) (f r a)
      unfold wsTracks
      by_cases hir : i = r
      · subst r
        omega
      · omega
    · rw [if_neg he]
      exact Or.inl (Nat.lt_succ_self n)
  rw [if_neg hl]
  have hir : i ≤ r := by omega
  split
  · change wsTracks n d (d+1) (f r a)
    unfold wsTracks
    omega
  split
  · change wsTracks n d i (f r a)
    unfold wsTracks
    omega
  split
  · change wsTracks n d (i+1-16*H) (f r a)
    unfold wsTracks
    omega
  split
  · split
    · dsimp only [wsTracks]
      omega
    · exact Or.inl (Nat.lt_succ_self n)
  · change wsTracks n d (i+1) (f r a)
    unfold wsTracks
    omega

lemma wlang_safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d u H k R S j z b : ℕ) (c : Bool)
    (hf : ∀ q a, q+1 ≤ f q a) (hu : 0 < u) (hus : u ≤ H)
    (hS : 12*H ≤ S) (hE : d < n-S) (hz : z = 0 ∨ d+16*H < z) :
    admissible f n d (wlang f t n d u H k R S j z b c) := by
  let g := wstep f t n d u H k R S j z b c
  let L := wlang f t n d u H k R S j z b c
  have run (w : List α) :
      wsShape n u H S z (w.foldl g (0,0)) ∧
      wsTracks n d (w.foldl g (0,0)).1 (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨ws_shape_step f t n d u H k R S j z b c hu hus hE _ a ih.1,
        ws_tracks_step f t n d u H k R S j z b c hf hE hz _ _ a ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := ws_envelope n u H S z hu hus hS (by omega)
  let T : ℕ × ℕ → Language α := fun q => {w : List α | (w.foldl g q).1 ≠ d}
  have sub : Set.range L.leftQuotient ⊆ T '' (Q : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl g (0,0), hQ _ (run v).1, Language.ext fun w => ?_⟩
    change (w.foldl g (v.foldl g (0,0))).1 ≠ d ↔ ((v++w).foldl g (0,0)).1 ≠ d
    rw [List.foldl_append]
  have fin := Q.finite_toSet.image T
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub), ?_, ?_⟩
  · unfold myhill_nerode_index
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := T) Q.finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset]
    exact hcard
  · intro w hw hw'
    change (w.foldl g (0,0)).1 ≠ d
    have h := (run w).2
    unfold wsTracks at h
    omega

end GateWidth

namespace GateWidth

-- Stop just before the first failed doubling. No monotonicity of the peak
-- condition is required, since the preceding scale always works.
private lemma wnd_power (P : ℕ → ℕ) (K r : ℕ) (hk : 64 ≤ K)
    (init : r+64 ≤ P 1) (cap : ∀ v ≤ K, P v ≤ r+K) :
    ∃ u : ℕ, (∃ a : ℕ, u = 2^a) ∧ 0 < u ∧ 64*u ≤ K ∧
      r+64*u ≤ P u ∧ P (2*u) < r+128*u := by
  classical
  let ok (v : ℕ) := 64*v ≤ K ∧ r+64*v ≤ P v
  have ex : ∃ a : ℕ, ¬ok (2^(a+1)) := by
    refine ⟨Nat.log 2 K,?_⟩
    intro h
    have high : K < 2^(Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two K
    have low := h.1
    omega
  have good (a : ℕ) (ha : a = Nat.find ex) : ok (2^a) := by
    cases a with
    | zero => exact ⟨hk,init⟩
    | succ a =>
      by_contra bad
      have := Nat.find_min' ex (m := a) bad
      omega
  let u := 2^(Nat.find ex)
  obtain ⟨hK,hP⟩ : ok u := good (Nat.find ex) rfl
  have bad : ¬ok (2*u) := by
    have h : ¬ok (2^(Nat.find ex + 1)) := Nat.find_spec ex
    rw [pow_succ'] at h
    exact h
  refine ⟨u,⟨Nat.find ex,rfl⟩,Nat.two_pow_pos (Nat.find ex),hK,hP,?_⟩
  have upper := cap (2*u) (by omega)
  by_contra! high
  exact bad ⟨by omega,by omega⟩

private lemma wnd_peak_bounds {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ}
    {n d e r D : ℕ} {w : List α} (h : Ready f t w n d e r D)
    (hw : n+D < w.length) (hl : t w[n+D] < d) (hg : r+64 ≤ t w[n+D]) :
    ∃ u y : ℕ, (∃ a : ℕ, u = 2^a) ∧ 0 < u ∧ 64*u ≤ min (n-d-1) (d-r) ∧
      r ≤ y ∧ y < r+u ∧ u ∣ y ∧
      r+64*u ≤ wpeak t d w (n+D+(y-r)) (2*u) ∧
      wpeak t d w (n+D+(y-r)) (2*u) < r+128*u := by
  have hd := h.hd
  have he := h.eqn
  have len := h.len
  let K := min (n-d-1) (d-r)
  let P (v : ℕ) := wpeak t d w (n+D) (v+1)
  have hk : 64 ≤ K := by
    have ht := (h.letters _ hw).2
    unfold K
    omega
  have init : r+64 ≤ P 1 := by
    have mem : n+D ∈ Finset.Ico (n+D+1-(1+1)) (n+D+1) :=
      Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    have hit : wl t d w (n+D) = t w[n+D] := by rw [wl,dif_pos hw,if_pos hl.le]
    exact hg.trans (hit.symm.trans_le (Finset.le_sup (f := wl t d w) mem))
  have cap (v : ℕ) (hv : v ≤ K) : P v ≤ r+K := by
    unfold P wpeak
    apply Finset.sup_le
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have hiw : i < w.length := by omega
    have ht := (h.letters i hiw).2
    rw [wl,dif_pos hiw]
    unfold K at hv ⊢
    split <;> omega
  obtain ⟨u,hpow,hu,hcap,hlo,hup⟩ := wnd_power P K r hk init cap
  let y := (r+u-1)/u*u
  have hy : r ≤ y ∧ y < r+u := by
    have div := Nat.mod_add_div' (r+u-1) u
    have rem := Nat.mod_lt (r+u-1) hu
    unfold y
    omega
  have dvd : u ∣ y := ⟨(r+u-1)/u,Nat.mul_comm _ _⟩
  refine ⟨u,y,hpow,hu,hcap,hy.1,hy.2,dvd,?_,?_⟩
  · -- Rounding the target up by less than u keeps the original u+1 letters.
    refine hlo.trans ?_
    unfold P wpeak
    apply Finset.sup_mono
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · -- On the left the doubled peak controls the labels, on the right the tail does.
    suffices hs : wpeak t d w (n+D+(y-r)) (2*u) ≤ r+128*u-1 by omega
    unfold wpeak
    apply Finset.sup_le
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    by_cases before : i ≤ n+D
    · have mem : i ∈ Finset.Ico (n+D+1-(2*u+1)) (n+D+1) :=
        Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      have hiP : wl t d w i ≤ P (2*u) := Finset.le_sup (f := wl t d w) mem
      omega
    · have hiw : i < w.length := by
        unfold K at hcap
        omega
      have ht := h.tail i hiw (by omega)
      rw [wl,dif_pos hiw]
      split <;> omega

lemma wchoose {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ}
    {n d e r D : ℕ} {w : List α} (h : Ready f t w n d e r D)
    (hw : n+D < w.length) (hl : t w[n+D] < d) (hg : r+64 ≤ t w[n+D]) :
    ∃ u y k H s : ℕ, (∃ a : ℕ, u=2^a) ∧ (∃ a : ℕ, H=2^a) ∧ u ≤ H ∧
      64*H ≤ min (n-d-1) (d-r) ∧ r ≤ y ∧ y < r+u ∧ u ∣ y ∧
      1 ≤ k ∧ k ≤ 128 ∧ 48*H ≤ s ∧ d+1+s ≤ n ∧
      (d+1+s=n ∨ d+1+s+16*H ≤ n) ∧ (min (n-d-1) (d-r) < 128*H ∨ s ≤ 96*H) ∧
      (16*H ∣ n-(d+1+s)) ∧ wpeak t d w (n+D+(y-r)) (2*u) / u = y/u+k ∧
      wpeak t d w (d+1+D+(y-r)+s) (2*u) / u = y/u+k ∧
      wpeak t d w (d+1+D+(y-r)+s-16*H) (2*u) / u ≠ y/u+k := by
  obtain ⟨u,y,upow,hu,hK,hry,hy,dvd,lo,up⟩ := wnd_peak_bounds h hw hl hg
  have hd := h.hd
  have he := h.eqn
  let M := n-d-1
  let K := min M (d-r)
  let σ (i : ℕ) := wpeak t d w (d+1+D+(y-r)+i) (2*u) / u
  have endpos : d+1+D+(y-r)+M = n+D+(y-r) := by unfold M; omega
  have last : σ M = wpeak t d w (n+D+(y-r)) (2*u) / u := by
    unfold σ
    rw [endpos]
  have lower : y/u+63 ≤ σ M := by
    rw [last, ← Nat.add_mul_div_right y 63 hu]
    exact Nat.div_le_div_right (by omega)
  have upper : σ M ≤ y/u+128 := by
    rw [last, ← Nat.add_mul_div_right y 128 hu]
    exact Nat.div_le_div_right (by omega)
  have early (i : ℕ) (h₁ : 32*u ≤ i) (h₂ : i < 48*u) : σ i ≠ σ M := by
    have bound : wpeak t d w (d+1+D+(y-r)+i) (2*u) ≤ y+48*u := by
      unfold wpeak
      apply Finset.sup_le
      intro j hj
      obtain ⟨hlo,hup⟩ := Finset.mem_Ico.mp hj
      have hjw : j < w.length := by omega
      have ht := (h.letters j hjw).2
      rw [wl,dif_pos hjw]
      split <;> omega
    have small : σ i ≤ y/u+48 := by
      rw [← Nat.add_mul_div_right y 48 hu]
      exact Nat.div_le_div_right bound
    omega
  obtain ⟨H,s,⟨a,ha⟩,cap,left,right,gap,narrow,div,matchS,miss⟩ :=
    op_3013_window_scale M K u hu hK (min_le_left _ _) σ early
  have large : u ≤ H := by
    rw [ha]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left u (show 1 ≤ 2^a from Nat.two_pow_pos a)
  have powH : ∃ b : ℕ, H = 2^b := by
    obtain ⟨b,hb⟩ := upow
    exact ⟨b+a,by rw [ha,hb,pow_add]⟩
  let k := σ M - y/u
  have exactK : σ M = y/u+k := by unfold k; omega
  have pos : d+1+M = n := by unfold M; omega
  refine ⟨u,y,k,H,s,upow,powH,large,cap,hry,hy,dvd,by unfold k; omega,
    by unfold k; omega,left,by omega,by omega,narrow,?_,last.symm.trans exactK,
    matchS.trans exactK,?_⟩
  · rw [show n-(d+1+s) = M-s by omega]
    exact div
  · rw [show d+1+D+(y-r)+s-16*H = d+1+D+(y-r)+(s-16*H) by omega, ← exactK]
    exact miss

end GateWidth

namespace GateWidth

-- In the short range the first coordinate encodes R/H. Near d it is free
-- to encode a position instead, since d/H - R/H is then bounded.
private lemma wnd_fixed_budget {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k b : ℕ) (hd : d < n) (hp : 0 < H) (hn : H ≤ n) :
    ∃ A : Finset (Language α), A.card ≤ 268320*n ∧
      ∀ R S j z : ℕ, ∀ c : Bool, R ≤ d → H ∣ R →
        ((S=12*H ∧ d < j ∧ j ≤ n ∧ z=0 ∧ (j ≤ d+1+128*H ∨ d < R+129*H)) ∨
         (S ≤ 28*H ∧ j=d+1 ∧ d < z ∧ z+S ≤ n ∧ (16*H ∣ n-(z+S)) ∧
           (z+S ≤ d+1+128*H ∨ d < R+129*H))) →
        wlang f t n d u H k R S j z b c ∈ A := by
  classical
  let Q := (n-d-1)/(16*H)
  let pack (x y a : ℕ) (c : Bool) : Finset (Language α) :=
    {wlang f t n d u H k (x*H) (12*H) (d+1+y) 0 b c,
     wlang f t n d u H k ((d/H-a)*H) (12*H) (y+x*H) 0 b c,
     wlang f t n d u H k (x*H) y (d+1) (n-16*H*(Q-a)-y) b c,
     wlang f t n d u H k ((d/H-a)*H) y (d+1) (n-16*H*x-y) b c}
  let I := Finset.range (n/H+1) ×ˢ (Finset.range (129*H) ×ˢ
    (Finset.range 130 ×ˢ (Finset.univ : Finset Bool)))
  let emit (i : ℕ × ℕ × ℕ × Bool) := pack i.1 i.2.1 i.2.2.1 i.2.2.2
  refine ⟨I.biUnion emit, ?_, ?_⟩
  · have four (i : ℕ × ℕ × ℕ × Bool) (_hi : i ∈ I) : (emit i).card ≤ 4 := by
      unfold emit pack
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact le_of_eq (Finset.card_singleton _)
    have bound : (n/H+1)*H ≤ 2*n := by
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self n H
      omega
    calc
      _ ≤ I.card * 4 := Finset.card_biUnion_le_card_mul I emit 4 four
      _ = 134160 * ((n/H+1)*H) := by
        simp only [I, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
        ring
      _ ≤ 134160 * (2*n) := Nat.mul_le_mul_left _ bound
      _ = 268320*n := by ring
  have mem (x y a : ℕ) (c : Bool) (hx : x ≤ n/H) (hy : y < 129*H) (ha : a < 130)
      {L : Language α} (hl : L ∈ pack x y a c) : L ∈ I.biUnion emit := by
    refine Finset.mem_biUnion.mpr ⟨(x,y,a,c), ?_, hl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_univ _⟩⟩⟩
  intro R S j z c hr dvd data
  have re : R/H*H = R := Nat.div_mul_cancel dvd
  have rx : R/H ≤ n/H := Nat.div_le_div_right (by omega)
  have ra : (d/H-(d/H-R/H))*H = R := by
    have : R/H ≤ d/H := Nat.div_le_div_right hr
    rw [Nat.sub_sub_self this, re]
  have near (h : d < R+129*H) : d/H-R/H < 130 := by
    by_contra! fail
    have large : R/H+129 ≤ d/H := by omega
    have cmp := Nat.mul_le_mul_right H large
    rw [Nat.add_mul,re] at cmp
    have := Nat.div_mul_le_self d H
    omega
  rcases data with ⟨rfl,hj,hjn,rfl,short | close⟩ | ⟨hS,rfl,hz,hzn,⟨l,hl⟩,range⟩
  · refine mem (R/H) (j-(d+1)) 0 c rx (by omega) (by omega) ?_
    simp only [pack, Finset.mem_insert, Finset.mem_singleton]
    left
    rw [re, show d+1+(j-(d+1)) = j by omega]
  · refine mem (j/H) (j%H) (d/H-R/H) c (Nat.div_le_div_right hjn)
      (by have := Nat.mod_lt j hp; omega) (near close) ?_
    simp only [pack, Finset.mem_insert, Finset.mem_singleton]
    right
    left
    rw [ra, Nat.mod_add_div' j H]
  · have eq : n-16*H*l-S = z := by omega
    rcases range with short | close
    · have lq : l ≤ Q := by
        apply (Nat.le_div_iff_mul_le (show 0 < 16*H by omega)).mpr
        rw [Nat.mul_comm l (16*H)]
        omega
      have diff : Q-l < 130 := by
        by_contra! fail
        have big : l+9 ≤ Q := by omega
        have cmp := Nat.mul_le_mul_left (16*H) big
        rw [Nat.mul_add, ← hl] at cmp
        have upper : 16*H*Q ≤ n-d-1 := Nat.mul_div_le _ _
        omega
      refine mem (R/H) S (Q-l) c rx (by omega) diff ?_
      simp only [pack, Finset.mem_insert, Finset.mem_singleton]
      right
      right
      left
      rw [re, show Q-(Q-l) = l by omega, eq]
    · have small : l ≤ n/H := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        rw [Nat.mul_comm l H]
        have := Nat.mul_le_mul_right l (show H ≤ 16*H by omega)
        omega
      refine mem l S (d/H-R/H) c small (by omega) (near close) ?_
      simp only [pack, Finset.mem_insert, Finset.mem_singleton]
      right
      right
      right
      rw [ra, eq]

lemma wlang_budget {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n) :
    ∃ A : Finset (Language α), A.card ≤ 100000000*n*(Nat.log 2 n+1)^3 ∧
      ∀ u H k R S j z b : ℕ, ∀ c : Bool,
        (∃ a : ℕ, u=2^a) → (∃ a : ℕ, H=2^a) → u ≤ H → H ≤ n → k ≤ 128 →
        R ≤ d → H ∣ R → b ≤ Nat.log 2 n →
        ((S=12*H ∧ d < j ∧ j ≤ n ∧ z=0 ∧ b=0 ∧ c=false ∧
            (j ≤ d+1+96*H ∨ d < R+129*H ∨ n-d-1 < 128*H)) ∨
         (S ≤ 28*H ∧ j=d+1 ∧ d < z ∧ z+S ≤ n ∧ (16*H ∣ n-(z+S)) ∧
            (z+S ≤ d+1+96*H ∨ d < R+129*H ∨ n-d-1 < 128*H))) →
        wlang f t n d u H k R S j z b c ∈ A := by
  classical
  have pos (a : ℕ) : 0 < min n (2^a) :=
    lt_min (by omega) (Nat.pow_pos (by decide : 0 < 2))
  choose A cap get using fun i a k b : ℕ =>
    wnd_fixed_budget f t n d (2^i) (min n (2^a)) k b hd (pos a) (min_le_left _ _)
  let V := Finset.range (Nat.log 2 n+1)
  let I := V ×ˢ (V ×ˢ (Finset.range 129 ×ˢ V))
  let emit (r : ℕ × ℕ × ℕ × ℕ) := A r.1 r.2.1 r.2.2.1 r.2.2.2
  refine ⟨I.biUnion emit, ?_, ?_⟩
  · calc
      _ ≤ I.card * (268320*n) := Finset.card_biUnion_le_card_mul I emit _ (fun r _ => cap r.1 r.2.1 r.2.2.1 r.2.2.2)
      _ = 34613280*n*(Nat.log 2 n+1)^3 := by
        simp only [I, V, Finset.card_range, Finset.card_product]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 34613280 ≤ 100000000))
  intro u H k R S j z b c hu hH huH hn hk hr dvd hb data
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := hH
  have inside (v : ℕ) (hv : 2^v ≤ n) : v ∈ V :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le Nat.one_lt_two hv))
  have hin : (i,a,k,b) ∈ I := Finset.mem_product.mpr ⟨inside i (huH.trans hn),
    Finset.mem_product.mpr ⟨inside a hn, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩⟩⟩
  refine Finset.mem_biUnion.mpr ⟨(i,a,k,b), hin, ?_⟩
  have avail := get i a k b
  rw [min_eq_right hn] at avail
  apply avail R S j z c hr dvd
  rcases data with ⟨hS,hj,hjn,hz,_,_,range⟩ | ⟨hS,hj,hz,hzn,hdv,range⟩
  · exact Or.inl ⟨hS,hj,hjn,hz,by omega⟩
  · exact Or.inr ⟨hS,hj,hz,hzn,hdv,by omega⟩

end GateWidth

namespace GateWidth
variable {α : Type}

lemma wpre (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d u H k R S j z b : ℕ) (c : Bool) (w : List α) (p : ℕ)
    (hk : 1 ≤ k) (hj : d < j) (hj' : j ≤ n-S) (hz : z = 0 ∨ j ≤ z)
    (hjp : j ≤ p) (hp : p < w.length)
    (pre : ∀ i, ∀ hi : i < w.length, i < d → f i w[i] = i+1)
    (no : ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) :
    (w.take p).foldl (wstep f t n d u H k R S j z b c) (0,0) = (j,0) := by
  let g := wstep f t n d u H k R S j z b c
  have reach : (w.take j).foldl g (0,0) = (j,0) := by
    apply wsegment w g (fun i => (i,0)) 0 j (by simp) (by omega) (by omega)
    intro i _ hij hi
    by_cases h : i < d
    · simp only [g,wstep, if_neg (show ¬ n < i by omega), if_pos h, if_pos (pre i hi h)]
    by_cases he : i = d
    · subst i
      simp only [g,wstep, if_neg (show ¬ n < d by omega), if_neg (lt_irrefl d), if_true]
    have hzero : wread t d u (R/u+k-1) (H/u+2) w[i] = 0 := by
      have no' := no _ hi (by omega) (by omega)
      unfold wread
      split
      next ht =>
        have h' : t w[i] ≤ R := by omega
        have hh : t w[i] / u ≤ R / u := Nat.div_le_div_right h'
        rw [Nat.sub_eq_zero_of_le (hh.trans (by omega)),min_eq_right (Nat.zero_le _)]
      · rfl
    simp only [g,wstep, if_neg (show ¬ n < i by omega), if_neg h, if_neg he,
      show i ≠ j by omega, show i ≠ z by omega, false_and, if_false,
      if_neg (show i ≠ n-S by omega), hzero, max_self, ite_self]
  apply wsegment w g (fun _ => (j,0)) j p reach hjp hp.le
  intro i hji hip hi
  simp only [g,wstep, if_neg (show ¬ n < j by omega), if_neg (show ¬ j < d by omega),
    if_neg (show j ≠ d by omega), true_and,if_pos (no i hi (by omega) hip)]

lemma wpost {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (u H k R S j z b : ℕ) (c : Bool) (y : ℕ)
    (hry : r ≤ y) (hy : y ≤ d)
    (run : (w.take (n+D+(y-r)+1)).foldl (wstep f t n d u H k R S j z b c) (0,0) =
      (y,0)) : w ∉ wlang f t n d u H k R S j z b c := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  let a := n+D+(y-r)+1
  have al : a ≤ w.length := by unfold a; omega
  let g := wstep f t n d u H k R S j z b c
  have tail : (w.take w.length).foldl g (0,0) = (d+w.length-w.length,0) := by
    apply wsegment w g (fun i => (d+i-w.length,0)) a w.length
      (by rw [show d+a-w.length=y by unfold a; omega]; exact run) al le_rfl
    intro i ha hi hi'
    have tlo := h.tail i hi' (by unfold a at ha; omega)
    have unit := h.ht w[i] (d+i-w.length) (by omega) (by omega)
    simp only [g,wstep, if_neg (show ¬ n < d+i-w.length by omega),
      if_pos (show d+i-w.length < d by omega), if_pos unit]
    congr 1
    omega
  rw [List.take_length, Nat.add_sub_cancel] at tail
  change ¬ (w.foldl g (0,0)).1 ≠ d
  rw [tail]
  simp

lemma wclip_exact (R H u k y : ℕ) (hu : 0 < u) (hk : 1 ≤ k)
    (hRy : R ≤ y) (hyR : y ≤ R+H) (huR : u ∣ R) :
    R/u+k-1 + wclip (R/u+k-1) (H/u+2) (y/u+k) = y/u+k ∧
    R/u+k-1 < y/u+k ∧ y/u+k < R/u+k-1+(H/u+2) := by
  have h1 : R/u ≤ y/u := Nat.div_le_div_right hRy
  have h2 : y/u ≤ R/u + H/u := by
    apply (Nat.div_le_div_right hyR).trans
    obtain ⟨a,ha⟩ := huR
    rw [ha, Nat.mul_div_cancel_left _ hu, Nat.mul_add_div hu]
  unfold wclip
  generalize R/u = a, y/u = b, H/u = c at *
  omega

lemma wpeak_fire {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (u H k R s y : ℕ) (hu : 0 < u) (hk : 1 ≤ k)
    (hRy : R ≤ y) (hry : r ≤ y) (hRy' : y < R+2*H) (hs : 48*H ≤ s) (huH : u ≤ H)
    (hlen : d+1+D+(y-r)+s < w.length)
    (he : wpeak t d w (d+1+D+(y-r)+s) (2*u) / u = y/u+k) :
    ∃ p, d < p ∧ p < w.length ∧ p ≤ d+1+D+(y-r)+s ∧
      d+1+D+(y-r) ≤ p+2*H ∧
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) ∧
      (∀ hp : p < w.length, R ≤ t w[p] ∧ t w[p] ≤ d) := by
  classical
  let a := d+1+D+(y-r)+s
  have ex : ∃ i, d < i ∧ ∃ hi : i < w.length, R ≤ t w[i] ∧ t w[i] ≤ d ∧ i ≤ a := by
    have nz : (Finset.Ico (a+1-2*u) (a+1)).Nonempty := ⟨a,Finset.mem_Ico.mpr
      ⟨by omega,by omega⟩⟩
    obtain ⟨i,hi,hm⟩ := Finset.exists_mem_eq_sup _ nz (wl t d w)
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    have ai : i < w.length := by unfold a at *; omega
    change wpeak t d w a (2*u) / u = y/u+k at he
    rw [wpeak,hm] at he
    have ht : y < wl t d w i := by
      by_contra! le
      have hq : wl t d w i /u ≤ y/u := Nat.div_le_div_right le
      omega
    rw [wl,dif_pos ai] at ht
    refine ⟨i,by unfold a at *; omega,ai,?_⟩
    split at ht <;> omega
  let p := Nat.find ex
  obtain ⟨hpd,hp,hpt,hpt',hpa⟩ := (show d < p ∧ ∃ hp : p < w.length,
      R ≤ t w[p] ∧ t w[p] ≤ d ∧ p ≤ a from Nat.find_spec ex)
  refine ⟨p,hpd,hp,hpa,?_,?_,fun _ => ⟨hpt,hpt'⟩⟩
  · have := (h.letters p hp).2
    have := h.eqn
    omega
  · intro i hi di ip hi'
    have hpi : p ≤ i := Nat.find_min' ex ⟨di,hi,hi'.1,hi'.2,by omega⟩
    omega

end GateWidth

namespace GateWidth
variable {α : Type}

lemma wlang_large (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n)
    (hf : ∀ q a, q+1 ≤ f q a) :
    ∃ A : Finset (Language α), A.card ≤ 100000000*n*(Nat.log 2 n+1)^3 ∧
    (∀ K ∈ A, admissible f n d K) ∧
    ∀ (w : List α) (e r D : ℕ), Ready f t w n d e r D →
      ∀ hw : n+D < w.length, t w[n+D] < d → r+64 ≤ t w[n+D] → ∃ K ∈ A, w ∉ K := by
  classical
  obtain ⟨A,ca,mem⟩ := wlang_budget f t n d hd
  refine ⟨A.filter (admissible f n d), (Finset.card_filter_le _ _).trans ca,
    fun K hK => (Finset.mem_filter.mp hK).2,?_⟩
  intro w e r D h hw hl hg
  have len := h.len
  have eqn := h.eqn
  obtain ⟨u,y,k,H,s,pu,pH,us,cap,hry,hy,uy,hk,kmax,hs,sn,sep,narrow,
    div,peak,endp,prev⟩ := wchoose h hw hl hg
  have hu : 0 < u := by obtain ⟨a,ha⟩ := pu; rw [ha]; exact Nat.pow_pos (by decide)
  have hH : 0 < H := by omega
  have udH : u ∣ H := by
    obtain ⟨a,ha⟩ := pu
    obtain ⟨b,hb⟩ := pH
    rw [ha,hb] at us ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp us)
  let R := r/H*H
  have Rr : R ≤ r := Nat.div_mul_le_self _ _
  have rR : r < R+H := by
    have := Nat.mod_lt r hH
    have := Nat.mod_add_div' r H
    unfold R
    omega
  have HR : H ∣ R := dvd_mul_left _ _
  have uR := udH.trans HR
  have yR : y ≤ R+H := by
    by_contra! hh
    obtain ⟨a,ha⟩ := uy
    obtain ⟨b,hb⟩ := dvd_add uR udH
    have lt : b < a := by
      rw [ha,hb] at hh
      exact (Nat.mul_lt_mul_left hu).mp hh
    have hle := Nat.mul_le_mul_left u (show b+1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  obtain ⟨pv,lower,upper⟩ := wclip_exact R H u k y hu hk (by omega) yR uR
  obtain ⟨p,pd,hp,ps,plo,no,fire⟩ :=
    wpeak_fire h u H k R s y hu hk (by omega) hry (by omega) hs us (by omega) endp
  let τ := D+(y-r)
  have term : wvalue t d w u H k R (n+τ) = y/u+k := by
    simp only [wvalue, show n+τ=n+D+(y-r) by unfold τ; omega,peak,pv]
  have bound : s ≤ 96*H ∨ d < R+129*H ∨ n-d-1 < 128*H := by omega
  have ymul : (y/u+k-k)*u=y := by rw [Nat.add_sub_cancel,Nat.div_mul_cancel uy]
  have yin : y+28*H ≤ d := by omega
  by_cases late : d+1+τ+12*H ≤ p
  · let S := 12*H
    let j := p-(τ+S)
    have hj : d < j := by unfold j S; omega
    have hjn : j ≤ n-S := by unfold j S τ; omega
    have jp : j+(τ+S)=p := by unfold j S; omega
    have E : n-S+(τ+S)=n+τ := by omega
    refine ⟨_,Finset.mem_filter.mpr ⟨mem u H k R S j 0 0 false pu pH us (by omega)
      kmax (by omega) HR (Nat.zero_le _) (Or.inl ⟨rfl,hj,by omega,rfl,rfl,rfl,
        by unfold j S τ; omega⟩),
      wlang_safe f t n d u H k R S j 0 0 false hf hu us le_rfl (by omega) (Or.inl rfl)⟩,?_⟩
    apply wpost h u H k R S j 0 0 false y hry (by omega)
    have lead := wpre f t n d u H k R S j 0 0 false w p hk hj hjn
      (Or.inl rfl) (by omega) hp h.pre no
    have run := wscan f t n d u H k R S j 0 0 false w j (n-S) (τ+S)
      hu hj hjn le_rfl (Or.inl rfl) (by omega) (Or.inl (by omega)) (Or.inl rfl)
      (by unfold τ at *; omega) le_rfl (by rw [jp]; exact fun _ => fire)
      (by
        intro i hi hip
        have hiw : i < w.length := by omega
        have hn := no i hiw (by unfold τ at *; omega) (by omega)
        rw [wl,dif_pos hiw]
        split
        next hle =>
          have hh : t w[i]/u ≤ R/u := Nat.div_le_div_right (by omega)
          omega
        · simp)
      (by rw [jp]; exact lead)
    rw [E,term,wpoint,if_neg (by rintro ⟨hbad,_⟩; omega),if_pos rfl,ymul,
      if_pos (by unfold S; omega)] at run
    simpa only [τ, Nat.add_assoc] using run
  let P := p-(d+1)
  let S := P+16*H-τ
  let z := d+1+s-S
  have pP : d+1+P = p := by unfold P; omega
  have loS : 14*H ≤ S := by unfold S P τ; omega
  have hiS : S ≤ 28*H := by unfold S P; omega
  have eqP : τ+S=P+16*H := by unfold S P τ; omega
  have zS : z+S=d+1+s := by unfold z; omega
  have zlo : d+16*H < z := by omega
  have zhi : z ≤ n-S := by omega
  have gap : z=n-S ∨ z+16*H ≤ n-S := by omega
  have eP : n-S+(τ+S)=n+τ := by omega
  have goal : wvalue t d w u H k R (z+(τ+S)) = y/u+k := by
    rw [show z+(τ+S)=d+1+D+(y-r)+s by unfold τ; omega]
    simp only [wvalue,endp,pv]
  have diff : wvalue t d w u H k R (z+P) ≠ y/u+k := by
    rw [show z+P=d+1+D+(y-r)+s-16*H by unfold τ at *; omega]
    simp only [wvalue,wclip]
    omega
  have gb : y/u+k ≤ d := by
    rw [← peak]
    apply (Nat.div_le_self _ _).trans
    unfold wpeak
    apply Finset.sup_le
    intro i _
    unfold wl
    split_ifs <;> omega
  have vb : wvalue t d w u H k R (z+P) ≤ n := by
    have hlu : H/u ≤ H := Nat.div_le_self _ _
    simp only [wvalue,wclip]
    omega
  obtain ⟨b,hb,c,hbit,hneq⟩ := distinguishing_bit _ _ _ vb (gb.trans hd.le) diff
  refine ⟨_,Finset.mem_filter.mpr ⟨mem u H k R S (d+1) z b c pu pH us (by omega)
    kmax (by omega) HR hb (Or.inr ⟨hiS,rfl,by omega,by omega,by rw [zS]; exact div,
      by omega⟩),wlang_safe f t n d u H k R S (d+1) z b c hf hu us
      (by omega) (by omega) (Or.inr zlo)⟩,?_⟩
  apply wpost h u H k R S (d+1) z b c y hry (by omega)
  have lead := wpre f t n d u H k R S (d+1) z b c w p hk (by omega)
    (by omega) (Or.inr (by omega)) pd hp h.pre no
  have first := wscan f t n d u H k R S (d+1) z b c w (d+1) z P hu
    (by omega) (by omega) zhi (Or.inr rfl) zhi (Or.inr le_rfl) (by omega)
    (by unfold τ at *; omega) le_rfl (by rw [pP]; exact fun _ => fire)
    (by intro i h1 h2; omega) (by rw [pP]; exact lead)
  rw [wpoint,if_pos ⟨rfl,hbit⟩] at first
  have second := wscan f t n d u H k R S (d+1) z b c w (z+1-16*H) z (τ+S)
    hu (by omega) (by omega) zhi (Or.inr rfl) zhi (Or.inr le_rfl) (by omega)
    (by unfold τ at *; omega) (by omega) (by intro h1; omega)
    (by intro i h1 h2; omega) (by rw [show z+1-16*H+(τ+S) = z+P+1 by omega]; exact first)
  rw [goal,wpoint,if_neg (by rintro ⟨_,h1⟩; exact hneq h1)] at second
  have exit : wpoint n d u H k S z b c (n-S) (y/u+k) = (y,0) := by
    rw [wpoint,if_neg (by rintro ⟨_,h1⟩; exact hneq h1),if_pos rfl,
      ymul,if_pos (by omega)]
  rcases gap with e'|sep'
  · rw [if_pos e',ymul,if_pos (by omega),e',eP] at second
    simpa only [e',τ,Nat.add_assoc] using second
  · rw [if_neg (by omega : z ≠ n-S)] at second
    have last := wscan f t n d u H k R S (d+1) z b c w (z+1) (n-S) (τ+S)
      hu (by omega) (by omega) le_rfl (Or.inl rfl) zhi (Or.inl (by omega))
      (Or.inl rfl) (by unfold τ at *; omega) (by omega) (by intro h1; omega)
      (by intro i h1 h2; omega) (by rw [show z+1+(τ+S)=z+(τ+S)+1 by omega]; exact second)
    rw [eP,term,exit] at last
    simpa only [τ,Nat.add_assoc] using last

end GateWidth

namespace GateWidth
variable {α : Type}

lemma wlang_all (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    ∃ S : Finset (Language α), S.card ≤ 100004930*n*(Nat.log 2 n+1)^3 ∧
    (∀ K ∈ S, admissible f n d K) ∧
    ∀ (w : List α) (e r D : ℕ), Ready f t w n d e r D →
      (D=0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) → ∃ K ∈ S, w ∉ K := by
  classical
  obtain ⟨A,ca,ha,large⟩ := wlang_large f t n d hd hf
  obtain ⟨B,cb,hb,top⟩ := rounded_grid f t n d (n+1) (Nat.succ_pos _)
  rw [Nat.div_eq_of_lt (by omega : d < n+1), Nat.zero_add] at cb
  choose G cG hG hitG using fun l : ℕ =>
    op_3013_reflection_delay_cover f t (fun a => min d (t a-l)) n d hd
  let I := Finset.range 64
  have cc : (I.biUnion G).card ≤ 64*(77*n*(Nat.log 2 n+1)^3) := by
    simpa only [I,Finset.card_range] using Finset.card_biUnion_le_card_mul I G _
      (fun i _ => cG i)
  refine ⟨A ∪ B ∪ I.biUnion G, ?_, ?_, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ca cb)) cc).trans
    have h1 : 1 ≤ (Nat.log 2 n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
    have h2 : 2*n ≤ 2*n*(Nat.log 2 n+1)^3 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*n) h1
    calc
      _ ≤ 100000000*n*(Nat.log 2 n+1)^3 + 2*n*(Nat.log 2 n+1)^3 +
          64*(77*n*(Nat.log 2 n+1)^3) := Nat.add_le_add (Nat.add_le_add le_rfl h2) le_rfl
      _ = _ := by ring
  · intro K hk
    rcases Finset.mem_union.mp hk with hu|hi
    · exact (Finset.mem_union.mp hu).elim (ha _) (hb _)
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hi
    exact hG _ _ hi
  · intro w e r D h cut
    have near (l : ℕ) (hlim : l < 64) (hc : D = 0 ∨ ∃ hw : n+D < w.length,
        r ≤ t w[n+D] ∧ t w[n+D] ≤ d ∧ t w[n+D] - r = l) :
        ∃ K ∈ A ∪ B ∪ I.biUnion G, w ∉ K := by
      obtain ⟨K,hk,hn⟩ := hitG l w e r D (toTrigger h l hc)
      exact ⟨K,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨l,Finset.mem_range.mpr hlim,hk⟩),hn⟩
    rcases cut with he|⟨hw,hr⟩
    · exact near 0 (by decide) (Or.inl he)
    by_cases big : d ≤ t w[n+D]
    · obtain ⟨K,hk,ho⟩ := top w e r D h hw (Or.inl big)
      exact ⟨K,Finset.mem_union_left _ (Finset.mem_union_right _ hk),ho⟩
    by_cases gap : r+64 ≤ t w[n+D]
    · obtain ⟨K,hk,ho⟩ := large w e r D h hw (by omega) gap
      exact ⟨K,Finset.mem_union_left _ (Finset.mem_union_left _ hk),ho⟩
    exact near (t w[n+D] - r) (by omega) (Or.inr ⟨hw,hr,by omega,rfl⟩)

lemma window_budget (n : ℕ) :
    n+1 + 100004930*n*(Nat.log 2 n+1)^3 ≤
      100004931*(n+2)*(Nat.log 2 (n+2)+1)^3 := by
  have hlog : Nat.log 2 n+1 ≤ Nat.log 2 (n+2)+1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have one : 1 ≤ (Nat.log 2 (n+2)+1)^3 := Nat.pow_pos (Nat.succ_pos _)
  calc
    _ ≤ (n+2)*(Nat.log 2 (n+2)+1)^3 +
        100004930*(n+2)*(Nat.log 2 (n+2)+1)^3 :=
      Nat.add_le_add (by simpa using Nat.mul_le_mul (by omega : n+1 ≤ n+2) one)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hlog _))
    _ = _ := by ring

end GateWidth

theorem op_3013_window_width {α : Type} [Finite α] (L : Language α)
    (fin : (L : Set (List α)).Finite) (comp : is_composite_language L) :
    language_width L ≤ 100004931 * myhill_nerode_index L *
      (Nat.log 2 (myhill_nerode_index L)+1)^3 := by
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨hs,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  rw [hi]
  obtain ⟨B,hne,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have hb : ∀ K ∈ B, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ L, w ∈ K :=
    fun K hk => ⟨(hB K hk).1,(hB K hk).2.1,fun w hw => (hB K hk).2.2 w ((hL w).mp hw)⟩
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard ?_).trans (GateWidth.window_budget n))
    · exact fun K hk => ⟨(hG K hk).1,(hG K hk).2.1,fun w hw =>
        (hG K hk).2.2 w (hF _ ((hL w).mp hw))⟩
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      exact hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    · have hp : 1 ≤ (Nat.log 2 n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
      exact hg.trans (le_trans (by omega : n ≤ 100004930*n) (by simpa using Nat.mul_le_mul_left (100004930*n) hp))
  · push Not at safe
    obtain ⟨d,hd,hr⟩ := safe
    have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
        ∀ i, t ≤ i → i < n → f i a = i+1 := by
      let U := (Finset.range n).filter fun i => f i a ≠ i+1
      obtain ⟨i,hi,hs⟩ := hs a
      have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
      let m := U.max' hU
      have hm : m ∈ U := Finset.max'_mem U hU
      obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
      have := Finset.mem_range.mp ht
      refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
      intro k hk hkn
      by_contra ne
      have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
      omega
    choose t ht using ex
    obtain ⟨G,hg,hG,hout⟩ := GateWidth.wlang_all f t n d hd hf
    refine (GateWidth.union_width L n hi B G hne hb ?_ ?_).trans
      ((Nat.add_le_add hcard hg).trans (GateWidth.window_budget n))
    · intro K hk
      refine ⟨(hG K hk).1,(hG K hk).2.1,?_⟩
      intro w hw
      have hw' := (hL w).mp hw
      exact (hG K hk).2.2 w (hF _ hw') (fun e => hr (e ▸ hw'))
    · intro w hw hp
      obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
      obtain ⟨e,r,D,h,cut⟩ := GateWidth.prepare f t n d hd hf ht w hl ho
      exact hout w e r D h cut
