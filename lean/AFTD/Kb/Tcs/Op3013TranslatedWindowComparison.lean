import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_translated_window_comparison

Topic: automata   Node: 0ccb6797aff6

Provenance: helper lemma. OP-3013, arXiv:2612.05989 Section 5. Step for the general upper bound in the campaign blueprint and small.md, after the large-excess cover.

For an advancing natural counter and natural letter labels, take an absolute wait state J>d, a positive window length H, a jump length δ≥H, a window endpoint Z≥J+δ with Z+H≤n and a return state y with y+H≤d. Two admissible factors suffice to force equality of the H-window signals at threshold B ending at p+(Z−J) and at its translate by δ on each Ready word whose first trigger at threshold R occurs at p≥J, with r≤y and p+(n−H−J)+δ+1+d equal to the word length plus y.
-/

set_option maxHeartbeats 1200000

namespace GateWidth.Translate
open _root_.GateWidth.Span
variable {α : Type}

/-- Wait at W, store the window signal through J, then jump on value b. -/
noncomputable def step (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (q : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  let (i,v) := q
  let V := read t d B H Z i v x
  if n < i then (n+1,0)
  else if i < d then if f i x = i+1 then (i+1,0) else (n+1,0)
  else if i = d then (d+1,0)
  else if i = W ∧ ¬ (R ≤ t x ∧ t x ≤ d) then (i,v)
  else if i = J ∧ V = b then (i+1-l,0)
  else if i = E then (y,0)
  else (i+1,if i < J then V else 0)

def lang (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ) : Language α :=
  {w : List α | (w.foldl (step f t n d R B H y Z J l E W b) (0,0)).1 ≠ d}

lemma step_shape (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (hd : d < E) (hy : y ≤ d) (hl : 1 ≤ l)
    (q : ℕ × ℕ) (x : α) (hq : shape n H Z J E q) :
    shape n H Z J E (step f t n d R B H y Z J l E W b q x) := by
  rcases q with ⟨i,v⟩
  have sink : shape n H Z J E (n+1,0) := Or.inl ⟨rfl,rfl⟩
  have base (i) (hi : i ≤ E) : shape n H Z J E (i,0) := Or.inr ⟨hi,Or.inl rfl⟩
  have e := hq
  dsimp only [shape] at e
  dsimp only [step]
  by_cases h : n < i
  · rw [if_pos h]
    exact sink
  rw [if_neg h]
  have hi : i ≤ E := by omega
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
  · exact base _ (by omega)
  split
  · unfold GateWidth.Span.read GateWidth.Span.bit
    split
    · exact Or.inr ⟨by omega,Or.inr ⟨by omega,by omega,rfl⟩⟩
    · exact base _ (by omega)
  · exact base _ (by omega)

lemma step_tracks (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < n) (hy : y+n ≤ E+d)
    (hj : d+l < J) (q : ℕ × ℕ) (r : ℕ) (x : α) (hq : tracks n d q.1 r) :
    tracks n d (step f t n d R B H y Z J l E W b q x).1 (f r x) := by
  rcases q with ⟨i,v⟩
  have hg := hf r x
  dsimp only [tracks] at hq
  dsimp only [step]
  by_cases hb : n < i
  · rw [if_pos hb]
    exact Or.inl (Nat.lt_succ_self n)
  rw [if_neg hb]
  by_cases hl : i < d
  · rw [if_pos hl]
    by_cases he : f i x = i+1
    · rw [if_pos he]
      change tracks n d (i+1) (f r x)
      unfold tracks
      by_cases hir : i = r
      · subst r
        omega
      · omega
    · rw [if_neg he]
      exact Or.inl (Nat.lt_succ_self n)
  rw [if_neg hl]
  have hir : i ≤ r := by omega
  split
  · change tracks n d (d+1) (f r x)
    unfold tracks
    omega
  split
  · change tracks n d i (f r x)
    unfold tracks
    omega
  split
  · change tracks n d (i+1-l) (f r x)
    unfold tracks
    omega
  split
  · change tracks n d y (f r x)
    unfold tracks
    omega
  · change tracks n d (i+1) (f r x)
    unfold tracks
    omega

lemma safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < E) (hn : E ≤ n)
    (hy : y+n ≤ E+d) (hj : d+l < J) (hl : 1 ≤ l)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hc : E+J+H ≤ n+Z) :
    admissible f n d (lang f t n d R B H y Z J l E W b) := by
  let g := step f t n d R B H y Z J l E W b
  let L := lang f t n d R B H y Z J l E W b
  have run (w : List α) : shape n H Z J E (w.foldl g (0,0)) ∧
      tracks n d (w.foldl g (0,0)).1 (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨step_shape f t n d R B H y Z J l E W b hd (by omega) hl _ x ih.1,
        step_tracks f t n d R B H y Z J l E W b hf (by omega) hy hj _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := envelope n H Z J E hH hz hc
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
    unfold tracks at h
    omega

lemma pre (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (hd : d < W) (hw : W+H ≤ Z) (hz : Z ≤ J) (hj : J ≤ E) (he : E ≤ n) (w : List α) (p : ℕ) (dp : W ≤ p) (hp : p < w.length)
    (h : ∀ i, ∀ hi : i < w.length, i < d → f i w[i] = i+1)
    (no : ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) :
    (w.take p).foldl (step f t n d R B H y Z J l E W b) (0,0) = (W,0) := by
  let g := step f t n d R B H y Z J l E W b
  have start : (w.take (W)).foldl g (0,0) = (W,0) := by
    apply wsegment w g (fun i => (i,0)) 0 (W) (by simp) (by omega) (by omega)
    intro i _ hid hi
    by_cases he : i < d
    · simp only [g,step,if_neg (show ¬ n < i by omega),if_pos he,if_pos (h i hi he)]
    by_cases eq : i = d
    · subst i
      simp only [g,step,if_neg (show ¬ n < d by omega),if_neg (lt_irrefl d),if_true]
    have zero : read t d B H Z i 0 w[i] = 0 := bit_zero (by omega)
    simp only [g,step,if_neg (show ¬ n < i by omega),if_neg he,if_neg eq,
      show i ≠ W by omega, show i ≠ J by omega, false_and,if_false,
      if_neg (show i ≠ E by omega), zero, ite_self]
  apply wsegment w g (fun _ => (W,0)) (W) p start dp hp.le
  intro i hdi hip hi
  simp only [g,step,if_neg (show ¬ n < W by omega),if_neg (show ¬ W < d by omega),
    if_neg (show W ≠ d by omega),true_and,if_pos (no i hi (by omega) hip)]

lemma scan (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (w : List α) (P A : ℕ) (hd : d < W) (hw : W ≤ A) (ha : A+H ≤ Z+1)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hJ : W < J) (hj : J ≤ E) (he : E ≤ n)
    (hlen : J+P < w.length)
    (fire : A = W → ∀ hi : A+P < w.length, R ≤ t w[A+P] ∧ t w[A+P] ≤ d)
    (start : (w.take (A+P)).foldl (step f t n d R B H y Z J l E W b) (0,0) = (A,0)) :
    (w.take (J+P+1)).foldl (step f t n d R B H y Z J l E W b) (0,0) =
      (if bit (signal t w d B H (Z+P)) = b then (J+1-l,0)
        else if J = E then (y,0) else (J+1,0)) := by
  let g := step f t n d R B H y Z J l E W b
  let acc (i : ℕ) := bit (past t w d B H (Z+P) i)
  have no_wait (i : ℕ) (hi : i < w.length) (ha' : A+P ≤ i) :
      ¬ (i-P = W ∧ ¬ (R ≤ t w[i] ∧ t w[i] ≤ d)) := by
    rintro ⟨h₁,h₂⟩
    have eq : i = A+P := by omega
    subst i
    exact h₂ (fire (by omega) hi)
  have run : (w.take (J+P)).foldl g (0,0) = (J,acc (J+P)) := by
    have h0 : acc (A+P) = 0 := bit_zero (by
      rintro ⟨i,_,hi,_,hu,_⟩
      omega)
    have h := wsegment w g (fun i => (i-P,acc i)) (A+P) (J+P)
      (by rw [h0,Nat.add_sub_cancel]; exact start) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h
    apply h
    intro i hia hij hi
    change step f t n d R B H y Z J l E W b (i-P,acc i) w[i] = (i+1-P,acc (i+1))
    simp only [step,if_neg (show ¬ n < i-P by omega),if_neg (show ¬ i-P < d by omega),
      if_neg (show i-P ≠ d by omega),if_neg (no_wait i hi hia), show i-P ≠ J by omega,
      false_and,if_false,if_neg (show i-P ≠ E by omega),if_pos (show i-P < J by omega)]
    rw [show i+1-P=i-P+1 by omega]
    exact congrArg (fun v => (i-P+1,v)) (read_next t w d B H Z i P (by omega) hi)
  have hv := read_next t w d B H Z (J+P) P (by omega) hlen
  have eq : past t w d B H (Z+P) (J+P+1) = signal t w d B H (Z+P) := by
    apply propext
    exact ⟨fun ⟨i,hi,_,a⟩ => ⟨i,hi,a⟩, fun ⟨i,hi,a,b⟩ => ⟨i,hi,by omega,a,b⟩⟩
  rw [Nat.add_sub_cancel,eq] at hv
  change read t d B H Z J (acc (J+P)) w[J+P] = _ at hv
  rw [List.take_succ_eq_append_getElem hlen,List.foldl_append,run,List.foldl_cons,List.foldl_nil]
  simp only [step,if_neg (show ¬ n < J by omega),if_neg (show ¬ J < d by omega),
    if_neg (show J ≠ d by omega),show J ≠ W by omega,false_and,if_false,true_and,
    hv,if_neg (lt_irrefl J)]

lemma finish (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E W b : ℕ)
    (w : List α) (P : ℕ) (hd : d < W) (hw : W < J) (hj : J ≤ E) (he : E ≤ n)
    (hlen : E+P < w.length)
    (start : (w.take (J+P+1)).foldl (step f t n d R B H y Z J l E W b) (0,0) =
      (if J = E then (y,0) else (J+1,0))) :
    (w.take (E+P+1)).foldl (step f t n d R B H y Z J l E W b) (0,0) = (y,0) := by
  by_cases eq : J = E
  · simpa only [eq,if_true] using start
  rw [if_neg eq] at start
  let g := step f t n d R B H y Z J l E W b
  have run : (w.take (E+P)).foldl g (0,0) = (E,0) := by
    have h := wsegment w g (fun i => (i-P,0)) (J+P+1) (E+P)
      (by rw [show J+P+1-P=J+1 by omega]; exact start) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    apply h
    intro i hi he' hi'
    change step f t n d R B H y Z J l E W b (i-P,0) w[i] = (i+1-P,0)
    simp only [step,if_neg (show ¬ n < i-P by omega),if_neg (show ¬ i-P < d by omega),
      if_neg (show i-P ≠ d by omega),show i-P ≠ W by omega, show i-P ≠ J by omega,
      false_and,if_false,if_neg (show i-P ≠ E by omega),if_neg (show ¬ i-P < J by omega)]
    rw [show i+1-P=i-P+1 by omega]
  rw [List.take_succ_eq_append_getElem hlen,List.foldl_append,run,List.foldl_cons,List.foldl_nil]
  simp only [step,if_neg (show ¬ n < E by omega),if_neg (show ¬ E < d by omega),
    if_neg (show E ≠ d by omega),show E ≠ W by omega, Ne.symm eq,false_and,if_false,if_true]

lemma post {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (R B H y Z J l E W b : ℕ)
    (hry : r ≤ y) (hy : y ≤ d)
    (run : (w.take (n+D+(y-r)+1)).foldl (step f t n d R B H y Z J l E W b) (0,0) =
      (y,0)) : w ∉ lang f t n d R B H y Z J l E W b := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  let a := n+D+(y-r)+1
  have al : a ≤ w.length := by unfold a; omega
  let g := step f t n d R B H y Z J l E W b
  have tail : (w.take w.length).foldl g (0,0) = (d+w.length-w.length,0) := by
    apply wsegment w g (fun i => (d+i-w.length,0)) a w.length
      (by rw [show d+a-w.length=y by unfold a; omega]; exact run) al le_rfl
    intro i ha hi hi'
    have tlo := h.tail i hi' (by unfold a at ha; omega)
    have unit := h.ht w[i] (d+i-w.length) (by omega) (by omega)
    simp only [g,step, if_neg (show ¬ n < d+i-w.length by omega),
      if_pos (show d+i-w.length < d by omega), if_pos unit]
    congr 1
    omega
  rw [List.take_length, Nat.add_sub_cancel] at tail
  change ¬ (w.foldl g (0,0)).1 ≠ d
  rw [tail]
  simp

end GateWidth.Translate

theorem op_3013_translated_window_comparison {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (n d R B J Z H δ y : ℕ) (hf : ∀ q a, q+1 ≤ f q a)
    (hj : d < J) (hh : 1 ≤ H) (hδ : H ≤ δ)
    (land : J+δ ≤ Z) (room : Z+H ≤ n) (ret : y+H ≤ d) :
    GateWidth.Forces f n d 2 (fun w =>
      ∀ (e r D p : ℕ), GateWidth.Ready f t w n d e r D →
        GateWidth.trigger t w d R p → J ≤ p → r ≤ y →
        p+(n-H-J)+δ+1+d=w.length+y →
        (GateWidth.signal t w d B H (p+(Z-J)) ↔
          GateWidth.signal t w d B H (p+(Z-J)+δ))) := by
  classical
  let E := n-H
  have zE : Z ≤ E := by unfold E; omega
  have En : E ≤ n := by unfold E; omega
  let K (b : ℕ) := GateWidth.Translate.lang f t n d R B H y Z Z δ E J b
  refine ⟨(Finset.range 2).image K,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro L hL
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hL
    exact GateWidth.Translate.safe f t n d R B H y Z Z δ E J b hf (by omega) En
      (by unfold E; omega) (by omega) (by omega) hh le_rfl (by unfold E; omega)
  intro w hw e r D p h tr jp ry eq
  obtain ⟨hp,dp,lo,hi,no⟩ := tr
  let P := p-J
  have JP : J+P = p := by unfold P; omega
  have len := h.len
  have er := h.eqn
  have al : E+(P+δ) = n+D+(y-r) := by unfold E P; omega
  have ok : E+(P+δ) < w.length := by omega
  let b := GateWidth.Span.bit (GateWidth.signal t w d B H (p+(Z-J)))
  have hb : b < 2 := by unfold b GateWidth.Span.bit; split <;> omega
  have start := GateWidth.Translate.pre f t n d R B H y Z Z δ E J b hj
    (by omega) le_rfl zE En w p jp hp h.pre no
  have first := GateWidth.Translate.scan f t n d R B H y Z Z δ E J b w P J
    hj le_rfl (by omega) hh le_rfl (by omega) zE En (by omega)
    (by rw [JP]; exact fun _ _ => ⟨lo,hi⟩) (by rw [JP]; exact start)
  rw [show Z+P=p+(Z-J) by omega,if_pos (show GateWidth.Span.bit (GateWidth.signal t w d B H (p+(Z-J))) = b from rfl)] at first
  have second := GateWidth.Translate.scan f t n d R B H y Z Z δ E J b w (P+δ) (Z+1-δ)
    hj (by omega) (by omega) hh le_rfl (by omega) zE En (by omega)
    (by intro bad; omega) (by rw [show Z+1-δ+(P+δ)=p+(Z-J)+1 by omega]; exact first)
  rw [show Z+(P+δ)=p+(Z-J)+δ by omega] at second
  by_cases same : GateWidth.Span.bit (GateWidth.signal t w d B H (p+(Z-J)+δ)) = b
  · unfold b at same
    rw [← GateWidth.Span.bit_ne_iff (P := GateWidth.signal t w d B H (p+(Z-J))),← GateWidth.Span.bit_ne_iff (P := GateWidth.signal t w d B H (p+(Z-J)+δ)),same]
  rw [if_neg same, show p+(Z-J)+δ=Z+(P+δ) by omega] at second
  have fin := GateWidth.Translate.finish f t n d R B H y Z Z δ E J b w (P+δ) hj
    (by omega) zE En ok second
  rw [al] at fin
  exact False.elim (GateWidth.Translate.post h R B H y Z Z δ E J b ry (by omega) fin
    (hw _ (Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr hb,rfl⟩)))
