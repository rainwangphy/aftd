import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# op_3013_boolean_window_comparison

Topic: automata   Node: 8870d7918e37

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Comparison step for the two-scale upper bound. Uses the prefix and suffix conventions of op_3013_window_width.

For an advancing counter with a rejected state d, construct one admissible factor for a comparison between two windows of H letters with endpoints separated by l. A prepared word has a first trigger after d in [R,d] at p with p+a=e+1+y. If the first window has no letter with label in [B,d] and the second has one, this factor rejects the word. Here r≤y, 1≤a≤2H, both the first offset s and the lag l are at least 4H, both s+l and 2l fit above d, and y+l≤d.
-/

namespace GateWidth
variable {α : Type}

def signal (t : α → ℕ) (w : List α) (d B H z : ℕ) : Prop :=
  ∃ i, ∃ hi : i < w.length, i ≤ z ∧ z < i+H ∧ B ≤ t w[i] ∧ t w[i] ≤ d

end GateWidth

set_option maxHeartbeats 1200000

namespace GateWidth

variable {α : Type}

namespace Span

noncomputable def bit (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

lemma bit_zero {P : Prop} (hp : ¬ P) : bit P = 0 := by simp [bit,hp]

lemma bit_nonzero {P : Prop} (hp : P) : bit P ≠ 0 := by simp [bit,hp]

lemma bit_ne_iff {P : Prop} : bit P ≠ 0 ↔ P := by
  by_cases hp : P <;> simp [bit,hp]

def past (t : α → ℕ) (w : List α) (d B H z m : ℕ) : Prop :=
  ∃ i, ∃ hi : i < w.length, i < m ∧ i ≤ z ∧ z < i+H ∧ B ≤ t w[i] ∧ t w[i] ≤ d

noncomputable def read (t : α → ℕ) (d B H Z i v : ℕ) (x : α) :=
  bit (v ≠ 0 ∨ (i ≤ Z ∧ Z < i+H ∧ B ≤ t x ∧ t x ≤ d))

lemma read_next (t : α → ℕ) (w : List α) (d B H Z i P : ℕ) (hp : P ≤ i)
    (hi : i < w.length) :
    read t d B H Z (i-P) (bit (past t w d B H (Z+P) i)) w[i] =
    bit (past t w d B H (Z+P) (i+1)) := by
  unfold read
  apply congrArg bit
  rw [bit_ne_iff]
  apply propext
  constructor
  · rintro (⟨j,hj,hji,hs⟩ | ⟨h₁,h₂,h₃⟩)
    · exact ⟨j,hj,by omega,hs⟩
    · exact ⟨i,hi,by omega,by omega,by omega,h₃⟩
  · rintro ⟨j,hj,hji,h₁,h₂,h₃⟩
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨by omega,by omega,h₃⟩
    exact Or.inl ⟨j,hj,by omega,h₁,h₂,h₃⟩

/-- Nominal state E returns to y. State J corrects a missing signal by l.
The window ends at Z, possibly strictly before J. -/
noncomputable def step (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (q : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  let (i,v) := q
  let V := read t d B H Z i v x
  if n < i then (n+1,0)
  else if i < d then if f i x = i+1 then (i+1,0) else (n+1,0)
  else if i = d then (d+1,0)
  else if i = d+1 ∧ ¬ (R ≤ t x ∧ t x ≤ d) then (i,v)
  else if i = J ∧ V = 0 then (i+1-l,0)
  else if i = E then (y,0)
  else (i+1,if i < J then V else 0)

def lang (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ) : Language α :=
  {w : List α | (w.foldl (step f t n d R B H y Z J l E) (0,0)).1 ≠ d}

def shape (n H Z J E : ℕ) (q : ℕ × ℕ) : Prop :=
  (q.1 = n+1 ∧ q.2 = 0) ∨ (q.1 ≤ E ∧
    (q.2 = 0 ∨ (Z+2-H ≤ q.1 ∧ q.1 ≤ J ∧ q.2 = 1)))

lemma envelope (n H Z J E : ℕ) (hH : 1 ≤ H) (hz : Z ≤ J) (hc : E+J+H ≤ n+Z) :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ n+1 ∧ ∀ q, shape n H Z J E q → q ∈ Q := by
  let B := (Finset.range (E+1)).image (fun i => (i, (0 : ℕ)))
  let T := (Finset.Icc (Z+2-H) J).image (fun i => (i,(1 : ℕ)))
  refine ⟨insert (n+1,0) (B ∪ T), ?_, ?_⟩
  · have b : B.card ≤ E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i : ℕ => (i,(0 : ℕ))) (s := Finset.range (E+1)))
    have h : T.card ≤ J+1-(Z+2-H) := by
      simpa only [Nat.card_Icc] using (Finset.card_image_le
        (f := fun i : ℕ => (i,(1 : ℕ))) (s := Finset.Icc (Z+2-H) J))
    have := Finset.card_union_le B T
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro ⟨i,v⟩ h
    dsimp only [shape] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨hi,hv⟩
    · exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases hv with rfl | ⟨h₁,h₂,rfl⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨h₁,h₂⟩,rfl⟩)

lemma step_shape (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hd : d < E) (hy : y ≤ d) (hl : 1 ≤ l)
    (q : ℕ × ℕ) (x : α) (hq : shape n H Z J E q) :
    shape n H Z J E (step f t n d R B H y Z J l E q x) := by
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
  · unfold read bit
    split
    · exact Or.inr ⟨by omega,Or.inr ⟨by omega,by omega,rfl⟩⟩
    · exact base _ (by omega)
  · exact base _ (by omega)

def tracks (n d i r : ℕ) : Prop :=
  n < i ∨ (i ≤ d ∧ (i = r ∨ i+n+1 ≤ r+d)) ∨ (d < i ∧ i ≤ r)

lemma step_tracks (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < n) (hy : y+n ≤ E+d)
    (hj : d+l < J) (q : ℕ × ℕ) (r : ℕ) (x : α) (hq : tracks n d q.1 r) :
    tracks n d (step f t n d R B H y Z J l E q x).1 (f r x) := by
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

lemma safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < E) (hn : E ≤ n)
    (hy : y+n ≤ E+d) (hj : d+l < J) (hl : 1 ≤ l)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hc : E+J+H ≤ n+Z) :
    admissible f n d (lang f t n d R B H y Z J l E) := by
  let g := step f t n d R B H y Z J l E
  let L := lang f t n d R B H y Z J l E
  have run (w : List α) : shape n H Z J E (w.foldl g (0,0)) ∧
      tracks n d (w.foldl g (0,0)).1 (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨step_shape f t n d R B H y Z J l E hd (by omega) hl _ x ih.1,
        step_tracks f t n d R B H y Z J l E hf (by omega) hy hj _ _ x ih.2⟩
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

end Span
end GateWidth

namespace GateWidth.Span
variable {α : Type}

lemma pre (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hd : d < n) (w : List α) (p : ℕ) (dp : d < p) (hp : p < w.length)
    (h : ∀ i, ∀ hi : i < w.length, i < d → f i w[i] = i+1)
    (no : ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) :
    (w.take p).foldl (step f t n d R B H y Z J l E) (0,0) = (d+1,0) := by
  let g := step f t n d R B H y Z J l E
  have start : (w.take (d+1)).foldl g (0,0) = (d+1,0) := by
    apply wsegment w g (fun i => (i,0)) 0 (d+1) (by simp) (by omega) (by omega)
    intro i _ hid hi
    by_cases he : i < d
    · simp only [g,step,if_neg (show ¬ n < i by omega),if_pos he,if_pos (h i hi he)]
    have eq : i = d := by omega
    subst i
    simp only [g,step,if_neg (show ¬ n < d by omega),if_neg (lt_irrefl d),if_true]
  apply wsegment w g (fun _ => (d+1,0)) (d+1) p start dp hp.le
  intro i hdi hip hi
  simp only [g,step,if_neg (show ¬ n < d+1 by omega),if_neg (show ¬ d+1 < d by omega),
    if_neg (show d+1 ≠ d by omega),true_and,if_pos (no i hi (by omega) hip)]

lemma scan (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (w : List α) (P A : ℕ) (hd : d < A) (ha : A+H ≤ Z+1)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hJ : d+1 < J) (hj : J ≤ E) (he : E ≤ n)
    (hlen : J+P < w.length)
    (fire : A = d+1 → ∀ hi : A+P < w.length, R ≤ t w[A+P] ∧ t w[A+P] ≤ d)
    (start : (w.take (A+P)).foldl (step f t n d R B H y Z J l E) (0,0) = (A,0)) :
    (w.take (J+P+1)).foldl (step f t n d R B H y Z J l E) (0,0) =
      (if bit (signal t w d B H (Z+P)) = 0 then (J+1-l,0)
        else if J = E then (y,0) else (J+1,0)) := by
  let g := step f t n d R B H y Z J l E
  let acc (i : ℕ) := bit (past t w d B H (Z+P) i)
  have no_wait (i : ℕ) (hi : i < w.length) (ha' : A+P ≤ i) :
      ¬ (i-P = d+1 ∧ ¬ (R ≤ t w[i] ∧ t w[i] ≤ d)) := by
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
    change step f t n d R B H y Z J l E (i-P,acc i) w[i] = (i+1-P,acc (i+1))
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
    if_neg (show J ≠ d by omega),show J ≠ d+1 by omega,false_and,if_false,true_and,
    hv,if_neg (lt_irrefl J)]

lemma finish (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (w : List α) (P : ℕ) (hd : d+1 < J) (hj : J ≤ E) (he : E ≤ n)
    (hlen : E+P < w.length)
    (start : (w.take (J+P+1)).foldl (step f t n d R B H y Z J l E) (0,0) =
      (if J = E then (y,0) else (J+1,0))) :
    (w.take (E+P+1)).foldl (step f t n d R B H y Z J l E) (0,0) = (y,0) := by
  by_cases eq : J = E
  · simpa only [eq,if_true] using start
  rw [if_neg eq] at start
  let g := step f t n d R B H y Z J l E
  have run : (w.take (E+P)).foldl g (0,0) = (E,0) := by
    have h := wsegment w g (fun i => (i-P,0)) (J+P+1) (E+P)
      (by rw [show J+P+1-P=J+1 by omega]; exact start) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    apply h
    intro i hi he' hi'
    change step f t n d R B H y Z J l E (i-P,0) w[i] = (i+1-P,0)
    simp only [step,if_neg (show ¬ n < i-P by omega),if_neg (show ¬ i-P < d by omega),
      if_neg (show i-P ≠ d by omega),show i-P ≠ d+1 by omega, show i-P ≠ J by omega,
      false_and,if_false,if_neg (show i-P ≠ E by omega),if_neg (show ¬ i-P < J by omega)]
    rw [show i+1-P=i-P+1 by omega]
  rw [List.take_succ_eq_append_getElem hlen,List.foldl_append,run,List.foldl_cons,List.foldl_nil]
  simp only [step,if_neg (show ¬ n < E by omega),if_neg (show ¬ E < d by omega),
    if_neg (show E ≠ d by omega),show E ≠ d+1 by omega, Ne.symm eq,false_and,if_false,if_true]

lemma post {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (R B H y Z J l E : ℕ)
    (hry : r ≤ y) (hy : y ≤ d)
    (run : (w.take (n+D+(y-r)+1)).foldl (step f t n d R B H y Z J l E) (0,0) =
      (y,0)) : w ∉ lang f t n d R B H y Z J l E := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  let a := n+D+(y-r)+1
  have al : a ≤ w.length := by unfold a; omega
  let g := step f t n d R B H y Z J l E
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

end GateWidth.Span

namespace GateWidth
variable {α : Type}

/-- A wait for the first eligible letter, a one-bit comparison, and a single
backward jump suffice. If the comparison is too early for the jump, retain
its result until the first nominal state from which the jump is legal. -/
theorem span_gate (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y a s l : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b)
    (hh : 1 ≤ H) (ha : 1 ≤ a) (ha' : a ≤ 2*H) (hl : 4*H ≤ l)
    (hs : 4*H ≤ s) (hm : d+1+s+l ≤ n) (hm' : d+1+2*l ≤ n) (hy : y+l ≤ d) :
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D : ℕ), Ready f t w n d e r D →
      r ≤ y → ∀ p, ∀ hp : p < w.length, d < p → p+a=e+1+y →
      R ≤ t w[p] → t w[p] ≤ d →
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
      ¬ signal t w d B H (e+1+y+s) → signal t w d B H (e+1+y+(s+l)) → w ∉ K := by
  let E := n-(l-a)
  let Z := d+1+a+s
  let J := max Z (d+1+l)
  have ez : Z = d+1+a+s := rfl
  have ej : J = max Z (d+1+l) := rfl
  have ee : E = n-(l-a) := rfl
  have hj : J ≤ E := by omega
  have he : E ≤ n := by omega
  have hz : Z ≤ J := by omega
  have hj' : d+1 < J := by omega
  refine ⟨Span.lang f t n d R B H y Z J l E,
    Span.safe f t n d R B H y Z J l E hf (by omega) he (by omega) (by omega)
      (by omega) hh hz (by omega),?_⟩
  intro w e r D h hry p hp hdp eqp hlo hup no miss hit
  let P := p-(d+1)
  have eP : d+1+P = p := by unfold P; omega
  have len := h.len
  have eqn := h.eqn
  have align : E+(P+l) = n+D+(y-r) := by omega
  have endok : E+(P+l) < w.length := by omega
  have start := Span.pre f t n d R B H y Z J l E hd w p hdp hp h.pre no
  have first := Span.scan f t n d R B H y Z J l E w P (d+1)
    (by omega) (by omega) hh hz hj' hj he (by omega)
    (by rw [eP]; exact fun _ _ => ⟨hlo,hup⟩) (by rw [eP]; exact start)
  rw [show Z+P=e+1+y+s by omega,if_pos (Span.bit_zero miss)] at first
  have second := Span.scan f t n d R B H y Z J l E w (P+l) (J+1-l)
    (by omega) (by omega) hh hz hj' hj he (by omega)
    (by intro hbad; omega) (by rw [show J+1-l+(P+l)=J+P+1 by omega]; exact first)
  rw [show Z+(P+l)=e+1+y+(s+l) by omega,if_neg (Span.bit_nonzero hit)] at second
  have finish := Span.finish f t n d R B H y Z J l E w (P+l) hj' hj he endok second
  rw [align] at finish
  exact Span.post h R B H y Z J l E hry (by omega) finish

end GateWidth

theorem op_3013_boolean_window_comparison {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y a s l : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b)
    (hh : 1 ≤ H) (ha : 1 ≤ a) (ha' : a ≤ 2*H) (hl : 4*H ≤ l)
    (hs : 4*H ≤ s) (hm : d+1+s+l ≤ n) (hm' : d+1+2*l ≤ n) (hy : y+l ≤ d) :
    ∃ K, GateWidth.admissible f n d K ∧ ∀ (w : List α) (e r D : ℕ), GateWidth.Ready f t w n d e r D →
      r ≤ y → ∀ p, ∀ hp : p < w.length, d < p → p+a=e+1+y →
      R ≤ t w[p] → t w[p] ≤ d →
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
      ¬ (∃ i, ∃ hi : i < w.length, i ≤ (e+1+y+s) ∧ (e+1+y+s) < i+H ∧ B ≤ t w[i] ∧ t w[i] ≤ d) → (∃ i, ∃ hi : i < w.length, i ≤ (e+1+y+(s+l)) ∧ (e+1+y+(s+l)) < i+H ∧ B ≤ t w[i] ∧ t w[i] ≤ d) → w ∉ K := by
  exact GateWidth.span_gate f t n d R B H y a s l hd hf hh ha ha' hl hs hm hm' hy
