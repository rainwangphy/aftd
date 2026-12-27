import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Bit

/-!
# op_3013_local_lattice_comparison

Topic: automata   Node: 351c204e851b

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Local propagation for the calibrated logarithmic estimate, using the delayed jump of op_3013_boolean_window_comparison.

The local comparison rule holds for every advancing counter and letter labelling. At width H and return iH, a family of at most 64(k+1)H admissible factors transfers agreement with the capped value at a distant site A to equality at all k+1 near sites spaced by 32H, when the local threshold has an early trigger. The value is at most i+8.
-/

namespace GateWidth
variable {α : Type}

def bucket (t : α → ℕ) (w : List α) (d H z : ℕ) : ℕ :=
  viewAt (fun x => if t x ≤ d then (t x + (H-1))/H else 0) w z H

def WindowEq (t : α → ℕ) (w : List α) (d e H i k U : ℕ) : Prop :=
  U ≤ i+8 ∧ ∀ j ≤ k, bucket t w d H (e+1+i*H+8*H+j*(32*H)) = U

def LocalRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (M X A H i k : ℕ), d < n → (∀ q x, q+1 ≤ f q x) → d+1+M=n → X ≤ M →
    1 ≤ H → 1 ≤ k → 128*(k*H) ≤ A → 2*A ≤ X → i*H+A ≤ d →
    Forces f n d (64*(k+1)*H) (fun w =>
      ∀ (e r D p U : ℕ), Ready f t w n d e r D → r ≤ i*H → i ≤ U →
      trigger t w d (i*H+1-2*H) p → p < e+1+i*H →
      min (i+9) (bucket t w d H (e+1+i*H+A)) = min (i+9) U →
      WindowEq t w d e H i k U)

end GateWidth

set_option maxHeartbeats 1200000

namespace GateWidth
variable {α : Type}

/- In the reverse direction jump when the probe sees a signal. The
nominal states, one-bit register, and admissibility bounds are unchanged. -/
namespace ReverseSpan
open _root_.GateWidth.Span (bit bit_zero bit_nonzero past read read_next shape tracks envelope)

noncomputable def step (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (q : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  if q.1 = J then
    if read t d B H Z J q.2 x ≠ 0 then (J+1-l,0)
    else if J = E then (y,0) else (J+1,0)
  else Span.step f t n d R B H y Z J l E q x

def lang (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ) : Language α :=
  {w : List α | (w.foldl (step f t n d R B H y Z J l E) (0,0)).1 ≠ d}

lemma step_info (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < E) (hn : E ≤ n)
    (hy : y+n ≤ E+d) (hj : d+l < J) (hl : 1 ≤ l) (hJ : J ≤ E)
    (q : ℕ × ℕ) (r : ℕ) (x : α) (hq : shape n H Z J E q) (hr : tracks n d q.1 r) :
    shape n H Z J E (step f t n d R B H y Z J l E q x) ∧
    tracks n d (step f t n d R B H y Z J l E q x).1 (f r x) := by
  by_cases h : q.1 = J
  · rw [step,if_pos h]
    have base (i) (hi : i ≤ E) : shape n H Z J E (i,0) := Or.inr ⟨hi,Or.inl rfl⟩
    have hg := hf r x
    unfold tracks at hr
    split
    · exact ⟨base _ (by omega), Or.inr (Or.inr ⟨by dsimp; omega,by dsimp; omega⟩)⟩
    split
    · exact ⟨base _ (by omega), Or.inr (Or.inl ⟨by dsimp; omega,Or.inr (by dsimp; omega)⟩)⟩
    exact ⟨base _ (by omega), Or.inr (Or.inr ⟨by dsimp; omega,by dsimp; omega⟩)⟩
  rw [step,if_neg h]
  exact ⟨Span.step_shape f t n d R B H y Z J l E hd (by omega) hl q x hq,
    Span.step_tracks f t n d R B H y Z J l E hf (by omega) hy hj q r x hr⟩

lemma safe (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (hd : d < E) (hn : E ≤ n)
    (hy : y+n ≤ E+d) (hj : d+l < J) (hl : 1 ≤ l)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hc : E+J+H ≤ n+Z) (hJ : J ≤ E) :
    admissible f n d (lang f t n d R B H y Z J l E) := by
  let g := step f t n d R B H y Z J l E
  let L := lang f t n d R B H y Z J l E
  have run (w : List α) : shape n H Z J E (w.foldl g (0,0)) ∧
      tracks n d (w.foldl g (0,0)).1 (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact step_info f t n d R B H y Z J l E hf hd hn hy hj hl hJ _ _ x ih.1 ih.2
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

lemma pre (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (hd : d < n) (hj : d+1 < J) (w : List α) (p : ℕ) (dp : d < p) (hp : p < w.length)
    (h : ∀ i, ∀ hi : i < w.length, i < d → f i w[i] = i+1)
    (no : ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) :
    (w.take p).foldl (step f t n d R B H y Z J l E) (0,0) = (d+1,0) := by
  let g := step f t n d R B H y Z J l E
  have start : (w.take (d+1)).foldl g (0,0) = (d+1,0) := by
    apply wsegment w g (fun i => (i,0)) 0 (d+1) (by simp) (by omega) (by omega)
    intro i _ hid hi
    by_cases he : i < d
    · simp only [g,step, if_neg (show i ≠ J by omega), Span.step,if_neg (show ¬ n < i by omega),if_pos he,if_pos (h i hi he)]
    have eq : i = d := by omega
    subst i
    simp only [g,step, if_neg (show d ≠ J by omega), Span.step,if_neg (show ¬ n < d by omega),if_neg (lt_irrefl d),if_true]
  apply wsegment w g (fun _ => (d+1,0)) (d+1) p start dp hp.le
  intro i hdi hip hi
  simp only [g,step, if_neg (show d+1 ≠ J by omega), Span.step,if_neg (show ¬ n < d+1 by omega),if_neg (show ¬ d+1 < d by omega),
    if_neg (show d+1 ≠ d by omega),true_and,if_pos (no i hi (by omega) hip)]

lemma scan (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y Z J l E : ℕ)
    (w : List α) (P A : ℕ) (hd : d < A) (ha : A+H ≤ Z+1)
    (hH : 1 ≤ H) (hz : Z ≤ J) (hJ : d+1 < J) (hj : J ≤ E) (he : E ≤ n)
    (hlen : J+P < w.length)
    (fire : A = d+1 → ∀ hi : A+P < w.length, R ≤ t w[A+P] ∧ t w[A+P] ≤ d)
    (start : (w.take (A+P)).foldl (step f t n d R B H y Z J l E) (0,0) = (A,0)) :
    (w.take (J+P+1)).foldl (step f t n d R B H y Z J l E) (0,0) =
      (if bit (signal t w d B H (Z+P)) ≠ 0 then (J+1-l,0)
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
    simp only [step,Span.step,if_neg (show ¬ n < i-P by omega),if_neg (show ¬ i-P < d by omega),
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
  simp only [step,if_true,hv]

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
    simp only [step,Span.step,if_neg (show ¬ n < i-P by omega),if_neg (show ¬ i-P < d by omega),
      if_neg (show i-P ≠ d by omega),show i-P ≠ d+1 by omega, show i-P ≠ J by omega,
      false_and,if_false,if_neg (show i-P ≠ E by omega),if_neg (show ¬ i-P < J by omega)]
    rw [show i+1-P=i-P+1 by omega]
  rw [List.take_succ_eq_append_getElem hlen,List.foldl_append,run,List.foldl_cons,List.foldl_nil]
  simp only [step,Span.step,if_neg (show ¬ n < E by omega),if_neg (show ¬ E < d by omega),
    if_neg (show E ≠ d by omega),show E ≠ d+1 by omega, Ne.symm eq,false_and,if_false,if_true]

lemma post {f : ℕ → α → ℕ} {t : α → ℕ} {n d e r D : ℕ} {w : List α}
    (h : Ready f t w n d e r D) (R B H y Z J l E : ℕ)
    (hry : r ≤ y) (hy : y ≤ d) (hj : d < J)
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
    simp only [g,step, if_neg (show d+i-w.length ≠ J by omega),Span.step, if_neg (show ¬ n < d+i-w.length by omega),
      if_pos (show d+i-w.length < d by omega), if_pos unit]
    congr 1
    omega
  rw [List.take_length, Nat.add_sub_cancel] at tail
  change ¬ (w.foldl g (0,0)).1 ≠ d
  rw [tail]
  simp

end ReverseSpan

lemma reverse_span_gate (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y a s l : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b)
    (hh : 1 ≤ H) (ha : 1 ≤ a) (ha' : a ≤ 2*H) (hl : 4*H ≤ l)
    (hs : 4*H ≤ s) (hm : d+1+s+l ≤ n) (hm' : d+1+2*l ≤ n) (hy : y+l ≤ d) :
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D : ℕ), Ready f t w n d e r D →
      r ≤ y → ∀ p, ∀ hp : p < w.length, d < p → p+a=e+1+y →
      R ≤ t w[p] → t w[p] ≤ d →
      (∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)) →
      signal t w d B H (e+1+y+s) → ¬ signal t w d B H (e+1+y+(s+l)) → w ∉ K := by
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
  refine ⟨ReverseSpan.lang f t n d R B H y Z J l E,
    ReverseSpan.safe f t n d R B H y Z J l E hf (by omega) he (by omega) (by omega)
      (by omega) hh hz (by omega) hj,?_⟩
  intro w e r D h hry p hp hdp eqp hlo hup no hit miss
  let P := p-(d+1)
  have eP : d+1+P = p := by unfold P; omega
  have len := h.len
  have eqn := h.eqn
  have align : E+(P+l) = n+D+(y-r) := by omega
  have endok : E+(P+l) < w.length := by omega
  have start := ReverseSpan.pre f t n d R B H y Z J l E hd hj' w p hdp hp h.pre no
  have first := ReverseSpan.scan f t n d R B H y Z J l E w P (d+1)
    (by omega) (by omega) hh hz hj' hj he (by omega)
    (by rw [eP]; exact fun _ _ => ⟨hlo,hup⟩) (by rw [eP]; exact start)
  rw [show Z+P=e+1+y+s by omega,if_pos (Span.bit_nonzero hit)] at first
  have second := ReverseSpan.scan f t n d R B H y Z J l E w (P+l) (J+1-l)
    (by omega) (by omega) hh hz hj' hj he (by omega)
    (by intro hbad; omega) (by rw [show J+1-l+(P+l)=J+P+1 by omega]; exact first)
  rw [show Z+(P+l)=e+1+y+(s+l) by omega,if_neg (not_not.mpr (Span.bit_zero miss))] at second
  have finish := ReverseSpan.finish f t n d R B H y Z J l E w (P+l) hj' hj he endok second
  rw [align] at finish
  exact ReverseSpan.post h R B H y Z J l E hry (by omega) (by omega) finish

end GateWidth

namespace GateWidth
variable {α : Type}

/-- The two tests use the same window and delay. Jointly they rule out both
orientations of a change in the threshold comparison. -/
lemma local_signal_force (f : ℕ → α → ℕ) (t : α → ℕ) (n d R B H y a s l : ℕ)
    (hd : d < n) (hf : ∀ q b, q+1 ≤ f q b)
    (hh : 1 ≤ H) (ha : 1 ≤ a) (ha' : a ≤ 2*H) (hl : 4*H ≤ l)
    (hs : 4*H ≤ s) (hm : d+1+s+l ≤ n) (hm' : d+1+2*l ≤ n) (hy : y+l ≤ d) :
    Forces f n d 2 (fun w => ∀ e r D p, Ready f t w n d e r D → r ≤ y →
      trigger t w d R p → p+a=e+1+y →
      (signal t w d B H (e+1+y+s) ↔ signal t w d B H (e+1+y+(s+l)))) := by
  classical
  obtain ⟨K,ok,hit⟩ :=
    span_gate f t n d R B H y a s l hd hf hh ha ha' hl hs hm hm' hy
  obtain ⟨L,ok',hit'⟩ :=
    reverse_span_gate f t n d R B H y a s l hd hf hh ha ha' hl hs hm hm' hy
  refine ⟨{K,L},Finset.card_le_two,?_,?_⟩
  · simp [ok,ok']
  intro w hw e r D p ready hry htr pe
  obtain ⟨hp,dp,rp,pt,no⟩ := htr
  constructor
  · intro a
    by_contra b
    exact hit' w e r D ready hry p hp dp pe rp pt no a b (hw L (by simp))
  intro b
  by_contra a
  exact hit w e r D ready hry p hp dp pe rp pt no a b (hw K (by simp))

lemma local_bucket_iff (t : α → ℕ) (w : List α) (d H z m : ℕ)
    (hh : 1 ≤ H) (hm : 1 ≤ m) :
    m ≤ bucket t w d H z ↔ signal t w d ((m-1)*H+1) H z := by
  have ceil_iff (v : ℕ) : m ≤ (v+(H-1))/H ↔ (m-1)*H+1 ≤ v := by
    rw [Nat.le_div_iff_mul_le hh]
    have : m*H = (m-1)*H+H := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    omega
  unfold bucket viewAt
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < m from hm)]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp hj
    by_cases hj' : j < w.length
    · simp only [dif_pos hj'] at h
      by_cases tj : t w[j] ≤ d
      · rw [if_pos tj] at h
        exact ⟨j,hj',by omega,by omega,(ceil_iff _).mp h,tj⟩
      rw [if_neg tj] at h
      omega
    rw [dif_neg hj'] at h
    omega
  rintro ⟨j,hj,jl,ju,mj,tj⟩
  refine ⟨j,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  simp only [dif_pos hj,if_pos tj]
  exact (ceil_iff _).mpr mj

lemma local_rule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : LocalRule f t n d := by
  intro M X A H i k hd hf hn hx hh hk ha ha' hy
  let U := Finset.range (2*H) ×ˢ (Finset.range (k+1) ×ˢ Finset.range 10)
  let s (j : ℕ) := 8*H+j*(32*H)
  let R := i*H+1-2*H
  let B (c : ℕ) := (i+c-1)*H+1
  let P (u : ℕ × ℕ × ℕ) (w : List α) : Prop :=
    ∀ e r D p, Ready f t w n d e r D → r ≤ i*H →
      trigger t w d R p → p+(u.1+1)=e+1+i*H →
      (signal t w d (B u.2.2) H (e+1+i*H+s u.2.1) ↔
       signal t w d (B u.2.2) H (e+1+i*H+A))
  have each : ∀ u ∈ U, Forces f n d 2 (P u) := by
    rintro ⟨a,j,c⟩ hu
    simp only [U,Finset.mem_product,Finset.mem_range] at hu
    have lj : j*H ≤ k*H := Nat.mul_le_mul_right _ (by omega)
    have lm : H ≤ k*H := by simpa using Nat.mul_le_mul_right H hk
    have t₁ : s j+4*H ≤ A := by
      unfold s
      rw [show j*(32*H) = 32*(j*H) by ring]
      omega
    have t₂ : 4*H ≤ s j := by unfold s; omega
    have h := local_signal_force f t n d R (B c) H (i*H) (a+1) (s j) (A-s j)
      hd hf hh (by omega) (by omega) (by omega) t₂ (by omega) (by omega) (by omega)
    rw [Nat.add_sub_of_le (show s j ≤ A by omega)] at h
    exact h
  refine (Forces.allOf U 2 P each).mono ?_ ?_
  · simp only [U,Finset.card_product,Finset.card_range]
    calc
      _ = 40*(k+1)*H := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  intro w facts e r D p v ready hr iv tr ep cap
  have ⟨hp,dp,rp,pt,_⟩ := tr
  have low := (ready.letters p hp).2
  let a := e+i*H-p
  have ac : a < 2*H := by unfold a; omega
  have pe : p+(a+1) = e+1+i*H := by unfold a; omega
  have test (j : ℕ) (hj : j ≤ k) (m : ℕ) (im : i ≤ m) (mi : m ≤ i+9) :
      m ≤ bucket t w d H (e+1+i*H+s j) ↔ m ≤ v := by
    by_cases zero : m=0
    · simp [zero]
    have hm : 1 ≤ m := by omega
    have us : (a,j,m-i) ∈ U := by
      simp only [U,Finset.mem_product,Finset.mem_range]
      omega
    have raw := facts _ us e r D p ready hr tr pe
    dsimp only [B] at raw
    rw [Nat.add_sub_of_le im] at raw
    rw [local_bucket_iff _ _ _ _ _ _ hh hm,raw,← local_bucket_iff _ _ _ _ _ _ hh hm]
    omega
  have bound : v ≤ i+8 := by
    by_contra! high
    have h := (test 0 (Nat.zero_le _) (i+9) (by omega) le_rfl).mpr (by omega)
    rw [local_bucket_iff _ _ _ _ _ _ hh (by omega)] at h
    obtain ⟨j,hj,jl,ju,bt,dt⟩ := h
    simp only [s,Nat.zero_mul,add_zero] at jl ju
    rw [show i+9-1=i+8 by omega, Nat.add_mul] at bt
    have := (ready.letters j hj).2
    omega
  refine ⟨bound,?_⟩
  intro j hj
  rw [Nat.add_assoc (e+1+i*H) (8*H)]
  have lo := (test j hj v iv (by omega)).mpr le_rfl
  have hi := (test j hj (v+1) (by omega) (by omega)).not.mpr (by omega)
  exact Nat.le_antisymm (by exact Nat.le_of_lt_succ (lt_of_not_ge hi)) lo

end GateWidth

theorem op_3013_local_lattice_comparison {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : GateWidth.LocalRule f t n d := by
  exact GateWidth.local_rule f t n d
