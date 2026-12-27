import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicSuffixAgreement
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ProgressBaseCover

/-!
# op_3013_adaptive_digit_agreement

Topic: automata   Node: acc1f102c2e4

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Adaptive terminal shift in the last reset argument of op_3013_cubic_suffix_agreement, experiment 84059.

For an advancing counter and digit function b, at most 6n+(R+1)(2R+1) admissible factors enforce agreement with the terminal digit on positions d+D through n+D of a prepared word with positive D and terminal label r. Assume the terminal digit l satisfies 2^l ≤ R and 1+2·2^l ≤ d−r. Assume agreement already holds at positions i through n+D with n−i < 1024(1+2·2^l) or 256(n−i) < D, with truncated natural subtraction.
-/

namespace GateWidth.Adapt

variable {α : Type}
set_option maxHeartbeats 1400000

/-- Adjacent candidate waits whose masks differ exactly in the chosen bit. -/
lemma flip (q l m : ℕ) (hz : q.testBit l = false) (ne : m ≠ l) :
    (2^l+q).testBit m = q.testBit m := by
  rcases lt_or_gt_of_ne ne with small|big
  · exact Nat.testBit_two_pow_add_gt small _
  have h : (2^l+q)/2^(l+1) = q/2^(l+1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hz
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      Nat.add_div_left _ (Nat.two_pow_pos l)]
    simp only [decide_eq_false_iff_not] at hz
    omega
  obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le (show l+1 ≤ m from big)
  rw [ec, Nat.add_comm (l+1), ← Nat.testBit_div_two_pow,← Nat.testBit_div_two_pow,h]

lemma masks (p l m d : ℕ) (lo : d+2*2^l < p) (ne : m ≠ l) :
    ∃ a j : ℕ, a < 3 ∧ d < j ∧ j+a*2^l=p ∧ j.testBit m ≠ j.testBit l := by
  have choose (q a : ℕ) (eq : 2^l+q+a*2^l=p) (ha : a ≤ 1) (hz : q.testBit l = false) :
      ∃ a j : ℕ, a < 3 ∧ d < j ∧ j+a*2^l=p ∧ j.testBit m ≠ j.testBit l := by
    have one := Nat.mul_le_mul_right (2^l) ha
    rw [one_mul] at one
    by_cases good : q.testBit m = q.testBit l
    · refine ⟨a,2^l+q,by omega,by omega,eq,?_⟩
      rw [flip q l m hz ne,Nat.testBit_two_pow_add_eq,good,hz]
      decide
    exact ⟨a+1,q,by omega,by omega,by rw [Nat.succ_mul]; omega,good⟩
  let q := p-2^l
  have eq : 2^l+q=p := by unfold q; omega
  by_cases zero : q.testBit l = false
  · exact choose q 0 (by simpa) (by decide) zero
  let z := q-2^l
  have eq' : 2^l+z=q := by unfold z; omega
  apply choose z 1 (by rw [one_mul]; omega) le_rfl
  have flipbit := Nat.testBit_two_pow_add_eq z l
  rw [eq'] at flipbit
  cases hv : z.testBit l <;> simp_all

def slack (a l : ℕ) := 1+a*2^l

def step (f : ℕ → α → ℕ) (t b : α → ℕ) (n d a j : ℕ) (c : Bool) (q : ℕ) (z : α) :=
  if n ≤ q then n
  else if q < d then if f q z = q+1 then q+1 else n
  else if j ≤ q ∧ j.testBit (b z) = c then j
  else if q+slack a (b z) = n ∧ j+1024*slack a (b z) ≤ n ∧ t z+slack a (b z) ≤ d
    then t z
  else q+1

def lang (f : ℕ → α → ℕ) (t b : α → ℕ) (n d a j : ℕ) (c : Bool) : Language α :=
  {w : List α | w.foldl (step f t b n d a j c) 0 ≠ d}

lemma safe (f : ℕ → α → ℕ) (t b : α → ℕ) (n d a j : ℕ) (c : Bool)
    (hd : d < n) (dj : d < j) (hf : ∀ q z, q+1 ≤ f q z) :
    admissible f n d (lang f t b n d a j c) := by
  let g := step f t b n d a j c
  have sm := small g {q | q ≠ d} n (by
    intro q x h
    unfold g step
    split_ifs <;> omega)
  let follows (q r : ℕ) := q=n ∨ (q≤d ∧ (q=r ∨ q+n+1≤r+d)) ∨ (d<q ∧ q≤r)
  have keep (q r : ℕ) (x : α) (h : follows q r) : follows (g q x) (f r x) := by
    have inc := hf r x
    unfold follows at h ⊢
    unfold g step
    by_cases lo : q = r
    · subst r
      split_ifs <;> omega
    split_ifs <;> omega
  have run (w : List α) : follows (w.foldl g 0) (w.foldl f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ x ih
  refine ⟨sm.1,sm.2,?_⟩
  intro w hw ne
  change w.foldl g 0 ≠ d
  have h := run w
  unfold follows at h
  omega

lemma reject (f : ℕ → α → ℕ) (t b : α → ℕ) (n d a j : ℕ) (c : Bool)
    (w : List α) (e r D i : ℕ) (h : Ready f t w n d e r D) (dj : d < j) (ji : j ≤ i)
    (hi : i < w.length) (hit : j.testBit (b w[i]) = c)
    (hw : n+D < w.length) (term : t w[n+D] = r)
    (miss : j.testBit (b w[n+D]) ≠ c)
    (after : ∀ k, ∀ hk : k < w.length, i < k → k ≤ n+D → b w[k] = b w[n+D])
    (S : ℕ) (se : slack a (b w[n+D]) = S) (phase : j+S+D=i+1)
    (cap : j+1024*S ≤ n) (away : n-j < 1024*(n-i)) (fit : r+S ≤ d) :
    w ∉ lang f t b n d a j c := by
  let g := step f t b n d a j c
  have len := h.len
  have eqn := h.eqn
  have rd := h.hr
  have pos : 1 ≤ S := by rw [← se]; unfold slack; omega
  have early (q : ℕ) (z : α) (qi : q ≤ i) :
      ¬ (q+slack a (b z) = n ∧ j+1024*slack a (b z) ≤ n ∧ t z+slack a (b z) ≤ d) := by omega
  have start : (w.take j).foldl g 0 = j := by
    apply segment w g (fun k => k) 0 j rfl (by omega) (by omega)
    intro k _ kj hk
    unfold g step
    by_cases kd : k < d
    · rw [if_neg (by omega),if_pos kd,if_pos (h.pre k hk kd)]
    rw [if_neg (by omega),if_neg kd,if_neg (by omega),if_neg (early k _ (by omega))]
  have bounds (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) :
      j ≤ (w.take k).foldl g 0 ∧ (w.take k).foldl g 0 ≤ k := by
    induction k, jk using Nat.le_induction with
    | base => rw [start]; exact ⟨le_rfl,le_rfl⟩
    | succ k jk ih =>
      have hk : k < w.length := by omega
      have prev := ih (by omega)
      rw [List.take_succ_eq_append_getElem hk,List.foldl_append,List.foldl_cons,List.foldl_nil]
      let q := (w.take k).foldl g 0
      change j ≤ q ∧ q ≤ k at prev
      change j ≤ g q w[k] ∧ g q w[k] ≤ k+1
      unfold g step
      split_ifs <;> omega
  have reset : (w.take (i+1)).foldl g 0 = j := by
    have jq := bounds i ji le_rfl
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]
    let q := (w.take i).foldl g 0
    change j ≤ q ∧ q ≤ i at jq
    change g q w[i] = j
    unfold g step
    rw [if_neg (by omega),if_neg (by omega),if_pos ⟨jq.1,hit⟩]
  have count : (w.take (n+D)).foldl g 0 = n-S := by
    have run := segment w g (fun k => k-(D+S)) (i+1) (n+D) (by omega) (by omega) hw.le
    refine (run ?_).trans (by omega)
    intro k ik kt hk
    unfold g step
    rw [after k hk ik kt.le,se,if_neg (by omega),if_neg (by omega),
      if_neg (fun hh => miss hh.2),if_neg (by omega)]
    omega
  have back : (w.take (n+D+1)).foldl g 0 = r := by
    rw [List.take_succ_eq_append_getElem hw,List.foldl_append,List.foldl_cons,List.foldl_nil,count]
    unfold g step
    rw [se,term,if_neg (by omega),if_neg (by omega),if_neg (fun hh => miss hh.2),
      if_pos ⟨by omega,cap,fit⟩]
  have tail : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun k => d+k-w.length) (n+D+1) w.length (by omega) hw le_rfl
    intro k tk kl hk
    have tl := h.tail k hk (by omega)
    have unit := h.ht w[k] (d+k-w.length) (by omega) (by omega)
    unfold g step
    rw [if_neg (by omega),if_pos (by omega),if_pos unit]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at tail
  exact fun accept => accept tail

end GateWidth.Adapt

theorem op_3013_adaptive_digit_agreement {α : Type} (f : ℕ → α → ℕ) (t b : α → ℕ)
    (n d R : ℕ) (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) :
    GateWidth.Forces f n d (6*n+(R+1)*(2*R+1)) (fun w =>
      ∀ e r D, GateWidth.Ready f t w n d e r D → 0 < D → ∀ hw : n+D < w.length,
      t w[n+D] = r → 2^(b w[n+D]) ≤ R → 1+2*2^(b w[n+D]) ≤ d-r →
      (∀ i, ∀ hi : i < w.length, i ≤ n+D →
        (n-i < 1024*(1+2*2^(b w[n+D])) ∨ 256*(n-i) < D) → b w[i] = b w[n+D]) →
      ∀ i, ∀ hi : i < w.length, d+D ≤ i → i ≤ n+D → b w[i] = b w[n+D]) := by
  classical
  let U := Finset.range 3 ×ˢ Finset.Ioc d n ×ˢ (Finset.univ : Finset Bool)
  let V := Finset.range (R+1) ×ˢ Finset.Ioc d (d+2*R+1)
  let L (z : ℕ × ℕ × Bool) := GateWidth.Adapt.lang f t b n d z.1 z.2.1 z.2.2
  let tag (l : ℕ) (a : α) := decide (b a ≠ l)
  let K (z : ℕ × ℕ) := GateWidth.Color.lastLang f t n d (tag z.1) true z.2
  refine ⟨U.image L ∪ V.image K,(Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_)),?_,?_⟩
  · simp only [U,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.card_Ioc,Finset.card_range]
    omega
  · simp only [V,Finset.card_product,Nat.card_Ioc,Finset.card_range]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro G hG
    rcases Finset.mem_union.mp hG with l|k
    · obtain ⟨⟨a,j,c⟩,h,rfl⟩ := Finset.mem_image.mp l
      have dj := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp h).2).1).1
      exact GateWidth.Adapt.safe f t b n d a j c hd dj hf
    obtain ⟨⟨l,j⟩,h,rfl⟩ := Finset.mem_image.mp k
    have dj := (Finset.mem_Ioc.mp (Finset.mem_product.mp h).2).1
    exact GateWidth.Color.last_safe f t n d (tag l) true j hd dj hf
  intro w accept e r D h pos hw term low room same p hp dp pt
  by_contra bad
  let l := b w[n+D]
  let A := (Finset.Icc (d+D) (n+D)).filter fun k =>
    ∃ hk : k < w.length, b w[k] ≠ l
  have nonempty : A.Nonempty :=
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨dp,pt⟩,hp,bad⟩⟩
  let i := A.max' nonempty
  have mem : i ∈ A := Finset.max'_mem A nonempty
  obtain ⟨di,hi,ne⟩ := Finset.mem_filter.mp mem
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp di
  have early : 1024*(1+2*2^l) ≤ n-i ∧ D ≤ 256*(n-i) := by
    have h' : ¬(n-i < 1024*(1+2*2^l) ∨ 256*(n-i) < D) := fun a => ne (same i hi up a)
    omega
  have later (k : ℕ) (hk : k < w.length) (ik : i < k) (kt : k ≤ n+D) :
      b w[k] = l := by
    by_contra dif
    have ki : k ≤ i := Finset.le_max' A k (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,kt⟩,hk,dif⟩)
    omega
  change 2^l ≤ R at low
  change 1+2*2^l ≤ d-r at room
  by_cases near : i-D ≤ d+2*2^l
  · let j := i+1-D
    have dj : d < j := by unfold j; omega
    have ji : j ≤ i := by unfold j; omega
    have phase : j+D = i+1 := by unfold j; omega
    have size : l < 2^l := Nat.lt_two_pow_self
    have mem : (l,j) ∈ V := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_Ioc.mpr ⟨dj,by omega⟩⟩
    apply GateWidth.Color.last_reject f t n d (tag l) true j w e r D i h dj ji
      (by omega) phase hi (by simp [tag,ne]) hw term _ (accept _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem,rfl⟩)))
    intro k hk ik kt
    simp [tag,later k hk ik kt]
  obtain ⟨a,j,ha,dj,eq,mask⟩ := GateWidth.Adapt.masks (i-D) l (b w[i]) d (by omega) ne
  let c := j.testBit (b w[i])
  have jn : j ≤ n := by omega
  have mem : (a,j,c) ∈ U := Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
    Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨dj,jn⟩,Finset.mem_univ _⟩⟩
  have small := Nat.mul_le_mul_right (2^l) (show a ≤ 2 by omega)
  exact GateWidth.Adapt.reject f t b n d a j c w e r D i h dj (by omega) hi rfl hw term
    (Ne.symm mask) later (1+a*2^l) rfl (by omega) (by omega) (by omega) (by omega)
    (accept _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,mem,rfl⟩)))
