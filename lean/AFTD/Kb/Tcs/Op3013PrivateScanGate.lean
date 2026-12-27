import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_private_scan_gate

Topic: automata   Node: 9a79e8cbada9

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

For any advancing counter and letter labels, the far comparison rule holds. A single admissible factor uses a separate initial scan to choose a displacement, then compares two blocks separated by a backward jump under the stated distance and memory bounds.
-/

namespace GateWidth.Thin
variable {α : Type}

def readAt (c : ℕ → α → ℕ) (w : List α) (off first stop : ℕ) : ℕ :=
  (Finset.Ico first stop).sup fun i => if h : off+i < w.length then c i w[off+i] else 0

def FarRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (M R Z C L U Δ B G : ℕ) (c g : ℕ → α → ℕ) (cal : ℕ → ℕ) (bad : ℕ → Prop),
    (∀ i a, c i a ≤ B) → (∀ i a, g i a ≤ G) →
    d+1+M=n → 1 ≤ C → C+Δ+1 ≤ L → L ≤ U → U < L+Δ → U+Δ ≤ M → Z+Δ ≤ d →
    C*(B+1)+(U-L)*G+1 ≤ Δ →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D p A : ℕ),
      Ready f t w n d e r D → r ≤ Z → trigger t w d R p →
      A ≤ C → p+A=e+1+Z → cal (readAt c w p 0 (C+1))=A →
      bad (readAt g w (e+1+Z) L (U+1)) →
      ¬ bad (readAt g w (e+1+Z+Δ) L (U+1)) → w ∉ K

end GateWidth.Thin

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

namespace GateWidth.Thin
open scoped Classical
variable {α : Type}

/-- The two scans have separate registers. Calibration coordinates with
positive register are private, so a backward move cannot restart calibration. -/
structure FarPlan (α : Type) where
  f : ℕ → α → ℕ
  t : α → ℕ
  n : ℕ
  d : ℕ
  M : ℕ
  R : ℕ
  Z : ℕ
  C : ℕ
  L : ℕ
  U : ℕ
  Δ : ℕ
  B : ℕ
  G : ℕ
  c : ℕ → α → ℕ
  g : ℕ → α → ℕ
  cal : ℕ → ℕ
  bad : ℕ → Prop
  hf : ∀ q a, q+1 ≤ f q a
  hc : ∀ i a, c i a ≤ B
  hg : ∀ i a, g i a ≤ G
  dim : d+1+M=n
  pos : 1 ≤ C
  sep : C+Δ+1 ≤ L
  order : L ≤ U
  short : U < L+Δ
  room : U+Δ ≤ M
  ret : Z+Δ ≤ d
  cost : C*(B+1)+(U-L)*G+1 ≤ Δ

namespace FarPlan
variable (P : FarPlan α)

def E := P.M-P.Δ
def up (q v : ℕ) := (P.d+1+q,v)
def sink := (P.n+1,(0:ℕ))

lemma bounds : P.d+1+P.E+P.Δ=P.n ∧ 1 ≤ P.C ∧ P.C+P.Δ+1 ≤ P.L ∧
    P.L ≤ P.U ∧ P.U < P.L+P.Δ ∧ P.U ≤ P.E ∧ P.Z+P.Δ ≤ P.d := by
  have := P.dim
  have := P.room
  exact ⟨by unfold E; omega,P.pos,P.sep,P.order,P.short,by unfold E; omega,P.ret⟩

noncomputable def high (q v : ℕ) (x : α) : ℕ × ℕ :=
  if q=0 ∧ ¬ (P.R ≤ P.t x ∧ P.t x ≤ P.d) then P.up 0 0
  else if q=0 ∨ (q ≤ P.C ∧ v≠0) then
    if q=P.C then P.up (q+1-min P.C (P.cal (max (v-1) (P.c q x)))) 0
    else P.up (q+1) (max (v-1) (P.c q x)+1)
  else if q=P.U ∧ P.bad (max v (P.g q x)) then P.up (q+1-P.Δ) 0
  else if q=P.E then (P.Z,0)
  else P.up (q+1) (if P.L ≤ q ∧ q < P.U then max v (P.g q x) else 0)

noncomputable def step (p : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  if P.n < p.1 then P.sink
  else if p.1 < P.d then if P.f p.1 x=p.1+1 then (p.1+1,0) else P.sink
  else if p.1=P.d then P.up 0 0
  else P.high (p.1-(P.d+1)) p.2 x

def lang : Language α := {w : List α | (w.foldl P.step (0,0)).1 ≠ P.d}

lemma step_up (q v : ℕ) (x : α) (hq : q ≤ P.E) :
    P.step (P.up q v) x = P.high q v x := by
  have := P.bounds
  simp only [step,up,if_neg (show ¬ P.n < P.d+1+q by omega),
    if_neg (show ¬ P.d+1+q < P.d by omega),if_neg (show P.d+1+q ≠ P.d by omega),
    Nat.add_sub_cancel_left]

def shape (p : ℕ × ℕ) : Prop :=
  p=P.sink ∨ (p.1 ≤ P.d+1+P.E ∧ (p.2=0 ∨
    (P.d+1 < p.1 ∧ p.1 ≤ P.d+1+P.C ∧ p.2 ≤ P.B+1) ∨
    (P.d+1+P.L < p.1 ∧ p.1 ≤ P.d+1+P.U ∧ p.2 ≤ P.G)))

lemma envelope :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ P.n+1 ∧ ∀ q, P.shape q → q ∈ Q := by
  have sz := P.bounds
  have cost := P.cost
  let A := (Finset.range (P.d+1+P.E+1)).image (fun i => (i,(0:ℕ)))
  let X := Finset.Ioc (P.d+1) (P.d+1+P.C) ×ˢ Finset.Ioc 0 (P.B+1)
  let Y := Finset.Ioc (P.d+1+P.L) (P.d+1+P.U) ×ˢ Finset.Ioc 0 P.G
  refine ⟨insert P.sink (A ∪ (X ∪ Y)), ?_, ?_⟩
  · have a : A.card ≤ P.d+1+P.E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i : ℕ => (i,(0:ℕ))) (s := Finset.range (P.d+1+P.E+1)))
    have x : X.card = P.C*(P.B+1) := by
      simp only [X,Finset.card_product,Nat.card_Ioc,Nat.sub_zero,Nat.add_sub_cancel_left]
    have y : Y.card = (P.U-P.L)*P.G := by
      simp only [Y,Finset.card_product,Nat.card_Ioc,Nat.sub_zero,
        show P.d+1+P.U-(P.d+1+P.L)=P.U-P.L by omega]
    have := Finset.card_union_le X Y
    have := Finset.card_union_le A (X ∪ Y)
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro ⟨i,v⟩ h
    dsimp only [shape] at h
    rcases h with eq|⟨hi,hv⟩
    · rw [eq]; exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases v0 : v=0
    · subst v
      exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    right
    apply Finset.mem_union.mpr
    rcases hv.resolve_left v0 with ⟨l,u,b⟩|⟨l,u,b⟩
    · exact Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ⟨l,u⟩, Finset.mem_Ioc.mpr ⟨by omega,b⟩⟩)
    · exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ⟨l,u⟩, Finset.mem_Ioc.mpr ⟨by omega,b⟩⟩)

lemma step_shape (p : ℕ × ℕ) (x : α) (h : P.shape p) : P.shape (P.step p x) := by
  have sz := P.bounds
  have base (i : ℕ) (hi : i ≤ P.d+1+P.E) : P.shape (i,0) := Or.inr ⟨hi,Or.inl rfl⟩
  have upper (q : ℕ) (hq : q ≤ P.E) : P.shape (P.up q 0) := base _ (by omega)
  have sn : P.shape P.sink := Or.inl rfl
  rcases p with ⟨i,v⟩
  by_cases hn : P.n < i
  · simpa only [step,if_pos hn] using sn
  have h' := h
  dsimp only [shape,sink] at h'
  rcases h' with he|⟨hi,hv⟩
  · have := (Prod.mk.inj he).1
    omega
  by_cases hd : i ≤ P.d
  · simp only [step,if_neg hn]
    split
    · split
      · exact base _ (by omega)
      · exact sn
    · rw [if_pos (by omega : i=P.d)]
      exact upper _ (Nat.zero_le _)
  obtain ⟨q,eq⟩ : ∃ q, i=P.d+1+q := ⟨i-(P.d+1),by omega⟩
  subst i
  change P.shape (P.step (P.up q v) x)
  rw [P.step_up _ _ _ (by omega)]
  unfold high
  split
  · exact upper _ (by omega)
  split
  · next hcal =>
      split
      · exact upper _ (by omega)
      · have hb : v-1 ≤ P.B := by omega
        have hmax := max_le hb (P.hc q x)
        refine Or.inr ⟨?_,Or.inr (Or.inl ⟨?_,?_,?_⟩)⟩ <;> dsimp only [up] <;> omega
  split
  · exact upper _ (by omega)
  split
  · exact base _ (by omega)
  split
  · next hscan =>
      have hg : v ≤ P.G := by omega
      have hmax := max_le hg (P.hg q x)
      refine Or.inr ⟨?_,Or.inr (Or.inr ⟨?_,?_,?_⟩)⟩ <;> dsimp only [up] <;> omega
  · exact upper _ (by omega)

lemma step_tracks (p : ℕ × ℕ) (r : ℕ) (x : α) (h : Span.tracks P.n P.d p.1 r) :
    Span.tracks P.n P.d (P.step p x).1 (P.f r x) := by
  rcases p with ⟨i,v⟩
  have sz := P.bounds
  have hg := P.hf r x
  have sn : Span.tracks P.n P.d P.sink.1 (P.f r x) := Or.inl (Nat.lt_succ_self _)
  dsimp only [Span.tracks] at h
  dsimp only [step]
  by_cases hb : P.n < i
  · rw [if_pos hb]
    exact sn
  rw [if_neg hb]
  by_cases hl : i < P.d
  · rw [if_pos hl]
    by_cases he : P.f i x=i+1
    · rw [if_pos he]
      change Span.tracks P.n P.d (i+1) (P.f r x)
      unfold Span.tracks
      by_cases hir : i=r
      · subst r
        omega
      · omega
    · rw [if_neg he]
      exact sn
  rw [if_neg hl]
  have hir : i ≤ r := by omega
  have upper (q w : ℕ) (hq : P.d+1+q ≤ i+1) :
      Span.tracks P.n P.d (P.up q w).1 (P.f r x) :=
    Or.inr (Or.inr ⟨by dsimp only [up]; omega,by dsimp only [up]; omega⟩)
  split
  · exact upper _ _ (by omega)
  unfold high
  split
  · exact upper _ _ (by omega)
  split
  · split <;> exact upper _ _ (by omega)
  split
  · exact upper _ _ (by omega)
  split
  · change Span.tracks P.n P.d P.Z (P.f r x)
    unfold Span.tracks
    omega
  · exact upper _ _ (by omega)

lemma safe : admissible P.f P.n P.d P.lang := by
  have run (w : List α) : P.shape (w.foldl P.step (0,0)) ∧
      Span.tracks P.n P.d (w.foldl P.step (0,0)).1 (w.foldl P.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨P.step_shape _ x ih.1,P.step_tracks _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := P.envelope
  let T : ℕ × ℕ → Language α := fun q => {w : List α | (w.foldl P.step q).1 ≠ P.d}
  have sub : Set.range P.lang.leftQuotient ⊆ T '' (Q : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl P.step (0,0),hQ _ (run v).1, Language.ext fun w => ?_⟩
    change (w.foldl P.step (v.foldl P.step (0,0))).1 ≠ P.d ↔
      ((v++w).foldl P.step (0,0)).1 ≠ P.d
    rw [List.foldl_append]
  have fin := Q.finite_toSet.image T
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub), ?_, ?_⟩
  · unfold myhill_nerode_index
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := T) Q.finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset]
    exact hcard
  · intro w hw hw'
    change (w.foldl P.step (0,0)).1 ≠ P.d
    have h := (run w).2
    have := P.bounds
    unfold Span.tracks at h
    omega

lemma empty_read (g : ℕ → α → ℕ) (w : List α) (m i j : ℕ) (h : j ≤ i) :
    readAt g w m i j=0 := by
  simp [readAt,Finset.Ico_eq_empty_of_le h]

lemma read_next (g : ℕ → α → ℕ) (w : List α) (m i q : ℕ) (h : i ≤ q)
    (hq : m+q < w.length) :
    max (readAt g w m i q) (g q w[m+q]) = readAt g w m i (q+1) := by
  simp only [readAt,← Finset.insert_Ico_right_eq_Ico_add_one h,Finset.sup_insert,dif_pos hq]
  exact max_comm _ _

noncomputable def atTime (w : List α) (i : ℕ) := (w.take i).foldl P.step (0,0)

lemma next (w : List α) (i : ℕ) (hi : i < w.length) :
    P.atTime w (i+1) = P.step (P.atTime w i) w[i] := by
  simp only [atTime,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

lemma count (w : List α) (m i j : ℕ) (v : ℕ → ℕ)
    (start : P.atTime w (m+i) = P.up i (v i)) (ij : i ≤ j) (hj : m+j ≤ w.length)
    (go : ∀ q, i ≤ q → q < j → ∀ hq : m+q < w.length,
      P.step (P.up q (v q)) w[m+q] = P.up (q+1) (v (q+1))) :
    P.atTime w (m+j) = P.up j (v j) := by
  induction j, ij using Nat.le_induction with
  | base => exact start
  | succ j ij ih =>
    rw [← Nat.add_assoc,P.next w _ (by omega),ih (by omega) (fun q hq hq' => go q hq (by omega))]
    exact go j ij (by omega) _

lemma pre (w : List α) (p : ℕ) (hp : trigger P.t w P.d P.R p)
    (h : ∀ i, ∀ hi : i < w.length, i < P.d → P.f i w[i] = i+1) :
    P.atTime w p = P.up 0 0 := by
  obtain ⟨hl,dp,_,_,no⟩ := hp
  have hd := P.bounds
  have start : (w.take (P.d+1)).foldl P.step (0,0) = (P.d+1,0) := by
    apply wsegment w P.step (fun i => (i,0)) 0 (P.d+1) (by simp) (by omega) (by omega)
    intro i _ hid hi
    by_cases he : i < P.d
    · simp only [step,if_neg (show ¬ P.n < i by omega),if_pos he,if_pos (h i hi he)]
    have eq : i=P.d := by omega
    subst i
    simp only [step,up,if_neg (show ¬ P.n < P.d by omega),if_neg (lt_irrefl P.d),if_true,
      Nat.add_zero]
  apply wsegment w P.step (fun _ => P.up 0 0) (P.d+1) p start dp hl.le
  intro i hdi hip hi
  rw [P.step_up _ _ _ (Nat.zero_le _)]
  simp only [high,true_and,if_pos (no i hi (by omega) hip)]

/-- The release letter itself is sample zero. Its successor enters the private
copy, where the register encodes the current maximum plus one. -/
lemma calibrate (w : List α) (p A : ℕ) (hp : trigger P.t w P.d P.R p)
    (start : P.atTime w p=P.up 0 0) (hw : p+P.C < w.length)
    (ha : A ≤ P.C) (value : P.cal (readAt P.c w p 0 (P.C+1))=A) :
    P.atTime w (p+P.C+1)=P.up (P.C+1-A) 0 := by
  have sz := P.bounds
  obtain ⟨hl,_,hr,hd,_⟩ := hp
  let v (q : ℕ) := readAt P.c w p 0 q+1
  have init : P.atTime w (p+1)=P.up 1 (v 1) := by
    have h0 : v 1 = P.c 0 w[p]+1 := by
      have h0' := read_next P.c w p 0 0 le_rfl (by omega)
      simp only [empty_read P.c w p 0 0 le_rfl,max_eq_right (Nat.zero_le _),Nat.add_zero] at h0'
      exact congrArg (fun j : ℕ => j+1) h0'.symm
    rw [P.next w p hl,start,P.step_up _ _ _ (Nat.zero_le _)]
    have fire : P.R ≤ P.t w[p] ∧ P.t w[p] ≤ P.d := ⟨hr,hd⟩
    simp only [high,true_and,fire,not_true_eq_false,if_false,true_or,if_true,
      show (0:ℕ) ≠ P.C by omega,h0,Nat.zero_sub,max_eq_right (Nat.zero_le _)]
  have endCal : P.atTime w (p+P.C)=P.up P.C (v P.C) := by
    refine P.count w p 1 P.C v init P.pos hw.le ?_
    intro q lo hi hq
    rw [P.step_up _ _ _ (by omega)]
    have active : q=0 ∨ (q ≤ P.C ∧ v q≠0) :=
      Or.inr ⟨hi.le,Nat.succ_ne_zero _⟩
    rw [high,if_neg (by omega : ¬ (q=0 ∧ ¬ (P.R ≤ P.t w[p+q] ∧ P.t w[p+q] ≤ P.d))),
      if_pos active,if_neg hi.ne]
    simp only [v,Nat.add_sub_cancel,read_next P.c w p 0 q (Nat.zero_le q) hq]
  rw [P.next w _ hw,endCal,P.step_up _ _ _ (by omega)]
  have active : P.C=0 ∨ (P.C ≤ P.C ∧ v P.C≠0) := Or.inr ⟨le_rfl,Nat.succ_ne_zero _⟩
  rw [high,if_neg (by omega : ¬ (P.C=0 ∧ ¬ (P.R ≤ P.t w[p+P.C] ∧ P.t w[p+P.C] ≤ P.d))),
    if_pos active,if_pos rfl]
  simp only [v,Nat.add_sub_cancel,read_next P.c w p 0 P.C (Nat.zero_le _) hw,value,min_eq_right ha]

/-- Ordinary coordinates in the short scan reuse register zero even if they
lie in the calibration interval. The jump has priority over a simultaneous return. -/
lemma probe (w : List α) (m i : ℕ) (pos : 1 ≤ i) (hi : i ≤ P.L) (hw : m+P.U < w.length)
    (start : P.atTime w (m+i)=P.up i 0) :
    P.atTime w (m+P.U+1) =
      (if P.bad (readAt P.g w m P.L (P.U+1)) then P.up (P.U+1-P.Δ) 0
       else if P.U=P.E then (P.Z,0) else P.up (P.U+1) 0) := by
  have sz := P.bounds
  let v (q : ℕ) := readAt P.g w m P.L q
  have zero (q : ℕ) (le : q ≤ P.L) : v q=0 := empty_read _ _ _ _ _ le
  have run : P.atTime w (m+P.U)=P.up P.U (v P.U) := by
    refine P.count w m i P.U v (by rw [zero i hi]; exact start) (by omega) hw.le ?_
    intro q lo ub hq
    rw [P.step_up _ _ _ (by omega)]
    have ordinary : ¬ (q=0 ∨ (q ≤ P.C ∧ v q≠0)) := by
      rintro (h|⟨hc,ne⟩)
      · omega
      exact ne (zero q (by omega))
    rw [high,if_neg (by omega : ¬ (q=0 ∧ ¬ (P.R ≤ P.t w[m+q] ∧ P.t w[m+q] ≤ P.d))),
      if_neg ordinary,if_neg (show ¬ (q=P.U ∧ P.bad (max (v q) (P.g q w[m+q]))) by omega),
      if_neg (show q≠P.E by omega)]
    by_cases lq : P.L ≤ q
    · rw [if_pos (And.intro lq ub)]
      exact congrArg (P.up (q+1)) (read_next P.g w m P.L q lq hq)
    · rw [if_neg (show ¬ (P.L ≤ q ∧ q < P.U) by omega),zero (q+1) (by omega)]
  rw [P.next w _ hw,run,P.step_up _ _ _ (by omega)]
  simp only [high,show P.U≠0 by omega,show ¬ P.U ≤ P.C by omega,false_and,if_false,false_or,
    v,read_next P.g w m P.L P.U P.order hw,true_and,lt_self_iff_false,and_false]

lemma finish (w : List α) (m : ℕ) (hw : m+P.E < w.length)
    (st : P.atTime w (m+P.U+1) =
      (if P.U=P.E then (P.Z,0) else P.up (P.U+1) 0)) :
    P.atTime w (m+P.E+1) = (P.Z,0) := by
  have sz := P.bounds
  by_cases same : P.U=P.E
  · simpa only [same,if_true] using st
  rw [if_neg same,Nat.add_assoc] at st
  have run : P.atTime w (m+P.E)=P.up P.E 0 := by
    refine P.count w m (P.U+1) P.E (fun _ => 0) st (by omega) hw.le ?_
    intro q lo ub hq
    rw [P.step_up _ _ _ ub.le]
    simp only [high,show q≠0 by omega,show ¬ q ≤ P.C by omega,show q≠P.U by omega,
      show ¬ q < P.U by omega,ub.ne,false_and,and_false,false_or,if_false]
  rw [P.next w _ hw,run,P.step_up _ _ _ le_rfl]
  simp only [high,show P.E≠0 by omega,show ¬ P.E ≤ P.C by omega,Ne.symm same,
    false_and,false_or,if_false,if_true]

lemma post (w : List α) (e r D : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ P.Z) (st : P.atTime w (P.n+D+(P.Z-r)+1) = (P.Z,0)) : w ∉ P.lang := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  have hy := P.ret
  let a := P.n+D+(P.Z-r)+1
  have al : a ≤ w.length := by unfold a; omega
  have tail : (w.take w.length).foldl P.step (0,0) = (P.d+w.length-w.length,0) := by
    apply wsegment w P.step (fun i => (P.d+i-w.length,0)) a w.length
      (by rw [show P.d+a-w.length=P.Z by unfold a; omega]; exact st) al le_rfl
    intro i ha hi hi'
    have tlo := h.tail i hi' (by unfold a at ha; omega)
    have unit := h.ht w[i] (P.d+i-w.length) (by omega) (by omega)
    simp only [step, if_neg (show ¬ P.n < P.d+i-w.length by omega),
      if_pos (show P.d+i-w.length < P.d by omega), if_pos unit]
    congr 1
    omega
  rw [List.take_length, Nat.add_sub_cancel] at tail
  change ¬ (w.foldl P.step (0,0)).1 ≠ P.d
  rw [tail]
  simp

lemma reject (w : List α) (e r D p A : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ P.Z) (hp : trigger P.t w P.d P.R p)
    (ha : A ≤ P.C) (eqp : p+A=e+1+P.Z)
    (value : P.cal (readAt P.c w p 0 (P.C+1))=A)
    (hit : P.bad (readAt P.g w (e+1+P.Z) P.L (P.U+1)))
    (pass : ¬ P.bad (readAt P.g w (e+1+P.Z+P.Δ) P.L (P.U+1))) : w ∉ P.lang := by
  have sz := P.bounds
  have len := h.len
  have eqn := h.eqn
  have align : e+1+P.Z+P.Δ+P.E=P.n+D+(P.Z-r) := by omega
  have endok : e+1+P.Z+P.Δ+P.E < w.length := by omega
  have initial := P.calibrate w p A hp (P.pre w p hp h.pre) (by omega) ha value
  have first := P.probe w (e+1+P.Z) (P.C+1-A) (by omega) (by omega) (by omega)
    (by rw [show e+1+P.Z+(P.C+1-A)=p+P.C+1 by omega]; exact initial)
  rw [if_pos hit] at first
  have second := P.probe w (e+1+P.Z+P.Δ) (P.U+1-P.Δ) (by omega) (by omega) (by omega)
    (by rw [show e+1+P.Z+P.Δ+(P.U+1-P.Δ)=e+1+P.Z+P.U+1 by omega]; exact first)
  rw [if_neg pass] at second
  have final := P.finish w (e+1+P.Z+P.Δ) endok second
  rw [align] at final
  exact P.post w e r D h hry final

end FarPlan
end GateWidth.Thin

theorem op_3013_private_scan_gate {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) : GateWidth.Thin.FarRule f t n d := by
  intro M R Z C L U Δ B G c g cal bad hc hg dim pos sep order short room ret cost
  let P : GateWidth.Thin.FarPlan α := ⟨f,t,n,d,M,R,Z,C,L,U,Δ,B,G,c,g,cal,bad,
    hf,hc,hg,dim,pos,sep,order,short,room,ret,cost⟩
  exact ⟨P.lang,P.safe,P.reject⟩
