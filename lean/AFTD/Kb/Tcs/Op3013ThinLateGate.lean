import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_thin_late_gate

Topic: automata   Node: fd662755d09e

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

For any advancing counter and letter labels, the late trigger rule holds. When the trigger is late by at least the specified memory cost, one admissible language can wait for it, read a short final window and decode the required return from its maximum.
-/

namespace GateWidth.Thin
variable {α : Type}

def LateRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (M R ρ h B : ℕ) (g : α → ℕ) (ret : ℕ → ℕ), (∀ a, g a ≤ B) →
    d+1+M=n → 1 ≤ h → ρ+h ≤ M → (h-1)*B+1 ≤ ρ →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D p y : ℕ),
      Ready f t w n d e r D → r ≤ y → y+ρ ≤ d → trigger t w d R p →
      p=e+1+y+ρ → ret (viewAt g w (e+1+y+M) h)=y → w ∉ K

set_option maxHeartbeats 1000000

/-- A late release lets the counter stop ρ states early. Reserve a sink
and store a maximum only on the last h−1 states before the return. -/
structure LatePlan (α : Type) where
  f : ℕ → α → ℕ
  t : α → ℕ
  n : ℕ
  d : ℕ
  M : ℕ
  R : ℕ
  ρ : ℕ
  H : ℕ
  L : ℕ
  g : α → ℕ
  ret : ℕ → ℕ
  hf : ∀ q x, q+1 ≤ f q x
  hg : ∀ x, g x ≤ L
  hm : d+1+M=n
  hh : 1 ≤ H
  fit : ρ+H ≤ M
  cap : (H-1)*L+1 ≤ ρ

namespace LatePlan
open GateWidth.Phase
variable (P : LatePlan α)

def E := P.M-P.ρ
def up (q v : ℕ) := (P.d+1+q,v)
def sink := (P.n+1,(0:ℕ))

lemma bounds : P.d+1+P.E+P.ρ=P.n ∧ P.H ≤ P.E ∧ 1 ≤ P.H ∧ P.d < P.n := by
  have := P.hm
  have := P.fit
  have := P.hh
  unfold E
  omega

def exitAt (v : ℕ) : ℕ × ℕ :=
  if P.ret v + P.ρ ≤ P.d then (P.ret v,0) else P.sink

def high (q v : ℕ) (x : α) : ℕ × ℕ :=
  if q=0 ∧ ¬ (P.R ≤ P.t x ∧ P.t x ≤ P.d) then P.up q v
  else if q=P.E then P.exitAt (max v (P.g x))
  else P.up (q+1) (if P.E < q+P.H then max v (P.g x) else 0)

noncomputable def step (q : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  if P.n < q.1 then P.sink
  else if q.1 < P.d then if P.f q.1 x = q.1+1 then (q.1+1,0) else P.sink
  else if q.1=P.d then P.up 0 0
  else P.high (q.1-(P.d+1)) q.2 x

def lang : Language α := {w : List α | (w.foldl P.step (0,0)).1 ≠ P.d}

lemma step_up (q v : ℕ) (x : α) (hq : q ≤ P.E) :
    P.step (P.up q v) x = P.high q v x := by
  have := P.bounds
  simp only [step,up,if_neg (show ¬ P.n < P.d+1+q by omega),
    if_neg (show ¬ P.d+1+q < P.d by omega),if_neg (show P.d+1+q ≠ P.d by omega),
    Nat.add_sub_cancel_left]


def shape (p : ℕ × ℕ) : Prop :=
  p = P.sink ∨ (p.1 ≤ P.d+1+P.E ∧
    (p.2=0 ∨ (P.d+1+P.E+2-P.H ≤ p.1 ∧ p.2 ≤ P.L)))

lemma envelope :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ P.n+1 ∧ ∀ q, P.shape q → q ∈ Q := by
  have sz := P.bounds
  have cap := P.cap
  let B := (Finset.range (P.d+1+P.E+1)).image (fun i => (i,(0:ℕ)))
  let W := Finset.Icc (P.d+1+P.E+2-P.H) (P.d+1+P.E)
  let X := W ×ˢ Finset.Ioc 0 P.L
  refine ⟨insert P.sink (B ∪ X), ?_, ?_⟩
  · have b : B.card ≤ P.d+1+P.E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i : ℕ => (i,(0:ℕ))) (s := Finset.range (P.d+1+P.E+1)))
    have w : W.card ≤ P.H-1 := by simp only [W,Nat.card_Icc]; omega
    have x : X.card ≤ (P.H-1)*P.L := by
      simp only [X,Finset.card_product,Nat.card_Ioc,Nat.sub_zero]
      exact Nat.mul_le_mul_right _ w
    have := Finset.card_union_le B X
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
    obtain ⟨hw,vl⟩ := hv.resolve_left v0
    exact Or.inr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hw,hi⟩,Finset.mem_Ioc.mpr ⟨by omega,vl⟩⟩)

lemma step_shape (p : ℕ × ℕ) (x : α) (h : P.shape p) : P.shape (P.step p x) := by
  classical
  have sz := P.bounds
  have base (i : ℕ) (hi : i ≤ P.d+1+P.E) : P.shape (i,0) := Or.inr ⟨hi,Or.inl rfl⟩
  have upper (q : ℕ) (hq : q ≤ P.E) : P.shape (P.up q 0) := base _ (by omega)
  have sn : P.shape P.sink := Or.inl rfl
  rcases p with ⟨i,v⟩
  by_cases hn : P.n < i
  · simpa only [step,if_pos hn] using sn
  have h' := h
  dsimp only [shape,sink] at h'
  have hi : i ≤ P.d+1+P.E := by
    rcases h' with he|h'
    · have := (Prod.mk.inj he).1
      omega
    · exact h'.1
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
  have hv : v ≤ P.L := by
    rcases h' with he | ⟨_,h₀|⟨_,hₗ⟩⟩
    · have := (Prod.mk.inj he).2
      omega
    · omega
    · exact hₗ
  change P.shape (P.step (P.up q v) x)
  rw [step_up P _ _ _ (by omega)]
  unfold high
  split
  · exact h
  split

  · unfold exitAt
    split
    · exact base _ (by omega)
    · exact sn
  split
  · exact Or.inr ⟨by simp only [up]; omega, Or.inr
      ⟨by simp only [up]; omega, max_le hv (P.hg x)⟩⟩
  · exact upper _ (by omega)

def tracks (i r : ℕ) : Prop :=
  P.n < i ∨ (i ≤ P.d ∧ (i = r ∨ i+P.n+1 ≤ r+P.d)) ∨ (P.d < i ∧ i ≤ r)

lemma step_tracks (p : ℕ × ℕ) (r : ℕ) (x : α) (h : P.tracks p.1 r) :
    P.tracks (P.step p x).1 (P.f r x) := by
  classical
  rcases p with ⟨i,v⟩
  have sz := P.bounds
  have hg := P.hf r x
  have sn : P.tracks P.sink.1 (P.f r x) := Or.inl (Nat.lt_succ_self _)
  dsimp only [tracks] at h
  dsimp only [step]
  by_cases hb : P.n < i
  · rw [if_pos hb]
    exact sn
  rw [if_neg hb]
  by_cases hl : i < P.d
  · rw [if_pos hl]
    by_cases he : P.f i x=i+1
    · rw [if_pos he]
      change P.tracks (i+1) (P.f r x)
      unfold tracks
      by_cases hir : i = r
      · subst r
        omega
      · omega
    · rw [if_neg he]
      exact sn
  rw [if_neg hl]
  have hir : i ≤ r := by omega
  have upper (q : ℕ) (w : ℕ) (hq : P.d+1+q ≤ i+1) :
      P.tracks (P.up q w).1 (P.f r x) := Or.inr (Or.inr ⟨by dsimp only [up]; omega,
        by dsimp only [up]; omega⟩)
  split
  · exact upper _ _ (by omega)
  unfold high
  split
  · exact upper _ _ (by omega)
  split
  · unfold exitAt
    split
    · dsimp only [tracks]
      omega
    · exact sn
  exact upper _ _ (by omega)

lemma safe : admissible P.f P.n P.d P.lang := by
  have run (w : List α) : P.shape (w.foldl P.step (0,0)) ∧
      P.tracks (w.foldl P.step (0,0)).1 (w.foldl P.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩,Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨P.step_shape _ x ih.1,P.step_tracks _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := P.envelope
  let T : ℕ × ℕ → Language α := fun q => {w : List α | (w.foldl P.step q).1 ≠ P.d}
  have sub : Set.range P.lang.leftQuotient ⊆ T '' (Q : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl P.step (0,0), hQ _ (run v).1, Language.ext fun w => ?_⟩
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
    unfold tracks at h
    omega

noncomputable def atTime (w : List α) (i : ℕ) := (w.take i).foldl P.step (0,0)

lemma next (w : List α) (i : ℕ) (hi : i < w.length) :
    P.atTime w (i+1) = P.step (P.atTime w i) w[i] := by
  simp only [atTime,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

lemma count (w : List α) (m i j : ℕ) (v : ℕ → ℕ)
    (start : P.atTime w (m+i) = P.up i (v i)) (ij : i ≤ j) (hj : m+j ≤ w.length)
    (step : ∀ q, i ≤ q → q < j → ∀ hq : m+q < w.length,
      P.step (P.up q (v q)) w[m+q] = P.up (q+1) (v (q+1))) :
    P.atTime w (m+j) = P.up j (v j) := by
  induction j, ij using Nat.le_induction with
  | base => exact start
  | succ j ij ih =>
    rw [← Nat.add_assoc,P.next w _ (by omega),ih (by omega) (fun q hq hq' => step q hq (by omega))]
    exact step j ij (by omega) _

/-- Once the release is known, scanning a window only requires updating the
register while the remaining distance is smaller than its width. -/
lemma scan (g : α → ℕ) (w : List α) (m i j H : ℕ)
    (hh : 1 ≤ H) (ij : i+H ≤ j+1) (hj : m+j < w.length)
    (start : P.atTime w (m+i) = P.up i 0)
    (step : ∀ q, i ≤ q → q < j → ∀ hq : m+q < w.length, ∀ v,
      P.step (P.up q v) w[m+q] = P.up (q+1) (if j < q+H then max v (g w[m+q]) else 0)) :
    ∃ v, P.atTime w (m+j) = P.up j v ∧ max v (g w[m+j]) = viewAt g w (m+j) H := by
  let B := m+j+1-H
  let reg (q : ℕ) := accumulation g w B (m+q)
  refine ⟨reg j, ?_, accumulation_next g w B (m+j) (by unfold B; omega) hj⟩
  have zero (q : ℕ) (h : q+H ≤ j+1) : reg q=0 :=
    accumulation_zero _ _ _ _ (by unfold B; omega)
  refine P.count w m i j reg (by rw [zero i ij]; exact start) (by omega) hj.le ?_
  intro q hi hq hw
  rw [step q hi hq hw]
  by_cases h : j < q+H
  · rw [if_pos h]
    exact congrArg (P.up (q+1)) (accumulation_next g w B (m+q) (by unfold B; omega) hw)
  · rw [if_neg h,zero (q+1) (by omega)]

lemma pre (w : List α) (p : ℕ) (hp : trigger P.t w P.d P.R p)
    (h : ∀ i, ∀ hi : i < w.length, i < P.d → P.f i w[i] = i+1) :
    P.atTime w p = P.up 0 0 := by
  classical
  obtain ⟨hl,dp,_,_,no⟩ := hp
  have hd := P.bounds.2.2.2
  have start : (w.take (P.d+1)).foldl P.step (0,0) = (P.d+1,0) := by
    apply wsegment w P.step (fun i => (i,0)) 0 (P.d+1) (by simp) (by omega) (by omega)
    intro i _ hid hi
    by_cases he : i < P.d
    · simp only [step,if_neg (show ¬ P.n < i by omega),if_pos he,if_pos (h i hi he)]
    have eq : i = P.d := by omega
    subst i
    simp only [step,up,if_neg (show ¬ P.n < P.d by omega),if_neg (lt_irrefl P.d),if_true,
      Nat.add_zero]
  apply wsegment w P.step (fun _ => P.up 0 0) (P.d+1) p start dp hl.le
  intro i hdi hip hi
  rw [P.step_up _ _ _ (Nat.zero_le _)]
  simp only [high,true_and,if_pos (no i hi (by omega) hip)]

lemma release (w : List α) (p : ℕ) (hp : trigger P.t w P.d P.R p)
    (q : ℕ) (hq : p+q < w.length) :
    ¬ (q=0 ∧ ¬ (P.R ≤ P.t w[p+q] ∧ P.t w[p+q] ≤ P.d)) := by
  rintro ⟨rfl,h⟩
  obtain ⟨hl,_,a,b,_⟩ := hp
  exact h ⟨a,b⟩

lemma post (w : List α) (e r D y : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ y) (hy : y ≤ P.d)
    (st : P.atTime w (P.n+D+(y-r)+1) = (y,0)) : w ∉ P.lang := by
  have hd := P.bounds.2.2.2
  have hl := h.len
  have he := h.eqn
  let a := P.n+D+(y-r)+1
  have al : a ≤ w.length := by unfold a; omega
  have tail : (w.take w.length).foldl P.step (0,0) = (P.d+w.length-w.length,0) := by
    apply wsegment w P.step (fun i => (P.d+i-w.length,0)) a w.length
      (by rw [show P.d+a-w.length=y by unfold a; omega]; exact st) al le_rfl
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


lemma reject (w : List α) (e r D p y : ℕ)
    (h : Ready P.f P.t w P.n P.d e r D) (hry : r ≤ y) (hy : y+P.ρ ≤ P.d)
    (hp : trigger P.t w P.d P.R p) (pe : p=e+1+y+P.ρ)
    (ret : P.ret (viewAt P.g w (e+1+y+P.M) P.H)=y) : w ∉ P.lang := by
  have sz := P.bounds
  have len := h.len
  have eqn := h.eqn
  have m := P.hm
  have he : p+P.E=e+1+y+P.M := by omega
  have hw : p+P.E < w.length := by omega
  have walk (q : ℕ) (_ : 0 ≤ q) (hq : q < P.E) (hq' : p+q < w.length) (v : ℕ) :
      P.step (P.up q v) w[p+q] =
        P.up (q+1) (if P.E < q+P.H then max v (P.g w[p+q]) else 0) := by
    rw [P.step_up _ _ _ hq.le]
    simp only [high,if_neg (P.release w p hp q hq'),if_neg hq.ne]
  obtain ⟨v,atE,eq⟩ := P.scan P.g w p 0 P.E P.H P.hh (by omega) hw
    (P.pre w p hp h.pre) walk
  have done : P.atTime w (p+P.E+1) = (y,0) := by
    rw [P.next w _ hw, atE, P.step_up _ _ _ le_rfl]
    have hr : P.ret (viewAt P.g w (p+P.E) P.H) = y := by rw [he]; exact ret
    simp only [high,show P.E≠0 by omega,false_and,if_false,if_true,eq,exitAt,hr,if_pos hy]
  rw [show p+P.E=P.n+D+(y-r) by omega] at done
  exact P.post w e r D y h hry (by omega) done

end LatePlan
end GateWidth.Thin

theorem op_3013_thin_late_gate {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) : GateWidth.Thin.LateRule f t n d := by
  intro M R ρ h B g ret hg hm hh fit cap
  let P : GateWidth.Thin.LatePlan α := ⟨f,t,n,d,M,R,ρ,h,B,g,ret,hf,hg,hm,hh,fit,cap⟩
  exact ⟨P.lang,P.safe,P.reject⟩
