import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedResidual
import AFTD.Kb.Tcs.Op3013CalibratedWindowComparison
import AFTD.Kb.Tcs.Op3013BooleanWindowComparison
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# op_3013_narrow_lattice_gate

Topic: automata   Node: 1f4597ca8f88

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

For any advancing counter and letter labels, the narrow comparison rule holds. A single admissible factor with a periodic calibration uses all local probes jointly. One failed child probe after alignment and successful probes on the second pass suffice if the terminal maximum gives a valid return.
-/

namespace GateWidth
variable {α : Type}

def narrowAligned (c : α → ℕ) (C : ℕ → Prop) (w : List α) (p U H T a b v : ℕ) : Prop :=
  (T = 0 ∧ p+a = U) ∨
    (64*H ≤ a ∧ p+a ≤ U ∧ U+b ≤ p+T ∧ 64*H ∣ U-(p+a) ∧
      (p+a < U → C (viewAt c w (U+b-64*H) v)) ∧
      ∀ j, a+b+j*(64*H) ≤ T → ¬ C (viewAt c w (U+b+j*(64*H)) v))

def NarrowRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (R H h v k L T a b l : ℕ) (g c : α → ℕ) (G C : ℕ → Prop) (ret : ℕ → ℕ),
    d < n → (∀ q x, q+1 ≤ f q x) → (∀ x, g x ≤ L) → (∀ x, c x ≤ L) →
    1 ≤ H → 1 ≤ h → h ≤ H → 1 ≤ v → v ≤ 2*H →
    1 ≤ a → a ≤ 128*H → 16*H ≤ b → b ≤ 17*H →
    T ≤ (k+32)*H → a+32*H*k+64*H ≤ l → d+1+2*l+2*H ≤ n →
    2*L*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D y p : ℕ),
      Ready f t w n d e r D → r ≤ y → y+l ≤ d → trigger t w d R p →
      narrowAligned c C w p (e+1+y) H T a b v →
      ret (viewAt g w (n+D+(y-r)) h) = y →
      (∃ j ≤ k, G (viewAt g w (e+1+y+8*H+j*(32*H)) h)) →
      (∀ j ≤ k, ¬ G (viewAt g w (e+1+y+l+8*H+j*(32*H)) h)) →
      (∀ j, a+b+j*(64*H) ≤ T → ¬ C (viewAt c w (e+1+y+l+b+j*(64*H)) v)) → w ∉ K

end GateWidth

namespace GateWidth.Narrow

open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

abbrev State := ℕ × Bool × ℕ

structure Plan (α : Type) where
  f : ℕ → α → ℕ
  t : α → ℕ
  n : ℕ
  d : ℕ
  R : ℕ
  H : ℕ
  h : ℕ
  v : ℕ
  k : ℕ
  L : ℕ
  T : ℕ
  a : ℕ
  b : ℕ
  l : ℕ
  g : α → ℕ
  c : α → ℕ
  G : ℕ → Prop
  C : ℕ → Prop
  ret : ℕ → ℕ
  hd : d < n
  hf : ∀ q x, q+1 ≤ f q x
  hg : ∀ x, g x ≤ L
  hc : ∀ x, c x ≤ L
  hH : 1 ≤ H
  hh : 1 ≤ h
  hh' : h ≤ H
  hv : 1 ≤ v
  hv' : v ≤ 2*H
  ha : 1 ≤ a
  ha' : a ≤ 128*H
  hb : 16*H ≤ b
  hb' : b ≤ 17*H
  ht : T ≤ (k+32)*H
  hl : a+32*H*k+64*H ≤ l
  hm : d+1+2*l+2*H ≤ n
  cap : 2*L*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H

namespace Plan
variable {α : Type} (P : Plan α)

def E := P.n-(P.d+1+P.l)+P.a
def A := P.a+P.b
def K := 64*P.H
def Z := P.a+8*P.H
def back := P.A+1-P.K

lemma dims :
    1 ≤ P.H ∧ 1 ≤ P.h ∧ P.h ≤ P.H ∧ 1 ≤ P.v ∧ P.v ≤ 2*P.H ∧
    1 ≤ P.a ∧ 16*P.H ≤ P.b ∧ P.b ≤ 17*P.H ∧
    P.A=P.a+P.b ∧ P.K=64*P.H ∧ P.Z=P.a+8*P.H ∧
    P.T+16*P.H ≤ P.l ∧ P.Z+16*P.H ≤ P.l ∧ P.l+2*P.H ≤ P.E ∧
    P.d+1+P.E+P.l=P.n+P.a := by
  have sm := P.ht
  rw [Nat.add_mul] at sm
  have big := P.hl
  rw [Nat.mul_assoc, Nat.mul_comm P.H P.k] at big
  have := P.hH
  have := P.hm
  exact ⟨P.hH,P.hh,P.hh',P.hv,P.hv',P.ha,P.hb,P.hb',rfl,rfl,rfl,by omega,
    by unfold Z; omega,by unfold E; omega,by unfold E; omega⟩

def cal (q : ℕ) : Prop := q ≤ P.T ∧ ∃ j, q=P.A+j*P.K
def child (q : ℕ) : Prop := ∃ j ≤ P.k, q=P.Z+j*(32*P.H)
def readG (q : ℕ) : Prop := P.child q ∨ q=P.E
def site (q : ℕ) : Prop := P.cal q ∨ P.readG q

lemma child_size {q : ℕ} (hq : P.child q) : P.Z ≤ q ∧ q+16*P.H ≤ P.l := by
  obtain ⟨j,hj,hq⟩ := hq
  have := Nat.mul_le_mul_left (32*P.H) hj
  rw [Nat.mul_comm j] at hq
  have := P.hl
  unfold Z at *
  omega

lemma cal_bound {q : ℕ} (hq : P.cal q) :
    P.A ≤ q ∧ q ≤ P.T ∧ ∃ j ≤ P.k, q=P.A+j*P.K := by
  obtain ⟨qt,j,eq⟩ := hq
  refine ⟨by omega,qt,j,?_,eq⟩
  by_contra! bad
  have sm := P.ht
  rw [Nat.add_mul] at sm
  have lower := Nat.mul_le_mul_right P.H (show P.k+33 ≤ j*64 by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at lower
  unfold K at eq
  have := P.hH
  omega

lemma gap_cal {q z : ℕ} (a : P.cal q) (b : P.cal z) (lt : q < z) : q+P.K ≤ z := by
  obtain ⟨i,rfl⟩ := a.2
  obtain ⟨j,rfl⟩ := b.2
  have h : i+1 ≤ j := by
    by_contra! no
    have := Nat.mul_le_mul_right P.K (show j ≤ i by omega)
    omega
  have := Nat.mul_le_mul_right P.K h
  rw [Nat.succ_mul] at this
  omega

lemma gap_child {q z : ℕ} (a : P.child q) (b : P.child z) (lt : q < z) :
    q+32*P.H ≤ z := by
  obtain ⟨i,_,rfl⟩ := a
  obtain ⟨j,_,rfl⟩ := b
  have h : i+1 ≤ j := by
    by_contra! no
    have := Nat.mul_le_mul_right (32*P.H) (show j ≤ i by omega)
    omega
  have := Nat.mul_le_mul_right (32*P.H) h
  rw [Nat.succ_mul] at this
  omega

lemma apart {q z : ℕ} (a : P.cal q) (b : P.child z) :
    q+8*P.H ≤ z ∨ z+8*P.H ≤ q := by
  obtain ⟨_,i,e⟩ := a
  obtain ⟨j,_,g⟩ := b
  have sz := P.dims
  rw [show i*P.K=(2*i)*(32*P.H) by unfold K; ring] at e
  rcases le_or_gt j (2*i) with h|h
  · have := Nat.mul_le_mul_right (32*P.H) h
    omega
  have := Nat.mul_le_mul_right (32*P.H) (show 2*i+1 ≤ j by omega)
  rw [Nat.succ_mul] at this
  omega

lemma exclusive {q : ℕ} (c : P.cal q) (g : P.readG q) : False := by
  have := P.dims
  have := c.1
  rcases g with g|g
  · have := P.apart c g
    omega
  omega

lemma site_gap {q z : ℕ} (a : P.site q) (b : P.site z) (lt : q < z) :
    q+8*P.H ≤ z := by
  have := P.dims
  rcases a with a|(a|a) <;> rcases b with b|(b|b)
  · have := P.gap_cal a b lt; omega
  · have := P.apart a b; omega
  · have := a.1; omega
  · have := P.apart b a; omega
  · have := P.gap_child a b lt; omega
  · have := P.child_size a; omega
  · have := b.1; omega
  · have := P.child_size b; omega
  · omega

lemma site_low {z : ℕ} (hz : P.site z) : P.Z ≤ z := by
  have := P.dims
  rcases hz with c|(g|g)
  · have := P.cal_bound c; omega
  · exact (P.child_size g).1
  · omega

def hotC (q : ℕ) : Prop := ∃ z, P.cal z ∧ q < z ∧ z < q+P.v
def hotG (q : ℕ) : Prop := ∃ z, P.readG z ∧ q < z ∧ z < q+P.h
noncomputable def write (q u : ℕ) (x : α) :=
  if P.hotC q then max u (P.c x)
  else if P.hotG q then max u (P.g x) else 0

def up (q : ℕ) (B : Bool) (v : ℕ) : State := (P.d+1+q,B,v)
def sink : State := (P.n+1,false,0)

noncomputable def exitAt (u : ℕ) : State :=
  if P.ret u+P.l ≤ P.d then (P.ret u,false,0) else P.sink

noncomputable def high (q : ℕ) (B : Bool) (u : ℕ) (x : α) : State :=
  if q=0 ∧ ¬ (P.R ≤ P.t x ∧ P.t x ≤ P.d) then P.up 0 false 0
  else if P.cal q ∧ P.C (max u (P.c x)) then P.up P.back false 0
  else if q=P.l ∧ B=true then P.up 1 false 0
  else if q=P.E then P.exitAt (max u (P.g x))
  else P.up (q+1) (decide (B=true ∨ P.child q ∧ P.G (max u (P.g x)))) (P.write q u x)

noncomputable def step (p : State) (x : α) : State :=
  if P.n < p.1 then P.sink
  else if p.1 < P.d then
    if P.f p.1 x = p.1+1 then (p.1+1,false,0) else P.sink
  else if p.1=P.d then P.up 0 false 0
  else P.high (p.1-(P.d+1)) p.2.1 p.2.2 x

def lang : Language α := {w : List α | (w.foldl P.step (0,false,0)).1 ≠ P.d}

lemma step_up (q : ℕ) (B : Bool) (v : ℕ) (x : α) (hq : q ≤ P.E) :
    P.step (P.up q B v) x = P.high q B v x := by
  have := P.dims
  simp only [step,up,if_neg (show ¬ P.n < P.d+1+q by omega),
    if_neg (show ¬ P.d+1+q < P.d by omega),if_neg (show P.d+1+q ≠ P.d by omega),
    Nat.add_sub_cancel_left]


def box (z s : ℕ) := Finset.Icc (P.d+1+z+2-s) (P.d+1+z)
def active :=
  ((Finset.range (P.k+1)).biUnion fun j => P.box (P.A+j*P.K) P.v) ∪
  (((Finset.range (P.k+1)).biUnion fun j => P.box (P.Z+j*(32*P.H)) P.h) ∪
  P.box P.E P.h)

lemma active_size : P.active.card ≤ (P.k+2)*(P.h-1)+(P.k+1)*(P.v-1) := by
  have box (z s : ℕ) : (P.box z s).card ≤ s-1 := by
    rw [Plan.box,Nat.card_Icc]
    omega
  have sub (g : ℕ → ℕ) (s : ℕ) :
      ((Finset.range (P.k+1)).biUnion fun j => P.box (g j) s).card ≤ (P.k+1)*(s-1) := by
    simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul
      (Finset.range (P.k+1)) (fun j => P.box (g j) s) (s-1) (fun j _ => box (g j) s)
  unfold active
  apply (Finset.card_union_le _ _).trans
  refine (Nat.add_le_add (sub (fun j => P.A+j*P.K) P.v)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (sub (fun j => P.Z+j*(32*P.H)) P.h) (box P.E P.h)))).trans ?_
  rw [show (P.k+2)*(P.h-1)=(P.k+1)*(P.h-1)+(P.h-1) by ring]
  omega

lemma write_info (q u : ℕ) (x : α) (hu : u ≤ P.L) :
    P.write q u x ≤ P.L ∧ (P.write q u x = 0 ∨ P.d+1+(q+1) ∈ P.active) := by
  unfold write
  split
  next hot =>
    refine ⟨max_le hu (P.hc x),Or.inr (Finset.mem_union_left _ ?_)⟩
    obtain ⟨z,hz,hq,hq'⟩ := hot
    obtain ⟨_,_,j,hj,eq⟩ := P.cal_bound hz
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  split
  next hot =>
    refine ⟨max_le hu (P.hg x),Or.inr (Finset.mem_union_right _ ?_)⟩
    obtain ⟨z,hz,hq,hq'⟩ := hot
    rcases hz with ⟨j,hj,eq⟩|eq
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr (by omega),?_⟩)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  exact ⟨Nat.zero_le _,Or.inl rfl⟩

def shape (s : State) : Prop :=
  s=P.sink ∨ (s.1 ≤ P.d+1+P.E ∧
    (s.2.1 = true → P.d+1+P.Z < s.1 ∧ s.1 ≤ P.d+1+P.l) ∧
    s.2.2 ≤ P.L ∧ (s.2.2=0 ∨ s.1 ∈ P.active))

lemma envelope :
    ∃ Q : Finset State, Q.card ≤ P.n+1 ∧ ∀ s, P.shape s → s ∈ Q := by
  let X := (Finset.range (P.d+1+P.E+1)).image (fun i => (i,false,(0:ℕ)))
  let Y := (Finset.Ioc (P.d+1+P.Z) (P.d+1+P.l)).image (fun i => (i,true,(0:ℕ)))
  let W := P.active ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Ioc 0 P.L)
  refine ⟨insert P.sink (X ∪ Y ∪ W),?_,?_⟩
  · have sz := P.dims
    have x : X.card ≤ P.d+1+P.E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i => (i,false,(0:ℕ))) (s := Finset.range (P.d+1+P.E+1)))
    have y : Y.card ≤ P.l-P.Z := by
      refine Finset.card_image_le.trans ?_
      rw [Nat.card_Ioc]
      omega
    have w : W.card ≤ 8*P.H-1 := by
      simp only [W,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.card_Ioc,Nat.sub_zero]
      rw [Nat.mul_comm]
      have := P.cap
      exact (Nat.mul_le_mul_left (2*P.L) P.active_size).trans (by omega)
    have := Finset.card_union_le X Y
    have := Finset.card_union_le (X ∪ Y) W
    exact (Finset.card_insert_le _ _).trans (by omega)
  · rintro ⟨i,B,v⟩ h
    dsimp only [shape] at h
    rcases h with h|⟨hi,hb,hv,ha⟩
    · rw [h]
      exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    by_cases v0 : v=0
    · subst v
      left
      cases B
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_Ioc.mpr (hb rfl),rfl⟩)
    exact Or.inr (Finset.mem_product.mpr ⟨ha.resolve_left v0,Finset.mem_product.mpr
      ⟨Finset.mem_univ B,Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero v0,hv⟩⟩⟩)

lemma step_shape (s : State) (x : α) (h : P.shape s) : P.shape (P.step s x) := by
  have sz := P.dims
  have base (i : ℕ) (hi : i ≤ P.d+1+P.E) : P.shape (i,false,0) :=
    Or.inr ⟨hi,by simp,Nat.zero_le _,Or.inl rfl⟩
  have upper (q : ℕ) (hq : q ≤ P.E) : P.shape (P.up q false 0) := base _ (by omega)
  have sn : P.shape P.sink := Or.inl rfl
  rcases s with ⟨i,B,v⟩
  by_cases hn : P.n < i
  · simpa only [step,if_pos hn] using sn
  dsimp only [shape] at h
  obtain ⟨hi,hb,hv,_⟩ := h.resolve_left (by
    intro he
    have : i = P.n+1 := (Prod.mk.inj he).1
    omega)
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
  change P.shape (P.step (P.up q B v) x)
  rw [P.step_up _ _ _ _ (by omega)]
  unfold high
  split
  · exact upper _ (Nat.zero_le _)
  split
  · next hot =>
      have := P.cal_bound hot.1
      exact upper _ (by unfold back; omega)
  split
  · exact upper _ (by omega)
  next nojump =>
    split
    · unfold exitAt
      split
      · exact base _ (by omega)
      · exact sn
    refine Or.inr ⟨by simp only [up]; omega,?_,P.write_info q v x hv⟩
    simp only [up,decide_eq_true_eq]
    rintro (hit|⟨child,_⟩)
    · have := hb hit
      have : q ≠ P.l := fun eq => nojump ⟨eq,hit⟩
      omega
    · have := P.child_size child
      omega

lemma step_tracks (s : State) (r : ℕ) (x : α) (h : Span.tracks P.n P.d s.1 r) :
    Span.tracks P.n P.d (P.step s x).1 (P.f r x) := by
  rcases s with ⟨i,B,v⟩
  have sz := P.dims
  have hg := P.hf r x
  have sn : Span.tracks P.n P.d P.sink.1 (P.f r x) := Or.inl (Nat.lt_succ_self _)
  dsimp only [Span.tracks] at h
  dsimp only [step]
  by_cases hn : P.n < i
  · rw [if_pos hn]
    exact sn
  rw [if_neg hn]
  by_cases hl : i < P.d
  · rw [if_pos hl]
    by_cases he : P.f i x=i+1
    · rw [if_pos he]
      change Span.tracks P.n P.d (i+1) (P.f r x)
      unfold Span.tracks
      by_cases hir : i = r
      · subst r
        omega
      · omega
    · rw [if_neg he]
      exact sn
  rw [if_neg hl]
  have hir : i ≤ r := by omega
  have upper (q : ℕ) (b : Bool) (w : ℕ) (hq : P.d+1+q ≤ i+1) :
      Span.tracks P.n P.d (P.up q b w).1 (P.f r x) :=
    Or.inr (Or.inr ⟨by dsimp only [up]; omega,by dsimp only [up]; omega⟩)
  split
  · exact upper _ _ _ (by omega)
  unfold high
  split
  · exact upper _ _ _ (by omega)
  split
  · next hcal =>
      have := P.cal_bound hcal.1
      exact upper _ _ _ (by unfold back; omega)
  split
  · exact upper _ _ _ (by omega)
  split
  · unfold exitAt
    split
    · dsimp only [Span.tracks]
      omega
    · exact sn
  exact upper _ _ _ (by omega)

lemma safe : admissible P.f P.n P.d P.lang := by
  have run (w : List α) : P.shape (w.foldl P.step (0,false,0)) ∧
      Span.tracks P.n P.d (w.foldl P.step (0,false,0)).1 (w.foldl P.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inr ⟨Nat.zero_le _,by simp,Nat.zero_le _,Or.inl rfl⟩,
        Or.inr (Or.inl ⟨Nat.zero_le _,Or.inl rfl⟩)⟩
    | append_singleton w x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact ⟨P.step_shape _ x ih.1,P.step_tracks _ _ x ih.2⟩
  obtain ⟨Q,hcard,hQ⟩ := P.envelope
  let T : State → Language α := fun q => {w : List α | (w.foldl P.step q).1 ≠ P.d}
  have sub : Set.range P.lang.leftQuotient ⊆ T '' (Q : Set State) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v.foldl P.step (0,false,0), hQ _ (run v).1, Language.ext fun w => ?_⟩
    change (w.foldl P.step (v.foldl P.step (0,false,0))).1 ≠ P.d ↔
      ((v++w).foldl P.step (0,false,0)).1 ≠ P.d
    rw [List.foldl_append]
  have fin := Q.finite_toSet.image T
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub), ?_, ?_⟩
  · unfold myhill_nerode_index
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := T) Q.finite_toSet).trans ?_)
    rw [Set.ncard_coe_finset]
    exact hcard
  · intro w hw hw'
    change (w.foldl P.step (0,false,0)).1 ≠ P.d
    have h := (run w).2
    have := P.hd
    unfold Span.tracks at h
    omega


/-- Register values along an uninterrupted traversal at offset m. -/
noncomputable def tape (w : List α) (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun q v => if h : m+q < w.length then P.write q v w[m+q] else 0)

lemma tape_next (w : List α) (m q : ℕ) (h : m+q < w.length) :
    P.tape w m (q+1) = P.write q (P.tape w m q) w[m+q] := by
  change (if h : m+q < w.length then P.write q (P.tape w m q) w[m+q] else 0) = _
  rw [dif_pos h]

lemma write_zero (q u : ℕ) (x : α)
    (clear : ∀ z, P.site z → q < z → q+2*P.H ≤ z) :
    P.write q u x = 0 := by
  have := P.dims
  have noC : ¬ P.hotC q := by
    rintro ⟨z,hz,lo,hi⟩
    have := clear z (Or.inl hz) lo
    omega
  have noG : ¬ P.hotG q := by
    rintro ⟨z,hz,lo,hi⟩
    have := clear z (Or.inr hz) lo
    omega
  rw [write,if_neg noC,if_neg noG]

lemma tape_cold (w : List α) (m i : ℕ)
    (clear : ∀ z, P.site z → i ≤ z → i+2*P.H ≤ z+1) :
    P.tape w m i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : m+i < w.length
    · rw [P.tape_next w m i h]
      exact P.write_zero i _ _ (fun z hz lo => by have := clear z hz lo; omega)
    change (if h : m+i < w.length then P.write i (P.tape w m i) w[m+i] else 0) = 0
    rw [dif_neg h]

lemma close_unique {q z z' : ℕ} (hz : P.site z) (hz' : P.site z')
    (l : q < z) (lo : q < z') (b : z ≤ q+2*P.H) (c : z' ≤ q+2*P.H) :
    z'=z := by
  rcases lt_trichotomy z' z with a|a|a
  · have := P.site_gap hz' hz a
    omega
  · exact a
  · have := P.site_gap hz hz' a
    omega

lemma tape_read (g : α → ℕ) (w : List α) (m z s : ℕ)
    (hs : 1 ≤ s) (sd : s ≤ z) (hw : m+z < w.length)
    (near : ∀ q, q < z → z ≤ q+s → ∀ v x,
      P.write q v x = if z < q+s then max v (g x) else 0) :
    max (P.tape w m z) (g w[m+z]) = viewAt g w (m+z) s := by
  let A := m+z+1-s
  have reg (q : ℕ) (lo : z-s ≤ q) (hi : q ≤ z) :
      P.tape w m q = Phase.accumulation g w A (m+q) ∨ q=z-s := by
    induction q, lo using Nat.le_induction with
    | base => exact Or.inr rfl
    | succ q hq ih =>
      left
      rw [P.tape_next w m q (by omega),near q (by omega) (by omega)]
      by_cases h : z < q+s
      · rw [if_pos h,(ih (by omega)).resolve_right (by omega),← Nat.add_assoc]
        exact Phase.accumulation_next _ _ _ _ (by unfold A; omega) (by omega)
      rw [if_neg h,Phase.accumulation_zero _ _ _ _ (by unfold A; omega)]
  rw [(reg z (by omega) le_rfl).resolve_right (by omega)]
  exact Phase.accumulation_next g w A (m+z) (by unfold A; omega) hw

lemma tape_cal (w : List α) (m z : ℕ) (hz : P.cal z) (hw : m+z < w.length) :
    max (P.tape w m z) (P.c w[m+z]) = viewAt P.c w (m+z) P.v := by
  have sz := P.dims
  have low := P.cal_bound hz
  apply P.tape_read _ w m z _ P.hv (by omega) hw
  intro q l h u x
  have ct : P.hotC q ↔ z < q+P.v := by
    constructor
    · rintro ⟨z',hz',lo,b⟩
      have := P.close_unique (Or.inl hz) (Or.inl hz') l lo (by omega) (by omega)
      omega
    exact fun e => ⟨z,hz,l,e⟩
  have cg : ¬ P.hotG q := by
    rintro ⟨z',hz',lo,b⟩
    have eq := P.close_unique (Or.inl hz) (Or.inr hz') l lo (by omega) (by omega)
    exact P.exclusive hz (eq ▸ hz')
  simp only [write,ct,cg,if_false]

lemma tape_g (w : List α) (m z : ℕ) (hz : P.readG z) (hw : m+z < w.length) :
    max (P.tape w m z) (P.g w[m+z]) = viewAt P.g w (m+z) P.h := by
  have sz := P.dims
  have low := P.site_low (Or.inr hz)
  apply P.tape_read _ w m z _ P.hh (by omega) hw
  intro q l h u x
  have ct : ¬ P.hotC q := by
    rintro ⟨z',hz',lo,b⟩
    have eq := P.close_unique (Or.inr hz) (Or.inl hz') l lo (by omega) (by omega)
    exact P.exclusive (eq ▸ hz') hz
  have cg : P.hotG q ↔ z < q+P.h := by
    constructor
    · rintro ⟨z',hz',lo,b⟩
      have := P.close_unique (Or.inr hz) (Or.inr hz') l lo (by omega) (by omega)
      omega
    exact fun e => ⟨z,hz,l,e⟩
  simp only [write,ct,cg,if_false]

noncomputable def atTime (w : List α) (i : ℕ) := (w.take i).foldl P.step (0,false,0)

lemma next (w : List α) (i : ℕ) (hi : i < w.length) :
    P.atTime w (i+1) = P.step (P.atTime w i) w[i] := by
  simp only [atTime,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

def bad (w : List α) (m z : ℕ) : Prop := P.child z ∧ P.G (viewAt P.g w (m+z) P.h)

lemma sweep (w : List α) (m i j : ℕ) (B : Bool)
    (lo : 0 < i) (ij : i ≤ j) (limit : j ≤ P.E) (len : m+j < w.length)
    (nojump : ∀ q, i ≤ q → q < j → q ≠ P.l)
    (clear : ∀ q, i ≤ q → q < j → P.cal q → ¬ P.C (viewAt P.c w (m+q) P.v))
    (start : P.atTime w (m+i)=P.up i B (P.tape w m i)) :
    ∃ F, P.atTime w (m+j)=P.up j F (P.tape w m j) ∧
      (F=true ↔ B=true ∨ ∃ z, i ≤ z ∧ z < j ∧ P.bad w m z) := by
  induction j, ij using Nat.le_induction with
  | base =>
    refine ⟨B,start,fun e => Or.inl e,?_⟩
    rintro (b|⟨z,h,h',_⟩)
    · exact b
    · omega
  | succ j ij ih =>
    obtain ⟨F,run,flag⟩ := ih (by omega) (by omega)
      (fun q qi qj => nojump q qi (by omega)) (fun q qi qj => clear q qi (by omega))
    have hw : m+j < w.length := by omega
    have noC : ¬ (P.cal j ∧ P.C (max (P.tape w m j) (P.c w[m+j]))) := by
      rintro ⟨cj,h⟩
      rw [P.tape_cal w m j cj hw] at h
      exact clear j ij (by omega) cj h
    have cg : (P.child j ∧ P.G (max (P.tape w m j) (P.g w[m+j]))) ↔ P.bad w m j := by
      by_cases c : P.child j
      · rw [P.tape_g w m j (Or.inl c) hw]
        rfl
      simp only [bad,c,false_and]
    refine ⟨decide (F=true ∨ P.bad w m j),?_,?_⟩
    · rw [← Nat.add_assoc,P.next w _ hw,run,P.step_up _ _ _ _ (by omega)]
      simp only [high,show j≠0 by omega,show j≠P.E by omega,nojump j ij (by omega),
        false_and,if_false,if_neg noC,cg,P.tape_next w m j hw]
    rw [decide_eq_true_eq,flag]
    constructor
    · rintro ((b|⟨z,zi,zj,b⟩)|b)
      · exact Or.inl b
      · exact Or.inr ⟨z,zi,by omega,b⟩
      · exact Or.inr ⟨j,ij,by omega,b⟩
    rintro (b|⟨z,zi,zj,b⟩)
    · exact Or.inl (Or.inl b)
    by_cases eq : z=j
    · exact Or.inr (eq ▸ b)
    exact Or.inl (Or.inr ⟨z,zi,by omega,b⟩)


lemma path (w : List α) (u v : ℕ) (F : ℕ → State)
    (start : P.atTime w u = F u) (uv : u ≤ v) (hw : v ≤ w.length)
    (run : ∀ i, u ≤ i → i < v → ∀ hi : i < w.length, P.step (F i) w[i] = F (i+1)) :
    P.atTime w v = F v := by
  induction v, uv using Nat.le_induction with
  | base => exact start
  | succ v uv ih =>
    rw [P.next w v (by omega),ih (by omega) (fun i lo hi => run i lo (by omega))]
    exact run v uv (by omega) _

lemma release (w : List α) (p : ℕ) (hp : trigger P.t w P.d P.R p)
    (h : ∀ i, ∀ hi : i < w.length, i < P.d → P.f i w[i] = i+1) :
    P.atTime w (p+1) = P.up 1 false 0 := by
  obtain ⟨hl,dp,rl,td,no⟩ := hp
  have sz := P.dims
  have init : P.atTime w P.d = (P.d,false,0) := by
    apply P.path w 0 P.d (fun i => (i,false,0)) rfl (by omega) (by omega)
    intro i _ lt hi
    simp only [step,if_neg (show ¬ P.n < i by omega),if_pos lt,if_pos (h i hi lt)]
  have start : P.atTime w (P.d+1) = P.up 0 false 0 := by
    rw [P.next w P.d (by omega),init]
    simp only [step,if_neg (show ¬ P.n < P.d by omega),if_neg (lt_irrefl _),if_true]
  have gate : P.atTime w p = P.up 0 false 0 := by
    apply P.path w (P.d+1) p (fun _ => P.up 0 false 0) start (by omega) hl.le
    intro i lo hi hi'
    rw [P.step_up _ _ _ _ (by omega)]
    simp only [high,true_and,if_pos (no i hi' lo hi)]
  have nc : ¬ P.cal 0 := fun c => by have := P.cal_bound c; omega
  have ng : ¬ P.child 0 := fun g => by have := P.child_size g; omega
  rw [P.next w _ hl,gate,P.step_up _ _ _ _ (by omega)]
  have cold := P.write_zero 0 0 w[p] (fun z hz _ => by have := P.site_low hz; omega)
  simp [high,rl,td,nc,ng,show 0≠P.E by omega,cold]

lemma warm (w : List α) (p : ℕ) (ha : P.K ≤ P.a)
    (hw : p+P.l < w.length)
    (start : P.atTime w (p+1) = P.up 1 false 0) :
    P.atTime w (p+P.back) = P.up P.back false 0 := by
  have sz := P.dims
  have bk : 1 ≤ P.back ∧ P.back ≤ P.a := by unfold back; omega
  have zero (q : ℕ) (lo : q ≤ P.a) : P.tape w p q=0 :=
    P.tape_cold w p q (fun z hz _ => by have := P.site_low hz; omega)
  obtain ⟨F,endp,flag⟩ := P.sweep w p 1 P.back false (by omega) (by omega) (by omega)
    (by omega) (by intros; omega)
    (by intro q _ lt c; have := P.cal_bound c; omega)
    (by rw [zero 1 (by omega)]; exact start)
  have off : F=false := by
    cases F with
    | false => rfl
    | true =>
      obtain b|⟨z,_,hi,g,_⟩ := flag.mp rfl
      · contradiction
      have := P.child_size g
      omega
  rwa [zero _ bk.2,off] at endp

lemma block (w : List α) (m j : ℕ) (B : Bool) (ha : P.K ≤ P.a)
    (hj : P.A+j*P.K ≤ P.T) (hm : P.back+j*P.K ≤ m)
    (hw : m+P.K ≤ w.length)
    (st : P.atTime w m=P.up (P.back+j*P.K) B 0) :
    P.atTime w (m+P.K) = P.up P.back false 0 ∨
    (¬ P.C (viewAt P.c w (m+P.K-1) P.v) ∧
      ∃ F, P.atTime w (m+P.K) = P.up (P.back+(j+1)*P.K) F 0) := by
  let i := P.back+j*P.K
  let z := P.A+j*P.K
  let u := m-i
  have sz := P.dims
  have bi : 1 ≤ i ∧ i+P.K=z+1 := by unfold i z back; omega
  have um : u+i=m := by unfold u i; omega
  have uz : u+z=m+P.K-1 := by omega
  have hz : P.cal z := ⟨hj,j,rfl⟩
  have zt : z ≤ P.T := hj
  have zero : P.tape w u i = 0 := by
    apply P.tape_cold
    intro q hq iq
    by_cases e : j=0
    · have : i=P.back := by simp [i,e]
      have bk : P.back ≤ P.a := by unfold back; omega
      have := P.site_low hq
      omega
    obtain ⟨j',rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    have ij : i=P.A+j'*P.K+1 := by
      unfold i back
      rw [Nat.succ_mul]
      omega
    have site : P.cal (P.A+j'*P.K) := ⟨by omega,j',rfl⟩
    have := P.site_gap (Or.inl site) hq (by omega)
    omega
  have pre (q : ℕ) (lo : i ≤ q) (hi : q < z) (cq : P.cal q) :
      ¬ P.C (viewAt P.c w (u+q) P.v) := by
    have := P.gap_cal cq hz hi
    omega
  obtain ⟨F,run,_⟩ := P.sweep w u i z B (by omega) (by omega) (by omega) (by omega)
    (by intros; omega) pre (by rw [um,zero]; exact st)
  have hzlen : u+z < w.length := by omega
  have cold : P.write z (P.tape w u z) w[u+z] = 0 :=
    P.write_zero z (P.tape w u z) w[u+z]
      (fun q hq zq => by have := P.site_gap (Or.inl hz) hq zq; omega)
  have ng : ¬ P.child z := fun g => P.exclusive hz (Or.inl g)
  rw [show m+P.K=u+z+1 by omega,P.next w _ hzlen,run,P.step_up _ _ _ _ (by omega)]
  rw [show u+z+1-1=u+z by omega,Nat.succ_mul j P.K,
    show P.back+(j*P.K+P.K)=z+1 by unfold i at bi; omega]
  by_cases on : P.C (viewAt P.c w (u+z) P.v)
  · left
    simp only [high,show z≠0 by omega,false_and,if_false,hz,true_and,P.tape_cal w u z hz hzlen,
      if_pos on]
  refine Or.inr ⟨on,F,?_⟩
  cases F <;> simp [high,show z≠0 by omega,hz,P.tape_cal w u z hz hzlen,
    on,show z≠P.l by omega,show z≠P.E by omega,cold,ng]

lemma approach (w : List α) (p N : ℕ) (ha : P.K ≤ P.a)
    (hT : P.A+N*P.K ≤ P.T) (hw : p+P.T < w.length)
    (st : P.atTime w (p+P.back) = P.up P.back false 0)
    (last : 0 < N → P.C (viewAt P.c w (p+P.A+N*P.K-P.K) P.v)) :
    P.atTime w (p+N*P.K+P.back)=P.up P.back false 0 := by
  have sz := P.dims
  have bs : P.back+P.K=P.A+1 := by unfold back; omega
  have aux (k : ℕ) (hk : k ≤ N) :
      ∃ j ≤ k, ∃ F, (k=N → j=0 ∧ F=false) ∧
        P.atTime w (p+k*P.K+P.back) = P.up (P.back+j*P.K) F 0 := by
    induction k with
    | zero => exact ⟨0,le_rfl,false,fun _ => ⟨rfl,rfl⟩,by simpa using st⟩
    | succ k ih =>
      obtain ⟨j,hj,F,_,old⟩ := ih (by omega)
      have mul := Nat.mul_le_mul_right P.K hj
      have upper := Nat.mul_le_mul_right P.K hk
      rw [Nat.succ_mul] at upper
      have e := P.block w (p+k*P.K+P.back) j F ha (by omega) (by omega) (by omega) old
      rw [Nat.succ_mul,show p+(k*P.K+P.K)+P.back=p+k*P.K+P.back+P.K by omega]
      rcases e with e | ⟨neg,F',e⟩
      · exact ⟨0,Nat.zero_le _,false,fun _ => ⟨rfl,rfl⟩,by simpa using e⟩
      refine ⟨j+1,by omega,F',?_,e⟩
      intro kN
      have eq : N*P.K=k*P.K+P.K := by rw [← kN,Nat.succ_mul]
      apply False.elim
      apply neg
      rw [show p+k*P.K+P.back+P.K-1=p+P.A+N*P.K-P.K by omega]
      exact last (by omega)
  obtain ⟨j,_,F,eq,e⟩ := aux N le_rfl
  simpa only [(eq rfl).1,(eq rfl).2,zero_mul,Nat.add_zero] using e

lemma calibrated (w : List α) (p U : ℕ)
    (align : narrowAligned P.c P.C w p U P.H P.T P.a P.b P.v)
    (hw : U-P.a+P.l < w.length)
    (st : P.atTime w (p+1) = P.up 1 false 0) :
    ∃ i, 1 ≤ i ∧ i ≤ P.a ∧ P.atTime w (U-P.a+i) = P.up i false 0 ∧
      ∀ z, P.cal z → ¬ P.C (viewAt P.c w (U-P.a+z) P.v) := by
  have sz := P.dims
  rcases align with ⟨t0,eq⟩ | ⟨ha,lo,hi,⟨N,eN⟩,last,clear⟩
  · refine ⟨1,le_rfl,P.ha,by rwa [show U-P.a=p by omega],?_⟩
    intro z c
    have := P.cal_bound c
    omega
  have Ndef : U=p+P.a+N*P.K := by
    rw [show P.K=64*P.H by rfl,Nat.mul_comm N]
    omega
  have hT : P.A+N*P.K ≤ P.T := by omega
  have init := P.warm w p (by omega) (by omega) st
  have reach := P.approach w p N (by omega) hT (by omega) init (by
    intro npos
    have : P.K ≤ N*P.K := by
      simpa only [one_mul] using Nat.mul_le_mul_right P.K (show 1 ≤ N from npos)
    rw [show p+P.A+N*P.K-P.K=U+P.b-64*P.H by omega]
    exact last (by omega))
  rw [show p+N*P.K=U-P.a by omega] at reach
  refine ⟨P.back,by unfold back; omega,by unfold back; omega,reach,?_⟩
  rintro z ⟨zt,j,eq⟩
  rw [show U-P.a+z=U+P.b+j*(64*P.H) by rw [← show P.K=64*P.H by rfl]; omega]
  exact clear j (by rw [← show P.K=64*P.H by rfl]; omega)


lemma post (w : List α) (e r D y : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ y) (hy : y ≤ P.d)
    (st : P.atTime w (P.n+D+(y-r)+1)=(y,false,0)) : w ∉ P.lang := by
  have hd := P.hd
  have hl := h.len
  have he := h.eqn
  let a := P.n+D+(y-r)+1
  have al : a ≤ w.length := by unfold a; omega
  have tail : P.atTime w w.length = (P.d+w.length-w.length,false,0) := by
    apply P.path w a w.length (fun i => (P.d+i-w.length,false,0))
      (by rw [show P.d+a-w.length=y by unfold a; omega]; exact st) al le_rfl
    intro i ha hi hi'
    have tlo := h.tail i hi' (by unfold a at ha; omega)
    have unit := h.ht w[i] (P.d+i-w.length) (by omega) (by omega)
    simp only [step, if_neg (show ¬ P.n < P.d+i-w.length by omega),
      if_pos (show P.d+i-w.length < P.d by omega), if_pos unit,
      show P.d+(i+1)-w.length=P.d+i-w.length+1 by omega]
  rw [atTime,List.take_length,Nat.add_sub_cancel] at tail
  change ¬ (w.foldl P.step (0,false,0)).1 ≠ P.d
  rw [tail]
  simp

lemma through (w : List α) (m i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ P.a)
    (hw : m+P.l < w.length) (st : P.atTime w (m+i)=P.up i false 0)
    (clear : ∀ z, P.cal z → ¬ P.C (viewAt P.c w (m+z) P.v)) :
    ∃ F, P.atTime w (m+P.l) = P.up P.l F (P.tape w m P.l) ∧
      (F=true ↔ ∃ j ≤ P.k, P.G (viewAt P.g w (m+P.Z+j*(32*P.H)) P.h)) := by
  have sz := P.dims
  have z0 : P.tape w m i = 0 := P.tape_cold _ _ _ (fun z hz _ => by
    have := P.site_low hz; omega)
  obtain ⟨F,endp,flag⟩ := P.sweep w m i P.l false hi (by omega) (by omega) hw
    (by intros; omega) (fun z _ _ => clear z) (by rw [z0]; exact st)
  refine ⟨F,endp,flag.trans ⟨?_,?_⟩⟩
  · rintro (h|⟨z,_,_,⟨j,hj,rfl⟩,g⟩)
    · contradiction
    exact ⟨j,hj,by rw [Nat.add_assoc]; exact g⟩
  rintro ⟨j,hj,g⟩
  have c : P.child (P.Z+j*(32*P.H)) := ⟨j,hj,rfl⟩
  have := P.child_size c
  exact Or.inr ⟨P.Z+j*(32*P.H),by omega,by omega,c,by rw [← Nat.add_assoc]; exact g⟩

lemma finish (w : List α) (m : ℕ) (hw : m+P.E < w.length)
    (st : P.atTime w (m+P.l)=P.up P.l false (P.tape w m P.l)) :
    P.atTime w (m+P.E+1)=P.exitAt (viewAt P.g w (m+P.E) P.h) := by
  have sz := P.dims
  have nc (q : ℕ) (h : P.l ≤ q) : ¬ P.cal q := fun c => by have := c.1; omega
  have ng : ¬ P.child P.l := fun g => by have := P.child_size g; omega
  have more : P.atTime w (m+(P.l+1))=P.up (P.l+1) false (P.tape w m (P.l+1)) := by
    rw [← Nat.add_assoc,P.next w _ (by omega),st,P.step_up _ _ _ _ (by omega)]
    simp [high,nc _ le_rfl,ng,show P.l≠0 by omega,show P.l≠P.E by omega,
      P.tape_next w m P.l (by omega)]
  obtain ⟨F,endp,_⟩ := P.sweep w m (P.l+1) P.E false (by omega) (by omega) le_rfl hw
    (by intros; omega) (by intro q lo _ c; exact False.elim (nc q (by omega) c)) more
  rw [P.next w _ hw,endp,P.step_up _ _ _ _ le_rfl]
  simp only [high,show P.E≠0 by omega,nc P.E (by omega),show P.E≠P.l by omega,
    false_and,if_false,if_true,P.tape_g w m P.E (Or.inr rfl) hw]

lemma reject (w : List α) (e r D y p : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ y) (hy : y+P.l ≤ P.d) (hp : trigger P.t w P.d P.R p)
    (al : narrowAligned P.c P.C w p (e+1+y) P.H P.T P.a P.b P.v)
    (ret : P.ret (viewAt P.g w (P.n+D+(y-r)) P.h)=y)
    (hit : ∃ j ≤ P.k, P.G (viewAt P.g w (e+1+y+8*P.H+j*(32*P.H)) P.h))
    (good : ∀ j ≤ P.k, ¬ P.G (viewAt P.g w (e+1+y+P.l+8*P.H+j*(32*P.H)) P.h))
    (fine : ∀ j, P.a+P.b+j*(64*P.H) ≤ P.T →
      ¬ P.C (viewAt P.c w (e+1+y+P.l+P.b+j*(64*P.H)) P.v)) : w ∉ P.lang := by
  have sz := P.dims
  have len := h.len
  have eqn := h.eqn
  have lo : p+P.a ≤ e+1+y := al.elim (fun q => q.2.le) (fun q => q.2.1)
  let m := e+1+y-P.a
  have hm : m+P.a=e+1+y := by unfold m; omega
  have hz : m+P.Z=e+1+y+8*P.H := by omega
  have he : m+P.l+P.E=P.n+D+(y-r) := by omega
  have endok : m+P.l+P.E < w.length := by omega
  obtain ⟨i,hi,hi',st,clear⟩ := P.calibrated w p (e+1+y) al
    (by change m+P.l < w.length; omega) (P.release w p hp h.pre)
  obtain ⟨F,run,flag⟩ := P.through w m i hi hi' (by omega) st clear
  have yes : F=true := flag.mpr (by rw [hz]; exact hit)
  have jumped : P.atTime w (m+P.l+1)=P.up 1 false 0 := by
    have nc : ¬ P.cal P.l := fun c => by have := c.1; omega
    rw [P.next w _ (by omega),run,P.step_up _ _ _ _ (by omega)]
    simp only [high,show P.l≠0 by omega,nc,false_and,if_false,yes,and_self,if_true]
  have cal : ∀ z, P.cal z → ¬ P.C (viewAt P.c w (m+P.l+z) P.v) := by
    rintro z ⟨zt,j,rfl⟩
    unfold A K at *
    rw [show m+P.l+(P.a+P.b+j*(64*P.H))=e+1+y+P.l+P.b+j*(64*P.H) by omega]
    exact fine j zt
  obtain ⟨B,endp,second⟩ := P.through w (m+P.l) 1 le_rfl P.ha (by omega) jumped cal
  have off : B=false := by
    cases B with
    | false => rfl
    | true =>
      obtain ⟨j,hj,v⟩ := second.mp rfl
      rw [show m+P.l+P.Z=e+1+y+P.l+8*P.H by omega] at v
      exact False.elim (good j hj v)
  rw [off] at endp
  have final := P.finish w (m+P.l) endok endp
  rw [he,exitAt,ret,if_pos hy] at final
  exact P.post w e r D y h hry (by omega) final

end Plan
end GateWidth.Narrow

theorem op_3013_narrow_lattice_gate {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :
    GateWidth.NarrowRule f t n d := by
  intro R H h v k L T a b l g c G C ret hd hf hg hc hH hh hh' hv hv' ha ha' hb hb' ht hl hm cap
  let P : GateWidth.Narrow.Plan α :=
    ⟨f,t,n,d,R,H,h,v,k,L,T,a,b,l,g,c,G,C,ret,hd,hf,hg,hc,hH,hh,hh',hv,hv',ha,ha',hb,hb',
      ht,hl,hm,cap⟩
  exact ⟨P.lang,P.safe,P.reject⟩
