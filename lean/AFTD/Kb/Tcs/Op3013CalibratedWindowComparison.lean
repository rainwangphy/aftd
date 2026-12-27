import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013WindowWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_calibrated_window_comparison

Topic: automata   Node: 7ceaa79d747a

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Theorem 4.1 and Section 5. Phase calibration for reducing the two-scale bound to a single logarithm. Coordinates and timing are described in the campaign scales.md.

For an advancing counter and letter labels, the calibrated comparison rule holds. Fix an initial threshold, a periodic family of calibration sites, a longer comparison jump and a return computed from a bounded window maximum, subject to the spacing and state budget in the rule. One admissible factor excludes every prepared word with a first trigger and calibration witnesses whose comparison changes in the indicated direction and whose return reaches the certified suffix.
-/

namespace GateWidth
variable {α : Type}

def viewAt (b : α → ℕ) (w : List α) (z H : ℕ) :=
  (Finset.Ico (z+1-H) (z+1)).sup (fun i => if h : i < w.length then b w[i] else 0)

def trigger (t : α → ℕ) (w : List α) (d R p : ℕ) : Prop :=
  ∃ hp : p < w.length, d < p ∧ R ≤ t w[p] ∧ t w[p] ≤ d ∧
    ∀ i, ∀ hi : i < w.length, d < i → i < p → ¬(R ≤ t w[i] ∧ t w[i] ≤ d)

def aligned (c : α → ℕ) (C : ℕ → Prop) (w : List α) (p U H T a b : ℕ) : Prop :=
  (T = 0 ∧ p+a=U) ∨
    (64*H ≤ a ∧ p+a ≤ U ∧ U ≤ p+T-b ∧ 64*H ∣ U-(p+a) ∧
      (p+a < U → C (viewAt c w (U+b-64*H) (2*H))) ∧
      ∀ j, a+b+j*(64*H) ≤ T → ¬ C (viewAt c w (U+b+j*(64*H)) (2*H)))

def PhaseRule (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : Prop :=
  ∀ (R H L T a b s l : ℕ) (g c : α → ℕ) (G C : ℕ → Prop) (ret : ℕ → ℕ),
    d < n → (∀ q x, q+1 ≤ f q x) → (∀ x, g x ≤ L) → (∀ x, c x ≤ L) →
    1 ≤ H → 1 ≤ a → a ≤ 128*H → 16*H ≤ b → b ≤ 17*H →
    a + 1 + (T+4*H)*L ≤ l → 256*H ≤ l → l+T+4*H ≤ s →
    d+1+s+l ≤ n → (d+1+s+l+H ≤ n ∨ d+1+s+l = n) →
    ∃ K, admissible f n d K ∧ ∀ (w : List α) (e r D y p : ℕ),
      Ready f t w n d e r D → r ≤ y → y+l ≤ d → trigger t w d R p →
      aligned c C w p (e+1+y) H T a b →
      ret (viewAt g w (n+D+(y-r)) H) = y →
      G (viewAt g w (e+1+y+s) H) → ¬ G (viewAt g w (e+1+y+(s+l)) H) → w ∉ K

end GateWidth

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace GateWidth
namespace Phase
variable {α : Type}

/-- Positions in the upper part are numbered from zero, corresponding to d+1. -/
structure Plan (α : Type) where
  f : ℕ → α → ℕ
  t : α → ℕ
  n : ℕ
  d : ℕ
  R : ℕ
  H : ℕ
  L : ℕ
  T : ℕ
  a : ℕ
  b : ℕ
  s : ℕ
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
  hh : 1 ≤ H
  ha : 1 ≤ a
  ha' : a ≤ 128*H
  hb : 16*H ≤ b
  hb' : b ≤ 17*H
  cap : a+1+(T+4*H)*L ≤ l
  hl : 256*H ≤ l
  hs : l+T+4*H ≤ s
  hm : d+1+s+l ≤ n
  gap : d+1+s+l+H ≤ n ∨ d+1+s+l = n

namespace Plan
variable (P : Plan α)

def K := 64*P.H
def A := P.a+P.b
def Z := P.a+P.s
def E := P.n-(P.d+1+P.l)+P.a
def start := P.A+1-P.K
def up (q v : ℕ) := (P.d+1+q,v)
def sink := (P.n+1,(0:ℕ))

lemma bounds :
    1 ≤ P.H ∧ P.K=64*P.H ∧ 1 ≤ P.A ∧ P.start ≤ P.A ∧
    P.T+4*P.H+P.l ≤ P.Z ∧ P.Z ≤ P.E ∧
    (P.Z+P.H ≤ P.E ∨ P.Z=P.E) ∧ P.d+1+P.E+P.l=P.n+P.a ∧
    P.a+1+(P.T+4*P.H)*P.L ≤ P.l ∧ 256*P.H ≤ P.l := by
  have := P.hh
  have := P.ha
  have := P.hb
  have := P.hl
  have := P.hs
  have := P.hm
  have := P.cap
  have := P.gap
  refine ⟨P.hh,rfl,?_,?_,?_,?_,?_,?_,P.cap,P.hl⟩ <;> simp only [K,A,start,Z,E] <;> omega

def site (q : ℕ) := q ≤ P.T ∧ ∃ j, q=P.A+j*P.K
def hotC (q : ℕ) := ∃ z, P.site z ∧ q < z ∧ z < q+2*P.H
def hotG (q : ℕ) :=
  (q < P.Z ∧ P.Z < q+P.H) ∨ (q < P.E ∧ P.E < q+P.H)

noncomputable def normal (q v : ℕ) (x : α) : ℕ × ℕ := by
  classical
  exact P.up (q+1) (if P.hotC q then max v (P.c x)
    else if P.hotG q then max v (P.g x) else 0)

noncomputable def exitAt (v : ℕ) : ℕ × ℕ :=
  if P.ret v + P.l ≤ P.d then (P.ret v,0) else P.sink

noncomputable def high (q v : ℕ) (x : α) : ℕ × ℕ := by
  classical
  exact if q=0 ∧ ¬ (P.R ≤ P.t x ∧ P.t x ≤ P.d) then P.up q v
    else if P.site q ∧ P.C (max v (P.c x)) then P.up P.start 0
    else if q=P.Z ∧ P.G (max v (P.g x)) then P.up (q+1-P.l) 0
    else if q=P.E then P.exitAt (max v (P.g x))
    else P.normal q v x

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
  p = P.sink ∨ (p.1 ≤ P.d+1+P.E ∧ (p.2=0 ∨
    ((P.d+2 ≤ p.1 ∧ p.1 ≤ P.d+1+P.T ∨
      P.d+1+P.Z+2-P.H ≤ p.1 ∧ p.1 ≤ P.d+1+P.Z ∨
      P.d+1+P.E+2-P.H ≤ p.1 ∧ p.1 ≤ P.d+1+P.E) ∧ p.2 ≤ P.L)))

lemma envelope :
    ∃ Q : Finset (ℕ × ℕ), Q.card ≤ P.n+1 ∧ ∀ q, P.shape q → q ∈ Q := by
  have sz := P.bounds
  let B := (Finset.range (P.d+1+P.E+1)).image (fun i => (i,(0:ℕ)))
  let I := Finset.Icc (P.d+2) (P.d+1+P.T)
  let U (z : ℕ) := Finset.Icc (P.d+1+z+2-P.H) (P.d+1+z)
  let W := I ∪ (U P.Z ∪ U P.E)
  let X := W ×ˢ Finset.Ioc 0 P.L
  refine ⟨insert P.sink (B ∪ X), ?_, ?_⟩
  · have b : B.card ≤ P.d+1+P.E+1 := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (f := fun i : ℕ => (i,(0:ℕ))) (s := Finset.range (P.d+1+P.E+1)))
    have wi : I.card ≤ P.T := by simp only [I,Nat.card_Icc]; omega
    have wu (z) : (U z).card ≤ 2*P.H := by simp only [U,Nat.card_Icc]; omega
    have w : W.card ≤ P.T+4*P.H :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add wi
        ((Finset.card_union_le _ _).trans ((Nat.add_le_add (wu P.Z) (wu P.E)).trans (by omega))))
    have x : X.card ≤ (P.T+4*P.H)*P.L := by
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
    right
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_Ioc.mpr ⟨by omega,vl⟩⟩
    simpa only [W,I,U,Finset.mem_union,Finset.mem_Icc] using hw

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
  · next hcal =>
      have := hcal.1.1
      obtain ⟨j,hj⟩ := hcal.1.2
      exact upper _ (by omega)
  split
  · exact upper _ (by omega)
  split
  · unfold exitAt
    split
    · exact base _ (by omega)
    · exact sn
  unfold normal
  split
  · next hhot =>
      obtain ⟨z,hz,ql,_⟩ := hhot
      have := hz.1
      exact Or.inr ⟨by simp only [up]; omega,Or.inr
        ⟨Or.inl ⟨by simp only [up]; omega,by simp only [up]; omega⟩,max_le hv (P.hc x)⟩⟩
  split
  · next hhot =>
      refine Or.inr ⟨by simp only [up]; omega,Or.inr ⟨Or.inr ?_,max_le hv (P.hg x)⟩⟩
      dsimp only [up]
      unfold hotG at hhot
      omega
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
  · next hcal =>
      obtain ⟨j,hj⟩ := hcal.1.2
      exact upper _ _ (by omega)
  split
  · exact upper _ _ (by omega)
  split
  · unfold exitAt
    split
    · dsimp only [tracks]
      omega
    · exact sn
  unfold normal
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
    have := P.hd
    unfold tracks at h
    omega

end Plan
end Phase
end GateWidth

namespace GateWidth.Phase
open scoped Classical

variable {α : Type}

def accumulation (g : α → ℕ) (w : List α) (A i : ℕ) :=
  (Finset.Ico A i).sup fun j => if hj : j < w.length then g w[j] else 0

lemma accumulation_zero (g : α → ℕ) (w : List α) (A i : ℕ) (h : i ≤ A) :
    accumulation g w A i = 0 := by
  simp [accumulation,Finset.Ico_eq_empty_of_le h]

lemma accumulation_next (g : α → ℕ) (w : List α) (A i : ℕ) (h : A ≤ i)
    (hi : i < w.length) :
    max (accumulation g w A i) (g w[i]) = accumulation g w A (i+1) := by
  simp only [accumulation,← Finset.insert_Ico_right_eq_Ico_add_one h,Finset.sup_insert,
    dif_pos hi]
  exact max_comm _ _

namespace Plan
variable (P : Plan α)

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
  have hd := P.hd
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

lemma site_gap {q z : ℕ} (a : P.site q) (b : P.site z) (lt : q < z) :
    q+P.K ≤ z := by
  obtain ⟨i,rfl⟩ := a.2
  obtain ⟨j,rfl⟩ := b.2
  have h : i+1 ≤ j := by
    by_contra! no
    have := Nat.mul_le_mul_right P.K (show j ≤ i by omega)
    omega
  have := Nat.mul_le_mul_right P.K h
  rw [Nat.succ_mul] at this
  omega

lemma cal_hot (q z : ℕ) (hz : P.site z) (l : q < z) (k : z < q+P.K) :
    P.hotC q ↔ z < q+2*P.H := by
  have bounds := P.bounds
  constructor
  · rintro ⟨y,hy,hq,j⟩
    rcases lt_trichotomy y z with h|h|h
    · have := P.site_gap hy hz h
      omega
    · omega
    · have := P.site_gap hz hy h
      omega
  exact fun h => ⟨z,hz,l,h⟩

lemma cal_scan (w : List α) (m i z : ℕ) (hz : P.site z)
    (iz : i+P.K=z+1) (hi : 0 < i) (hw : m+z < w.length)
    (start : P.atTime w (m+i)=P.up i 0) :
    P.atTime w (m+z+1) =
      (if P.C (viewAt P.c w (m+z) (2*P.H)) then P.up P.start 0 else P.up (z+1) 0) := by
  classical
  have sz := P.bounds
  have ht := hz.1
  have small (q : ℕ) (h : q ≤ z) : ¬ P.hotG q := by unfold hotG; omega
  have walk (q : ℕ) (lb : i ≤ q) (ub : q < z) (hq : m+q < w.length) (v : ℕ) :
      P.step (P.up q v) w[m+q] =
        P.up (q+1) (if z < q+2*P.H then max v (P.c w[m+q]) else 0) := by
    have no : ¬ P.site q := fun e => by have := P.site_gap e hz ub; omega
    rw [P.step_up _ _ _ (by omega)]
    simp only [high,show q≠0 by omega,no,show q≠P.Z by omega,show q≠P.E by omega,
      false_and,if_false,normal,P.cal_hot q z hz ub (by omega),small q ub.le]
  obtain ⟨v,atZ,eq⟩ := P.scan P.c w m i z (2*P.H) (by omega) (by omega) hw start walk
  have cold : ¬ P.hotC z := by
    rintro ⟨r,hr,l,h⟩
    have := P.site_gap hz hr l
    omega
  rw [P.next w _ hw,atZ,P.step_up _ _ _ (by omega)]
  simp only [high,show z≠0 by omega,hz,eq,show z≠P.Z by omega, show z≠P.E by omega,
    false_and,if_false,true_and,normal,cold,small z le_rfl]

end Plan
end GateWidth.Phase

namespace GateWidth.Phase.Plan
open scoped Classical
variable {α : Type} (P : Plan α)

/-- Traverse the short prefix of the upper counter before its first
calibration block. -/
lemma warm (w : List α) (p : ℕ) (hp : trigger P.t w P.d P.R p)
    (st : P.atTime w p = P.up 0 0) (hA : P.A ≤ P.T)
    (ha : P.K ≤ P.a) (hw : p+P.T < w.length) :
    P.atTime w (p+P.start) = P.up P.start 0 := by
  have sz := P.bounds
  have bs : P.start+P.K=P.A+1 := by unfold start A; omega
  refine P.count w p 0 P.start (fun _ => 0) st (Nat.zero_le _) (by omega) ?_
  intro q _ hq hqw
  have no : ¬ P.site q := by
    rintro ⟨_,j,h⟩
    omega
  have cold : ¬ P.hotC q := by
    rintro ⟨z,⟨_,j,h⟩,_,hu⟩
    omega
  have low : ¬ P.hotG q := by unfold hotG; omega
  rw [P.step_up _ _ _ (by omega)]
  simp only [high,if_neg (P.release w p hp q hqw),no,show q ≠ P.Z by omega,
    show q ≠ P.E by omega,false_and,if_false,normal,cold,low]

/-- A block always consumes exactly K letters. A correction returns to the
first block; otherwise the counter enters the next one. -/
lemma block (w : List α) (m j : ℕ) (ha : P.K ≤ P.a)
    (hj : P.A+j*P.K ≤ P.T) (hm : P.start+j*P.K ≤ m)
    (hw : m+P.K ≤ w.length)
    (st : P.atTime w m=P.up (P.start+j*P.K) 0) :
    P.atTime w (m+P.K) =
      (if P.C (viewAt P.c w (m+P.K-1) (2*P.H)) then P.up P.start 0
       else P.up (P.start+(j+1)*P.K) 0) := by
  have sz := P.bounds
  have bs : P.start+P.K=P.A+1 := by unfold start A; omega
  have pos : 0 < P.start := by unfold A at bs; omega
  let u := m-(P.start+j*P.K)
  have um : u+(P.start+j*P.K) = m := by unfold u; omega
  have hn : u+(P.A+j*P.K) = m+P.K-1 := by omega
  have test : P.site (P.A+j*P.K) := ⟨hj,j,rfl⟩
  have e := P.cal_scan w u (P.start+j*P.K) (P.A+j*P.K) test (by omega) (by omega)
    (by omega) (by rwa [um])
  rw [hn,show m+P.K-1+1=m+P.K by omega] at e
  rw [Nat.succ_mul j P.K,show P.start+(j*P.K+P.K)=P.A+j*P.K+1 by omega]
  exact e

/-- The reading at the last negative lattice point forces a correction.
Earlier corrections can change the block number but preserve the phase. -/
lemma approach (w : List α) (p N : ℕ) (ha : P.K ≤ P.a)
    (hT : P.A+N*P.K ≤ P.T) (hw : p+P.T < w.length)
    (st : P.atTime w (p+P.start) = P.up P.start 0)
    (last : 0 < N → P.C (viewAt P.c w (p+P.A+N*P.K-P.K) (2*P.H))) :
    P.atTime w (p+N*P.K+P.start)=P.up P.start 0 := by
  have sz := P.bounds
  have bs : P.start+P.K=P.A+1 := by unfold start A; omega
  have aux (k : ℕ) (hk : k ≤ N) :
      ∃ j ≤ k, (k=N → j=0) ∧
        P.atTime w (p+k*P.K+P.start) = P.up (P.start+j*P.K) 0 := by
    induction k with
    | zero => exact ⟨0,le_rfl,fun _ => rfl,by simpa using st⟩
    | succ k ih =>
      obtain ⟨j,hj,_,old⟩ := ih (by omega)
      have mul := Nat.mul_le_mul_right P.K hj
      have upper := Nat.mul_le_mul_right P.K hk
      rw [Nat.succ_mul] at upper
      have e := P.block w (p+k*P.K+P.start) j ha (by omega) (by omega) (by omega) old
      rw [Nat.succ_mul,show p+(k*P.K+P.K)+P.start=p+k*P.K+P.start+P.K by omega]
      split at e
      · exact ⟨0,Nat.zero_le _, fun _ => rfl, by simpa using e⟩
      · next neg =>
          refine ⟨j+1,by omega,?_,e⟩
          intro kN
          have eq : N*P.K=k*P.K+P.K := by rw [← kN,Nat.succ_mul]
          apply False.elim
          apply neg
          rw [show p+k*P.K+P.start+P.K-1=p+P.A+N*P.K-P.K by omega]
          exact last (by omega)
  obtain ⟨j,_,eq,e⟩ := aux N le_rfl
  simpa only [eq rfl,zero_mul,Nat.add_zero] using e

/-- Starting at the target phase, no further calibration can fire. -/
lemma depart (w : List α) (u : ℕ) (ha : P.K ≤ P.a)
    (hT : P.A ≤ P.T) (hw : u+P.T < w.length)
    (st : P.atTime w (u+P.start) = P.up P.start 0)
    (clear : ∀ j, P.A+j*P.K ≤ P.T →
      ¬ P.C (viewAt P.c w (u+P.A+j*P.K) (2*P.H))) :
    ∃ i, 0 < i ∧ i ≤ P.T+1 ∧ P.atTime w (u+i) = P.up i 0 ∧
      ∀ z, i ≤ z → ¬ P.site z := by
  have sz := P.bounds
  have bs : P.start+P.K=P.A+1 := by unfold start A; omega
  have pos : 0 < P.start := by unfold A at bs; omega
  have reach (j : ℕ) (hj : P.start+j*P.K ≤ P.T+1) :
      P.atTime w (u+(P.start+j*P.K)) = P.up (P.start+j*P.K) 0 := by
    induction j with
    | zero => simpa using st
    | succ j ih =>
      rw [Nat.succ_mul] at hj ⊢
      have e := P.block w (u+(P.start+j*P.K)) j ha (by omega) (by omega)
        (by omega) (ih (by omega))
      rw [show u+(P.start+j*P.K)+P.K-1=u+P.A+j*P.K by omega,
        if_neg (clear j (by omega)),Nat.succ_mul] at e
      rwa [show u+(P.start+(j*P.K+P.K))=u+(P.start+j*P.K)+P.K by omega]
  let m := (P.T-P.A)/P.K
  have last : P.A+m*P.K ≤ P.T := by
    have := Nat.div_mul_le_self (P.T-P.A) P.K
    unfold m
    omega
  let i := P.start+(m+1)*P.K
  have eq : i=P.A+m*P.K+1 := by unfold i; rw [Nat.succ_mul]; omega
  refine ⟨i,by omega,by omega,reach (m+1) (by change i ≤ P.T+1; omega),?_⟩
  rintro z hiz ⟨le,j,hj⟩
  have lm : j ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < P.K)).mpr (by omega)
  have := Nat.mul_le_mul_right P.K lm
  omega

lemma calibrated (w : List α) (p U : ℕ) (hp : trigger P.t w P.d P.R p)
    (align : aligned P.c P.C w p U P.H P.T P.a P.b)
    (hw : U-P.a+P.T < w.length)
    (st : P.atTime w p = P.up 0 0) :
    ∃ i ≤ P.T+1, P.atTime w (U-P.a+i) = P.up i 0 ∧
      (i=0 → U-P.a=p) ∧ ∀ z, i ≤ z → ¬ P.site z := by
  have sz := P.bounds
  rcases align with ⟨t0,hp'⟩ | ⟨ha,lo,hi,⟨N,eN⟩,last,clear⟩
  · refine ⟨0,by omega,by rwa [show U-P.a+0=p by omega],by omega,?_⟩
    rintro z _ ⟨le,j,eq⟩
    omega
  have hA : P.A=P.a+P.b := rfl
  have hK : P.K=64*P.H := rfl
  have Ndef : U=p+P.a+N*P.K := by
    rw [hK,Nat.mul_comm N]
    omega
  have hT : P.A+N*P.K ≤ P.T := by omega
  have init := P.warm w p hp st (by omega) (by omega) (by omega)
  have reach := P.approach w p N (by omega) hT (by omega) init (by
    intro npos
    have : P.K ≤ N*P.K := by
      simpa only [one_mul] using Nat.mul_le_mul_right P.K (show 1 ≤ N from npos)
    rw [show p+P.A+N*P.K-P.K=U+P.b-64*P.H by omega]
    exact last (by omega))
  rw [show p+N*P.K=U-P.a by omega] at reach
  obtain ⟨i,ip,it,run,no⟩ := P.depart w (U-P.a) (by omega) (by omega) hw reach (by
    intro j hj
    rw [show U-P.a+P.A=U+P.b by omega,hK]
    exact clear j hj)
  exact ⟨i,it,run,by omega,no⟩

end GateWidth.Phase.Plan

namespace GateWidth.Phase.Plan
open scoped Classical
variable {α : Type} (P : Plan α)

lemma probe (w : List α) (m i : ℕ) (hi : i+P.H ≤ P.Z+1)
    (no : ∀ z, i ≤ z → ¬ P.site z) (hw : m+P.Z < w.length)
    (fire : i=0 → trigger P.t w P.d P.R m)
    (st : P.atTime w (m+i) = P.up i 0) :
    P.atTime w (m+P.Z+1) =
      (if P.G (viewAt P.g w (m+P.Z) P.H) then P.up (P.Z+1-P.l) 0
       else if P.Z=P.E then P.exitAt (viewAt P.g w (m+P.Z) P.H)
       else P.up (P.Z+1) 0) := by
  have sz := P.bounds
  have cold (q : ℕ) (lb : i ≤ q) : ¬ P.hotC q := by
    rintro ⟨z,hz,hq,_⟩
    exact no z (by omega) hz
  have walk (q : ℕ) (lb : i ≤ q) (ub : q < P.Z) (hq : m+q < w.length) (v : ℕ) :
      P.step (P.up q v) w[m+q] =
        P.up (q+1) (if P.Z < q+P.H then max v (P.g w[m+q]) else 0) := by
    have nowait : ¬ (q=0 ∧ ¬ (P.R ≤ P.t w[m+q] ∧ P.t w[m+q] ≤ P.d)) := by
      intro e
      exact P.release w m (fire (by omega)) q hq e
    have hot : P.hotG q ↔ P.Z < q+P.H := by unfold hotG; omega
    rw [P.step_up _ _ _ (by omega)]
    simp only [high,if_neg nowait,no q lb,show q≠P.Z by omega,show q≠P.E by omega,
      false_and,if_false,normal,cold q lb,hot]
  obtain ⟨v,reach,eq⟩ := P.scan P.g w m i P.Z P.H (by omega) hi hw st walk
  have past : ¬ P.hotG P.Z := by unfold hotG; omega
  rw [P.next w _ hw,reach,P.step_up _ _ _ (by omega)]
  simp only [high,show P.Z≠0 by omega,no P.Z (by omega),eq,false_and,if_false,true_and,
    normal,cold P.Z (by omega),past]

lemma finish (w : List α) (m : ℕ) (hw : m+P.E < w.length)
    (st : P.atTime w (m+P.Z+1) =
      (if P.Z=P.E then P.exitAt (viewAt P.g w (m+P.Z) P.H) else P.up (P.Z+1) 0)) :
    P.atTime w (m+P.E+1) = P.exitAt (viewAt P.g w (m+P.E) P.H) := by
  have sz := P.bounds
  by_cases same : P.Z=P.E
  · simpa only [same,if_true] using st
  rw [if_neg same, Nat.add_assoc] at st
  have no (q : ℕ) (hq : P.Z < q) : ¬ P.site q := fun a => by
    have := a.1
    omega
  have walk (q : ℕ) (lb : P.Z+1 ≤ q) (ub : q < P.E) (hq : m+q < w.length) (v : ℕ) :
      P.step (P.up q v) w[m+q] =
        P.up (q+1) (if P.E < q+P.H then max v (P.g w[m+q]) else 0) := by
    have cold : ¬ P.hotC q := by
      rintro ⟨z,hz,hq',_⟩
      exact no z (by omega) hz
    have hot : P.hotG q ↔ P.E < q+P.H := by unfold hotG; omega
    rw [P.step_up _ _ _ (by omega)]
    simp only [high,show q≠0 by omega,no q lb,show q≠P.Z by omega,show q≠P.E by omega,
      false_and,if_false,normal,cold,hot]
  obtain ⟨v,reach,eq⟩ := P.scan P.g w m (P.Z+1) P.E P.H (by omega) (by omega) hw st walk
  rw [P.next w _ hw,reach,P.step_up _ _ _ le_rfl]
  simp only [high,show P.E≠0 by omega,no P.E (by omega),Ne.symm same,eq,
    false_and,if_false,if_true]

lemma post (w : List α) (e r D y : ℕ) (h : Ready P.f P.t w P.n P.d e r D)
    (hry : r ≤ y) (hy : y ≤ P.d)
    (st : P.atTime w (P.n+D+(y-r)+1) = (y,0)) : w ∉ P.lang := by
  have hd := P.hd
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

lemma reject (w : List α) (e r D y p : ℕ)
    (h : Ready P.f P.t w P.n P.d e r D) (hry : r ≤ y) (hy : y+P.l ≤ P.d)
    (hp : trigger P.t w P.d P.R p) (al : aligned P.c P.C w p (e+1+y) P.H P.T P.a P.b)
    (ret : P.ret (viewAt P.g w (P.n+D+(y-r)) P.H) = y)
    (hit : P.G (viewAt P.g w (e+1+y+P.s) P.H))
    (pass : ¬ P.G (viewAt P.g w (e+1+y+(P.s+P.l)) P.H)) : w ∉ P.lang := by
  have sz := P.bounds
  have len := h.len
  have eqn := h.eqn
  have lo : p+P.a ≤ e+1+y := al.elim (fun q => q.2.le) (fun q => q.2.1)
  let m := e+1+y-P.a
  have hm : m+P.a=e+1+y := by unfold m; omega
  have hz : m+P.Z=e+1+y+P.s := by unfold Z; omega
  have he : m+P.l+P.E=P.n+D+(y-r) := by omega
  have endok : m+P.l+P.E < w.length := by omega
  obtain ⟨i,hi,start,eq,no⟩ := P.calibrated w p (e+1+y) hp al
    (by change m+P.T < w.length; omega) (P.pre w p hp h.pre)
  have first := P.probe w m i (by omega) no (by omega)
    (fun h0 => by rw [show m=p from eq h0]; exact hp) start
  rw [if_pos (by rw [hz]; exact hit : P.G (viewAt P.g w (m+P.Z) P.H))] at first
  have second := P.probe w (m+P.l) (P.Z+1-P.l) (by omega)
    (by intro z lb hs; have := hs.1; omega) (by omega)
    (by intro hz'; omega)
    (by rw [show m+P.l+(P.Z+1-P.l)=m+P.Z+1 by omega]; exact first)
  rw [if_neg (by rw [show m+P.l+P.Z=e+1+y+(P.s+P.l) by omega]; exact pass :
    ¬ P.G (viewAt P.g w (m+P.l+P.Z) P.H))] at second
  have final := P.finish w (m+P.l) endok second
  rw [he,exitAt,ret,if_pos hy] at final
  exact P.post w e r D y h hry (by omega) final

end GateWidth.Phase.Plan

namespace GateWidth

theorem phase_rule {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) :
    PhaseRule f t n d := by
  intro R H L T a b s l g c G C ret hd hf hg hc hh ha ha' hb hb' cap hl hs hm gap
  let P : Phase.Plan α := ⟨f,t,n,d,R,H,L,T,a,b,s,l,g,c,G,C,ret,hd,hf,hg,hc,hh,ha,ha',
    hb,hb',cap,hl,hs,hm,gap⟩
  exact ⟨P.lang,P.safe,P.reject⟩

end GateWidth

theorem op_3013_calibrated_window_comparison {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) : GateWidth.PhaseRule f t n d := by
  exact GateWidth.phase_rule f t n d
