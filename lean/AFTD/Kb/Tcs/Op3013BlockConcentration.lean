import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement

/-!
# op_3013_block_concentration

Topic: automata   Node: 9ac27d8a46c8

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87251. Combines consecutive windows with a block counter and the single-position comparison of op_3013_shifted_masks.

Write R=A+KB=n−2B−1, with d<A, d+E≤R and B positive. At most (K+1)B+20(E+1) admissible factors force the following for every Ready word with 2B+1<e≤E, 2B+2≤d−r and a final miss of a prescribed marker. A counter advancing from zero and discarding the unfinished B-block at every marker from A onward loses strictly fewer than e steps through the first R+e−B letters.
-/

namespace GateWidth.Tiles
variable {α : Type}
set_option maxHeartbeats 1500000

/-- Start at Q. A marked letter discards the unfinished block of B steps. -/
def tick (b : α → Bool) (B Q q : ℕ) (a : α) :=
  if Q ≤ q ∧ b a = true then Q+(q-Q)/B*B else q+1

def pos (b : α → Bool) (B Q : ℕ) (v : List α) := v.foldl (tick b B Q) 0

variable {b : α → Bool} {A B Q R n d K e r D u : ℕ}
  {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α}

lemma bounds (q : ℕ) (a : α) :
    min Q (q+1) ≤ tick b B Q q a ∧ tick b B Q q a ≤ q+1 := by
  have := Nat.div_mul_le_self (q-Q) B
  unfold tick
  split <;> omega

lemma persist (hB : 0 < B) (eq : R=Q+K*B) {q : ℕ} (h : R ≤ q) (a : α) :
    R ≤ tick b B Q q a := by
  unfold tick
  split
  · have k : K ≤ (q-Q)/B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
    rw [eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right B k) Q
  omega

lemma near (v : List α) :
    min Q v.length ≤ pos b B Q v ∧ (pos b B Q v < Q → pos b B Q v = v.length) := by
  induction v using List.reverseRecOn with
  | nil => simp [pos]
  | append_singleton v a ih =>
    rw [List.length_append,List.length_singleton]
    have eq : pos b B Q (v++[a]) = tick b B Q (pos b B Q v) a := by simp [pos]
    rw [eq]
    have := bounds (b:=b) (B:=B) (Q:=Q) (pos b B Q v) a
    unfold tick at *
    split <;> omega

lemma step_compare {q z : ℕ} (a : α) (h : z ≤ q+B) :
    tick b B (Q+B) z a ≤ tick b B Q q a+B := by
  by_cases act : Q ≤ q ∧ b a = true
  · rw [tick, tick, if_pos act]
    split
    · have le : z-(Q+B) ≤ q-Q := by omega
      have := Nat.mul_le_mul_right B (Nat.div_le_div_right (c:=B) le)
      omega
    · rename_i no
      have : z < Q+B := lt_of_not_ge (fun h => no ⟨h,act.2⟩)
      omega
  have := (bounds (Q:=Q+B) (B:=B) (b:=b) z a).2
  have free : tick b B Q q a = q+1 := by rw [tick,if_neg act]
  rw [free]
  omega

lemma compare (v : List α) :
    pos b B (Q+B) v ≤ pos b B Q v+B := by
  induction v using List.reverseRecOn with
  | nil => simp [pos]
  | append_singleton v a ih =>
    simpa [pos] using step_compare (b:=b) (Q:=Q) a ih

lemma locate (v : List α) (hB : 0 < B) (eq : R=A+K*B)
    (long : R ≤ v.length) (slow : pos b B A v+B ≤ R) :
    ∃ j ≤ K, R ≤ pos b B (A+j*B) v+B ∧ pos b B (A+j*B) v < R := by
  have atK := (near (Q:=R) (b:=b) (B:=B) v).1
  rw [min_eq_left long] at atK
  have ex : ∃ j, R ≤ pos b B (A+j*B) v+B :=
    ⟨K, by rw [← eq]; omega⟩
  let j := Nat.find ex
  refine ⟨j,Nat.find_min' ex (m:=K) (by rw [← eq]; omega), Nat.find_spec ex, ?_⟩
  by_cases h : j=0
  · rw [h,zero_mul,add_zero]
    omega
  have minj : ¬ R ≤ pos b B (A+(j-1)*B) v+B :=
    Nat.find_min ex (show j-1 < j by omega)
  have cmp := compare (b:=b) (B:=B) (Q:=A+(j-1)*B) v
  rw [show A+(j-1)*B+B=A+j*B by
    rw [Nat.add_assoc,←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]] at cmp
  omega

def step (f : ℕ → α → ℕ) (b : α → Bool) (n d B Q R u q : ℕ) (a : α) :=
  if q < d then min (d+1) (f q a)
  else if q < R then tick b B Q q a
  else if q < n then q+1 else d-u

def lang (f : ℕ → α → ℕ) (b : α → Bool) (n d B Q R u : ℕ) : Language α :=
  {w | w.foldl (step f b n d B Q R u) 0 ≠ d}

lemma safe (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (dq : d < Q) (rn : R ≤ n) :
    admissible f n d (lang f b n d B Q R u) := by
  let g := step f b n d B Q R u
  have sm := small g {q | q ≠ d} n (by
    intro q a h
    have hb := bounds (Q:=Q) (B:=B) (b:=b) q a
    unfold g step
    split_ifs <;> omega)
  let rel (q z : ℕ) := n < z ∨ (q=z ∧ q ≤ d) ∨ (d < q ∧ q ≤ z)
  have keep (q z : ℕ) (a : α) (h : rel q z) : rel (g q a) (f z a) := by
    have grow := hf z a
    have hb := bounds (Q:=Q) (B:=B) (b:=b) q a
    unfold rel at *
    unfold g step
    split
    · by_cases eq : q=z
      · subst q; omega
      omega
    split_ifs <;> omega
  have track (v : List α) : rel (v.foldl g 0) (v.foldl f 0) := by
    induction v using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton v a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ _ ih
  refine ⟨sm.1,sm.2,?_⟩
  intro v live ne
  change v.foldl g 0 ≠ d
  have h := track v
  unfold rel at h
  omega

lemma simulate (ready : Ready f t w n d e r D) (dq : d < Q)
    (hB : 0 < B) (eq : R=Q+K*B) {i : ℕ} (le : i ≤ w.length)
    (low : pos b B Q (w.take i) < R) :
    (w.take i).foldl (step f b n d B Q R u) 0 = pos b B Q (w.take i) := by
  induction i with
  | zero => simp [pos]
  | succ i ih =>
    have iw : i < w.length := by omega
    have same : pos b B Q (w.take (i+1)) = tick b B Q (pos b B Q (w.take i)) w[i] := by
      unfold pos
      rw [List.take_succ_eq_append_getElem iw,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [same] at low ⊢
    have prior : pos b B Q (w.take i) < R := by
      by_contra! bad
      exact low.not_ge (persist hB eq bad _)
    rw [List.take_succ_eq_append_getElem iw,List.foldl_append,ih iw.le prior,
        List.foldl_cons,List.foldl_nil]
    unfold step
    split
    · rename_i lt
      have z := (near (Q:=Q) (b:=b) (B:=B) (w.take i)).2 (by omega)
      rw [List.length_take,min_eq_left iw.le] at z
      rw [z,ready.pre i iw (by omega),tick,if_neg (by omega)]
      omega
    rfl

lemma reject (ready : Ready f t w n d e r D) (dq : d < Q)
    (hB : 0 < B) (eq : R=Q+K*B) (rn : R ≤ n) (be : B ≤ e) (spare : B ≤ d-r)
    (gap : ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false)
    (upper : pos b B Q (w.take (R+e-B)) < R)
    (adj : pos b B Q (w.take (R+e-B))+B=R+u) :
    w ∉ lang f b n d B Q R u := by
  let g := step f b n d B Q R u
  have len := ready.len
  have balance := ready.eqn
  have hd := ready.hd
  have ur : u < B := by omega
  have hit := simulate (u:=u) ready dq hB eq (by omega : R+e-B ≤ w.length) upper
  have high : d < pos b B Q (w.take (R+e-B)) := by
    have a := (near (Q:=Q) (b:=b) (B:=B) (w.take (R+e-B))).1
    rw [List.length_take,min_eq_left (by omega)] at a
    omega
  have last : (w.take (n+e-u)).foldl g 0 = n+e-u-(e-u) := by
    apply segment w g (fun k => k-(e-u)) (R+e-B) (n+e-u)
      (hit.trans (by omega)) (by omega) (by omega)
    intro i lo hi iw
    unfold g step
    rw [if_neg (by omega)]
    split
    · rw [tick,if_neg (fun h => Bool.false_ne_true ((gap _ iw lo (by omega)).symm.trans h.2))]
      omega
    rw [if_pos (by omega)]
    omega
  rw [show n+e-u-(e-u)=n by omega] at last
  have endQ : (w.take w.length).foldl g 0=d+w.length-w.length := by
    apply segment w g (fun k => d+k-w.length) (n+e-u+1) w.length ?_ (by omega) le_rfl
    · intro i hi iw hw
      have := ready.tail i hw (by omega)
      have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
      unfold g step
      rw [if_pos (by omega),unit]
      omega
    rw [List.take_succ_eq_append_getElem (by omega : n+e-u < w.length),
      List.foldl_append,last,List.foldl_cons,List.foldl_nil]
    unfold g step
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at endQ
  exact fun h => h endQ

lemma window (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (t : α → ℕ)
    (b : α → Bool) (hB : 0 < B) (rn : R+2*B+1 = n) (lo : d+e ≤ R)
    (far : n < R+e) (bd : 2*B+2 ≤ d) :
    Forces f n d 20 (fun w => ∀ r D, Ready f t w n d e r D → 2*B+2 ≤ d-r →
      ∀ hu : n+e < w.length, b w[n+e] = false →
      ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false) := by
  have c := op_3013_consecutive_window_rule f t n d hd hf (R+1-B) B (2*B+1) e b
    hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let g (δ u : ℕ) (c : Bool) := Trace.Sweep.mk f (fun _ => True)
    (fun i a => i=n ∧ b a=c) n d (d+1) δ u
  have g1 := (g e 0 true).pay
  have g2 := (g (R+e-n) (n-R) false).pay
  refine ((c.joint g1).joint g2).mono (by omega) ?_
  rintro w ⟨⟨⟨constant,_⟩,one⟩,two⟩ r D ready spare hu final i hi lo' hi'
  have len := ready.len
  have start : Anchor.First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,fun j _ jl jh => by omega⟩
  have force (δ u : ℕ) (a : Bool) (h : (g δ u a).check w)
      (p : 0 < δ) (time : e=δ+u) (us : u ≤ d-r) (on : b w[n]=a) :
      ∃ hq : n+δ < w.length, b w[n+δ]=a := by
    have ok : (g δ u a).Ok := ⟨hf,by simp [g],by dsimp [g]; omega,p⟩
    have seen : (g δ u a).seen w 0 n := ⟨by dsimp [g]; omega,le_rfl,by omega,rfl,on⟩
    obtain ⟨_,j,_,⟨_,_,hj,eq,hit⟩,_⟩ := (g δ u a).shift ok ready (h ok)
      start (s:=0) rfl (by simpa [g] using time) us ⟨n,seen⟩
    change j=n at eq
    subst j
    simpa [g] using (show ∃ h : n+(0+δ)<w.length, b w[n+(0+δ)]=a from ⟨hj,hit⟩)
  have blank : b w[n] = false := by
    cases h : b w[n] with
    | false => rfl
    | true =>
      obtain ⟨_,h'⟩ := force e 0 true one (by omega) rfl (by omega) h
      simp [final] at h'
  obtain ⟨h',hblank⟩ := force (R+e-n) (n-R) false two (by omega) (by omega) (by omega) blank
  rw [constant _ _ ready spare i (n+(R+e-n)) hi h' (by omega) (by omega) (by omega)]
  exact hblank

lemma pool (hd : d < n) (hf : ∀ q a, q+1 ≤ f q a) (b : α → Bool)
    (A K B R : ℕ) (da : d < A) (rn : R ≤ n) :
    Forces f n d ((K+1)*B) (fun w =>
      ∀ j, j ≤ K → ∀ u, u < B → w ∈ lang f b n d B (A+j*B) R u) := by
  classical
  let I := Finset.range (K+1) ×ˢ Finset.range B
  let L := fun z : ℕ × ℕ => lang f b n d B (A+z.1*B) R z.2
  refine ⟨I.image L,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp [I]
  · intro S hS
    obtain ⟨⟨j,u⟩,_,rfl⟩ := Finset.mem_image.mp hS
    exact safe hd hf (by change d < A+j*B; omega) rn
  intro w ok j hj u hu
  exact ok _ (Finset.mem_image_of_mem L (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_range.mpr hu⟩ :
      (j,u) ∈ I))

end GateWidth.Tiles

open GateWidth GateWidth.Tiles in

theorem op_3013_block_concentration {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ) (b : α → Bool)
    (n d A K B R E : ℕ) (hf : ∀ q a, q+1 ≤ f q a) (da : d < A)
    (bp : 0 < B) (rk : R=A+K*B) (rn : R+2*B+1=n) (de : d+E ≤ R) :
    Forces f n d ((K+1)*B+(E+1)*20) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → 2*B+1 < e → 2*B+2 ≤ d-r →
      ∀ hu : n+e < w.length, b w[n+e] = false →
      R < Tiles.pos b B A (w.take (R+e-B))+B) := by
  have hd : d < n := by omega
  have tests := pool hd hf b A K B R da (by omega)
  let P (e : ℕ) (w : List α) :=
    ∀ r D, Ready f t w n d e r D → 2*B+1 < e → 2*B+2 ≤ d-r →
      ∀ hu : n+e < w.length, b w[n+e] = false →
      ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false
  have gaps := Forces.ranged (f:=f) (n:=n) (d:=d) (E+1) 20 P (by
    intro e he
    by_cases h : 2*B+1 < e ∧ 2*B+2 ≤ d
    · exact (window hd hf t b bp rn (e:=e) (by omega) (by omega) h.2).mono le_rfl
        (fun w q r D a _ => q r D a)
    exact Forces.pure (fun w r D _ _ _ => False.elim (by omega)))
  refine (tests.joint gaps).mono le_rfl ?_
  rintro w ⟨pay,all⟩ e r D ready he be sp hu miss
  have gap := all e (by omega) r D ready be sp hu miss
  have len := ready.len
  by_contra! slow
  obtain ⟨j,hj,lo,hi⟩ := locate (w.take (R+e-B)) bp rk
    (by rw [List.length_take]; omega) slow
  let u := Tiles.pos b B (A+j*B) (w.take (R+e-B))+B-R
  have eq : R=A+j*B+(K-j)*B := by
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hj]
    exact rk
  exact Tiles.reject ready (by omega : d < A+j*B) bp eq (by omega)
    (by omega) (by omega) gap hi (u:=u) (by unfold u; omega)
    (pay j hj _ (by unfold u; omega))
