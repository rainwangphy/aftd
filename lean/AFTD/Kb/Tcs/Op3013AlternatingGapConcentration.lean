import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BlockConcentration
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_alternating_gap_concentration

Topic: automata   Node: 4f6115ff5255

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87344. Combines the window and intermediate start of op_3013_block_concentration with a private state for each completed block.

For any Boolean test missing at n+e, set T=R+e−B, R=n−2B−1 and A=R−KB>d. Mark every hit and every miss in [A,T) with an odd number of hits still to come before T. If 2B+1<e≤E, 3B+1≤d−r, K≤2B and d+E≤R, then 2KB+20(E+1) admissible factors suffice to force fewer than e marked positions on every ready word. The terminal phase is false, and a hit toggles the phase.
-/

namespace GateWidth.Alternate
open GateWidth.Anchor
open scoped Classical
set_option maxHeartbeats 2000000

variable {α : Type} {A B R K Q n d e r D i T u : ℕ} {f : ℕ → α → ℕ}
    {b : α → Bool} {t : α → ℕ} {w : List α} {z a : ℕ → Bool}

def bits (b : α → Bool) (w : List α) (i : ℕ) : Bool :=
  if hi : i < w.length then b w[i] else false

/-- True at a hit or inside a gap that is not counted. -/
def lost (z a : ℕ → Bool) (A T : ℕ) :=
  ((Finset.Ico A T).filter fun j => z j = true ∨ a j = true).card

def base (A B q : ℕ) := A+(q-A)/B*B

def value (z a : ℕ → Bool) (A B Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let q := value z a A B Q i
    if i < Q then q+1
    else if z i then base A B q
    else if a i then q else q+1

lemma grid (bp : 0<B) (A k : ℕ) : base A B (A+k*B) = A+k*B := by
  simp [base,bp]

lemma floorLow (A B q : ℕ) : A ≤ base A B q ∧ base A B q ≤ max A q := by
  have := Nat.div_mul_le_self (q-A) B
  unfold base
  omega

lemma aligned (bp : 0<B) {q : ℕ} (aq : A ≤ q) (eq : Q=A+K*B) (l : Q ≤ q) :
    Q ≤ base A B q := by
  have h : K ≤ (q-A)/B := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  exact eq.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right B h) A)

lemma early (z a : ℕ → Bool) (A B : ℕ) (hi : i ≤ Q) :
    value z a A B Q i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value,if_pos (show i<Q by omega),ih (by omega)]

lemma keeps (bp : 0<B) (z a : ℕ → Bool) (eq : Q=A+K*B) (hi : Q ≤ i) :
    Q ≤ value z a A B Q i := by
  induction i,hi using Nat.le_induction with
  | base => rw [early _ _ _ _ le_rfl]
  | succ i lo ih =>
    have := aligned bp (by omega : A ≤ value z a A B Q i) eq ih
    rw [value]
    split_ifs <;> omega

lemma together (bp : 0<B) (z a : ℕ → Bool) (A k i : ℕ) :
    value z a A B (A+(k+1)*B) i ≤ value z a A B (A+k*B) i+B := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    by_cases low : i<A+k*B
    · rw [early _ _ _ _ (by rw [Nat.succ_mul]; omega : i+1 ≤ A+(k+1)*B),
        early _ _ _ _ (show i+1≤A+k*B by omega)]
      omega
    have old := keeps bp z a (A:=A) (K:=k) rfl (Nat.le_of_not_gt low)
    by_cases high : i < A+(k+1)*B
    · rw [early _ _ _ _ (show i+1 ≤ A+(k+1)*B by omega)]
      have now := keeps bp z a (A:=A) (K:=k) rfl (show A+k*B ≤ i+1 by omega)
      rw [Nat.succ_mul] at high
      omega
    have step : base A B (value z a A B (A+(k+1)*B) i) ≤
        base A B (value z a A B (A+k*B) i)+B := by
      have le : value z a A B (A+(k+1)*B) i - A ≤ value z a A B (A+k*B) i-A+B := by omega
      have lim := Nat.div_le_div_right (c:=B) le
      rw [Nat.add_div_right _ bp] at lim
      have m := Nat.mul_le_mul_right B lim
      rw [Nat.succ_mul ((value z a A B (A+k*B) i-A)/B) B] at m
      unfold base
      omega
    simp only [value,if_neg high,if_neg low]
    split_ifs <;> omega

lemma account (bp : 0 < B) (z a : ℕ → Bool) (lo : A ≤ T) :
    value z a A B A T + lost z a A T ≤ T := by
  induction T,lo using Nat.le_induction with
  | base => simp [early z a A B le_rfl,lost]
  | succ T lo ih =>
    have va := keeps bp z a (A:=A) (K:=0) (by simp : A=A+0*B) lo
    have hi := (floorLow A B (value z a A B A T)).2
    unfold lost at *
    rw [Nat.Ico_succ_right_eq_insert_Ico lo,Finset.filter_insert,value]
    have notin : T ∉ ((Finset.Ico A T).filter fun j => z j = true ∨ a j = true) := by simp
    cases hz : z T <;> cases ha : a T <;>
      simp only [if_neg (Nat.not_lt.mpr lo),Bool.false_eq_true,or_true,true_or,false_or,
        ↓reduceIte,Finset.card_insert_of_notMem notin] <;> omega

lemma cross (bp : 0<B) (eq : R=A+K*B) (lo : R ≤ T)
    (many : T+B ≤ R+lost z a A T) :
    ∃ j < K, R ≤ value z a A B (A+j*B) T+B ∧ value z a A B (A+j*B) T < R := by
  have atK := keeps bp z a eq lo
  have ex : ∃ j, R ≤ value z a A B (A+j*B) T+B := ⟨K,by rw [← eq]; omega⟩
  let j := Nat.find ex
  have jk : j ≤ K := Nat.find_min' ex (by rw [← eq]; omega)
  have lt : value z a A B (A+j*B) T < R := by
    by_cases zero : j=0
    · have := account bp z a (by omega : A ≤ T)
      rw [zero,zero_mul,add_zero]
      omega
    have minj : ¬R ≤ value z a A B (A+(j-1)*B) T+B :=
      Nat.find_min ex (show j-1<j by omega)
    have bound := together bp z a A (j-1) T
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at bound
    omega
  refine ⟨j,?_,Nat.find_spec ex,lt⟩
  by_contra! le
  have same : j=K := by omega
  rw [same,←eq] at lt
  omega

lemma backward (bp : 0<B) (eq : R=A+K*B) (h : value z a A B Q (i+1)<R) :
    value z a A B Q i<R := by
  by_contra! le
  have := aligned bp (by omega : A ≤ value z a A B Q i) eq le
  rw [value] at h
  split_ifs at h <;> omega

def cold (A B R q : ℕ) := R+1+(q-A)/B
def warm (A B R q : ℕ) := min R (A+(q-(R+1))*B)
def code (A B R q : ℕ) (mode : Bool) := if mode then cold A B R q else q

lemma coldBound (bp : 0<B) (eq : R=A+K*B) (sp : R+K < n)
    {q : ℕ} (aq : A ≤ q) (qr : q<R) : R < cold A B R q ∧ cold A B R q < n := by
  have h : (q-A)/B < K := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  unfold cold
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),by omega⟩

lemma decode {q : ℕ} (aq : A ≤ q) (qr : q<R) :
    warm A B R (cold A B R q)=base A B q := by
  have := (floorLow A B q).2
  unfold warm cold
  rw [Nat.add_sub_cancel_left]
  exact min_eq_right (by omega : base A B q ≤ R)

lemma encode (bp : 0<B) {q : ℕ} : cold A B R (base A B q) = cold A B R q := by
  simp [cold,base,bp]

def step (f : ℕ → α → ℕ) (b : α → Bool) (n d A B Q R u : ℕ) (mode : Bool)
    (q : ℕ) (x : α) :=
  if q<d then (if f q x=q+1 then q+1 else n)
  else if q=n then n
  else if R<q then (if b x then warm A B R q else q)
  else if q=R then d-(n-R+u)
  else if q+1=Q then code A B R Q mode
  else if Q≤q ∧ b x=true then cold A B R q
  else q+1

def lang (f : ℕ → α → ℕ) (b : α → Bool) (n d A B Q R u : ℕ) (mode : Bool) :
    Language α := {v | v.foldl (step f b n d A B Q R u mode) 0 ≠ d}

def eff (A B R q : ℕ) := if R<q then warm A B R q else q

lemma eff_cold (_l : A ≤ R) {q : ℕ} (aq : A ≤ q) (qr : q<R) :
    A ≤ eff A B R (cold A B R q) ∧ eff A B R (cold A B R q) ≤ q := by
  rw [eff,if_pos (by unfold cold; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),decode aq qr]
  have := floorLow A B q
  omega

lemma safe (hf : ∀ q x, q+1 ≤ f q x) (da : d < A) (bp : 0<B)
    (eq : R=A+K*B) (sp : R+K < n) (aq : A ≤ Q) (qr : Q<R)
    (mode : Bool) (u : ℕ) (ud : n-R+u ≤ d) :
    admissible f n d (lang f b n d A B Q R u mode) := by
  let g := step f b n d A B Q R u mode
  have size := small g {q | q ≠ d} n (by
    intro q x h
    have := coldBound bp eq sp aq qr
    unfold g step code
    split_ifs
    all_goals first | omega | exact (min_le_left _ _).trans (by omega) |
      exact (coldBound bp eq sp (q:=q) (by omega) (by omega)).2.le)
  let rel (q z : ℕ) := n < z ∨ q=n ∨ (q=z ∧ q ≤ d) ∨
    (d < eff A B R q ∧ eff A B R q ≤ z) ∨ (q≤d ∧ n+q<z+d)
  have keep (q z : ℕ) (x : α) (h : rel q z) : rel (g q x) (f z x) := by
    have grow := hf z x
    unfold rel at *
    unfold g step
    split
    · rw [eff,if_neg (by omega)] at h
      split
      · rw [eff,if_neg (by omega)]
        by_cases same : q=z
        · subst q
          omega
        omega
      omega
    split
    · omega
    split
    · rw [eff,if_pos (by omega)] at h
      have up : A ≤ warm A B R q := by unfold warm; omega
      have down : warm A B R q ≤ R := min_le_left _ _
      split
      · rw [eff,if_neg (by omega)]
        omega
      rw [eff,if_pos (by omega)]
      omega
    rw [eff,if_neg (by omega)] at h
    split
    · omega
    split
    · unfold code
      split
      · have := eff_cold (by omega) aq qr (B:=B)
        omega
      rw [eff,if_neg (by omega)]
      omega
    split
    · have := eff_cold (by omega : A ≤ R) (by omega : A ≤ q) (by omega) (B:=B)
      omega
    rw [eff,if_neg (by omega)]
    omega
  have track (v : List α) : rel (v.foldl g 0) (v.foldl f 0) := by
    induction v using List.reverseRecOn with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩))
    | append_singleton v x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ _ ih
  refine ⟨size.1,size.2,?_⟩
  intro v live ne
  change v.foldl g 0 ≠ d
  intro hv
  have h := track v
  unfold rel at h
  rw [hv,eff,if_neg (by omega)] at h
  omega


def sync (z a : ℕ → Bool) (T : ℕ) :=
  ∀ i, i<T → a (i+1) = if z i then !a i else a i

lemma launch (ready : Ready f t w n d e r D) (dq : d<Q) (qr : Q<R) (rn : R<n) (mode : Bool) :
    (w.take Q).foldl (step f b n d A B Q R u mode) 0 = code A B R Q mode := by
  let g := step f b n d A B Q R u mode
  have len := ready.len
  have before : (w.take (Q-1)).foldl g 0 = Q-1 := by
    apply segment w g id 0 (Q-1) (by simp) (by omega) (by omega)
    intro i _ hi iw
    dsimp [g,step]
    split
    · rw [if_pos (ready.pre i iw (by omega))]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega)]
  have h : w.take Q=w.take (Q-1)++[w[Q-1]'(by omega)] := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ Q by omega)]
    rw [List.take_succ_eq_append_getElem (by omega : Q-1<w.length)]
  change (w.take Q).foldl g 0=_
  rw [h,List.foldl_append,before,List.foldl_cons,List.foldl_nil]
  unfold g step
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]

lemma simulate (ready : Ready f t w n d e r D) (da : d<A)
    (bp : 0<B) (eq : R=A+K*B) (sp : R+K < n)
    {j : ℕ} (qa : Q=A+j*B) (qr : Q<R)
    (tw : T ≤ w.length) (alt : sync (bits b w) a T)
    (lo : Q ≤ i) (hi : i ≤ T) (low : value (bits b w) a A B Q i<R) :
    (w.take i).foldl (step f b n d A B Q R u (a Q)) 0 =
      code A B R (value (bits b w) a A B Q i) (a i) := by
  induction i,lo using Nat.le_induction with
  | base =>
    rw [early _ _ _ _ le_rfl]
    exact launch ready (by omega) qr (by omega) _
  | succ i lo ih =>
    have iw : i<w.length := by omega
    have prior := backward bp eq low
    have l := keeps bp (bits b w) a qa lo
    have bd := coldBound bp eq sp (q:=value (bits b w) a A B Q i) (by omega) prior
    have bit : bits b w i = b w[i] := dif_pos iw
    rw [List.take_succ_eq_append_getElem iw,List.foldl_append,ih (by omega) prior,
        List.foldl_cons,List.foldl_nil,alt i (by omega),value,if_neg (by omega : ¬i<Q),bit]
    cases h : a i with
    | true =>
      simp only [code,if_true,step]
      rw [if_neg (by omega),if_neg (by omega),if_pos bd.1]
      cases b w[i] <;> simp
      exact decode (B:=B) (by omega) prior
    | false =>
      simp only [code,Bool.false_eq_true,if_false,step]
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega)]
      cases b w[i] <;> simp [encode bp,l]

lemma reject (ready : Ready f t w n d e r D) (da : d<A)
    (bp : 0<B) (eq : R=A+K*B) (sp : R+K < n)
    {j : ℕ} (qa : Q=A+j*B) (qr : Q<R)
    (rn : R+2*B+1=n) (be : 2*B+1<e) (us : 3*B+1 ≤ d-r)
    (gap : ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false)
    (endp : a (R+e-B) = false) (alt : sync (bits b w) a (R+e-B))
    (upper : value (bits b w) a A B Q (R+e-B) < R)
    (adj : value (bits b w) a A B Q (R+e-B)+B=R+u) :
    w ∉ lang f b n d A B Q R u (a Q) := by
  let g := step f b n d A B Q R u (a Q)
  have len := ready.len
  have balance := ready.eqn
  have ur : u<B := by omega
  have hit := simulate (u:=u) ready da bp eq sp qa qr (by omega) alt
    (by omega) le_rfl upper
  rw [endp,code,if_neg (by decide : ¬false=true)] at hit
  have bound := keeps bp (bits b w) a qa (show Q ≤ R+e-B by omega)
  have last : (w.take (R+e-u)).foldl g 0 = R+e-u-(e-u) := by
    apply segment w g (fun k => k-(e-u)) (R+e-B) (R+e-u)
      (hit.trans (by omega)) (by omega) (by omega)
    intro i lo hi iw
    unfold g step
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (fun h => Bool.false_ne_true
        ((gap _ iw lo (by omega)).symm.trans h.2))]
    omega
  rw [show R+e-u-(e-u)=R by omega] at last
  have endQ : (w.take w.length).foldl g 0=d+w.length-w.length := by
    apply segment w g (fun k => d+k-w.length) (R+e-u+1) w.length ?_ (by omega) le_rfl
    · intro i hi iw hw
      have := ready.tail i hw (by omega)
      have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
      unfold g step
      rw [if_pos (by omega),if_pos unit]
      omega
    rw [List.take_succ_eq_append_getElem (by omega : R+e-u < w.length),
      List.foldl_append,last,List.foldl_cons,List.foldl_nil]
    unfold g step
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
    omega
  rw [List.take_length,Nat.add_sub_cancel] at endQ
  exact fun h => h endQ

lemma pool (hf : ∀ q x, q+1 ≤ f q x) (b : α → Bool)
    (A K B R : ℕ) (da : d < A) (bp : 0<B) (eq : R=A+K*B) (sp : R+K < n)
    (bd : n-R+B ≤ d) (mode : Bool) :
    Forces f n d (K*B) (fun w =>
      ∀ j, j < K → ∀ u, u < B → w ∈ lang f b n d A B (A+j*B) R u mode) := by
  let I := Finset.range K ×ˢ Finset.range B
  let L := fun z : ℕ × ℕ => lang f b n d A B (A+z.1*B) R z.2 mode
  refine ⟨I.image L,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp [I]
  · intro S hS
    obtain ⟨⟨j,u⟩,h,rfl⟩ := Finset.mem_image.mp hS
    simp [I] at h
    have := Nat.mul_lt_mul_of_pos_right h.1 bp
    exact safe hf da bp eq sp (Nat.le_add_right _ (j*B)) (by omega) mode u (by omega)
  intro w ok j hj u hu
  exact ok _ (Finset.mem_image_of_mem L (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hu⟩ : (j,u) ∈ I))

end GateWidth.Alternate

open GateWidth GateWidth.Alternate in

theorem op_3013_alternating_gap_concentration {α : Type} (f : ℕ → α → ℕ)
    (t : α → ℕ) (b : α → Bool) (n d A K B R E : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (da : d < A) (bp : 0<B)
    (rk : R=A+K*B) (rn : R+2*B+1=n) (ks : K ≤ 2*B) (de : d+E ≤ R) :
    Forces f n d (K*B+K*B+(E+1)*20) (fun w =>
      ∀ e r D, Ready f t w n d e r D → e ≤ E → 2*B+1<e → 3*B+1 ≤ d-r →
      ∀ hu : n+e < w.length, b w[n+e] = false →
      ∀ a : ℕ → Bool, a (R+e-B) = false → sync (bits b w) a (R+e-B) →
        lost (bits b w) a A (R+e-B) < e) := by
  by_cases bd : 3*B+1 ≤ d
  · have hd : d < n := by omega
    have tests := pool (n:=n) hf b A K B R da bp rk (by omega) (by omega)
    let P (e : ℕ) (w : List α) :=
      ∀ r D, Ready f t w n d e r D → 2*B+1 < e → 3*B+1 ≤ d-r →
        ∀ hu : n+e < w.length, b w[n+e] = false →
        ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false
    have gaps := Forces.ranged (f:=f) (n:=n) (d:=d) (E+1) 20 P (by
      intro e he
      by_cases h : 2*B+1 < e
      · exact (Tiles.window hd hf t b bp rn (e:=e) (by omega) (by omega) (by omega)).mono le_rfl
          (fun w q r D a _ s => q r D a (by omega))
      exact Forces.pure (fun w r D _ _ => False.elim (by omega)))
    refine (((tests true).joint (tests false)).joint gaps).mono le_rfl ?_
    rintro w ⟨⟨hot,cool⟩,all⟩ e r D ready he be spare hu miss a endp alt
    have gap := all e (by omega) r D ready be spare hu miss
    by_contra! many
    obtain ⟨j,hj,lo,hi⟩ := cross bp rk (by omega : R ≤ R+e-B)
      (z:=bits b w) (a:=a) (by omega)
    let u := value (bits b w) a A B (A+j*B) (R+e-B)+B-R
    have := Nat.mul_lt_mul_of_pos_right hj bp
    apply Alternate.reject (u:=u) ready da bp rk (by omega) (j:=j) rfl
      (by omega) rn be spare gap endp alt hi (by unfold u; omega)
    cases a (A+j*B)
    · exact cool j hj u (by unfold u; omega)
    exact hot j hj u (by unfold u; omega)
  exact Forces.pure (fun w e r D _ _ _ _ => False.elim (by omega))
