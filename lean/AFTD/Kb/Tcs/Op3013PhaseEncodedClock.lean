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
import AFTD.Kb.Tcs.Op3013AlternatingGapConcentration
import AFTD.Kb.Tcs.Op3013ReverseBatches

/-!
# op_3013_phase_encoded_clock

Topic: automata   Node: d33cadd2d366

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87618. Refines op_3013_alternating_gap_concentration with the grid of op_3013_block_concentration and the finite state bound of op_3013_reverse_batches.

Take a clock on Cm modes with the first m hot. A miss rotates the hot modes by one and preserves the cold subset. Hits can act arbitrarily. For positive m dividing B, R=A+KB=n−6B−1, m+KCm≤6B, d+m<A and d+E≤R, a family of 2CKB+20(E+1) admissible factors forces the following on ready words with 6B+1<e≤E, x≥8B+1 and a final miss. Along every clock trajectory on [A,T] ending in mode R mod m at T=R+e−2B, fewer than e positions before T in the interval are hits or cold.
-/

namespace GateWidth.PhaseTest
open GateWidth.Alternate Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {α : Type} {A B K R n d Q H u j i c s p q k m e r D T x E C ρ : ℕ}
    {f : ℕ → α → ℕ} {z : ℕ → Bool} {t : α → ℕ} {b : α → Bool} {w : List α}
    {a : ℕ → ℕ} {σ : ℕ → α → ℕ}

/-- Modes below m track the score residue. All other modes are cold. -/
structure Legal (b : α → Bool) (σ : ℕ → α → ℕ) (m C : ℕ) : Prop where
  cap : ∀ j x, j < C*m → σ j x < C*m
  hot : ∀ j x, j < m → b x=false → σ j x=(j+1)%m
  cold : ∀ j x, m ≤ j → b x=false → m ≤ σ j x

structure Path (σ : ℕ → α → ℕ) (w : List α) (A T m C : ℕ) (a : ℕ → ℕ) : Prop where
  ok : ∀ i, A ≤ i → i ≤ T → a i < C*m
  next : ∀ i, ∀ hi : i < w.length, A ≤ i → i<T → a (i+1) = σ (a i) w[i]

def loss (z : ℕ → Bool) (a : ℕ → ℕ) (m A T : ℕ) :=
  ((Ico A T).filter fun i => z i=true ∨ m ≤ a i).card

def value (z : ℕ → Bool) (a : ℕ → ℕ) (m A B Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let q := value z a m A B Q i
    if i < Q then q+1
    else if z i then base A B q
    else if a i=q%m then q+1 else q

lemma sameStep (_mp : 0 < m) (mb : m ∣ B) {p q : ℕ} (le : q ≤ p+B) (c : ℕ) :
    (if c=q%m then q+1 else q) ≤ (if c=p%m then p+1 else p)+B := by
  by_cases eq : q=p+B
  · rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd mb,add_zero,Nat.mod_mod]
    split_ifs <;> omega
  split_ifs <;> omega

lemma early {m : ℕ} (z : ℕ → Bool) (a : ℕ → ℕ) (A B : ℕ) (hi : i ≤ Q) :
    value z a m A B Q i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value,if_pos (show i<Q by omega),ih (by omega)]

lemma keeps (bp : 0<B) (z : ℕ → Bool) (a : ℕ → ℕ) (eq : Q=A+K*B) (hi : Q ≤ i) :
    Q ≤ value z a m A B Q i := by
  induction i,hi using Nat.le_induction with
  | base => rw [early _ _ _ _ le_rfl]
  | succ i lo ih =>
    have := GateWidth.Alternate.aligned bp (by omega : A ≤ value z a m A B Q i) eq ih
    rw [value]
    split_ifs <;> omega

lemma together (mp : 0 < m) (mb : m ∣ B) (bp : 0<B) (z : ℕ → Bool) (a : ℕ → ℕ) (A k i : ℕ) :
    value z a m A B (A+(k+1)*B) i ≤ value z a m A B (A+k*B) i+B := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    by_cases low : i<A+k*B
    · rw [early _ _ _ _ (by rw [Nat.succ_mul]; omega : i+1 ≤ A+(k+1)*B),
        early _ _ _ _ (show i+1≤A+k*B by omega)]
      omega
    have old := keeps (m:=m) bp z a (A:=A) (K:=k) rfl (Nat.le_of_not_gt low)
    by_cases high : i < A+(k+1)*B
    · rw [early _ _ _ _ (show i+1 ≤ A+(k+1)*B by omega)]
      have now := keeps (m:=m) bp z a (A:=A) (K:=k) rfl (show A+k*B ≤ i+1 by omega)
      rw [Nat.succ_mul] at high
      omega
    have step : base A B (value z a m A B (A+(k+1)*B) i) ≤
        base A B (value z a m A B (A+k*B) i)+B := by
      have le : value z a m A B (A+(k+1)*B) i - A ≤ value z a m A B (A+k*B) i-A+B := by omega
      have lim := Nat.div_le_div_right (c:=B) le
      rw [Nat.add_div_right _ bp] at lim
      have mm := Nat.mul_le_mul_right B lim
      rw [Nat.succ_mul ((value z a m A B (A+k*B) i-A)/B) B] at mm
      unfold base
      omega
    simp only [value,if_neg high,if_neg low]
    have blank := sameStep mp mb ih (a i)
    cases z i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact blank | exact step

lemma account (mp : 0 < m) (bp : 0 < B) (z : ℕ → Bool) (a : ℕ → ℕ) (lo : A ≤ T) :
    value z a m A B A T + loss z a m A T ≤ T := by
  induction T,lo using Nat.le_induction with
  | base => simp [early z a A B le_rfl,loss]
  | succ T lo ih =>
    have va := keeps (m:=m) bp z a (A:=A) (K:=0) (by simp : A=A+0*B) lo
    have hi := (floorLow A B (value z a m A B A T)).2
    unfold loss at *
    rw [Nat.Ico_succ_right_eq_insert_Ico lo,Finset.filter_insert,value]
    have notin : T ∉ ((Finset.Ico A T).filter fun j => z j = true ∨ m ≤ a j) := by simp
    have lt := Nat.mod_lt (value z a m A B A T) mp
    cases hz : z T <;> by_cases ha : m ≤ a T <;>
      simp only [ha,if_neg (Nat.not_lt.mpr lo),Bool.false_eq_true,or_true,true_or,false_or,
        ↓reduceIte,Finset.card_insert_of_notMem notin] <;> (try split_ifs) <;> omega

lemma cross (mp : 0 < m) (mb : m ∣ B) (bp : 0<B) (eq : R=A+K*B) (lo : R ≤ T)
    (many : T+B ≤ R+loss z a m A T) :
    ∃ j < K, R ≤ value z a m A B (A+j*B) T+B ∧ value z a m A B (A+j*B) T < R := by
  have atK := keeps (m:=m) bp z a eq lo
  have ex : ∃ j, R ≤ value z a m A B (A+j*B) T+B := ⟨K,by rw [← eq]; omega⟩
  let j := Nat.find ex
  have jk : j ≤ K := Nat.find_min' ex (by rw [← eq]; omega)
  have lt : value z a m A B (A+j*B) T < R := by
    by_cases zero : j=0
    · have := account (m:=m) mp bp z a (by omega : A ≤ T)
      rw [zero,zero_mul,add_zero]
      omega
    have minj : ¬R ≤ value z a m A B (A+(j-1)*B) T+B :=
      Nat.find_min ex (show j-1<j by omega)
    have bound := together mp mb bp z a A (j-1) T
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at bound
    omega
  refine ⟨j,?_,Nat.find_spec ex,lt⟩
  by_contra! le
  have same : j=K := by omega
  rw [same,←eq] at lt
  omega

lemma backward (bp : 0<B) (eq : R=A+K*B) (h : value z a m A B Q (i+1)<R) :
    value z a m A B Q i<R := by
  by_contra! le
  have := GateWidth.Alternate.aligned bp (by omega : A ≤ value z a m A B Q i) eq le
  rw [value] at h
  split_ifs at h <;> omega


/-- At physical score v−ρ, tag 1 indicates the implicit hot state. -/
def storeAt (m ρ v j : ℕ) := (v-ρ,if j=v%m then 1 else j+2)

def pool (A B K Q R ρ N n : ℕ) : Finset (ℕ × ℕ) :=
  insert (n,0) (((range Q).image (fun i => (i,0)) ∪
    (Ico (Q-ρ) (R+1)).image (fun i => (i,1))) ∪
      ((range K) ×ˢ (range N)).image (fun w => (A+w.1*B-ρ,w.2+2)))

structure Params (A B K Q R ρ m C n d u : ℕ) : Prop where
  mp : 0 < m
  room : d+m < A
  grid : ∃ j < K, Q=A+j*B
  endg : R=A+K*B
  bp : 0 < B
  rm : ρ < m
  spare : R+m+K*(C*m) < n
  exit : n-R+u ≤ d

lemma Params.span (h : Params A B K Q R ρ m C n d u) :
    A ≤ Q ∧ d < Q-ρ ∧ Q < R ∧ R < n := by
  obtain ⟨j,jk,eq⟩ := h.grid
  have := Nat.mul_lt_mul_of_pos_right jk h.bp
  have := h.endg
  have := h.room
  have := h.rm
  have := h.spare
  omega

lemma ordinary (lo : i<Q) : (i,0) ∈ pool A B K Q R ρ x n := by
  unfold pool
  exact mem_insert_of_mem (mem_union_left _
    (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr lo,rfl⟩)))

lemma implicit (lo : Q ≤ q) (hi : q-ρ ≤ R) : (q-ρ,1) ∈ pool A B K Q R ρ x n := by
  exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨q-ρ,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩)))

lemma explicitState (bp : 0<B) (eq : R=A+K*B)
    (lo : Q ≤ q) (hi : q < R) (hj : j < x) (bd : base A B q=q) :
    storeAt m ρ q j ∈ pool A B K Q R ρ x n := by
  unfold storeAt
  split
  · exact implicit lo (by omega)
  have jk : (q-A)/B < K := by
    have aq : A≤q := (floorLow A B q).1.trans bd.le
    exact (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨((q-A)/B,j),mem_product.mpr ⟨mem_range.mpr jk,mem_range.mpr hj⟩,
      by change (base A B q-ρ,j+2)=_; rw [bd]⟩))

def decode (m ρ : ℕ) (s : ℕ × ℕ) :=
  if s.2=1 then (s.1+ρ)%m else s.2-2

lemma revive (lo : ρ ≤ q) (j : ℕ) : decode m ρ (storeAt m ρ q j)=j := by
  unfold decode storeAt
  split_ifs <;> simp_all [Nat.sub_add_cancel lo]

def raw (b : α → Bool) (σ : ℕ → α → ℕ) (A B Q ρ m x : ℕ)
    (s : ℕ × ℕ) (a : α) : ℕ × ℕ :=
  if s.2=0 then
    if s.1+1=Q then storeAt m ρ Q x else (s.1+1,0)
  else
    let j := decode m ρ s
    let v := s.1+ρ
    let y := if b a then base A B v else if j=v%m then v+1 else v
    storeAt m ρ y (σ j a)

noncomputable def step (f : ℕ → α → ℕ) (b : α → Bool) (σ : ℕ → α → ℕ)
    (n d A B K Q R ρ m C x u : ℕ) (s : ℕ × ℕ) (a : α) : ℕ × ℕ :=
  if s.1 < d then (if f s.1 a=s.1+1 then (s.1+1,0) else (n,0))
  else if s.1=n then (n,0)
  else if s.1=R then (d-(n-R+u),0)
  else
    let y := raw b σ A B Q ρ m x s a
    if d < y.1 ∧ y.1 ≤ s.1+1 ∧ y ∈ pool A B K Q R ρ (C*m) n then y else (n,0)

def lang (f : ℕ → α → ℕ) (b : α → Bool) (σ : ℕ → α → ℕ)
    (n d A B K Q R ρ m C x u : ℕ) : Language α :=
  {v | (v.foldl (step f b σ n d A B K Q R ρ m C x u) (0,0)).1 ≠ d}

lemma safe (hf : ∀ q y, q+1 ≤ f q y) (hp : Params A B K Q R ρ m C n d u)
    (b : α → Bool) (σ : ℕ → α → ℕ) (x : ℕ) :
    admissible f n d (lang f b σ n d A B K Q R ρ m C x u) := by
  let g := step f b σ n d A B K Q R ρ m C x u
  let S := pool A B K Q R ρ (C*m) n
  have ⟨aq,dq,qr,rn⟩ := hp.span
  have sz : S.card ≤ n+1 := by
    have lim := hp.spare
    have rm := hp.rm
    unfold S pool
    refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ _)
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le)
    simp only [card_product,card_range,Nat.card_Ico]
    omega
  have cl (s : ℕ × ℕ) (_ : s ∈ S) (a : α) : g s a ∈ S := by
    have sink : (n,0) ∈ S := mem_insert_self _ _
    simp only [g,step]
    split
    · split
      · exact ordinary (by omega)
      exact sink
    split
    · exact sink
    split
    · exact ordinary (by omega)
    split
    next ok => exact ok.2.2
    exact sink
  have := Batches.smallSet (g:=g) S sz (ordinary (by omega)) cl d
  refine ⟨this.1,this.2,?_⟩
  let rel (q z : ℕ) := n<z ∨ q=n ∨ (q=z ∧ q≤d) ∨ (d<q ∧ q≤z) ∨ (q≤d ∧ n+q<z+d)
  have keep (s : ℕ × ℕ) (z : ℕ) (a : α) (h : rel s.1 z) : rel (g s a).1 (f z a) := by
    have grow := hf z a
    have budget := hp.exit
    unfold rel at *
    simp only [g,step]
    split
    · split
      · change rel (s.1+1) (f z a)
        unfold rel
        by_cases same : s.1=z
        · subst z; omega
        omega
      exact Or.inr (Or.inl rfl)
    split
    · exact Or.inr (Or.inl rfl)
    split
    · change rel (d-(n-R+u)) (f z a)
      unfold rel
      omega
    split
    · change rel (raw b σ A B Q ρ m x s a).1 (f z a)
      unfold rel
      omega
    exact Or.inr (Or.inl rfl)
  have track (v : List α) : rel (v.foldl g (0,0)).1 (v.foldl f 0) := by
    induction v using List.reverseRecOn with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩))
    | append_singleton v a ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ a ih
  intro v live ne
  have bound := track v
  change (v.foldl g (0,0)).1 ≠ d
  unfold rel at bound
  omega


lemma synced (mp : 0 < m) (leg : Legal b σ m C) (path : Path σ w A T m C a)
    (lo : A ≤ Q) (qi : Q ≤ T-m) (tm : m ≤ T) (wt : T ≤ w.length)
    (blank : ∀ i, ∀ hi : i<w.length, T-m ≤ i → i<T → b w[i]=false)
    (last : a T < m) :
    a T=value (bits b w) a m A B Q T % m := by
  let P := T-m
  have pt : P+m=T := by unfold P; omega
  let v := value (bits b w) a m A B Q
  have useA (i : ℕ) (l : P ≤ i) (h : i<T) :
      a i < m ∧ a (i+1)=(a i+1)%m := by
    have hot : ∀ j, P ≤ j → j ≤ T → a j < m := by
      intro j pl jt
      by_contra! z
      have cold (k : ℕ) (jk : j ≤ k) (kt : k ≤ T) : m ≤ a k := by
        induction k,jk using Nat.le_induction with
        | base => exact z
        | succ k jk ih =>
          rw [path.next _ (by omega) (by omega) (by omega)]
          exact leg.cold _ _ (ih (by omega)) (blank _ _ (by omega) (by omega))
      exact last.not_ge (cold T jt le_rfl)
    exact ⟨hot i l h.le,(path.next _ (by omega) (by omega) h).trans
      (leg.hot _ _ (hot i l h.le) (blank _ _ l h))⟩
  have stepV (i : ℕ) (l : P ≤ i) (h : i<T) :
      v (i+1) = if a i=v i%m then v i+1 else v i := by
    have hi : i<w.length := by omega
    unfold v
    rw [value]
    simp [bits,hi,blank _ hi l h,show ¬ (i < Q) by omega]
  have go (i : ℕ) (l : P ≤ i) (h : i<T) (eq : a i=v i%m) :
      a (i+1)=v (i+1)%m := by
    rw [(useA i l h).2,stepV i l h,if_pos eq,eq,Nat.mod_add_mod]
  by_contra ne
  change a T ≠ v T%m at ne
  have bad (j : ℕ) (jl : P ≤ j) (jt : j ≤ T) : a j ≠ v j%m := by
    intro eq
    apply ne
    suffices ∀ i, j ≤ i → i ≤ T → a i=v i%m from this T jt le_rfl
    intro i ji it
    induction i,ji using Nat.le_induction with
    | base => exact eq
    | succ i ji ih => exact go i (by omega) (by omega) (ih (by omega))
  have init := (useA P le_rfl (by omega)).1
  have fixed (i : ℕ) (h : i ≤ m) : v (P+i)=v P ∧ a (P+i)=(a P+i)%m := by
    induction i with
    | zero => simp [Nat.mod_eq_of_lt init]
    | succ i ih =>
      obtain ⟨x,y⟩ := ih (by omega)
      rw [←Nat.add_assoc,stepV _ (by omega) (by omega),if_neg (bad _ (by omega) (by omega)),
        x,(useA (P+i) (by omega) (by omega)).2,y,Nat.mod_add_mod,Nat.add_assoc]
      exact ⟨rfl,rfl⟩
  let c := (v P%m + m-a P)%m
  have := Nat.mod_lt (v P%m+m-a P) mp
  obtain ⟨x,y⟩ := fixed c (by unfold c; omega)
  apply bad (P+c) (by omega) (by unfold c; omega)
  rw [x,y]
  unfold c
  rw [Nat.add_mod_mod,show a P+(v P%m+m-a P)=v P%m+m by omega,Nat.add_mod_right,Nat.mod_mod]


noncomputable def run (f : ℕ → α → ℕ) (b : α → Bool) (σ : ℕ → α → ℕ)
    (n d A B K Q R ρ m C x u : ℕ) (w : List α) (i : ℕ) :=
  (w.take i).foldl (step f b σ n d A B K Q R ρ m C x u) (0,0)

lemma one {s : ℕ × ℕ} (h : run f b σ n d A B K Q R ρ m C x u w i=s)
    (hi : i < w.length) :
    run f b σ n d A B K Q R ρ m C x u w (i+1)=
      step f b σ n d A B K Q R ρ m C x u s w[i] := by
  unfold run at *
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil,h]

lemma upper {s y : ℕ × ℕ} {l : α} (dq : d ≤ s.1) (qr : s.1<R) (rn : R<n)
    (rawY : raw b σ A B Q ρ m x s l=y) (dy : d<y.1) (ys : y.1 ≤ s.1+1)
    (poolY : y ∈ pool A B K Q R ρ (C*m) n) :
    step f b σ n d A B K Q R ρ m C x u s l=y := by
  simp [step,dq.not_gt,show s.1≠n by omega,qr.ne,rawY,dy,ys,poolY]

lemma launch (hp : Params A B K Q R ρ m C n d u) (ready : Ready f t w n d e r D)
    (xok : x<C*m) (b : α → Bool) (σ : ℕ → α → ℕ) :
    run f b σ n d A B K Q R ρ m C x u w Q=storeAt m ρ Q x := by
  have ⟨aq,dq,qr,rn⟩ := hp.span
  have len := ready.len
  have init (i : ℕ) (lt : i<Q) :
      run f b σ n d A B K Q R ρ m C x u w i=(i,0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi : i < w.length := by omega
      rw [one (ih (by omega)) hi]
      by_cases low : i<d
      · simp [step,low,ready.pre i hi low]
      exact upper (by simp; omega) (by simp; omega) rn (by simp [raw,lt.ne])
        (by simp; omega) (by simp) (ordinary lt)
  obtain ⟨j,jk,eq⟩ := hp.grid
  have bd : base A B Q=Q := by rw [eq,grid hp.bp]
  have enter := one (init (Q-1) (by omega)) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤Q)] at enter
  rw [enter]
  exact upper (by simp; omega) (by simp; omega) rn
    (by simp [raw,Nat.sub_add_cancel (by omega : 1≤Q)])
    dq (by simp [storeAt]; omega) (explicitState hp.bp hp.endg le_rfl qr xok bd)

lemma raw_step (path : Path σ w A T m C a)
    (h : ρ ≤ value (bits b w) a m A B Q i) (aq : A ≤ Q) (lo : Q ≤ i)
    (it : i < T) (hi : i < w.length) :
    raw b σ A B Q ρ m x (storeAt m ρ (value (bits b w) a m A B Q i) (a i)) w[i] =
      storeAt m ρ (value (bits b w) a m A B Q (i+1)) (a (i+1)) := by
  have tag : (storeAt m ρ (value (bits b w) a m A B Q i) (a i)).2 ≠ 0 := by
    unfold storeAt; split_ifs <;> simp
  rw [raw,if_neg tag,revive h,path.next i hi (by omega) it,value]
  simp only [storeAt,bits,hi,↓reduceDIte,if_neg lo.not_gt,Nat.sub_add_cancel h]

lemma track (leg : Legal b σ m C) (hp : Params A B K Q R ρ m C n d u)
    (ready : Ready f t w n d e r D) (wt : T ≤ w.length) (path : Path σ w A T m C a)
    (qi : Q ≤ i) (it : i ≤ T) (hi : value (bits b w) a m A B Q i < R) :
    run f b σ n d A B K Q R ρ m C (a Q) u w i =
      storeAt m ρ (value (bits b w) a m A B Q i) (a i) := by
  have ⟨aq,dq,qr,rn⟩ := hp.span
  obtain ⟨j,jk,eq⟩ := hp.grid
  let v := value (bits b w) a m A B Q
  have bound (l : ℕ) (ql : Q≤l) : Q ≤ v l := keeps hp.bp _ _ eq ql
  have mark (l : ℕ) (ql : Q≤l) (lt : l ≤ T) :
      base A B (v l)=v l ∨ a l=v l%m := by
    induction l,ql using Nat.le_induction with
    | base =>
      left
      unfold v
      rw [early _ _ _ _ le_rfl]
      rw [eq,grid hp.bp]
    | succ l ql ih =>
      have hh : l<w.length := by omega
      have recStep : v (l+1) =
          if b w[l] then base A B (v l) else if a l=v l%m then v l+1 else v l := by
        unfold v
        rw [value]
        simp [bits,hh,ql.not_gt]
      rw [recStep]
      cases h : b w[l] with
      | true =>
        left
        simp only [↓reduceIte]
        exact grid hp.bp A ((v l-A)/B)
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        by_cases al : a l=v l%m
        · right
          rw [if_pos al,path.next l hh (by omega) (by omega),
            leg.hot _ _ (by rw [al]; exact Nat.mod_lt _ hp.mp) h,al,Nat.mod_add_mod]
        left
        rw [if_neg al]
        exact (ih (by omega)).resolve_right al
  induction i,qi using Nat.le_induction with
  | base =>
    rw [early _ _ _ _ le_rfl]
    exact launch hp ready (path.ok _ aq it) _ _
  | succ i qi ih =>
    have old := backward hp.bp hp.endg hi
    have iw : i<w.length := by omega
    rw [one (ih (by omega) old) iw]
    have oi := bound i qi
    have ni := bound (i+1) (by omega)
    change Q ≤ value (bits b w) a m A B Q i at oi
    change Q ≤ value (bits b w) a m A B Q (i+1) at ni
    have grow : v (i+1) ≤ v i+1 := by
      have := (floorLow A B (v i)).2
      unfold v at *
      rw [value]
      split_ifs <;> omega
    unfold v at grow
    refine upper (by simp [storeAt]; omega) (by simp [storeAt]; omega) rn
      (raw_step path (by omega) aq qi (by omega) iw) (by simp [storeAt]; omega)
      (by simp [storeAt]; omega) ?_
    rcases mark (i+1) (by omega) it with bb|aa
    · exact explicitState hp.bp hp.endg ni hi (path.ok _ (by omega) it) bb
    unfold v at aa
    rw [storeAt,if_pos aa]
    exact implicit ni (by omega)


lemma reject (leg : Legal b σ m C) (hp : Params A B K Q R ρ m C n d u)
    (ready : Ready f t w n d e r D) (spare : n-R+u ≤ d-r)
    (ti : T ≤ R+e-u) (qo : Q ≤ q) (qu : q+R+e=T+R+u+ρ)
    (start : run f b σ n d A B K Q R ρ m C x u w T=(q-ρ,1))
    (blank : ∀ i, ∀ hi : i < w.length, T ≤ i → i < R+e → b w[i]=false) :
    w ∉ lang f b σ n d A B K Q R ρ m C x u := by
  have ⟨aq,dq,qr,rn⟩ := hp.span
  have len := ready.len
  have balance := ready.eqn
  have last (i : ℕ) (l : T ≤ i) (h : i ≤ R+e-u) :
      run f b σ n d A B K Q R ρ m C x u w i=(q+(i-T)-ρ,1) := by
    induction i,l using Nat.le_induction with
    | base => simpa using start
    | succ i l ih =>
      have iw : i < w.length := by omega
      rw [one (ih (by omega)) iw]
      have pos : ρ ≤ q+(i-T) := by omega
      have eq : q+(i+1-T)-ρ=q+(i-T)-ρ+1 := by omega
      refine upper (by simp; omega) (by simp; omega) rn ?_ (by simp; omega) (by simp; omega)
        (implicit (by omega) (by omega))
      have h0 := blank i iw l (by omega)
      have update := leg.hot _ _ (Nat.mod_lt (q+(i-T)) hp.mp) h0
      simp [raw,decode,h0,storeAt,Nat.sub_add_cancel pos,update,Nat.mod_add_mod,eq]
      omega
  have endQ := last (R+e-u) ti le_rfl
  rw [show q+(R+e-u-T)-ρ=R by omega] at endQ
  have first := one endQ (by omega)
  simp only [step,if_neg (by omega : ¬R < d),if_neg rn.ne,↓reduceIte] at first
  have tail (i : ℕ) (hi : R+e-u+1 ≤ i) (iw : i ≤ w.length) :
      run f b σ n d A B K Q R ρ m C x u w i = (d+i-w.length,0) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [first]
      congr 1
      omega
    | succ i lo ih =>
      have hw : i < w.length := by omega
      have hh := ready.tail i hw (by omega)
      have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
      rw [one (ih hw.le) hw]
      simp only [step,if_pos (by omega : d+i-w.length < d),if_pos unit]
      congr 1
      omega
  have out := tail w.length (by omega) le_rfl
  unfold run at out
  rw [List.take_length,Nat.add_sub_cancel] at out
  change ¬(w.foldl (step f b σ n d A B K Q R ρ m C x u) (0,0)).1 ≠ d
  rw [out]
  simp


def delay (B m u : ℕ) := (2*B-u)%m

lemma calibrate (_mp : 0 < m) (mb : m ∣ B) (rm : ρ < m) (le : R ≤ q+B)
    (lt : q < R) (clk : q%m=R%m) :
    ∃ u, u<2*B ∧ q+2*B=R+u+ρ ∧ delay B m u=ρ := by
  have := Nat.le_of_dvd (by omega : 0<B) mb
  refine ⟨q+2*B-R-ρ,by omega,by omega,?_⟩
  have div : m ∣ R-q := by
    have rq := Nat.mod_add_div R m
    have qq := Nat.mod_add_div q m
    rw [clk] at qq
    exact ⟨R/m-q/m,by rw [Nat.mul_sub]; omega⟩
  unfold delay
  rw [show 2*B-(q+2*B-R-ρ)=R-q+ρ by omega,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt rm]

def family (f : ℕ → α → ℕ) (b : α → Bool) (σ : ℕ → α → ℕ)
    (n d A B K R m C : ℕ) (idx : ℕ × ℕ × ℕ) : Language α :=
  let r := delay B m idx.2.2
  lang f b σ n d A B K (A+idx.1*B) R r m C (idx.2.1*m+r) idx.2.2

lemma cover (hf : ∀ q y, q+1 ≤ f q y) (b : α → Bool) (σ : ℕ → α → ℕ)
    (mp : 0 < m) (room : d+m < A) (bp : 0 < B) (rk : R=A+K*B)
    (sp : R+m+K*(C*m)<n) (bd : n-R+2*B ≤ d) :
    Forces f n d (K*(C*(2*B))) (fun w =>
      ∀ j<K, ∀ l<C, ∀ u<2*B, w ∈ family f b σ n d A B K R m C (j,l,u)) := by
  classical
  let I := range K ×ˢ range C ×ˢ range (2*B)
  refine ⟨I.image (family f b σ n d A B K R m C),card_image_le.trans ?_,?_,?_⟩
  · simp [I]
  · intro S h
    obtain ⟨⟨j,l,u⟩,hi,rfl⟩ := mem_image.mp h
    simp only [I,mem_product,mem_range] at hi
    apply safe hf
    exact ⟨mp,room,⟨j,hi.1,rfl⟩,rk,bp,Nat.mod_lt _ mp,sp,by change n-R+u ≤ d; omega⟩
  intro w hw j jk l lc u ub
  exact hw _ (mem_image_of_mem _ (show (j,l,u) ∈ I by simp [I,jk,lc,ub]))

end GateWidth.PhaseTest

open GateWidth GateWidth.Alternate GateWidth.PhaseTest in

theorem op_3013_phase_encoded_clock {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (b : α → Bool) (σ : ℕ → α → ℕ) (n d A B K R E m C : ℕ)
    (hf : ∀ q y, q+1 ≤ f q y) (leg : Legal b σ m C) (mp : 0 < m) (mb : m ∣ B)
    (da : d+m < A) (bp : 0 < B) (rk : R=A+K*B) (rn : R+6*B+1=n)
    (sp : m+K*(C*m) ≤ 6*B) (lo : d+E ≤ R) :
    Forces f n d (K*(C*(2*B))+(E+1)*20) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 6*B+1 < e → e ≤ E → 8*B+1 ≤ d-r →
      ∀ hu : n+e<w.length, b w[n+e]=false →
      ∀ a, Path σ w A (R+e-2*B) m C a → a (R+e-2*B)=R%m →
        loss (bits b w) a m A (R+e-2*B) < e) := by
  by_cases bd : 8*B+1 ≤ d
  · have pool := PhaseTest.cover (n:=n) hf b σ mp da bp rk (C:=C) (by omega) (by omega)
    let P (e : ℕ) (w : List α) :=
      ∀ r D, Ready f t w n d e r D → 6*B+1 < e → 8*B+1 ≤ d-r →
        ∀ hu : n+e < w.length, b w[n+e] = false →
        ∀ i, ∀ hi : i < w.length, R+e-3*B ≤ i → i < R+e → b w[i] = false
    have gaps := Forces.ranged (f:=f) (n:=n) (d:=d) (E+1) 20 P (by
      intro e he
      by_cases h : 6*B+1 < e
      · exact (Tiles.window (B:=3*B) (by omega : d<n) hf t b (by omega) (R:=R) (by omega)
          (e:=e) (by omega) (by omega) (by omega)).mono le_rfl
          (fun w q r D a _ s => q r D a (by omega))
      exact Forces.pure (fun w r D _ _ => False.elim (by omega)))
    refine (pool.joint gaps).mono le_rfl ?_
    rintro w ⟨accept,pay⟩ e r D ready be el spare hu miss a path last
    have gap := pay e (by omega) r D ready be spare hu miss
    by_contra! big
    let T := R+e-2*B
    obtain ⟨j,jk,le,lt⟩ := PhaseTest.cross (z:=bits b w) (a:=a) mp mb bp rk
      (by unfold T; omega : R≤T) (by unfold T; omega)
    let Q := A+j*B
    let v := PhaseTest.value (bits b w) a m A B Q T
    have qr : Q < R := by have := Nat.mul_lt_mul_of_pos_right jk bp; unfold Q; omega
    have aq : A ≤ Q := Nat.le_add_right _ _
    have qt : Q ≤ T := by unfold T; omega
    have len := ready.len
    have wt : T ≤ w.length := by unfold T; omega
    have mm := Nat.le_of_dvd bp mb
    have syncEnd : a T=v%m := PhaseTest.synced mp leg path aq
      (by unfold T; omega) (by unfold T; omega) wt
      (fun i hi l h => gap i hi (by omega) (by omega)) (last.trans_lt (Nat.mod_lt _ mp))
    have ok := path.ok Q aq qt
    let ρ := a Q % m
    have hr : ρ < m := Nat.mod_lt _ mp
    obtain ⟨u,ub,eq,enc⟩ := calibrate mp mb hr le lt (syncEnd.symm.trans last)
    have pars : Params A B K Q R ρ m C n d u :=
      ⟨mp,da,⟨j,jk,rfl⟩,rk,bp,hr,by omega,by omega⟩
    have tracked := PhaseTest.track leg pars ready wt path qt le_rfl lt
    change PhaseTest.run f b σ n d A B K Q R ρ m C (a Q) u w T=storeAt m ρ v (a T) at tracked
    rw [storeAt,if_pos syncEnd] at tracked
    change v+2*B=R+u+ρ at eq
    have qv : Q≤v := PhaseTest.keeps bp _ _ (K:=j) rfl qt
    have outside := PhaseTest.reject leg pars ready (by omega) (by unfold T; omega : T ≤ R+e-u)
      qv (by unfold T; omega) tracked (fun i hi l h => gap i hi (by unfold T at l; omega) h)
    have paid := accept j jk (a Q/m) ((Nat.div_lt_iff_lt_mul mp).mpr ok) u ub
    change w ∈ PhaseTest.lang f b σ n d A B K Q R (delay B m u) m C
      (a Q/m*m+delay B m u) u at paid
    rw [enc,show a Q/m*m+ρ=a Q by unfold ρ; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]] at paid
    exact outside paid
  exact Forces.pure fun w e r D _ _ _ _ => False.elim (by omega)
