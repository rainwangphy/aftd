import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013UnanchoredGapRule
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover

/-!
# op_3013_post_jump_density

Topic: automata   Node: 770fed122faa

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover, experiment 86112 and backward.md. Absolute coordinates with two independent letter tests.

Assume A+C+K+1≤n. At most 6CK admissible factors force the following on Ready words with d−r≥K+1 and d+e≤A, e<C. Take two predicates F and G. Let P be the first F from A and suppose P>A. Let Y≥0 satisfy P+Y<A+e and suppose an F occurs in [A+e−Y,A+e]. If there is a G at P+C+Y then there are at least K hits of G in [P+C,P+C+Y).
-/

namespace GateWidth.Horizon
open GateWidth.Anchor
open scoped Classical
variable {α : Type}
set_option maxHeartbeats 2800000

noncomputable def amount (G : α → Prop) (w : List α) (i j : ℕ) :=
  ((Finset.Ico i j).filter fun z => ∃ h : z < w.length, G w[z]).card

lemma amount_mono {G : α → Prop} {w : List α} {l i j u : ℕ} (a : l ≤ i) (b : j ≤ u) :
    amount G w i j ≤ amount G w l u := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico a b)

lemma amount_step {G : α → Prop} {w : List α} {l i : ℕ} (lo : l ≤ i) (hi : i < w.length) :
    amount G w l (i+1) = amount G w l i + if G w[i] then 1 else 0 := by
  unfold amount
  rw [Nat.Ico_succ_right_eq_insert_Ico lo,Finset.filter_insert]
  simp only [show (∃ h : i < w.length, G w[i]) ↔ G w[i] from ⟨by rintro ⟨_,h⟩; exact h,fun h => ⟨hi,h⟩⟩]
  split <;> simp

/-- The first gate is used twice. The last gate passes the (k+1)st match. -/
structure Clock (α : Type) where
  f : ℕ → α → ℕ
  F : α → Prop
  G : α → Prop
  n : ℕ
  d : ℕ
  A : ℕ
  W : ℕ
  δ : ℕ
  b : ℕ
  k : ℕ

namespace Clock
variable (g : Clock α)
def V := g.n-g.k-2

structure Ok : Prop where
  up : ∀ q z, q+1 ≤ g.f q z
  spare : g.k+2 ≤ g.d
  jump : 1 ≤ g.δ
  land : g.d+g.δ ≤ g.A
  order : g.A < g.W
  room : g.W < g.V

lemma sizes (ok : g.Ok) :
    g.k+2 ≤ g.d ∧ 1 ≤ g.δ ∧ g.d+g.δ ≤ g.A ∧ g.A < g.W ∧ g.W < g.V ∧ g.V+g.k+2=g.n := by
  rcases ok with ⟨_,a,b,c,d,e⟩
  unfold V at *
  omega

def bit (i : ℕ) := if g.b=2 then min i 1 else i%2
def slot (i : ℕ) := if g.bit i=0 then g.A else g.n-1
def store (i : ℕ) := if i=g.k then g.W else g.V+1+i

noncomputable def early (q : ℕ) (z : α) :=
  if g.F z then
    if (if q=g.A then 0 else 1) = min g.b 1 then g.A+1-g.δ else g.A+1
  else if q=g.A ∨ g.b=2 then g.n-1 else g.A

noncomputable def late (q : ℕ) (z : α) :=
  let i := if q=g.W then g.k else q-g.V-1
  if g.G z then (if i=0 then g.W+1 else g.store (i-1)) else q

noncomputable def step (q : ℕ) (z : α) :=
  if q < g.d then (if g.f q z=q+1 then q+1 else g.n)
  else if g.n ≤ q then g.n
  else if q=g.A ∨ q=g.n-1 then g.early q z
  else if q=g.W ∨ g.V < q then g.late q z
  else if q < g.V then q+1 else g.d-g.k-2

def lang : Language α := {w : List α | w.foldl g.step 0 ≠ g.d}

def tracks (q r : ℕ) := g.n < r ∨ q=g.n ∨ (q=r ∧ q ≤ g.d) ∨
    (g.d < q ∧ q ≤ g.V ∧ q ≤ r) ∨ (q=g.n-1 ∧ g.A ≤ r) ∨
    (g.V < q ∧ q < g.n-1 ∧ g.W ≤ r) ∨ (q < g.d ∧ g.n+1+q ≤ r+g.d)

lemma early_range (ok : g.Ok) (q : ℕ) (z : α) :
    g.early q z=g.n-1 ∨ (g.d < g.early q z ∧ g.early q z ≤ g.A+1) := by
  have := g.sizes ok
  unfold early
  split_ifs <;> omega

lemma late_range (ok : g.Ok) (q : ℕ) (z : α) (hi : q < g.n-1) (lo : q=g.W ∨ g.V < q) :
    g.late q z=g.W ∨ g.late q z=g.W+1 ∨ g.V < g.late q z ∧ g.late q z < g.n-1 := by
  have := g.sizes ok
  unfold late store
  dsimp only
  split_ifs <;> omega

lemma bounds (ok : g.Ok) (q : ℕ) (z : α) (_ : q ≤ g.n) : g.step q z ≤ g.n := by
  have := g.sizes ok
  unfold step
  split
  · split <;> omega
  split
  · omega
  split
  · have := g.early_range ok q z
    omega
  split
  · rename_i h
    have := g.late_range ok q z (by omega) h
    omega
  split <;> omega

lemma keep (ok : g.Ok) (q r : ℕ) (z : α) (h : g.tracks q r) :
    g.tracks (g.step q z) (g.f r z) := by
  have := g.sizes ok
  have grow := ok.up r z
  unfold tracks at *
  unfold step
  split
  · split
    · by_cases eq : q=r
      · subst q; omega
      omega
    omega
  split
  · omega
  split
  · have := g.early_range ok q z
    omega
  split
  · rename_i l
    have := g.late_range ok q z (by omega) l
    omega
  split <;> omega

lemma safe (ok : g.Ok) : admissible g.f g.n g.d g.lang := by
  have sm := small g.step {q | q ≠ g.d} g.n (g.bounds ok)
  refine ⟨sm.1,sm.2,?_⟩
  have track (w : List α) : g.tracks (w.foldl g.step 0) (w.foldl g.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩))
    | append_singleton w z ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact g.keep ok _ _ _ ih
  intro w live ne
  change w.foldl g.step 0 ≠ g.d
  have h := track w
  have := g.sizes ok
  unfold tracks at h
  omega

def atQ (w : List α) (i q : ℕ) : Prop := (w.take i).foldl g.step 0=q
variable {w : List α} {i j q e r D P R T : ℕ} {t : α → ℕ}

lemma one (h : g.atQ w i q) (hi : i < w.length) :
    g.atQ w (i+1) (g.step q w[i]) := by
  unfold atQ at *
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,h]
  rfl

lemma front (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D) : g.atQ w g.A g.A := by
  have := g.sizes ok
  have len := ready.len
  apply segment w g.step (fun i => i) 0 g.A rfl (by omega) (by omega)
  intro i _ hi hi'
  unfold step
  by_cases low : i < g.d
  · rw [if_pos low,if_pos (ready.pre i hi' low)]
  split_ifs <;> omega

lemma walk (ok : g.Ok) (h : g.atQ w i q) (le : i ≤ j) (hw : j ≤ w.length)
    (start : g.d < q) (stop : q+j-i ≤ g.V) (avoid : q+j ≤ g.A+i ∨ g.A < q)
    (avoid' : q+j ≤ g.W+i ∨ g.W < q) : g.atQ w j (q+j-i) := by
  apply segment w g.step (fun k => q+k-i) i j (by simpa [atQ] using h) le hw
  intro k ik kj hk
  unfold step
  have := g.sizes ok
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  omega

lemma counting (ok : g.Ok) (atA : g.atQ w i g.A) (first : First w g.F i j) :
    g.atQ w (j+1) (if g.bit (j-i)=min g.b 1 then g.A+1-g.δ else g.A+1) := by
  have := g.sizes ok
  have start : g.slot 0=g.A := by simp [slot,bit]
  have wait : g.atQ w j (g.slot (j-i)) := by
    apply segment w g.step (fun k => g.slot (k-i)) i j
      (by simpa [atQ,start] using atA) first.le first.lt.le
    intro k ik kj hk
    have miss := first.prior k hk ik kj
    have decide : g.slot (k-i)=g.A ∨ g.slot (k-i)=g.n-1 := by unfold slot; split <;> omega
    unfold step
    rw [if_neg (by omega),if_neg (by omega),if_pos decide,early,if_neg miss]
    unfold slot bit
    split_ifs <;> omega
  have out := g.one wait first.lt
  have decide : g.slot (j-i)=g.A ∨ g.slot (j-i)=g.n-1 := by unfold slot; split <;> omega
  unfold step at out
  rw [if_neg (by omega),if_neg (by omega),if_pos decide,early,if_pos first.hit] at out
  have read : (if g.slot (j-i)=g.A then 0 else 1) = g.bit (j-i) := by
    unfold slot bit
    split_ifs <;> omega
  rwa [read] at out

lemma transfer (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D)
    (l : First w g.F g.A P) (h : First w g.F (P+g.δ) R)
    (jump : g.bit (P-g.A)=min g.b 1) (pass : g.bit (R-(P+g.δ))≠min g.b 1)
    (endTime : R+(g.W-g.A) < w.length) :
    g.atQ w (R+(g.W-g.A)) g.W := by
  have := g.sizes ok
  have pl := l.le
  have rl := h.le
  have first := g.counting ok (g.front ok ready) l
  rw [if_pos jump] at first
  have run := g.walk ok first (j:=P+g.δ) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show g.A+1-g.δ+(P+g.δ)-(P+1)=g.A by omega] at run
  have next := g.counting ok run h
  rw [if_neg pass] at next
  have coast := g.walk ok next (j:=R+(g.W-g.A)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rwa [show g.A+1+(R+(g.W-g.A))-(R+1)=g.W by omega] at coast

lemma use_store (ok : g.Ok) (l : ℕ) (kl : l ≤ g.k) (z : α) :
    g.step (g.store l) z = if g.G z then
      (if l=0 then g.W+1 else g.store (l-1)) else g.store l := by
  have := g.sizes ok
  have valid : g.store l=g.W ∨ g.V < g.store l ∧ g.store l < g.n-1 := by
    unfold store; split <;> omega
  have read : (if g.store l=g.W then g.k else g.store l-g.V-1) = l := by
    unfold store; split_ifs <;> omega
  unfold step
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  unfold late
  rw [read]

lemma ordinal (ok : g.Ok) (h : g.atQ w i g.W) (le : i ≤ T)
    (hi : T < w.length) (hit : g.G w[T]) (skips : amount g.G w i T = g.k) :
    g.atQ w (T+1) (g.W+1) := by
  have scan : g.atQ w T (g.store (g.k-amount g.G w i T)) := by
    apply segment w g.step (fun j => g.store (g.k-amount g.G w i j)) i T
      (by simpa [store,amount,atQ] using h) le hi.le
    intro j ij jt hj
    have b : amount g.G w i (j+1) ≤ g.k :=
      le_trans (amount_mono (le_refl i) jt) skips.le
    rw [amount_step ij hj] at b
    rw [g.use_store ok _ (by omega),amount_step ij hj]
    by_cases yes : g.G w[j]
    · rw [if_pos yes] at b
      rw [if_pos yes, if_pos yes,if_neg (by omega)]
      rw [show g.k-amount g.G w i j-1=g.k-(amount g.G w i j+1) by omega]
    rw [if_neg yes,if_neg yes,Nat.add_zero]
  rw [skips,Nat.sub_self] at scan
  have out := g.one scan hi
  rwa [g.use_store ok _ (by omega),if_pos hit,if_pos rfl] at out

lemma finish (ok : g.Ok) (ready : Ready g.f t w g.n g.d e r D)
    (spare : g.k+2 ≤ g.d-r) (h : g.atQ w (g.W+e+1) (g.W+1)) : w ∉ g.lang := by
  have := g.sizes ok
  have len := ready.len
  have eq := ready.eqn
  have hr := ready.hr
  have top := g.walk ok h (j:=g.V+e) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [show g.W+1+(g.V+e)-(g.W+e+1)=g.V by omega] at top
  have out := g.one top (by omega)
  unfold step at out
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)] at out
  have last : (w.take w.length).foldl g.step 0 = g.d+w.length-w.length := by
    apply segment w g.step (fun k => g.d+k-w.length) (g.V+e+1) w.length ?_ (by omega) le_rfl
    · intro i ik _ hi
      have := ready.tail i hi (by omega)
      have unit := ready.ht w[i] (g.d+i-w.length) (by omega) (by omega)
      unfold step
      rw [if_pos (by omega),if_pos unit]
      omega
    · rw [show g.d+(g.V+e+1)-w.length=g.d-g.k-2 by omega]
      exact out
  rw [List.take_length,Nat.add_sub_cancel] at last
  exact fun h => h last

def tested (w : List α) := g.Ok → w ∈ g.lang

lemma pay : Forces g.f g.n g.d 1 g.tested := by
  by_cases ok : g.Ok
  · exact ⟨{g.lang},by simp,by simpa using g.safe ok,fun _ h _ => h _ (by simp)⟩
  exact Forces.pure fun _ ok' => False.elim (ok ok')

end Clock

variable {f : ℕ → α → ℕ} {F G : α → Prop} {t : α → ℕ}
variable {n d A C e r D P R Y X K T S W δ : ℕ} {w : List α}

def checked (f : ℕ → α → ℕ) (F G : α → Prop) (n d A C K : ℕ) (w : List α) :=
  ∀ l < C, ∀ a < 2, ∀ b < 3, ∀ k < K,
    (Clock.mk f F G n d A (A+l) (C-l+a) b k).tested w

lemma budget (f : ℕ → α → ℕ) (F G : α → Prop) (n d A C K : ℕ) :
    Forces f n d (C*(2*(3*(K*1)))) (checked f F G n d A C K) := by
  exact Forces.ranged C (2*(3*(K*1)))
    (fun l w => ∀ a < 2, ∀ b < 3, ∀ k < K,
      (Clock.mk f F G n d A (A+l) (C-l+a) b k).tested w)
    (fun l _ => Forces.ranged 2 (3*(K*1))
      (fun a w => ∀ b < 3, ∀ k < K,
        (Clock.mk f F G n d A (A+l) (C-l+a) b k).tested w)
      (fun a _ => Forces.ranged 3 (K*1)
        (fun b w => ∀ k < K, (Clock.mk f F G n d A (A+l) (C-l+a) b k).tested w)
        (fun b _ => Forces.ranged K 1
          (fun k => (Clock.mk f F G n d A (A+l) (C-l+a) b k).tested)
          (fun k _ => Clock.pay (Clock.mk f F G n d A (A+l) (C-l+a) b k)))))

lemma choose_bit (pos : A < P) (lo : P+δ ≤ R) :
    ∃ a < 2, ∃ b < 3, P+(δ+a) ≤ R ∧
      (if b=2 then min (P-A) 1 else (P-A)%2)=min b 1 ∧
      (if b=2 then min (R-(P+(δ+a))) 1 else (R-(P+(δ+a)))%2)≠min b 1 := by
  by_cases eq : P+δ=R
  · exact ⟨0,by decide,2,by decide,by omega,by split <;> omega,by split <;> omega⟩
  let b := (P-A)%2
  by_cases same : (R-(P+δ))%2=b
  · exact ⟨1,by decide,b,by unfold b; omega,by omega,
      by unfold b; split <;> omega,by unfold b at *; split <;> omega⟩
  exact ⟨0,by decide,b,by unfold b; omega,by omega,
    by unfold b; split <;> omega,by unfold b at *; split <;> omega⟩

lemma forceCount (checks : checked f F G n d A C K w)
    (ready : Ready f t w n d e r D) (spare : K+1 ≤ d-r) (left : d+e ≤ A)
    (right : A+C+K+1 ≤ n) (short : e < C) (start : A < P) (first : First w F A P)
    (pbound : P+Y < A+e) (xs : A+e ≤ S+Y) (se : S ≤ A+e)
    (hs : S < w.length) (pulse : F w[S]) (ht : P+C+Y < w.length)
    (goal : G w[P+C+Y]) : K ≤ amount G w (P+C) (P+C+Y) := by
  let l := P+C+Y-(A+e)
  have prop : 0 < l ∧ l < C ∧ A+l+e=P+C+Y ∧ P+(C-l) ≤ S ∧ P+(C-l)+l=P+C := by
    unfold l
    omega
  obtain ⟨R,rs,second⟩ := find_first w F (P+(C-l)) S prop.2.2.2.1 hs pulse
  have rl := second.le
  obtain ⟨a,ha,b,hb,low,jump,pass⟩ := choose_bit start rl
  let k := amount G w (R+l) (P+C+Y)
  by_contra! few
  have kk : k < K := lt_of_le_of_lt (amount_mono (by omega : P+C ≤ R+l)
    (le_refl (P+C+Y))) few
  let g := Clock.mk f F G n d A (A+l) (C-l+a) b k
  have ok : g.Ok := by
    have := ready.hf
    constructor <;> dsimp [g,Clock.V] <;> first | assumption | omega
  have next : First w F (P+(C-l+a)) R :=
    ⟨low,second.lt,second.hit,fun i hi ih ie => second.prior i hi (by omega) ie⟩
  have move := g.transfer ok ready first next jump pass (by dsimp [g]; omega)
  have atW : g.atQ w (R+l) g.W := by
    rwa [show g.W-g.A=l by dsimp [g]; omega] at move
  have last := g.ordinal ok atW (by omega) ht goal (by rfl)
  have timed : P+C+Y=g.W+e := by dsimp [g]; omega
  rw [timed] at last
  exact g.finish ok ready (by dsimp [g]; omega) last (checks l prop.2.1 a ha b hb k kk ok)

end GateWidth.Horizon

open GateWidth GateWidth.Horizon GateWidth.Anchor in
theorem op_3013_post_jump_density {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (F G : α → Prop) (n d A C K : ℕ) (right : A+C+K+1 ≤ n) :
    Forces f n d (6*C*K) (fun w =>
      ∀ e r D, Ready f t w n d e r D → K+1 ≤ d-r → d+e ≤ A → e < C →
      ∀ P S Y, A < P → First w F A P → P+Y < A+e →
        A+e ≤ S+Y → S ≤ A+e → ∀ hs : S < w.length, F w[S] →
        ∀ ht : P+C+Y < w.length, G w[P+C+Y] →
        K ≤ amount G w (P+C) (P+C+Y)) := by
  refine (budget f F G n d A C K).mono (by exact le_of_eq (by ring)) ?_
  intro w checks e r D ready spare left short P S Y start first pbound xs se hs pulse ht goal
  exact forceCount checks ready spare left right short start first pbound xs se hs pulse ht goal
