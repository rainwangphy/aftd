import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_anchored_tail_agreement

Topic: automata   Node: 28b6f74dc03a

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Alternating waits for op_3013_missing_marker_cover. See alternating.md in the campaign and experiments 84996, 85013 and 85108 with the dfa_anchored_tail tool.

For every positive Y with d+1+9Y≤n and any two letter predicates C,F, at most 64Y admissible factors force agreement on F throughout the final Y+1 letters of every Ready word with r<d, excess e≥6Y and first C after d at p in [d+1+e−Y,d+1+e).
-/

namespace GateWidth.Anchor
variable {α : Type}
set_option maxHeartbeats 2000000

/-- Mode 0 or 1 jumps on this parity at the second gate. Mode 2 jumps
at the end on a hit. Mode 3 only waits. -/
structure Plan (α : Type) where
  f : ℕ → α → ℕ
  C : α → Prop
  F : α → Prop
  n : ℕ
  d : ℕ
  W : ℕ
  J : ℕ
  δ : ℕ
  b : ℕ

namespace Plan
variable (g : Plan α)

def E := if g.b < 2 then g.n-1 else g.n

def slot (i : ℕ) := if g.b < 2 ∧ i%2 = 1 then g.n else g.J

def after := if g.J < g.E then g.J+1 else g.d-1

noncomputable def step (q : ℕ) (z : α) : ℕ := by
  classical
  exact if q < g.d then min (g.d+1) (g.f q z)
    else if q = g.W ∧ ¬g.C z then q
    else if q=g.J ∨ (g.b < 2 ∧ q=g.n) then
      if ¬g.F z then (if g.b < 2 ∧ q=g.J then g.n else g.J)
      else if g.b < 2 ∧ (if q=g.J then 0 else 1) = g.b then g.J+1-g.δ
      else g.after
    else if q < g.E then q+1
    else if g.b=2 ∧ g.F z then g.n+1-g.δ
    else if g.b < 2 then g.d-1 else g.d

def lang : Language α := {w : List α | w.foldl g.step 0 ≠ g.d}

structure Ok : Prop where
  pos : 0 < g.d
  fst : g.d < g.W
  snd : g.W < g.J
  top : g.J < g.n
  up : ∀ q a, q+1 ≤ g.f q a
  alt : g.b < 2 → 1 ≤ g.δ ∧ g.W+g.δ ≤ g.J
  back : g.b=2 → 1 ≤ g.δ ∧ g.J+g.δ ≤ g.n

def tracks (q z : ℕ) : Prop :=
  g.n < z ∨ (q=z ∧ q ≤ g.d) ∨ (g.d < q ∧ q ≤ z) ∨
    (q=g.n ∧ g.b<2 ∧ g.J ≤ z) ∨ (q=g.d-1 ∧ g.n ≤ z)

lemma bounds (ok : g.Ok) (q : ℕ) (a : α) (h : q ≤ g.n) : g.step q a ≤ g.n := by
  rcases ok with ⟨pos,fst,snd,top,up,alt,back⟩
  unfold step after E
  split_ifs <;> omega

lemma keep (ok : g.Ok) (q z : ℕ) (a : α) (h : g.tracks q z) :
    g.tracks (g.step q a) (g.f z a) := by
  rcases ok with ⟨pos,fst,snd,top,up,alt,back⟩
  have grow := up z a
  unfold tracks at *
  unfold step
  by_cases low : q < g.d
  · rw [if_pos low]
    by_cases same : q=z
    · subst q; omega
    omega
  rw [if_neg low]
  unfold after E
  split_ifs <;> omega

lemma safe (ok : g.Ok) : admissible g.f g.n g.d g.lang := by
  have sm := small g.step {q | q ≠ g.d} g.n (g.bounds ok)
  refine ⟨sm.1,sm.2,?_⟩
  have track (w : List α) : g.tracks (w.foldl g.step 0) (w.foldl g.f 0) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩)
    | append_singleton w z ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact g.keep ok _ _ _ ih
  intro w live good
  change w.foldl g.step 0 ≠ g.d
  have h := track w
  have := ok.pos
  have := ok.top
  have := ok.snd
  have := ok.fst
  unfold tracks at h
  omega

def atQ (w : List α) (i q : ℕ) : Prop := (w.take i).foldl g.step 0 = q

variable {w : List α} {i j q : ℕ}

lemma one (h : g.atQ w i q) (hi : i < w.length) :
    g.atQ w (i+1) (g.step q w[i]) := by
  unfold atQ at *
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,h]
  rfl

lemma walk (ok : g.Ok) (h : g.atQ w i q) (le : i ≤ j) (hw : j ≤ w.length)
    (start : g.W < q) (stop : q+j-i ≤ g.E) (avoid : q+j ≤ g.J+i ∨ g.J < q) :
    g.atQ w j (q+j-i) := by
  have := ok.fst
  have := ok.snd
  have : g.E ≤ g.n := by unfold E; split <;> omega
  apply segment w g.step (fun k => q+k-i) i j (by simpa [atQ] using h) le hw
  intro k ik kj hk
  unfold step
  rw [if_neg (by omega),if_neg (by rintro ⟨_,_⟩; omega),if_neg (by omega),if_pos (by omega)]
  omega

lemma wait (g : Plan α) (ok : g.Ok) (h : g.atQ w i g.J) (le : i ≤ j) (hw : j ≤ w.length)
    (miss : ∀ k, ∀ hk : k < w.length, i ≤ k → k < j → ¬g.F w[k]) :
    g.atQ w j (g.slot (j-i)) := by
  have := ok.fst
  have := ok.snd
  have := ok.top
  apply segment w g.step (fun k => g.slot (k-i)) i j (by simpa [slot,atQ] using h) le hw
  intro k ik kj hk
  have no := miss k hk ik kj
  unfold slot
  split
  · unfold step
    rw [if_neg (by omega), if_neg (by rintro ⟨_,_⟩; omega), if_pos (by omega),if_pos no]
    split_ifs <;> omega
  · unfold step
    rw [if_neg (by omega), if_neg (by rintro ⟨_,_⟩; omega), if_pos (by omega),if_pos no]
    split_ifs <;> omega

lemma release (ok : g.Ok) (i : ℕ) (z : α) (hit : g.F z) :
    g.step (g.slot i) z = if g.b<2 ∧ i%2=g.b then g.J+1-g.δ else g.after := by
  have := ok.fst
  have := ok.snd
  have := ok.top
  unfold slot
  split
  · unfold step
    rw [if_neg (by omega), if_neg (by rintro ⟨_,_⟩; omega), if_pos (by omega),
      if_neg (not_not.mpr hit), if_neg (by omega : ¬g.n=g.J)]
    split_ifs <;> omega
  · unfold step
    rw [if_neg (by omega), if_neg (by rintro ⟨_,_⟩; omega), if_pos (by omega),
      if_neg (not_not.mpr hit), if_pos (rfl : g.J=g.J)]
    split_ifs <;> omega

end Plan
end GateWidth.Anchor

namespace GateWidth.Anchor

variable {α : Type}
set_option maxHeartbeats 2000000

structure First (w : List α) (C : α → Prop) (u i : ℕ) : Prop where
  le : u ≤ i
  lt : i < w.length
  hit : C w[i]
  prior : ∀ j, ∀ hj : j < w.length, u ≤ j → j < i → ¬C w[j]

lemma find_first (w : List α) (C : α → Prop) (u v : ℕ) (uv : u ≤ v)
    (hv : v < w.length) (hit : C w[v]) : ∃ i ≤ v, First w C u i := by
  classical
  let p (i : ℕ) := u ≤ i ∧ ∃ hi : i < w.length, C w[i]
  have ex : ∃ i, p i := ⟨v,uv,hv,hit⟩
  obtain ⟨h,hw,hc⟩ := Nat.find_spec ex
  exact ⟨_,Nat.find_min' ex ⟨uv,hv,hit⟩,h,hw,hc,
    fun j hj uj ji bad => Nat.find_min ex ji ⟨uj,hj,bad⟩⟩

namespace Plan

variable (g : Plan α) {w : List α} {t : α → ℕ} {p v u e r D : ℕ}

lemma front (ok : g.Ok) (a : Ready g.f t w g.n g.d e r D)
    (h : First w g.C (g.d+1) p) (wp : g.W ≤ p)
    (eq : u+g.W=p+g.J) (l : First w g.F u v) :
    g.atQ w v (g.slot (v-u)) := by
  have := ok.fst
  have := ok.snd
  have := ok.top
  have pw := h.lt
  have uw := l.le
  have vw := l.lt
  have pre : g.atQ w g.W g.W := by
    apply segment w g.step (fun i => i) 0 g.W rfl (by omega) (by omega)
    intro i _ wi hw
    unfold step
    by_cases low : i < g.d
    · rw [if_pos low,a.pre i hw low]
      omega
    rw [if_neg low,if_neg (by rintro ⟨_,_⟩; omega),if_neg (by omega),
      if_pos (by unfold E; split <;> omega)]
  have stall : g.atQ w p g.W := by
    apply segment w g.step (fun _ => g.W) g.W p pre wp pw.le
    intro k wk kp hw
    unfold step
    rw [if_neg (by omega),if_pos ⟨rfl,h.prior k hw (by omega) kp⟩]
  have openW : g.atQ w (p+1) (g.W+1) := by
    have good := g.one stall pw
    unfold step at good
    rw [if_neg (by omega),if_neg (fun y => y.2 h.hit),if_neg (by omega),
      if_pos (by unfold E; split <;> omega)] at good
    exact good
  have run := g.walk ok openW (j:=u) (by omega) (by omega) (by omega)
    (by unfold E; split <;> omega) (by omega)
  rw [show g.W+1+u-(p+1) = g.J by omega] at run
  exact g.wait ok run l.le l.lt.le l.prior

lemma done (ok : g.Ok) (a : Ready g.f t w g.n g.d e r D) (rd : r < g.d)
    (last : g.atQ w (g.E+e+1) (if g.b < 2 then g.d-1 else g.d)) :
    w ∉ g.lang := by
  have dd := ok.pos
  have hd := a.hd
  have len := a.len
  have eqn := a.eqn
  have stop : g.atQ w w.length g.d := by
    by_cases mode : g.b < 2
    · rw [if_pos mode, E, if_pos mode,show g.n-1+e+1=g.n+e by omega] at last
      have hl : g.n+e < w.length := by omega
      have st := a.tail (g.n+e) hl (by omega)
      have unit := a.ht w[g.n+e] (g.d-1) (by omega) (by omega)
      have res := g.one last hl
      unfold step at res
      rw [if_pos (by omega),unit,show min (g.d+1) (g.d-1+1)=g.d by omega,← len] at res
      exact res
    rw [if_neg mode,E,if_neg mode,← len] at last
    exact last
  unfold atQ at stop
  rw [List.take_length] at stop
  exact fun h => h stop

lemma coast (ok : g.Ok) (a : Ready g.f t w g.n g.d e r D) (rd : r < g.d)
    (pass : g.atQ w (g.J+e+1) g.after) (plain : g.b ≠ 2) :
    w ∉ g.lang := by
  apply g.done ok a rd
  have := ok.fst
  have := ok.snd
  have := ok.top
  have len := a.len
  have bound : g.J ≤ g.E ∧ g.E ≤ g.n := by unfold E; split <;> omega
  by_cases edge : g.J=g.E
  · have m : g.b<2 := by unfold E at edge; split at edge <;> omega
    rw [after,if_neg (by omega),edge] at pass
    rwa [if_pos m]
  rw [after,if_pos (by omega)] at pass
  have run := g.walk ok pass (j:=g.E+e) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show g.J+1+(g.E+e)-(g.J+e+1)=g.E by omega] at run
  have out := g.one run (by omega)
  have inner : g.b < 2 → g.E < g.n := by unfold E; split <;> omega
  unfold step at out
  rw [if_neg (by omega),if_neg (by rintro ⟨_,_⟩; omega),if_neg (by omega),
    if_neg (lt_irrefl _),if_neg (fun h => plain h.1)] at out
  exact out

lemma two (ok : g.Ok) (a : Ready g.f t w g.n g.d e r D) (rd : r < g.d)
    (m : g.b < 2) (l : First w g.F u v) (k : First w g.F (v+g.δ) p)
    (jump : (v-u)%2=g.b) (free : (p-(v+g.δ))%2≠g.b) (timed : p=g.J+e)
    (front : g.atQ w v (g.slot (v-u))) : w ∉ g.lang := by
  have := ok.fst
  have := ok.snd
  have := ok.top
  obtain ⟨lo,high⟩ := ok.alt m
  have := k.le
  have := k.lt
  have first := g.one front l.lt
  rw [release g ok _ _ l.hit,if_pos ⟨m,jump⟩] at first
  have run := g.walk ok first (j:=v+g.δ) (by omega) (by omega) (by omega)
    (by unfold E; split <;> omega) (by omega)
  rw [show g.J+1-g.δ+(v+g.δ)-(v+1) = g.J by omega] at run
  have hold := g.wait ok run k.le k.lt.le k.prior
  have letgo := g.one hold k.lt
  rw [release g ok _ _ k.hit,if_neg (fun h => free h.2),timed] at letgo
  exact g.coast ok a rd letgo (by omega)

lemma cross (ok : g.Ok) (a : Ready g.f t w g.n g.d e r D) (rd : r < g.d)
    (m : g.b = 2) (l : First w g.F u v)
    (phase : v+g.n+g.δ=g.n+e+g.J)
    (hh : v+g.n-g.J < w.length) (hit : g.F w[v+g.n-g.J])
    (hu : g.n+e < w.length) (miss : ¬g.F w[g.n+e])
    (front : g.atQ w v (g.slot (v-u))) : w ∉ g.lang := by
  have := ok.fst
  have := ok.snd
  have := ok.top
  obtain ⟨lo,high⟩ := ok.back m
  have top : g.E = g.n := by unfold E; split <;> omega
  have first := g.one front l.lt
  rw [release g ok _ _ l.hit,if_neg (by omega),after,if_pos (by omega)] at first
  have run := g.walk ok first (j:=v+g.n-g.J) (by omega) hh.le (by omega)
    (by omega) (by omega)
  rw [show g.J+1+(v+g.n-g.J)-(v+1) = g.n by omega] at run
  have jump := g.one run hh
  unfold step at jump
  rw [if_neg (by omega),if_neg (by rintro ⟨_,_⟩; omega),if_neg (by omega),
    if_neg (by omega),if_pos ⟨m,hit⟩] at jump
  have again := g.walk ok jump (j:=g.n+e) (by omega) hu.le (by omega) (by omega) (by omega)
  rw [show g.n+1-g.δ+(g.n+e)-(v+g.n-g.J+1) = g.n by omega] at again
  have out := g.one again hu
  unfold step at out
  rw [if_neg (by omega),if_neg (by rintro ⟨_,_⟩; omega),if_neg (by omega),
    if_neg (by omega),if_neg (fun h => miss h.2),if_neg (by omega)] at out
  apply g.done ok a rd
  rwa [top,if_neg (by omega)]

end Plan
end GateWidth.Anchor

namespace GateWidth.Anchor
variable {α : Type} {f : ℕ → α → ℕ} {n d : ℕ}
set_option maxHeartbeats 2500000

def tested (g : Plan α) (w : List α) := g.Ok → w ∈ g.lang

lemma test (g : Plan α) : Forces g.f g.n g.d 1 (tested g) := by
  classical
  by_cases o : g.Ok
  · exact ⟨{g.lang},by simp,by simpa using g.safe o,fun _ h _ => h _ (by simp)⟩
  exact Forces.pure fun _ h => False.elim (o h)

def gates (f : ℕ → α → ℕ) (C F : α → Prop) (n d Y B : ℕ) (w : List α) :=
  (∀ i < 5*Y+1, tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,0,3⟩ w) ∧
  (∀ i < Y+1, tested ⟨f,C,F,n,d,d+1+2*Y,d+1+2*Y+B,2*Y+i,2⟩ w) ∧
  (∀ i < 5*Y+1, ∀ k < 2, ∀ b < 2,
    tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,3*Y+k,b⟩ w)

lemma prepare (f : ℕ → α → ℕ) (C F : α → Prop) (n d Y B : ℕ) (hy : 0 < Y) :
    Forces f n d (32*Y) (gates f C F n d Y B) := by
  have o := Forces.ranged (5*Y+1) 1
    (fun i => tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,0,3⟩) (fun i _ => test ⟨f,C,F,n,d,d+1+i,d+1+i+B,0,3⟩)
  have s := Forces.ranged (Y+1) 1
    (fun i => tested ⟨f,C,F,n,d,d+1+2*Y,d+1+2*Y+B,2*Y+i,2⟩) (fun i _ => test ⟨f,C,F,n,d,d+1+2*Y,d+1+2*Y+B,2*Y+i,2⟩)
  have a := Forces.ranged (5*Y+1) (2*(2*1))
    (fun i w => ∀ k < 2, ∀ b < 2, tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,3*Y+k,b⟩ w)
    (fun i _ => Forces.ranged 2 (2*1)
      (fun k w => ∀ b < 2, tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,3*Y+k,b⟩ w)
      (fun k _ => Forces.ranged 2 1
        (fun b => tested ⟨f,C,F,n,d,d+1+i,d+1+i+B,3*Y+k,b⟩) (fun b _ => test ⟨f,C,F,n,d,d+1+i,d+1+i+B,3*Y+k,b⟩)))
  exact (o.joint (s.joint a)).mono (by omega) (fun _ h => h)

lemma excludes {C F : α → Prop} {w : List α} {Y B p e r D i : ℕ} {t : α → ℕ}
    (family : gates f C F n d Y B w) (mn : d+1+B+5*Y=n)
    (wide : 6*Y ≤ e) (space : 4*Y ≤ B) (pos : 0 < Y)
    (a : Ready f t w n d e r D) (rd : r < d)
    (h : First w C (d+1) p) (lo : d+1+e ≤ p+Y) (hi : p < d+1+e)
    (hu : n+e < w.length) (miss : ¬F w[n+e]) (near : n+e ≤ i+Y) (last : i ≤ n+e)
    (hw : i < w.length) (hit : F w[i]) : False := by
  have early : i < n+e := by
    by_contra! ne
    have eq : i=n+e := by omega
    subst i
    exact miss hit
  obtain ⟨v,vi,l⟩ := find_first w F (p+B) i (by omega) hw hit
  have pv := l.le
  have force := a.hf
  by_cases late : d+1+e+B ≤ v
  · let j := v-(d+1+e+B)
    let g : Plan α := ⟨f,C,F,n,d,d+1+j,d+1+j+B,0,3⟩
    have ok : g.Ok := by
      constructor <;> dsimp [g,j] <;> first | exact force | omega
    have run := g.front ok a h (by dsimp [g,j]; omega) (by dsimp [g,j]; omega) l
    have out := g.one run l.lt
    rw [g.release ok _ _ l.hit, if_neg (by dsimp [g]; omega),
      show v = g.J+e by dsimp [g,j]; omega] at out
    exact g.coast ok a rd out (by dsimp [g]; omega)
      (family.1 j (by dsimp [j]; omega) ok)
  have hv : v+3*Y < w.length := by omega
  by_cases atR : F w[v+3*Y]
  · let j := d+1+e+B-v
    let g : Plan α := ⟨f,C,F,n,d,d+1+2*Y,d+1+2*Y+B,2*Y+j,2⟩
    have ok : g.Ok := by
      constructor <;> dsimp [g,j] <;> first | exact force | omega
    have run := g.front ok a h (by dsimp [g]; omega) (by dsimp [g]; omega) l
    have veq : v+g.n-g.J=v+3*Y := by dsimp [g]; omega
    exact g.cross ok a rd rfl l (by dsimp [g,j]; omega)
      (by omega) (by simpa only [veq] using atR) hu miss run
      (family.2.1 j (by dsimp [j]; omega) ok)
  obtain ⟨z,zi,l'⟩ := find_first w F (v+3*Y) i (by omega) hw hit
  have vz : v+3*Y < z := by
    have := l'.le
    by_contra! rev
    have eq : z=v+3*Y := by omega
    subst z
    exact atR l'.hit
  let j := z-(d+1+e+B)
  let b := (v-(p+B))%2
  let k := if (z-(v+3*Y))%2=b then 1 else 0
  have parity : (z-(v+(3*Y+k)))%2≠b := by unfold k; split <;> omega
  have bk : b<2 := by dsimp [b]; omega
  have kk : k<2 := by unfold k; split <;> omega
  let g : Plan α := ⟨f,C,F,n,d,d+1+j,d+1+j+B,3*Y+k,b⟩
  have ok : g.Ok := by
    constructor <;> dsimp [g,j] <;> first | exact force | omega
  have run := g.front ok a h (by dsimp [g,j]; omega) (by dsimp [g,j]; omega) l
  have nxt : First w F (v+g.δ) z :=
    ⟨by dsimp [g]; omega,l'.lt,l'.hit,fun m hm ml mz => l'.prior m hm (by dsimp [g] at ml; omega) mz⟩
  exact g.two ok a rd bk l nxt rfl parity (by dsimp [g,j]; omega) run
    (family.2.2 j (by dsimp [j]; omega) k kk b bk ok)

end GateWidth.Anchor

theorem op_3013_anchored_tail_agreement {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (C F : α → Prop) (n d Y : ℕ) (pos : 0 < Y) (room : d+1+9*Y ≤ n) :
    GateWidth.Forces f n d (64*Y) (fun w => ∀ e r D p, GateWidth.Ready f t w n d e r D →
      r < d → 6*Y ≤ e → GateWidth.Anchor.First w C (d+1) p →
      d+1+e ≤ p+Y → p < d+1+e → ∀ hu : n+e < w.length, ∀ i, ∀ hi : i < w.length,
      n+e ≤ i+Y → (F w[i] ↔ F w[n+e])) := by
  let B := n-(d+1+5*Y)
  have yes := GateWidth.Anchor.prepare f C F n d Y B pos
  have no := GateWidth.Anchor.prepare f C (fun z => ¬F z) n d Y B pos
  refine (yes.joint no).mono (by omega) ?_
  rintro w ⟨a,b⟩ e r D p ready rd wide h lo hi hu i hw near
  have len := ready.len
  have mn : d+1+B+5*Y=n := by unfold B; omega
  have space : 4*Y ≤ B := by unfold B; omega
  constructor
  · intro hit
    by_contra miss
    exact GateWidth.Anchor.excludes a mn wide space pos ready rd h lo hi hu miss near (by omega) hw hit
  · intro hit
    by_contra miss
    exact GateWidth.Anchor.excludes b mn wide space pos ready rd h lo hi hu (not_not.mpr hit)
      near (by omega) hw miss
