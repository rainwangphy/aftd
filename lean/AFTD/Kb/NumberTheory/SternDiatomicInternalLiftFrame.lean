import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift

/-!
# stern_diatomic_internal_lift_frame

Topic: elementary_number_theory   Node: 714118222c71

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Moving an internal bit at unrestricted orders on the half-grid.

For every positive k, three coefficient lists and five bits satisfy the boundary and interior congruences of DiatomicSlot.Frame. The lists have degree at most 4k−4, 4k−4 and 4k respectively. Both binary successors preserve the frame.
-/

namespace DiatomicSlot
open DiatomicPair DiatomicLift
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

def copies (m : ℕ) (p : List ℕ) := (List.replicate m p).flatten
def subs (j : ℕ) (p : List ℕ) := p.map fun i => 2*i+j
lemma S_copies (m : ℕ) (p : List ℕ) (f : ℕ → ℤ) : S (copies m p) f = m * S p f := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [show copies (m+1) p = p ++ copies m p by simp [copies,List.replicate_succ],S_app,ih]
    push_cast
    ring
lemma S_subs (j : ℕ) (p : List ℕ) (f : ℕ → ℤ) : S (subs j p) f = S p (fun i => f (2*i+j)) :=
  S_map _ _ _
def D (p : List ℕ) (i : ℕ) := T p i + T p (i+1) + T p (i+2)
def Bound (k : ℕ) (p : List ℕ) : Prop := ∀ i ∈ p, i+4 ≤ 4*k
def evenP (d : ℕ) (w u : List ℕ) :=
  copies 3 (E u) ++ copies 2 (subs 0 w ++ copies d (subs 1 w ++ subs 2 w))
def oddP (c f d : ℕ) (u v : List ℕ) :=
  copies (1+2*c) (subs 0 v) ++ copies (3+2*c) (subs 0 u) ++
  copies 2 (subs 2 u ++ copies f (subs 3 u) ++ subs 4 u ++ copies d (subs 6 u))
structure Bits where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  r : ℕ
  deriving DecidableEq, Repr
def Bits.c (z : Bits) := (z.a+z.d+z.e)%2
def Bits.f (z : Bits) := (z.d+z.r)%2
def Bits.left (z : Bits) : Bits := ⟨0,z.a,1-z.d,z.f,(z.a+z.b+1)%2⟩
def Bits.right (z : Bits) : Bits := ⟨1,z.a,z.f,1-z.e,(z.r+z.d+z.e+z.a+z.b)%2⟩
def Bits.ok (z : Bits) := z.a<2 ∧ z.b<2 ∧ z.d<2 ∧ z.e<2 ∧ z.r<2
structure Triple where
  w : List ℕ
  u : List ℕ
  v : List ℕ
def Triple.left (p : Triple) (z : Bits) : Triple :=
  ⟨subs 0 p.w ++ E p.u, evenP z.d p.w p.u, oddP z.c z.f z.d p.u p.v⟩
def Triple.right (p : Triple) (z : Bits) : Triple :=
  ⟨O p.u p.v ++ E p.u, oddP z.c z.f z.d p.u p.v, evenP z.e (p.u++p.v) p.v⟩
def startZ : Bits := ⟨1,0,0,1,0⟩
def startP : Triple := ⟨[0],[0],evenP 0 [0] [0]⟩

end DiatomicSlot


namespace DiatomicSlot
open DiatomicPair DiatomicLift

structure Core (k a b d : ℕ) (u : List ℕ) : Prop where
  d0 : (4:ℤ) ∣ D u 0 - (a+2*(d:ℤ))
  d1 : (4:ℤ) ∣ D u 1 + 1
  mid : ∀ i, 2 ≤ i → i+2 < 4*k → (4:ℤ) ∣ D u i
  dm : (4:ℤ) ∣ D u (4*k-2) - 2*(d:ℤ)
  dn : (4:ℤ) ∣ D u (4*k-1) - 2*(1+(a:ℤ)*d)
  dp : (4:ℤ) ∣ D u (4*k) - 2*((a:ℤ)+b*d)

structure Wing (k a b : ℕ) (w : List ℕ) : Prop where
  t0 : (2:ℤ) ∣ T w 0 - 1
  mid : ∀ i, 1 ≤ i → i+2 ≤ 4*k → (2:ℤ) ∣ T w i
  tm : (2:ℤ) ∣ T w (4*k-1) - 1
  tn : (2:ℤ) ∣ T w (4*k) - (a:ℤ)
  tp : (2:ℤ) ∣ T w (4*k+1) - (b:ℤ)

end DiatomicSlot

namespace DiatomicSlot.Even
open DiatomicPair DiatomicLift
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

lemma ysum (u : List ℕ) (j : ℕ) : Y u j + Y u (j+1) + Y u (j+2) = 2*T u j := by
  unfold Y T
  rw [← S_add, ← S_add, ← S_mul]
  simp only [← Nat.add_assoc, two]

lemma te (u : List ℕ) (j : ℕ) :
    T (subs 0 u) (2*j) = Y u j + Y u (j+1) := by
  unfold T Y
  rw [S_subs]
  simp only [Nat.add_zero, ← mul_add, t_even, Nat.add_assoc, S_add]

lemma to' (u : List ℕ) (j : ℕ) :
    T (subs 0 u) (2*j+1) = T u j + Y u (j+1) := by
  unfold T Y
  rw [S_subs]
  simp only [Nat.add_zero, ← Nat.add_assoc, ← mul_add, t_odd, S_add]

lemma de (u : List ℕ) (j : ℕ) :
    D (subs 0 u) (2*j) = 3*T u j + 2*Y u (j+1) := by
  rw [D,te,to',show 2*j+2 = 2*(j+1) by omega,te]
  have hh := ysum u j
  simp only [Nat.add_assoc j,Nat.reduceAdd]
  omega

lemma do' (u : List ℕ) (j : ℕ) :
    D (subs 0 u) (2*j+1) = T u j + T u (j+1) + 2*(Y u (j+1) + Y u (j+2)) := by
  rw [D,to',show 2*j+1+1 = 2*(j+1) by omega,te,show 2*j+1+2 = 2*(j+1)+1 by omega,to']
  ring

lemma tshift (u : List ℕ) (n i : ℕ) :
    T (subs n u) i = T (subs 0 u) (i+n) := by
  simp only [T,S_subs,Nat.add_zero,Nat.add_assoc,add_comm n i]

lemma dshift (u : List ℕ) (n i : ℕ) :
    D (subs n u) i = D (subs 0 u) (i+n) := by
  rw [D,D,tshift,tshift u n,tshift u n,show i+1+n=i+n+1 by omega,show i+2+n=i+n+2 by omega]

lemma tE (u : List ℕ) (i : ℕ) :
    T (E u) i = D (subs 0 u) (i+2) := by
  simp only [D,T,S_E,S_subs,Nat.add_zero,Nat.add_assoc,add_comm 2 i,add_comm 3 i,add_comm 4 i,
    Nat.reduceAdd,S_add]

lemma dE (u : List ℕ) (i : ℕ) : D (E u) i =
    D (subs 0 u) (i+2) + D (subs 0 u) (i+3) + D (subs 0 u) (i+4) := by
  rw [D,tE,tE,tE]

lemma dEe (u : List ℕ) (j : ℕ) : (4:ℤ) ∣ D (E u) (2*j) := by
  rw [dE,show 2*j+2=2*(j+1) by omega,show 2*j+3=2*(j+1)+1 by omega,
    show 2*j+4=2*(j+2) by omega,de,do',de]
  simp only [Nat.add_assoc j,Nat.reduceAdd]
  omega

lemma dEo (u : List ℕ) (j : ℕ) : (4:ℤ) ∣ D (E u) (2*j+1) - D u (j+1) := by
  rw [dE,show 2*j+1+2=2*(j+1)+1 by omega,show 2*j+1+3=2*(j+2) by omega,
    show 2*j+1+4=2*(j+2)+1 by omega,do',de,do',show D u (j+1) = T u (j+1)+T u (j+2)+T u (j+3) by rfl]
  have hh := ysum u (j+2)
  simp only [Nat.add_assoc j,Nat.reduceAdd] at hh ⊢
  omega

lemma dp (u w : List ℕ) (d i : ℕ) :
    D (evenP d w u) i = 3*D (E u) i + 2*(D (subs 0 w) i +
       d*(D (subs 0 w) (i+1)+D (subs 0 w) (i+2))) := by
  rw [← dshift w 1,← dshift w 2]
  simp only [D,T,evenP,S_app,S_copies,Nat.cast_ofNat]
  ring

lemma dpe (u w : List ℕ) (d j : ℕ) (hd : d<2) :
    (4:ℤ) ∣ D (evenP d w u) (2*j) - 2*(1+(d:ℤ))*T w j := by
  rw [dp,de,do',show 2*j+2=2*(j+1) by omega,de]
  have hh := dEe u j
  interval_cases d <;> norm_num <;> omega

lemma dpo (u w : List ℕ) (d j : ℕ) (hd : d<2) :
    (4:ℤ) ∣ D (evenP d w u) (2*j+1) + D u (j+1) -
      2*(T w j + T w (j+1) + (d:ℤ)*T w (j+2)) := by
  rw [dp,do',show 2*j+1+1=2*(j+1) by omega,show 2*j+1+2=2*(j+1)+1 by omega,de,do']
  have hh := dEo u j
  simp only [Nat.add_assoc j,Nat.reduceAdd]
  interval_cases d <;> norm_num <;> omega

lemma coreEven {k a b d : ℕ} {u w : List ℕ} (hk : 0<k) (ha : a<2) (hb : b<2) (hd : d<2)
    (h : Core k a b d u) (g : Wing k a b w) : Core (2*k) 0 a (1-d) (evenP d w u) := by
  constructor
  · have e := dpe u w d 0 hd
    have f := g.t0
    interval_cases d <;> norm_num at e ⊢ <;> omega
  · have e := dpo u w d 0 hd
    have f := g.t0
    have f1 := g.mid 1 (by omega) (by omega)
    have f2 := g.mid 2 (by omega) (by omega)
    have v := h.d1
    interval_cases d <;> norm_num at e ⊢ <;> omega
  · intro i hi hi'
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
    · have e := dpe u w d j hd
      have f := g.mid j (by omega) (by omega)
      interval_cases d <;> norm_num at e <;> omega
    · have e := dpo u w d j hd
      have f := g.mid j (by omega) (by omega)
      by_cases hx : j+2 < 4*k-1
      · have f1 := g.mid (j+1) (by omega) (by omega)
        have f2 := g.mid (j+2) (by omega) (by omega)
        have v := h.mid (j+1) (by omega) (by omega)
        interval_cases d <;> norm_num at e <;> omega
      by_cases hy : j+2 = 4*k-1
      · have f1 := g.mid (j+1) (by omega) (by omega)
        have f2 := g.tm
        have v := h.dm
        rw [hy,show j+1=4*k-2 by omega] at e
        rw [show j+1=4*k-2 by omega] at f1
        interval_cases d <;> norm_num at e v <;> omega
      · have f1 := g.tm
        have f2 := g.tn
        have v := h.dn
        rw [show j+2=4*k by omega,show j+1=4*k-1 by omega] at e
        interval_cases d <;> norm_num at e v <;> omega
  · rw [show 4*(2*k)-2 = 2*(4*k-1) by omega]
    have e := dpe u w d (4*k-1) hd
    have f := g.tm
    interval_cases d <;> norm_num at e ⊢ <;> omega
  · rw [show 4*(2*k)-1 = 2*(4*k-1)+1 by omega]
    have e := dpo u w d (4*k-1) hd
    have f := g.tm
    have f1 := g.tn
    have f2 := g.tp
    have v := h.dp
    rw [show 4*k-1+2=4*k+1 by omega,show 4*k-1+1=4*k by omega] at e
    interval_cases d <;> norm_num at e v ⊢ <;> omega
  · rw [show 4*(2*k) = 2*(4*k) by omega]
    have e := dpe u w d (4*k) hd
    have f := g.tn
    interval_cases d <;> norm_num at e ⊢ <;> omega

lemma tp (u w : List ℕ) (d i : ℕ) :
    T (evenP d w u) i = 3*D (subs 0 u) (i+2) + 2*(T (subs 0 w) i +
       d*(T (subs 0 w) (i+1)+T (subs 0 w) (i+2))) := by
  rw [← tE,← tshift w 1,← tshift w 2]
  simp only [T,evenP,S_app,S_copies,Nat.cast_ofNat]

lemma tOne {k a b d : ℕ} {u w : List ℕ} (hk : 0<k) (hd : d<2) (g : Wing k a b w)
    (ht : (4:ℤ) ∣ T u 2 - 2) (hu1 : (2:ℤ) ∣ T u 1)
    (hu : ∀ i, (2:ℤ) ∣ Y u i - (a:ℤ)*s i) (hw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    (4:ℤ) ∣ T (evenP d w u) 1 - T u 1 - 2*(1+(a:ℤ)+d) := by
  rw [tp,do' u 1,to' w 0,te w 1,to' w 1]
  have f := g.t0
  have f1 := g.mid 1 (by omega) (by omega)
  have u1 := hu 1
  rw [b1,mul_one] at u1
  have y := ysum u 1
  have w1 := hw 1
  rw [b1] at w1
  interval_cases d <;> norm_num at y ⊢ <;> omega

lemma tTwo {k a b d : ℕ} {u w : List ℕ} (hk : 0<k) (hd : d<2) (g : Wing k a b w)
    (ht : (4:ℤ) ∣ T u 2 - 2)
    (hu : ∀ i, (2:ℤ) ∣ Y u i - (a:ℤ)*s i) (hw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    (4:ℤ) ∣ T (evenP d w u) 2 - 2 := by
  rw [tp,de u 2,te w 1,to' w 1,te w 2]
  have f1 := g.mid 1 (by omega) (by omega)
  have u3 := hu 3
  rw [b3] at u3
  have w1 := hw 1
  have w2 := hw 2
  have w3 := hw 3
  rw [b1] at w1
  rw [show s 2=1 by rw [show 2=2*1 by rfl,even,b1]] at w2
  rw [b3] at w3
  have u3z : (2:ℤ) ∣ Y u 3 := by omega
  have wzz : (2:ℤ) ∣ Y w 1 + Y w 2 := by omega
  have wgg : (2:ℤ) ∣ T w 1 + Y w 2 + (Y w 2 + Y w 3) := by omega
  interval_cases d <;> norm_num <;> omega

end DiatomicSlot.Even

namespace DiatomicSlot.Low
open DiatomicPair DiatomicLift
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false
variable {k a b : ℕ} {u v w : List ℕ}

structure Good (k a b : ℕ) (u : List ℕ) : Prop where
  ys : ∀ i, (2:ℤ) ∣ Y u i - (a:ℤ)*s i
  t0 : (2:ℤ) ∣ T u 0 - (a:ℤ)
  t1 : (2:ℤ) ∣ T u 1
  per : ∀ i, 2 ≤ i → i ≤ 4*k+2 → (2:ℤ) ∣ T u i - s (i+1)
  d1 : (2:ℤ) ∣ D u (4*k+1)-1
  d2 : (2:ℤ) ∣ D u (4*k+2)-(a:ℤ)
  d3 : (2:ℤ) ∣ D u (4*k+3)-(b:ℤ)

lemma congr {p q : List ℕ} (h : Good k a b p)
    (g : ∀ f, (2:ℤ) ∣ S q f - S p f) : Good k a b q := by
  have ty (i : ℕ) : (2:ℤ) ∣ Y q i - Y p i := g _
  have tt (i : ℕ) : (2:ℤ) ∣ T q i - T p i := g _
  have td (i : ℕ) : (2:ℤ) ∣ D q i - D p i := by
    unfold D
    have := tt i
    have := tt (i+1)
    have := tt (i+2)
    omega
  constructor
  · intro i
    have := h.ys i
    have := ty i
    omega
  · have := h.t0
    have := tt 0
    omega
  · have := h.t1
    have := tt 1
    omega
  · intro i hi hu
    have := h.per i hi hu
    have := tt i
    omega
  · have := h.d1
    have := td (4*k+1)
    omega
  · have := h.d2
    have := td (4*k+2)
    omega
  · have := h.d3
    have := td (4*k+3)
    omega

lemma congrEven (d : ℕ) (w u : List ℕ) (g : ℕ → ℤ) :
    (2:ℤ) ∣ S (evenP d w u) g - S (E u) g := by
  rw [evenP,S_app,S_copies,S_copies]
  norm_num
  omega

lemma congrOdd (c f d : ℕ) (u v : List ℕ) (g : ℕ → ℤ) :
    (2:ℤ) ∣ S (oddP c f d u v) g - S (O u v) g := by
  rw [oddP,S_app,S_app,S_copies,S_copies,S_copies,S_O,S_subs,S_subs]
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  ring_nf
  omega

lemma bal (ha : a<2) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    balanced u v := by
  constructor
  · intro i
    have h := hu.ys i
    have l := hv.ys i
    interval_cases a <;> norm_num at h l <;> omega
  · have := hu.t0
    have := hv.t0
    omega

lemma de0 (u : List ℕ) (i : ℕ) : (2:ℤ) ∣ D (E u) (2*i) := by
  unfold D
  rw [show 2*i+2=2*(i+1) by omega]
  have := Te0 u i
  have := Te1 u i
  have e := Te0 u (i+1)
  rw [show i+1+1=i+2 by omega] at e
  omega

lemma de1 (u : List ℕ) (i : ℕ) : (2:ℤ) ∣ D (E u) (2*i+1)-D u (i+1) := by
  unfold D
  rw [show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega]
  have := Te1 u i
  have h := Te0 u (i+1)
  have g := Te1 u (i+1)
  rw [show i+1+1=i+2 by omega] at h g ⊢
  omega

lemma baseEven (h : Good k a b u) : Good (2*k) 0 a (E u) := by
  constructor
  · intro i
    simpa using Ye u i
  · have ht : (2:ℤ) ∣ T (E u) 0-T u 1 := Te0 u 0
    have := h.t1
    omega
  · have he : (2:ℤ) ∣ T (E u) 1 - (T u 1 + T u 2) := Te1 u 0
    have h₁ := h.t1
    have h₂ : (2:ℤ) ∣ T u 2 - s 3 := h.per 2 le_rfl (by omega)
    rw [b3] at h₂
    omega
  · intro i hi hu
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · have ht := Te0 u l
      have hl := h.per (l+1) (by omega) (by omega)
      rw [show l+1+1=l+2 by omega] at hl
      rw [odd]
      have := two l
      omega
    · have ht := Te1 u l
      have hl := h.per (l+1) (by omega) (by omega)
      have hr := h.per (l+2) (by omega) (by omega)
      rw [show 2*l+1+1=2*(l+1) by omega,even]
      have hp := two (l+1)
      rw [show l+1+2=l+2+1 by omega] at hp
      omega
  · rw [show 4*(2*k)=2*(4*k) by omega]
    have := de1 u (4*k)
    have := h.d1
    omega
  · rw [show 4*(2*k)+2=2*(4*k+1) by omega]
    simpa using de0 u (4*k+1)
  · rw [show 4*(2*k)+3=2*(4*k+1)+1 by omega]
    have ht := de1 u (4*k+1)
    rw [show 4*k+1+1=4*k+2 by omega] at ht
    have := h.d2
    omega

lemma lowEven (d : ℕ) (w : List ℕ) (h : Good k a b u) :
    Good (2*k) 0 a (evenP d w u) :=
  congr (baseEven h) (congrEven _ _ _)

lemma do0 (h : balanced u v) (i : ℕ) : (2:ℤ) ∣ D (O u v) (2*i)-(T u i+T v i) := by
  unfold D
  rw [show 2*i+2=2*(i+1) by omega]
  have := To0 h i
  have := To1 h i
  have e := To0 h (i+1)
  rw [show i+1+1=i+2 by omega] at e
  have := two i
  omega

lemma do1 (h : balanced u v) (i : ℕ) :
    (2:ℤ) ∣ D (O u v) (2*i+1)-(T u i+T v i+T u (i+1)+T v (i+1)) := by
  unfold D
  rw [show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega]
  have := To1 h i
  have := To0 h (i+1)
  have := To1 h (i+1)
  omega

lemma tail (hk : 0<k) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    (2:ℤ) ∣ T u (4*k+3)+T v (4*k+3)-1 ∧
    (2:ℤ) ∣ T u (4*k+4)+T v (4*k+4)-((1:ℤ)+a) ∧
    (2:ℤ) ∣ T u (4*k+5)+T v (4*k+5)-((a:ℤ)+b) := by
  have h1 := hu.d1
  have h2 := hu.d2
  have h3 := hu.d3
  simp only [D,Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3
  have e1 := hu.per (4*k+1) (by omega) (by omega)
  have e2 := hu.per (4*k+2) (by omega) (by omega)
  have f3 := hv.per (4*k+3) (by omega) (by omega)
  have f4 := hv.per (4*k+4) (by omega) (by omega)
  have f5 := hv.per (4*k+5) (by omega) (by omega)
  have w1 := two (4*k+2)
  have w2 := two (4*k+3)
  have w3 := two (4*k+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at e1 e2 f3 f4 f5 w1 w2 w3
  omega

lemma baseOdd (hk : 0<k) (ha : a<2) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    Good (2*k+1) 1 a (O u v) := by
  have h := bal ha hu hv
  have ⟨ht,hl,_⟩ := tail hk hu hv
  constructor
  · intro i
    simpa using Yo h i
  · have g : (2:ℤ) ∣ T (O u v) 0 - (s 0+s 1) := To0 h 0
    rw [b0,b1] at g
    omega
  · have he : (2:ℤ) ∣ T (O u v) 1 - (T u 0+T v 0+s 1) := To1 h 0
    have hz := h.2
    rw [b1] at he
    omega
  · intro i hi hx
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · rw [odd]
      exact To0 h _
    · rw [show 2*l+1+1=2*(l+1) by omega,even]
      have ge := To1 h l
      by_cases he : l=1
      · subst l
        have h₁ := hu.t1
        have h₂ := hv.t1
        omega
      have h₁ := hu.per l (by omega) (by omega)
      have h₂ := hv.per l (by omega) (by omega)
      omega
  · rw [show 4*(2*k+1)+1=2*(4*k+2)+1 by omega]
    have g := do1 h (4*k+2)
    rw [show 4*k+2+1=4*k+3 by omega] at g
    have := hu.per (4*k+2) (by omega) le_rfl
    have := hv.per (4*k+2) (by omega) (by omega)
    omega
  · rw [show 4*(2*k+1)+2=2*(4*k+3) by omega]
    have := do0 h (4*k+3)
    omega
  · rw [show 4*(2*k+1)+3=2*(4*k+3)+1 by omega]
    have g := do1 h (4*k+3)
    rw [show 4*k+3+1=4*k+4 by omega] at g
    omega

lemma lowOdd (c f d : ℕ) (hk : 0<k) (ha : a<2) (hu : Good k a b u)
    (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    Good (2*k+1) 1 a (oddP c f d u v) :=
  congr (baseOdd hk ha hu hv) (congrOdd _ _ _ _ _)

lemma tAppend (p q : List ℕ) (i : ℕ) : T (p ++ q) i = T p i + T q i := S_app _ _ _
lemma yAppend (p q : List ℕ) (i : ℕ) : Y (p ++ q) i = Y p i + Y q i := S_app _ _ _

lemma wing (hk : 0<k) (ha : a<2) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    Wing (k+1) (1-a) ((a+b)%2) (u++v) := by
  have ⟨ht,hm,hn⟩ := tail hk hu hv
  constructor
  · rw [tAppend]
    exact (bal ha hu hv).2
  · intro i hi hn
    rw [tAppend]
    by_cases e : i=1
    · subst i
      exact dvd_add hu.t1 hv.t1
    have := hu.per i (by omega) (by omega)
    have := hv.per i (by omega) (by omega)
    omega
  · rw [tAppend,show 4*(k+1)-1=4*k+3 by omega]
    exact ht
  · rw [tAppend,show 4*(k+1)=4*k+4 by omega]
    omega
  · rw [tAppend,show 4*(k+1)+1=4*k+5 by omega]
    omega

lemma wingRight (hk : 0<k) (ha : a<2) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    Wing (2*k+1) 1 a (O u v ++ E u) := by
  have hv' := baseOdd hk ha hu hv
  have e : (0+a)%2=a := by omega
  have g := wing (show 0<2*k by omega) (show 0<2 by decide) (baseEven hu)
    (show Good (2*k+1) (1-0) ((0+a)%2) (O u v) by rw [e]; exact hv')
  rw [e] at g
  have f (i : ℕ) : T (O u v ++ E u) i = T (E u ++ O u v) i := by
    rw [tAppend,tAppend,add_comm]
  constructor
  · rw [f]
    exact g.t0
  · intro i hi hh
    rw [f]
    exact g.mid i hi hh
  · rw [f]
    exact g.tm
  · rw [f]
    exact g.tn
  · rw [f]
    exact g.tp

lemma ysRight (ha : a<2) (hu : Good k a b u) (hv : Good (k+1) (1-a) ((a+b)%2) v) :
    ∀ i, (2:ℤ) ∣ Y (O u v ++ E u) i - s i := by
  intro i
  rw [yAppend]
  have := Yo (bal ha hu hv) i
  have := Ye u i
  omega

lemma ysLeft (u : List ℕ) (yw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    ∀ i, (2:ℤ) ∣ Y (subs 0 w ++ E u) i - s i := by
  intro i
  rw [yAppend]
  have h : (2:ℤ) ∣ Y (subs 0 w) i - s i := by
    rw [Y,S_subs]
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · have e (j : ℕ) : s (2*j+0+2*l) = s (j+l) := by rw [Nat.add_zero,←mul_add,even]
      simp only [e,even]
      exact yw l
    · have e (j : ℕ) : s (2*j+0+(2*l+1)) = s (j+l)+s (j+(l+1)) := by
        rw [show 2*j+0+(2*l+1)=2*(j+l)+1 by omega,odd,Nat.add_assoc]
      simp only [e,odd,S_add]
      have hl := yw l
      have hr := yw (l+1)
      unfold Y at hl hr
      omega
  have := Ye u i
  omega

lemma wingLeft (hk : 0<k) (h : Good k a b u) (hw : Wing k a b w)
    (yw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    Wing (2*k) 0 a (subs 0 w ++ E u) := by
  have hb : balanced w [] := by
    constructor
    · intro i
      rw [show Y [] i=0 by simp [Y],add_zero]
      exact yw i
    · rw [show T [] 0=0 by simp [T],add_zero]
      exact hw.t0
  rw [show subs 0 w = O w [] by simp [subs,O]]
  have ev (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ 4*k) :
      (2:ℤ) ∣ T (O w [] ++ E u) (2*j) := by
    rw [tAppend]
    have := Te0 u j
    have := To0 hb j
    have he := h.per (j+1) (by omega) (by omega)
    rw [show j+1+1=j+2 by omega] at he
    have := two j
    omega
  have od (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ 4*k) :
      (2:ℤ) ∣ T (O w [] ++ E u) (2*j+1) - T w j := by
    rw [tAppend]
    have := Te1 u j
    have ht := To1 hb j
    rw [show T [] j=0 by simp [T],add_zero] at ht
    have he := h.per (j+1) (by omega) (by omega)
    have hf := h.per (j+2) (by omega) (by omega)
    have hp := two (j+1)
    rw [show j+1+2=j+2+1 by omega] at hp
    omega
  constructor
  · rw [tAppend]
    have ht : (2:ℤ) ∣ T (O w []) 0-(s 0+s 1) := To0 hb 0
    have he : (2:ℤ) ∣ T (E u) 0-T u 1 := Te0 u 0
    rw [b0,b1] at ht
    have := h.t1
    omega
  · intro i hi hg
    obtain ⟨j,rfl|rfl⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
    · exact ev j (by omega) (by omega)
    by_cases hj : j=0
    · subst j
      rw [tAppend]
      have ht := To1 hb 0
      rw [show T [] 0=0 by simp [T],add_zero,b1] at ht
      have he := Te1 u 0
      have h1 := h.t1
      have h2 : (2:ℤ) ∣ T u 2-s 3 := h.per 2 le_rfl (by omega)
      rw [b3] at h2
      have := hw.t0
      norm_num at he ht ⊢
      omega
    have := od j (by omega) (by omega)
    have := hw.mid j (by omega) (by omega)
    omega
  · rw [show 4*(2*k)-1=2*(4*k-1)+1 by omega]
    have := od (4*k-1) (by omega) (by omega)
    have := hw.tm
    omega
  · rw [show 4*(2*k)=2*(4*k) by omega]
    have := ev (4*k) (by omega) le_rfl
    omega
  · rw [show 4*(2*k)+1=2*(4*k)+1 by omega]
    have := od (4*k) (by omega) le_rfl
    have := hw.tn
    omega

lemma seed : Good 1 1 0 [0] := by
  have s2 : s 2=1 := (even 1).trans b1
  have s4 : s 4=1 := (even 2).trans s2
  have s5 : s 5=3 := by
    have h : s 5=s 2 + s 3 := odd 2
    norm_num [h,s2,b3]
  have t0 : t 0=1 := by
    have h : t 0=s 0 + s 1 := t_even 0
    norm_num [h,b0,b1]
  have t1 : t 1=2 := by
    have h : t 1=t 0 + s 1 := t_odd 0
    norm_num [h,t0,b1]
  have t2 : t 2=2 := by
    have h : t 2=s 1 + s 2 := t_even 1
    norm_num [h,b1,s2]
  have t3 : t 3=3 := by
    have h : t 3=t 1 + s 2 := t_odd 1
    norm_num [h,t1,s2]
  have t4 : t 4=3 := by
    have h : t 4=s 2 + s 3 := t_even 2
    norm_num [h,s2,b3]
  have t5 : t 5=t 2+s 3 := t_odd 2
  have t6 : t 6=s 3+s 4 := t_even 3
  have t7 : t 7=t 3+s 4 := t_odd 3
  have t8 : t 8=s 4+s 5 := t_even 4
  have t9 : t 9=t 4+s 5 := t_odd 4
  constructor
  · intro i
    simp [Y]
  · simp [T,t0]
  · exact DiatomicPair.start.2.1.2.1
  · exact DiatomicPair.start.2.1.2.2
  all_goals norm_num [D,T,t5,t6,t7,t8,t9,t4,t3,t2,b3,s4,s5]

end DiatomicSlot.Low

namespace DiatomicSlot.Odd
open DiatomicPair DiatomicLift DiatomicSlot.Even Low
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
variable {k a b d e r : ℕ} {u v : List ℕ}

def Q (c : ℕ) (u v : List ℕ) (j : ℕ) := (1+2*(c:ℤ))*T v j + (3+2*(c:ℤ))*T u j

lemma expD (c f d : ℕ) (u v : List ℕ) (j : ℕ) :
    D (oddP c f d u v) j =
      (1+2*(c:ℤ))*D (subs 0 v) j + (3+2*(c:ℤ))*D (subs 0 u) j +
      2*(D (subs 0 u) (j+2) + f*D (subs 0 u) (j+3) + D (subs 0 u) (j+4) +
        d*D (subs 0 u) (j+6)) := by
  rw [←dshift u 2,←dshift u 3,←dshift u 4,←dshift u 6]
  simp only [D,T,oddP,S_app,S_copies]
  push_cast
  ring

lemma firstD (c f d : ℕ) (u v : List ℕ) (j : ℕ) :
    (4:ℤ) ∣ D (oddP c f d u v) (2*j) - (3*Q c u v j + 2*(Y u (j+1) + Y v (j+1)) +
    2*(1+(f:ℤ)+d)*(D u j+T u j) + 2*d*D u (j+1)) := by
  rw [expD,show 2*j+2=2*(j+1) by omega,show 2*j+3=2*(j+1)+1 by omega,
    show 2*j+4=2*(j+2) by omega,show 2*j+6=2*(j+3) by omega, de,de,de,do',de,de]
  simp only [D,Q,Nat.add_assoc j,Nat.reduceAdd]
  ring_nf
  omega

lemma nextD (c f d : ℕ) (u v : List ℕ) (j : ℕ) :
    (4:ℤ) ∣ D (oddP c f d u v) (2*j+1) - D (oddP c f d u v) (2*j)
      - D (oddP c f d u v) (2*(j+1)) -
      2*(T u j+T v j+T u (j+1)+T v (j+1)+(f:ℤ)*D u (j+1)) := by
  rw [expD,show 2*j+1+2=2*(j+1)+1 by omega,show 2*j+1+3=2*(j+2) by omega,
    show 2*j+1+4=2*(j+2)+1 by omega,show 2*j+1+6=2*(j+3)+1 by omega,
    do',do',do',de,do',do']
  have h := firstD c f d u v j
  have g := firstD c f d u v (j+1)
  simp only [D,Q,Nat.add_assoc j,Nat.reduceAdd,Nat.left_distrib,Nat.reduceMul] at h g ⊢
  ring_nf at h g ⊢
  omega

structure Ready (k a b d : ℕ) (u : List ℕ) : Prop extends Core k a b d u where
  lo : Good k a b u
  t2 : (4:ℤ) ∣ T u 2 - 2
  y0 : (4:ℤ) ∣ Y u 0
  y1 : (4:ℤ) ∣ Y u 1 - ((a:ℤ) + 2*(d+(a+b-a*b:ℤ)) + a*T u 1)

lemma Qper {c : ℕ} (hk : 0<k) (hu : Ready k a b d u)
    (hv : Ready (k+1) (1-a) ((a+b)%2) e v)
    (hr : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) (i : ℕ) (hi : 1 ≤ i) (hn : i<4*k) :
    (4:ℤ) ∣ Q c u v i - 2*(r:ℤ)*s (i+1) := by
  have he : (4:ℤ) ∣ Q c u v i - (T v i-T u i) := by
    have h : (2:ℤ) ∣ T v i + T u i := by
      by_cases t : i=1
      · subst i
        have := hu.lo.t1
        have := hv.lo.t1
        omega
      have := hu.lo.per i (by omega) (by omega)
      have := hv.lo.per i (by omega) (by omega)
      omega
    have m := dvd_mul_of_dvd_right h (c:ℤ)
    unfold Q
    ring_nf at m ⊢
    omega
  suffices (4:ℤ) ∣ T v i-T u i-2*(r:ℤ)*s (i+1) by omega
  clear he
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h2 : i≤2
    · interval_cases i
      · rw [show s (1+1)=1 by exact (even 1).trans b1]
        simpa using hr
      · rw [show s (2+1)=2 from b3]
        have := hu.t2
        have := hv.t2
        omega
    let j := i-2
    have t := ih j (by omega) (by omega) (by omega)
    have z := ih (j+1) (by omega) (by omega) (by omega)
    have q : (4:ℤ) ∣ D v j-D u j := by
      by_cases hj : j=1
      · rw [hj]
        have := hu.toCore.d1
        have := hv.toCore.d1
        omega
      exact dvd_sub (hv.mid _ (by omega) (by omega)) (hu.mid _ (by omega) (by omega))
    have y:=congrArg (fun w : ℤ => 2*(r:ℤ)*w) (two (j+1))
    rw [show i=j+2 by omega]
    simp only [D,Nat.add_assoc j,Nat.reduceAdd] at t z q y ⊢
    ring_nf at t z q y ⊢
    omega


def err (u v : List ℕ) (r i : ℕ) : ℤ := T v i - T u i - 2*r*s (i+1)
lemma errStep (u v : List ℕ) (r i : ℕ) :
    (4:ℤ) ∣ err u v r (i+2) + err u v r (i+1) + err u v r i - D v i + D u i := by
  have y:=congrArg (fun w : ℤ => 2*(r:ℤ)*w) (two (i+1))
  simp only [err,D,Nat.add_assoc i,Nat.reduceAdd] at y ⊢
  ring_nf at y ⊢
  omega

lemma errTail (hk : 0<k) (hu : Ready k a b d u)
    (hv : Ready (k+1) (1-a) ((a+b)%2) e v) (hr : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) :
    (4:ℤ) ∣ err u v r (4*k) - 2*d ∧
    (4:ℤ) ∣ err u v r (4*k+1) - 2*(1+(a:ℤ)*d+d) ∧
    (4:ℤ) ∣ err u v r (4*k+2) - 2*((a:ℤ)+b*d+1+a*d) := by
  have f (i : ℕ) (h : 1 ≤ i) (g : i < 4*k) : (4:ℤ) ∣ err u v r i := by
    have w := Qper (c:=0) hk hu hv hr i h g
    unfold Q at w
    unfold err
    norm_num at w
    omega
  have := f (4*k-2) (by omega) (by omega)
  have := f (4*k-1) (by omega) (by omega)
  have t:=errStep u v r (4*k-2)
  have z:=errStep u v r (4*k-1)
  have := errStep u v r (4*k)
  have := hv.mid (4*k-2) (by omega) (by omega)
  have := hv.mid (4*k-1) (by omega) (by omega)
  have := hv.mid (4*k) (by omega) (by omega)
  have := hu.dm
  have := hu.dn
  have := hu.dp
  rw [show 4*k-2+2=4*k by omega,show 4*k-2+1=4*k-1 by omega] at t
  rw [show 4*k-1+2=4*k+1 by omega,show 4*k-1+1=4*k by omega] at z
  omega

lemma transfer {c f i : ℕ} {x y z : ℤ}
    (ht : (2:ℤ) ∣ T u i - s (i+1)) (ht' : (2:ℤ) ∣ T v i - s (i+1))
    (hy : (2:ℤ) ∣ Y u (i+1)+Y v (i+1) - s (i+1))
    (hf : f=(d+r)%2) (hd : (2:ℤ) ∣ D u i-x) (hd' : (2:ℤ) ∣ D u (i+1)-y)
    (he : (4:ℤ) ∣ err u v r i-2*z) :
    (4:ℤ) ∣ D (oddP c f d u v) (2*i) - 2*(z + (1+(f:ℤ)+d)*x + d*y) := by
  have q := firstD c f d u v i
  have m1 := dvd_mul_of_dvd_right (dvd_add ht ht') (c:ℤ)
  have m2 := dvd_mul_of_dvd_right (dvd_add ht hd) (1+(f:ℤ)+d)
  have m3 := dvd_mul_of_dvd_right hd' (d:ℤ)
  have m4 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ (r:ℤ)+d+f by omega) (s (i+1))
  unfold err at he
  unfold Q at q
  ring_nf at q m1 m2 m3 m4 he hy ⊢
  omega

lemma zeroQ {c f : ℕ} (ha : a<2) (hc : c=(a+d+e)%2) (hf : f=(d+r)%2)
    (hu : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v)
    (hr : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) :
    (4:ℤ) ∣ D (oddP c f d u v) 0 - (1+2*(f:ℤ)) := by
  have h:=firstD c f d u v 0
  have t:=hu.d0
  have g:=hv.d0
  have l:=hu.d1
  have t2:=hu.t2
  have g2:=hv.t2
  have t0:=hu.lo.t0
  have g0:=hv.lo.t0
  have a0 : ((1-a:ℕ):ℤ) = 1-a := by omega
  have h₁:=hu.lo.ys 1
  have h₂:=hv.lo.ys 1
  rw [b1,mul_one] at h₁ h₂
  have m1:=dvd_mul_of_dvd_right (dvd_add t0 g0) (c:ℤ)
  have m2:=dvd_mul_of_dvd_right (show (2:ℤ) ∣ D u 0+T u 0 by omega) (1+(f:ℤ)+d)
  have m3:=dvd_mul_of_dvd_right l (d:ℤ)
  simp only [Q,D,a0,zero_add,zero_mul,Nat.reduceAdd] at *
  ring_nf at h m1 m2 m3 ⊢
  omega
end DiatomicSlot.Odd

namespace DiatomicSlot.Odd
open DiatomicPair DiatomicLift
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
variable {k a b d e r : ℕ} {u v : List ℕ}

lemma evenRange (hk : 0<k) (hu : Ready k a b d u)
    (i : ℕ) (hi : 2 ≤ i) (hn : i ≤ 4*k) : (2:ℤ) ∣ D u i := by
  by_cases h : i+2<4*k
  · have := hu.mid i hi h
    omega
  have := hu.dm
  have := hu.dn
  have := hu.dp
  rcases (show i = 4*k-2 ∨ i = 4*k-1 ∨ i = 4*k by omega) with t|t|t <;> rw [t] <;> omega

lemma extend {c f : ℕ} (hk : 0<k) (ha : a<2) (hc : c=(a+d+e)%2) (hf : f=(d+r)%2)
    (hu : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v)
    (hr : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) :
    Core (2*k+1) 1 a f (oddP c f d u v) := by
  let p := oddP c f d u v
  have balance (i : ℕ) : (2:ℤ) ∣ Y u i+Y v i - s i := by
    have h:=hu.lo.ys i
    have g:=hv.lo.ys i
    interval_cases a <;> norm_num at h g <;> omega
  have same (j : ℕ) (h : 1 ≤ j) (g : j ≤ 4*k+2) : (2:ℤ) ∣ T u j+T v j := by
    by_cases h1 : j=1
    · rw [h1]
      have := hu.lo.t1
      have := hv.lo.t1
      omega
    have := hu.lo.per j (by omega) g
    have := hv.lo.per j (by omega) (by omega)
    omega
  have h0 : (4:ℤ) ∣ D p 0 - (1+2*(f:ℤ)) := zeroQ ha hc hf hu hv hr
  have first : (4:ℤ) ∣ D p 2 := by
    have h:=firstD c f d u v 1
    have z:=Qper (c:=c) hk hu hv hr 1 le_rfl (by omega)
    have b1:=balance (1+1)
    have s1 : s (1+1)=1 := (even 1).trans DiatomicPair.b1
    rw [s1,mul_one] at z
    rw [s1] at b1
    have g := dvd_mul_of_dvd_right (evenRange hk hu 2 le_rfl (by omega)) (d:ℤ)
    have q := dvd_mul_of_dvd_right (show (2:ℤ) ∣ (D u 1 + T u 1) + 1 by
      have := hu.d1
      have := hu.lo.t1
      omega) (1+(f:ℤ)+d)
    change (4:ℤ) ∣ D (oddP c f d u v) 2
    norm_num at h z b1
    ring_nf at h g q z b1
    omega
  have all (j : ℕ) (h : 2 ≤ j) (g : j ≤ 4*k+2) (x y z : ℤ)
      (hx : (2:ℤ) ∣ D u j-x) (hy : (2:ℤ) ∣ D u (j+1)-y)
      (hz : (4:ℤ) ∣ err u v r j-2*z) :
      (4:ℤ) ∣ D p (2*j) - 2*(z+(1+(f:ℤ)+d)*x+d*y) :=
    transfer (hu.lo.per j h g) (hv.lo.per j h (by omega)) (balance _) hf hx hy hz
  obtain ⟨e0,e1,e2⟩ := errTail hk hu hv hr
  have fr (j : ℕ) (h : 1 ≤ j) (g : j ≤ 4*k) : (4:ℤ) ∣ D p (2*j) := by
    by_cases h1 : j=1
    · exact h1.symm ▸ first
    by_cases hl : j=4*k
    · subst j
      have z := all (4*k) (by omega) (by omega) 0 1 d
        (by rw [sub_zero]; exact evenRange hk hu _ (by omega) le_rfl) hu.lo.d1 e0
      norm_num at z
      omega
    have z:=all j (by omega) (by omega) 0 0 0
      (by rw [sub_zero]; exact evenRange hk hu _ (by omega) g)
      (by rw [sub_zero]; exact evenRange hk hu _ (by omega) (by omega)) (by
        have z:=Qper (c:=0) hk hu hv hr j h (by omega)
        unfold Q at z
        unfold err
        norm_num at z
        omega)
    simpa using z
  have h1 : (4:ℤ) ∣ D p 1 + 1 := by
    have m:=nextD c f d u v 0
    have y:=dvd_mul_of_dvd_right hu.d1 (f:ℤ)
    have :=hu.lo.t0
    have :=hv.lo.t0
    have :=same 1 le_rfl (by omega)
    change (4:ℤ) ∣ D p 1 - D p 0 - D p 2 -
      2*(T u 0+T v 0+T u 1+T v 1+(f:ℤ)*D u 1) at m
    rw [mul_add] at y
    omega
  have hx : (4:ℤ) ∣ D p (2*(4*k+1)) - 2*f := by
    have z:=all (4*k+1) (by omega) (by omega) 1 a (1+(a:ℤ)*d+d) hu.lo.d1 hu.lo.d2 e1
    rw [mul_one,mul_comm (d:ℤ)] at z
    omega
  have hz : (4:ℤ) ∣ D p (2*(4*k+2)) - 2*(1+(a:ℤ)*f) := by
    have z:=all (4*k+2) (by omega) (by omega) a b ((a:ℤ)+b*d+1+a*d) hu.lo.d2 hu.lo.d3 e2
    simp only [add_mul,one_mul,mul_comm (b:ℤ),mul_comm (a:ℤ)] at z ⊢
    omega
  have odd (j : ℕ) (hj : 1 ≤ j) (gj : j≤4*k+1) (x : ℤ) (h : (2:ℤ) ∣ D u (j+1)-x) :
      (4:ℤ) ∣ D p (2*j+1) - D p (2*j) - D p (2*(j+1)) - 2*f*x := by
    have m:=nextD c f d u v j
    have t:=dvd_mul_of_dvd_right h (f:ℤ)
    have := same j hj (by omega)
    have := same (j+1) (by omega) (by omega)
    dsimp [p]
    rw [mul_sub] at t
    rw [mul_assoc (2:ℤ)]
    omega
  constructor
  · exact h0
  · exact h1
  · intro i hi gi
    obtain ⟨j,hj|hj⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2, by omega⟩
    · rw [hj]
      exact fr j (by omega) (by omega)
    rw [hj]
    change (4:ℤ) ∣ D p (2*j+1)
    have := fr j (by omega) (by omega)
    by_cases gj : j=4*k
    · subst j
      have z:=odd (4*k) (by omega) (by omega) 1 hu.lo.d1
      rw [mul_one] at z
      omega
    have := fr (j+1) (by omega) (by omega)
    have z:=odd j (by omega) (by omega) 0
      (by rw [sub_zero]; exact evenRange hk hu _ (by omega) (by omega))
    rw [mul_zero] at z
    omega
  · rw [show 4*(2*k+1)-2=2*(4*k+1) by omega]
    exact hx
  · rw [show 4*(2*k+1)-1=2*(4*k+1)+1 by omega]
    have z:=odd (4*k+1) (by omega) (by omega) a hu.lo.d2
    rw [show 4*k+1+1=4*k+2 by rfl] at z
    change (4:ℤ) ∣ D p (2*(4*k+1)+1) - 2*(1+((1:ℕ):ℤ)*f)
    rw [mul_assoc (2:ℤ),mul_comm (f:ℤ)] at z
    norm_num
    omega
  · rw [show 4*(2*k+1)=2*(4*k+2) by omega]
    exact hz
end DiatomicSlot.Odd

namespace DiatomicSlot.Head
open DiatomicPair DiatomicLift DiatomicSlot.Even DiatomicSlot.Odd
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
variable {k a b d e r : ℕ} {u v w : List ℕ}

lemma ye (u : List ℕ) (j : ℕ) : Y (subs 0 u) (2*j) = Y u j := by
  unfold Y
  rw [S_subs]
  simp only [Nat.add_zero, ← mul_add, even]

lemma yo (u : List ℕ) (j : ℕ) : Y (subs 0 u) (2*j+1) = Y u j + Y u (j+1) := by
  unfold Y
  rw [S_subs]
  simp only [Nat.add_zero, ← Nat.add_assoc, ← mul_add, odd, S_add]

lemma yshift (u : List ℕ) (n i : ℕ) :
    Y (subs n u) i = Y (subs 0 u) (i+n) := by
  simp only [Y,S_subs,Nat.add_zero,Nat.add_assoc,add_comm n i]

lemma yE (u : List ℕ) (i : ℕ) : Y (E u) i = 2*T (subs 0 u) (i+2) := by
  rw [Y,S_E,T,S_subs,← S_mul]
  have aux (x : ℕ) : s (2*x+2+i)+s (2*x+3+i)+s (2*x+4+i) = 2*t (2*x+0+(i+2)) := by
    rw [show 2*x+3+i=2*x+2+i+1 by omega,show 2*x+4+i=2*x+2+i+2 by omega,two,
      show 2*x+2+i=2*x+0+(i+2) by omega]
  simp only [aux]

lemma evY (u w : List ℕ) (d i : ℕ) :
    Y (evenP d w u) i = 3*(2*T (subs 0 u) (i+2)) + 2*(Y (subs 0 w) i +
      d*(Y (subs 0 w) (i+1)+Y (subs 0 w) (i+2))) := by
  rw [← yE,← yshift w 1,← yshift w 2]
  simp only [Y,evenP,S_app,S_copies,Nat.cast_ofNat]

lemma headEven (hk : 0<k) (ha : a<2) (hb : b<2) (hd : d<2)
    (h : Ready k a b d u) (g : Wing k a b w) (hw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    let p := evenP d w u
    (4:ℤ) ∣ Y p 0 ∧ (4:ℤ) ∣ Y p 1 - 2*((↑(1-d) : ℤ)+a) := by
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  rw [b0] at w0
  rw [b1] at w1
  rw [show s 2=1 by exact (even 1).trans b1] at w2
  have u1 := h.lo.ys 1
  have u2 := h.lo.ys 2
  rw [b1,mul_one] at u1
  rw [show s 2=1 by exact (even 1).trans b1,mul_one] at u2
  have t1 := h.lo.t1
  dsimp only
  constructor
  · rw [evY,te u 1,ye w 0,yo w 0,ye w 1]
    interval_cases d <;> norm_num <;> omega
  · rw [evY,to' u 1,yo w 0,ye w 1,yo w 1]
    interval_cases d <;> norm_num <;> omega

lemma odY (c f d : ℕ) (u v : List ℕ) (j : ℕ) :
    Y (oddP c f d u v) j =
      (1+2*(c:ℤ))*Y (subs 0 v) j + (3+2*(c:ℤ))*Y (subs 0 u) j +
      2*(Y (subs 0 u) (j+2) + f*Y (subs 0 u) (j+3) + Y (subs 0 u) (j+4) +
        d*Y (subs 0 u) (j+6)) := by
  rw [←yshift u 2,←yshift u 3,←yshift u 4,←yshift u 6]
  simp only [Y,oddP,S_app,S_copies]
  push_cast
  ring

lemma odT (c f d : ℕ) (u v : List ℕ) (j : ℕ) :
    T (oddP c f d u v) j =
      (1+2*(c:ℤ))*T (subs 0 v) j + (3+2*(c:ℤ))*T (subs 0 u) j +
      2*(T (subs 0 u) (j+2) + f*T (subs 0 u) (j+3) + T (subs 0 u) (j+4) +
        d*T (subs 0 u) (j+6)) := by
  rw [←tshift u 2,←tshift u 3,←tshift u 4,←tshift u 6]
  simp only [T,oddP,S_app,S_copies]
  push_cast
  ring

lemma starters (h : Ready k a b d u) :
    (2:ℤ) ∣ Y u 1 - a ∧ (2:ℤ) ∣ Y u 2 - a ∧ (2:ℤ) ∣ Y u 3 ∧
    (2:ℤ) ∣ Y u 4 - a ∧ (2:ℤ) ∣ Y u 5 - a ∧ (2:ℤ) ∣ T u 3 - 1 := by
  have s2 : s 2=1 := (even 1).trans b1
  have s4 : s 4=1 := (even 2).trans s2
  have s5 : s 5=3 := by
    have h : s 5=s 2+s 3 := odd 2
    norm_num [h,s2,b3]
  have y1 := h.lo.ys 1
  have y2 := h.lo.ys 2
  have y3 := h.lo.ys 3
  have y4 := h.lo.ys 4
  have y5 := h.lo.ys 5
  have t1 := h.lo.t1
  have t2 := h.t2
  have t3 := h.toCore.d1
  norm_num [b1,s2,b3,s4,s5,D] at y1 y2 y3 y4 y5 t3
  omega

lemma odY0 (c f : ℕ) (h : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v) :
    (4:ℤ) ∣ Y (oddP c f d u v) 0 := by
  rw [odY,ye v 0,ye u 0,ye u 1,yo u 1,ye u 2,ye u 3]
  have ⟨y1,y2,y3,_⟩ := starters h
  have q1 := dvd_mul_of_dvd_right hv.y0 (1+2*(c:ℤ))
  have q2 := dvd_mul_of_dvd_right h.y0 (3+2*(c:ℤ))
  have q3 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y u 1 + Y u 2 by omega) (f:ℤ)
  have q4 := dvd_mul_of_dvd_right y3 (d:ℤ)
  norm_num
  omega

lemma odT2 (c f : ℕ) (h : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v) (ha : a<2) :
    (4:ℤ) ∣ T (oddP c f d u v) 2 - 2 := by
  rw [odT,te v 1,te u 1,te u 2,to' u 2,te u 3,te u 4]
  have ⟨y1,y2,y3,y4,y5,_⟩ := starters h
  have m := h.y0
  have n := hv.y0
  have t := h.lo.t0
  have t' := hv.lo.t0
  have z := h.t2
  have l := ysum u 0
  have l' := ysum v 0
  norm_num at l l' ⊢
  have q1 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y v 1 + Y v 2 by omega) (c:ℤ)
  have q2 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y u 1 + Y u 2 by omega) (c:ℤ)
  have q3 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ T u 2 + Y u 3 by omega) (f:ℤ)
  have q4 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y u 4 + Y u 5 by omega) (d:ℤ)
  ring_nf at q1 q2 q3 q4 ⊢
  omega

lemma odT1 (c f : ℕ) (h : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v) (ha : a<2) :
    (4:ℤ) ∣ T (oddP c f d u v) 1 - (T v 0+Y v 1-T u 0-Y u 1+
      2*((a:ℤ)+f*a+d*(1+a))) := by
  rw [odT,to' v 0,to' u 0,to' u 1,te u 2,to' u 2,to' u 3]
  have ⟨y1,y2,y3,y4,_,t3⟩ := starters h
  have ⟨v1,_⟩ := starters hv
  have t1 := h.lo.t1
  have t2 := h.t2
  have t := h.lo.t0
  have t' := hv.lo.t0
  have q1 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ T v 0+Y v 1+T u 0+Y u 1 by omega) (c:ℤ)
  have q2 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y u 2+Y u 3-a by omega) (f:ℤ)
  have q3 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ T u 3+Y u 4-(1+(a:ℤ)) by omega) (d:ℤ)
  norm_num
  ring_nf at q1 q2 q3 ⊢
  omega

lemma odY1 (c f : ℕ) (h : Ready k a b d u) (hv : Ready (k+1) (1-a) ((a+b)%2) e v) (ha : a<2) :
    (4:ℤ) ∣ Y (oddP c f d u v) 1 - T (oddP c f d u v) 1 -
      (T u 0 - T v 0 - 2*(c:ℤ) - 2*d) := by
  rw [odY,yo v 0,yo u 0,yo u 1,ye u 2,yo u 2,yo u 3,odT,to' v 0,to' u 0,to' u 1,te u 2,to' u 2,to' u 3]
  have ⟨y1,y2,y3,y4,_,t3⟩ := starters h
  have m := h.y0
  have n := hv.y0
  have t1 := h.lo.t1
  have t2 := h.t2
  have t := h.lo.t0
  have t' := hv.lo.t0
  have q1 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y v 0+Y u 0-T v 0-T u 0+1 by omega) (c:ℤ)
  have q2 := dvd_mul_of_dvd_right (show (2:ℤ) ∣ Y u 3-T u 3+1 by omega) (d:ℤ)
  have q3 := dvd_mul_of_dvd_right y3 (f:ℤ)
  norm_num
  ring_nf at q1 q2 q3 ⊢
  omega

lemma headOdd (hk : 0<k) (ha : a<2) (hb : b<2) (hd : d<2) (h : Ready k a b d u)
    (he : e<2) (hr : r<2) (hv : Ready (k+1) (1-a) ((a+b)%2) e v)
    (hrel : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) :
    let f := (d+r)%2
    let p := oddP ((a+d+e)%2) f d u v
    (4:ℤ) ∣ Y p 0 ∧ (4:ℤ) ∣ Y p 1 - (1+2*((f:ℤ)+1)+T p 1) ∧
    (4:ℤ) ∣ T p 2 - 2 ∧ (4:ℤ) ∣ T p 1 - T u 1 - 2*((d:ℤ)+b) := by
  let f := (d+r)%2
  let c := (a+d+e)%2
  refine ⟨odY0 c f h hv,?_,odT2 c f h hv ha,?_⟩
  · have y := odY1 c f h hv ha
    have m := h.d0
    have n := hv.d0
    have tu := h.t2
    have tv := hv.t2
    norm_num [D] at m n
    unfold c f at y
    omega
  · have t := odT1 c f h hv ha
    have m := h.d0
    have n := hv.d0
    have tu := h.t2
    have tv := hv.t2
    have y := h.y1
    have z := hv.y1
    have t1 := h.lo.t1
    unfold c f at t
    interval_cases a <;> norm_num [D] at t m n y z ⊢ <;> omega

end DiatomicSlot.Head

namespace DiatomicSlot.Odd
open DiatomicPair DiatomicLift
set_option maxHeartbeats 2000000

lemma stepEven {k a b d : ℕ} {u w : List ℕ} (hk : 0<k) (ha : a<2) (hb : b<2)
    (hd : d<2) (h : Ready k a b d u) (g : Wing k a b w) (hw : ∀ i, (2:ℤ) ∣ Y w i - s i) :
    Ready (2*k) 0 a (1-d) (evenP d w u) ∧
    (4:ℤ) ∣ T (evenP d w u) 1 - T u 1 - 2*(1+(a:ℤ)+d) := by
  have ⟨y0,y1⟩ := Head.headEven hk ha hb hd h g hw
  refine ⟨⟨Even.coreEven hk ha hb hd h.toCore g, Low.lowEven _ _ h.lo,
    Even.tTwo hk hd g h.t2 h.lo.ys hw, y0, ?_⟩,
    Even.tOne hk hd g h.t2 h.lo.t1 h.lo.ys hw⟩
  simpa using y1

lemma stepOdd {k a b d e r : ℕ} {u v : List ℕ} (hk : 0<k) (ha : a<2) (hb : b<2)
    (hd : d<2) (he : e<2) (hr : r<2) (h : Ready k a b d u)
    (hv : Ready (k+1) (1-a) ((a+b)%2) e v) (hrel : (4:ℤ) ∣ T v 1-T u 1-2*(r:ℤ)) :
    Ready (2*k+1) 1 a ((d+r)%2) (oddP ((a+d+e)%2) ((d+r)%2) d u v) ∧
    (4:ℤ) ∣ T (oddP ((a+d+e)%2) ((d+r)%2) d u v) 1 - T u 1 - 2*((d:ℤ)+b) := by
  have ⟨y0,y1,t2,t1⟩ := Head.headOdd hk ha hb hd h he hr hv hrel
  refine ⟨⟨extend hk ha rfl rfl h hv hrel, Low.lowOdd _ _ _ hk ha h.lo hv.lo, t2, y0, ?_⟩, t1⟩
  simpa using y1

end DiatomicSlot.Odd

namespace DiatomicSlot
open DiatomicPair DiatomicLift
set_option maxHeartbeats 2000000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false

structure Frame (k : ℕ) (z : Bits) (p : Triple) : Prop where
  pos : 0<k
  ok : z.ok
  a : z.a=k%2
  b : z.b=(k/2)%2
  u : Odd.Ready k z.a z.b z.d p.u
  v : Odd.Ready (k+1) (1-z.a) ((z.a+z.b)%2) z.e p.v
  link : (4:ℤ) ∣ T p.v 1 - T p.u 1 - 2*(z.r:ℤ)
  w : Wing k z.a z.b p.w
  yw : ∀ i, (2:ℤ) ∣ Y p.w i - s i
  bw : Bound k p.w
  bu : Bound k p.u
  bv : Bound (k+1) p.v

namespace Bound
variable {k l : ℕ} {u v w : List ℕ}

lemma inc (h : Bound k u) (hkl : k≤l) : Bound l u := by
  intro i hi
  have := h i hi
  omega

lemma add (h : Bound k u) (g : Bound k v) : Bound k (u++v) := by
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · exact h i hi
  · exact g i hi

lemma rep (h : Bound k u) (m : ℕ) : Bound k (copies m u) := by
  intro i hi
  obtain ⟨p,hp,h'⟩ := List.mem_flatten.mp hi
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
  exact h i h'

lemma exp (h : Bound k u) : Bound (2*k) (E u) := by
  intro i hi
  obtain ⟨j,hj,h'⟩ := List.mem_flatMap.mp hi
  have := h j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
  omega

lemma scale (h : Bound k u) (j : ℕ) (hp : 8*k+j ≤ 4*l+4) : Bound l (subs j u) := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  have := h t ht
  omega

lemma even (d : ℕ) (hw : Bound k w) (hu : Bound k u) : Bound (2*k) (evenP d w u) := by
  unfold evenP
  apply add (hu.exp.rep _)
  apply rep
  apply add (hw.scale 0 (by omega))
  apply rep
  exact add (hw.scale 1 (by omega)) (hw.scale 2 (by omega))

lemma odd (c f d : ℕ) (hu : Bound k u) (hv : Bound (k+1) v) :
    Bound (2*k+1) (oddP c f d u v) := by
  unfold oddP
  apply add
  · exact add ((hv.scale 0 (by omega)).rep _) ((hu.scale 0 (by omega)).rep _)
  apply rep
  exact add (add (add (hu.scale 2 (by omega)) ((hu.scale 3 (by omega)).rep _))
    (hu.scale 4 (by omega))) ((hu.scale 6 (by omega)).rep _)

lemma baseOdd (hu : Bound k u) (hv : Bound (k+1) v) : Bound (2*k+1) (O u v) := by
  rw [show O u v = subs 0 (u++v) by simp [O,subs]]
  exact ((hu.inc (by omega)).add hv).scale 0 (by omega)

end Bound

lemma initialRows : Odd.Ready 1 1 0 0 [0] ∧ Wing 1 1 0 [0] := by
  have s2 : s 2=1 := (even 1).trans b1
  have s4 : s 4=1 := (even 2).trans s2
  have t0 : t 0=1 := by
    have h : t 0=s 0+s 1 := t_even 0
    norm_num [h,b0,b1]
  have t1 : t 1=2 := by
    have h : t 1=t 0+s 1 := t_odd 0
    norm_num [h,t0,b1]
  have t2 : t 2=2 := by
    have h : t 2=s 1+s 2 := t_even 1
    norm_num [h,b1,s2]
  have t3 : t 3=t 1+s 2 := t_odd 1
  have t4 : t 4=s 2+s 3 := t_even 2
  have t5 : t 5=t 2+s 3 := t_odd 2
  have t6 : t 6=s 3+s 4 := t_even 3
  constructor
  · refine ⟨⟨?_,?_,fun i hi hj => by omega,?_,?_,?_⟩, Low.seed, ?_, ?_, ?_⟩
    all_goals norm_num [D,Y,T,t6,t5,t4,t3,t2,t1,t0,b3,s2,s4,b0,b1]
  · constructor
    case mid =>
      intro i hi hj
      have : i ≤ 2 := by omega
      interval_cases i <;> norm_num [T,t1,t2]
    all_goals norm_num [T,t6,t5,t4,t3,t2,t1,t0,b3,s2,s4,b0,b1]

variable {k : ℕ} {z : Bits} {p : Triple}

lemma Frame.left (h : Frame k z p) : Frame (2*k) z.left (p.left z) := by
  obtain ⟨ha,hb,hd,he,hr⟩ := h.ok
  obtain ⟨hu,tu⟩ := Odd.stepEven h.pos ha hb hd h.u h.w h.yw
  obtain ⟨hv,tv⟩ := Odd.stepOdd h.pos ha hb hd he hr h.u h.v h.link
  refine ⟨by have := h.pos; omega,?_,?_,?_,hu,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Bits.left,Bits.ok,Bits.f]
    omega
  · simp only [Bits.left]
    omega
  · simp only [Bits.left,h.a]
    omega
  · simp only [Bits.left,Triple.left,Bits.f,Nat.zero_add,Nat.mod_eq_of_lt ha]
    exact hv
  · simp only [Bits.left,Triple.left,Bits.c,Bits.f]
    omega
  · exact Low.wingLeft h.pos h.u.lo h.w h.yw
  · exact Low.ysLeft _ h.yw
  · exact (h.bw.scale 0 (by omega)).add h.bu.exp
  · exact Bound.even _ h.bw h.bu
  · exact Bound.odd _ _ _ h.bu h.bv

lemma Frame.right (h : Frame k z p) : Frame (2*k+1) z.right (p.right z) := by
  obtain ⟨ha,hb,hd,he,hr⟩ := h.ok
  obtain ⟨hu,tu⟩ := Odd.stepOdd h.pos ha hb hd he hr h.u h.v h.link
  have hw := Low.wing h.pos ha h.u.lo h.v.lo
  have hy : ∀ i, (2:ℤ) ∣ Y (p.u++p.v) i - s i := by
    intro i
    rw [Low.yAppend]
    exact (Low.bal ha h.u.lo h.v.lo).1 i
  obtain ⟨hv,tv⟩ := Odd.stepEven (by omega) (by omega) (by omega) he h.v hw hy
  have hlink := h.link
  refine ⟨by omega,?_,?_,?_,hu,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Bits.right,Bits.ok,Bits.f]
    omega
  · simp only [Bits.right]
    omega
  · simp only [Bits.right,h.a]
    omega
  · simp only [Bits.right,Triple.right]
    rw [show 2*k+1+1=2*(k+1) by omega, show (1+z.a)%2=1-z.a by omega]
    exact hv
  · simp only [Bits.right,Triple.right,Bits.c,Bits.f]
    omega
  · exact Low.wingRight h.pos ha h.u.lo h.v.lo
  · exact Low.ysRight ha h.u.lo h.v.lo
  · exact (Bound.baseOdd h.bu h.bv).add (h.bu.exp.inc (by omega))
  · exact Bound.odd _ _ _ h.bu h.bv
  · rw [show 2*k+1+1=2*(k+1) by omega]
    exact Bound.even _ ((h.bu.inc (by omega)).add h.bv) h.bv

lemma initial : Frame 1 startZ startP := by
  have ⟨hu,hw⟩ := initialRows
  have hy : ∀ i, (2:ℤ) ∣ Y [0] i - s i := by intro i; simp [Y]
  have hb : Bound 1 [0] := by simp [Bound]
  obtain ⟨hv,hv1⟩ := Odd.stepEven (by decide) (by decide) (by decide) (by decide) hu hw hy
  refine ⟨by decide, by norm_num [Bits.ok,startZ], rfl,rfl,hu,hv,?_,hw,hy,hb,hb,Bound.even _ hb hb⟩
  change (4:ℤ) ∣ T (evenP 0 [0] [0]) 1 - T [0] 1 - 2*0
  omega

lemma obtainFrame (k : ℕ) (hk : 0<k) : ∃ z p, Frame k z p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k=1
    · subst k
      exact ⟨_,_,initial⟩
    obtain ⟨z,p,h⟩ := ih (k/2) (by omega) (by omega)
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with hl|hr
    · exact ⟨_,_,hl.symm ▸ h.left⟩
    · exact ⟨_,_,hr.symm ▸ h.right⟩

end DiatomicSlot

theorem stern_diatomic_internal_lift_frame (k : ℕ) (hk : 0 < k) :
    ∃ z p, DiatomicSlot.Frame k z p := by exact DiatomicSlot.obtainFrame k hk
