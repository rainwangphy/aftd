import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# stern_diatomic_dyadic_complementary_lifts

Topic: elementary_number_theory   Node: 108583e21db4

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Nonvanishing beyond the parity classes by lifting an integral test vector modulo eight.

Let H(h,n) be the rational order-n Hankel determinant with entries s(h+i+j) for i,j from zero through n−1, where s is the diatomic sequence. For every h=2^b and every integer m≥0, at least one of two pairs consists entirely of nonzero determinants at shift h. The first pair uses orders (32m+11)h+1 and (32m+12)h+1. The second uses (32m+19)h+1 and (32m+20)h+1.
-/

namespace DiatomicPair
open DiatomicLift

def S (u : List ℕ) (g : ℕ → ℤ) : ℤ := (u.map g).sum

@[simp] lemma S_nil (g : ℕ → ℤ) : S [] g = 0 := rfl
@[simp] lemma S_cons (i : ℕ) (u : List ℕ) (g : ℕ → ℤ) :
    S (i::u) g = g i + S u g := by simp [S]
lemma S_map (u : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℤ) :
    S (u.map f) g = S u (fun i => g (f i)) := by simp [S,Function.comp_def]
lemma S_app (u v : List ℕ) (g : ℕ → ℤ) :
    S (u++v) g = S u g + S v g := by simp [S]
lemma S_add (u : List ℕ) (f g : ℕ → ℤ) :
    S u (fun i => f i + g i) = S u f + S u g := by
  induction u <;> simp_all
  ring
lemma S_sub (u : List ℕ) (f g : ℕ → ℤ) :
    S u (fun i => f i - g i) = S u f - S u g := by
  induction u <;> simp_all
  ring
lemma S_mul (u : List ℕ) (c : ℤ) (f : ℕ → ℤ) :
    S u (fun i => c * f i) = c * S u f := by
  induction u <;> simp_all [mul_add]
lemma S_swap (u v : List ℕ) (g : ℕ → ℕ → ℤ) :
    S u (fun i => S v (fun j => g i j)) = S v (fun j => S u (fun i => g i j)) := by
  induction u with
  | nil => simp [S]
  | cons i u ih => simp only [S_cons, S_add, ih]

lemma modSum (u : List ℕ) (d : ℤ) (f g : ℕ → ℤ) (he : ∀ i, d ∣ f i - g i) :
    d ∣ S u f - S u g := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [S_cons,S_cons,add_sub_add_comm]
    exact dvd_add (he i) ih

lemma modZero (u : List ℕ) (d : ℤ) (f : ℕ → ℤ) (he : ∀ i, d ∣ f i) :
    d ∣ S u f := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [S_cons]
    exact dvd_add (he i) ih

def E (u : List ℕ) := u.flatMap (fun i => [2*i+2,2*i+3,2*i+4])
def O (u v : List ℕ) := (u++v).map (fun i => 2*i)

lemma S_E (u : List ℕ) (g : ℕ → ℤ) :
    S (E u) g = S u (fun i => g (2*i+2)+g (2*i+3)+g (2*i+4)) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [show E (i::u)=(2*i+2)::(2*i+3)::(2*i+4)::E u from rfl]
    simp only [S_cons,ih]
    ring

lemma S_O (u v : List ℕ) (g : ℕ → ℤ) :
    S (O u v) g = S u (fun i => g (2*i)) + S v (fun i => g (2*i)) := by
  rw [O,S_map,S_app]

def peak (k : ℕ) (u : List ℕ) :=
  ∀ g : ℕ → ℤ, (∀ i, i+4 < 4*k → g i=0) →
    S u g = if k=0 then 0 else g (4*k-4)

lemma peakE {k : ℕ} {u : List ℕ} (hu : peak k u) : peak (2*k) (E u) := by
  intro g hg
  rw [S_E,hu _ (by intro i hi; rw [hg _ (by omega),hg _ (by omega),hg _ (by omega)]; ring)]
  split_ifs <;> try omega
  rw [hg _ (by omega),hg _ (by omega),show 2*(4*k-4)+4=4*(2*k)-4 by omega]
  ring

lemma peakO {k : ℕ} {u v : List ℕ} (hu : peak k u) (hv : peak (k+1) v) :
    peak (2*k+1) (O u v) := by
  intro g hg
  rw [S_O,hu _ (by intro i hi; exact hg _ (by omega)),hv _ (by intro i hi; exact hg _ (by omega))]
  rw [if_neg (show k+1≠0 by omega),if_neg (show 2*k+1≠0 by omega),
    show 2*(4*(k+1)-4)=4*(2*k+1)-4 by omega]
  split_ifs
  · simp
  · rw [hg _ (by omega),zero_add]

def Y (u : List ℕ) (j : ℕ) := S u (fun i => s (i+j))
def T (u : List ℕ) (j : ℕ) := S u (fun i => t (i+j))

def good (k : ℕ) (u : List ℕ) :=
  peak k u ∧ (2:ℤ) ∣ T u 1 ∧
    ∀ i, 2 ≤ i → i ≤ 4*k+2 → (2:ℤ) ∣ T u i - s (i+1)

def balanced (u v : List ℕ) :=
  (∀ i, (2:ℤ) ∣ Y u i + Y v i - s i) ∧ (2:ℤ) ∣ T u 0 + T v 0 - 1

lemma t_even (i : ℕ) : t (2*i) = s i + s (i+1) := by
  have h := two (2*i)
  rw [even,odd,show 2*i+2=2*(i+1) by omega,even] at h
  omega

lemma t_odd (i : ℕ) : t (2*i+1) = t i + s (i+1) := by
  unfold t s
  rw [DiatomicBinary.half_odd,Nat.cast_add]

lemma modEven (i : ℕ) :
    (2:ℤ) ∣ t (2*i)+t (2*i+1)+t (2*i+2)-t i := by
  rw [t_even,t_odd,show 2*i+2=2*(i+1) by omega,t_even]
  have h := two i
  rw [show i+1+1=i+2 by omega]
  omega

lemma modOdd (i : ℕ) :
    (2:ℤ) ∣ t (2*i+1)+t (2*i+2)+t (2*i+3)-(t i+t (i+1)) := by
  rw [t_odd,show 2*i+2=2*(i+1) by omega,t_even,show 2*i+3=2*(i+1)+1 by omega,t_odd]
  omega

end DiatomicPair

namespace DiatomicPair
open DiatomicLift

lemma Ye (u : List ℕ) (i : ℕ) : (2:ℤ) ∣ Y (E u) i := by
  rw [Y,S_E]
  apply modZero
  intro j
  rw [show 2*j+3+i=2*j+2+i+1 by omega,show 2*j+4+i=2*j+2+i+2 by omega,two]
  exact dvd_mul_right _ _

lemma Yo {u v : List ℕ} (h : balanced u v) (i : ℕ) :
    (2:ℤ) ∣ Y (O u v) i - s i := by
  rw [Y,S_O]
  obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
  · have e (j : ℕ) : s (2*j+2*l) = s (j+l) := by rw [←mul_add,even]
    simp only [e,even]
    exact h.1 _
  · have e (j : ℕ) : s (2*j+(2*l+1)) = s (j+l)+s (j+(l+1)) := by
      rw [show 2*j+(2*l+1)=2*(j+l)+1 by omega,odd,Nat.add_assoc]
    simp only [e,odd,S_add]
    have hl := h.1 l
    have hr := h.1 (l+1)
    unfold Y at hl hr
    omega

lemma Te0 (u : List ℕ) (i : ℕ) :
    (2:ℤ) ∣ T (E u) (2*i)-T u (i+1) := by
  unfold T
  rw [S_E]
  apply modSum
  intro j
  rw [show 2*j+2+2*i=2*(j+(i+1)) by omega,show 2*j+3+2*i=2*(j+(i+1))+1 by omega,
    show 2*j+4+2*i=2*(j+(i+1))+2 by omega]
  exact modEven _

lemma Te1 (u : List ℕ) (i : ℕ) :
    (2:ℤ) ∣ T (E u) (2*i+1)-(T u (i+1)+T u (i+2)) := by
  unfold T
  rw [S_E,←S_add]
  apply modSum
  intro j
  rw [show 2*j+2+(2*i+1)=2*(j+(i+1))+1 by omega,
      show 2*j+3+(2*i+1)=2*(j+(i+1))+2 by omega,
      show 2*j+4+(2*i+1)=2*(j+(i+1))+3 by omega,
      show j+(i+2)=j+(i+1)+1 by omega]
  exact modOdd _

lemma To0 {u v : List ℕ} (h : balanced u v) (i : ℕ) :
    (2:ℤ) ∣ T (O u v) (2*i) - (s i+s (i+1)) := by
  rw [T,S_O]
  have e (j : ℕ) : t (2*j+2*i)=s (j+i)+s (j+(i+1)) := by
    rw [←mul_add,t_even,Nat.add_assoc]
  simp only [e,S_add]
  have hl := h.1 i
  have hr := h.1 (i+1)
  unfold Y at hl hr
  omega

lemma To1 {u v : List ℕ} (h : balanced u v) (i : ℕ) :
    (2:ℤ) ∣ T (O u v) (2*i+1) - (T u i+T v i+s (i+1)) := by
  unfold T
  rw [S_O]
  have e (j : ℕ) : t (2*j+(2*i+1))=t (j+i)+s (j+(i+1)) := by
    rw [show 2*j+(2*i+1)=2*(j+i)+1 by omega,t_odd,Nat.add_assoc]
  simp only [e,S_add]
  have hr := h.1 (i+1)
  unfold Y at hr
  omega

lemma b0 : s 0 = 0 := by simp [s,sternDiatomic]
lemma b1 : s 1 = 1 := by simp [s,sternDiatomic]
lemma b3 : s 3 = 2 := by
  have he := odd 1
  rw [b1,show 1+1=2*1 by rfl,even,b1] at he
  exact he

lemma goodE {u : List ℕ} {k : ℕ} (h : good k u) : good (2*k) (E u) := by
  refine ⟨peakE h.1,?_,?_⟩
  · have he : (2:ℤ) ∣ T (E u) 1 - (T u 1 + T u 2) := Te1 u 0
    have h₁ := h.2.1
    have h₂ : (2:ℤ) ∣ T u 2 - s 3 := h.2.2 2 le_rfl (by omega)
    rw [b3] at h₂
    omega
  · intro i hi hu
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · have ht := Te0 u l
      have hl := h.2.2 (l+1) (by omega) (by omega)
      rw [show l+1+1=l+2 by omega] at hl
      rw [odd]
      have := two l
      omega
    · have ht := Te1 u l
      have hl := h.2.2 (l+1) (by omega) (by omega)
      have hr := h.2.2 (l+2) (by omega) (by omega)
      rw [show 2*l+1+1=2*(l+1) by omega,even]
      have hp := two (l+1)
      rw [show l+1+2=l+2+1 by omega] at hp
      omega

lemma goodO {u v : List ℕ} {k : ℕ} (hu : good k u) (hv : good (k+1) v) (h : balanced u v) :
    good (2*k+1) (O u v) := by
  refine ⟨peakO hu.1 hv.1,?_,?_⟩
  · have ht : (2:ℤ) ∣ T (O u v) 1 - (T u 0+T v 0+s 1) := To1 h 0
    have hz := h.2
    rw [b1] at ht
    omega
  · intro i hi hx
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · rw [odd]
      exact To0 h _
    · rw [show 2*l+1+1=2*(l+1) by omega,even]
      have ht := To1 h l
      by_cases he : l=1
      · subst l
        have h₁ := hu.2.1
        have h₂ := hv.2.1
        omega
      have h₁ := hu.2.2 l (by omega) (by omega)
      have h₂ := hv.2.2 l (by omega) (by omega)
      omega

lemma balance_step {u v w : List ℕ} {k : ℕ} (h : balanced u v) (hw : good k w) :
    balanced (E w) (O u v) := by
  constructor
  · intro i
    have ha := Ye w i
    have hb := Yo h i
    omega
  · have ht : (2:ℤ) ∣ T (E w) 0-T w 1 := Te0 w 0
    have hs : (2:ℤ) ∣ T (O u v) 0-(s 0+s 1) := To0 h 0
    have := hw.2.1
    rw [b0,b1] at hs
    omega

lemma balance_flip {u v : List ℕ} (h : balanced u v) : balanced v u := by
  constructor
  · intro i; rw [add_comm]; exact h.1 _
  · rw [add_comm]; exact h.2

def Pair (k : ℕ) (u v : List ℕ) := good k u ∧ good (k+1) v ∧ balanced u v

lemma Pair.evenPair {k : ℕ} {u v : List ℕ} (h : Pair k u v) : Pair (2*k) (E u) (O u v) :=
  ⟨goodE h.1, goodO h.1 h.2.1 h.2.2, balance_step h.2.2 h.1⟩

lemma Pair.oddPair {k : ℕ} {u v : List ℕ} (h : Pair k u v) : Pair (2*k+1) (O u v) (E v) :=
  ⟨goodO h.1 h.2.1 h.2.2,by rw [show 2*k+1+1=2*(k+1) by omega]; exact goodE h.2.1,
    balance_flip (balance_step h.2.2 h.2.1)⟩

lemma start : Pair 0 [] [0] := by
  have h₀ : good 0 [] := by
    refine ⟨by intro f hf; simp, by simp [T], ?_⟩
    intro i hi hu
    have : i=2 := by omega
    subst i
    change (2:ℤ) ∣ 0 - s 3
    rw [b3]
    decide
  have h₁ : good 1 [0] := by
    refine ⟨by intro f hf; simp, ?_, ?_⟩
    · simp only [T,S_cons,S_nil,add_zero,Nat.zero_add]
      have ht : 2 * t 1 = 4 := by
        rw [←two,b1,b3]
        have h₂ : s 2 = 1 := (even 1).trans b1
        rw [h₂]
        norm_num
      omega
    · intro i hi hu
      simp only [T,S_cons,S_nil,add_zero,Nat.zero_add]
      have he := two i
      obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
      interval_cases i <;> norm_num [s,e0,e1,e2,e3,e4,e5,e6,e7,e8] at he ⊢ <;> omega
  refine ⟨h₀,h₁,?_,?_⟩
  · intro i; simp [Y]
  · obtain ⟨e0,e1,e2,_⟩ := DiatomicBlocks.small
    have hu : t 0=1 := by
      norm_num [t,DiatomicBinary.half,e0,e1,e2]
    simp [T,hu]

lemma exists_pair (k : ℕ) : ∃ u v, Pair k u v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=0
    · subst k; exact ⟨_,_,start⟩
    obtain ⟨u,v,hv⟩ := ih (k/2) (by omega)
    have he : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
    rcases he with he|he
    · exact ⟨_,_,he.symm ▸ hv.evenPair⟩
    · exact ⟨_,_,he.symm ▸ hv.oddPair⟩

end DiatomicPair

namespace DiatomicPair
open DiatomicLift

def J (n : ℕ) := s (n+3)+2*s (n+4)+3*s (n+5)+2*s (n+6)+s (n+7)
def L (f : ℕ → ℤ) (u v : List ℕ) := S u (fun i => S v (fun j => f (i+j)))
def energy (u : List ℕ) := L J u u

lemma symmetric (g : ℕ → ℤ) (u v : List ℕ) : L g u v = L g v u := by
  unfold L
  rw [S_swap]
  simp only [Nat.add_comm]

lemma diag (u : List ℕ) (g : ℕ → ℤ) :
    (2:ℤ) ∣ L g u u - S u (fun i => g (2*i)) := by
  induction u with
  | nil => simp [L]
  | cons i u ih =>
    have he : L g (i::u) (i::u) =
        g (2*i) + 2*S u (fun j => g (i+j)) + L g u u := by
      simp only [L,S_cons,S_add,two_mul,Nat.add_comm i]
      ring
    rw [he,S_cons]
    omega

def first (u v : List ℕ) := O (O (E u) (O u v)) (E (O u v))
def second (u v : List ℕ) := O (E (O u v)) (O (O u v) (E v))

lemma first_good {m : ℕ} {u v : List ℕ} (h : Pair m u v) :
    good (8*m+3) (first u v) := by
  rw [show 8*m+3=2*(2*(2*m)+1)+1 by omega]
  exact h.evenPair.oddPair.oddPair.1

lemma second_good {m : ℕ} {u v : List ℕ} (h : Pair m u v) :
    good (8*m+5) (second u v) := by
  rw [show 8*m+5=2*(2*(2*m+1))+1 by omega]
  exact h.oddPair.evenPair.oddPair.1

def D (g : ℕ → ℤ) (n : ℕ) := g (8*n+8)+g (8*n+12)+g (8*n+16)
def B (g : ℕ → ℤ) (n : ℕ) := g (8*n)+g (8*n+4)+g (8*n+6)+g (8*n+8)
def A (g : ℕ → ℤ) (n : ℕ) := D g n + B g n

lemma firstS (u v : List ℕ) (g : ℕ → ℤ) :
    S (first u v) g = S u (A g) + S v (B g) := by
  change _ = S u (fun i => A g i) + S v (fun i => B g i)
  simp only [first,S_O,S_E, A,B,D,S_add]
  ring_nf

lemma secondS (u v : List ℕ) (g : ℕ → ℤ) :
    S (second u v) g = S u (B g) + S v (A g) := by
  change _ = S u (fun i => B g i) + S v (fun i => A g i)
  simp only [second,S_O,S_E, A,B,D,S_add]
  ring_nf

def Jd (n : ℕ) := D (fun i => D (fun j => J (i+j)) 0) n +
  2 * D (fun i => B (fun j => J (i+j)) 0) n
def Jb (n : ℕ) := B (fun i => B (fun j => J (i+j)) 0) n
def Jab (n : ℕ) := A (fun i => B (fun j => J (i+j)) 0) n

lemma idAB (i j : ℕ) : A (fun l => B (fun m => J (l+m)) j) i = Jab (i+j) := by
  unfold Jab A B D
  ring_nf
lemma idBA (i j : ℕ) : B (fun l => A (fun m => J (l+m)) j) i = Jab (i+j) := by
  unfold Jab A B D
  ring_nf
lemma idBB (i j : ℕ) : B (fun l => B (fun m => J (l+m)) j) i = Jb (i+j) := by
  unfold Jb B
  ring_nf
lemma idAA (i j : ℕ) : A (fun l => A (fun m => J (l+m)) j) i = Jd (i+j)+Jb (i+j) := by
  unfold Jd Jb A B D
  ring_nf

lemma Amove (v : List ℕ) (f : ℕ → ℕ → ℤ) (i : ℕ) :
    A (fun l => S v (f l)) i = S v (fun j => A (fun l => f l j) i) := by
  simp only [A,D,B,S_add]

lemma Bmove (v : List ℕ) (f : ℕ → ℕ → ℤ) (i : ℕ) :
    B (fun l => S v (f l)) i = S v (fun j => B (fun l => f l j) i) := by
  simp only [B,S_add]

lemma Aplus (f g : ℕ → ℤ) (i : ℕ) :
    A (fun l => f l+g l) i = A f i + A g i := by unfold A D B; ring
lemma Bplus (f g : ℕ → ℤ) (i : ℕ) :
    B (fun l => f l+g l) i = B f i + B g i := by unfold B; ring

lemma energyDiff (u v : List ℕ) :
    energy (first u v) - energy (second u v) = L Jd u u - L Jd v v := by
  have hAA (w : List ℕ) : A (fun i => S w (A (fun l => J (i+l)))) =
      fun i => S w (fun j => Jd (i+j)+Jb (i+j)) := by
    funext i
    change A (fun l => S w (fun j => A (fun m => J (l+m)) j)) i = _
    rw [Amove]
    simp only [idAA]
  have hBB (w : List ℕ) : B (fun i => S w (B (fun l => J (i+l)))) =
      fun i => S w (fun j => Jb (i+j)) := by
    funext i
    change B (fun l => S w (fun j => B (fun m => J (l+m)) j)) i = _
    rw [Bmove]
    simp only [idBB]
  have hAB (w : List ℕ) : A (fun i => S w (B (fun l => J (i+l)))) =
      fun i => S w (fun j => Jab (i+j)) := by
    funext i
    change A (fun l => S w (fun j => B (fun m => J (l+m)) j)) i = _
    rw [Amove]
    simp only [idAB]
  have hBA (w : List ℕ) : B (fun i => S w (A (fun l => J (i+l)))) =
      fun i => S w (fun j => Jab (i+j)) := by
    funext i
    change B (fun l => S w (fun j => A (fun m => J (l+m)) j)) i = _
    rw [Bmove]
    simp only [idBA]
  simp only [energy,L,firstS,secondS,S_add,hAA,hAB,hBA,hBB]
  ring

lemma eight (i j : ℕ) (hj : j ≤ 8) :
    s (8*i+j) = s (8-j)*s i+s j*s (i+1) := by
  have he (k : ℕ) : s (2*k) = s k := even k
  have ho (k : ℕ) : s (2*k+1) = s k+s (k+1) := odd k
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  have g0 : s 0 = 0 := b0
  have g1 : s 1 = 1 := b1
  have g2 : s 2 = 1 := by simp [s,e2]
  have g3 : s 3 = 2 := b3
  have g4 : s 4 = 1 := by simp [s,e4]
  have g5 : s 5 = 3 := by simp [s,e5]
  have g6 : s 6 = 2 := by simp [s,e6]
  have g7 : s 7 = 3 := by simp [s,e7]
  have g8 : s 8 = 1 := by simp [s,e8]
  have H0 : s (8*i)=s i := scale 3 i
  have H1 : s (8*i+1)=3*s i+s (i+1) := by
    rw [show 8*i=2*(2*(2*i)) by omega,ho,he,he,ho,he,ho]; ring
  have H2 : s (8*i+2)=2*s i+s (i+1) := by
    rw [show 8*i+2=2*(2*(2*i)+1) by omega,he,ho,he,ho]; ring
  have H4 : s (8*i+4)=s i+s (i+1) := by
    rw [show 8*i+4=2*(2*(2*i+1)) by omega,he,he,ho]
  have H6 : s (8*i+6)=s i+2*s (i+1) := by
    rw [show 8*i+6=2*(2*(2*i+1)+1) by omega,he,ho,ho,
      show 2*i+1+1=2*(i+1) by omega,he]; ring
  have H8 : s (8*i+8)=s (i+1) := by rw [show 8*i+8=8*(i+1) by omega]; exact scale 3 _
  have mid (l : ℕ) : s (8*i+(2*l+1))=s (8*i+2*l)+s (8*i+(2*l+2)) := by
    rw [show 8*i+(2*l+1)=2*(4*i+l)+1 by omega,show 8*i+2*l=2*(4*i+l) by omega,
      show 8*i+(2*l+2)=2*(4*i+l+1) by omega,ho,he,he]
  have H3 : s (8*i+3)=s (8*i+2)+s (8*i+4) := mid 1
  have H5 : s (8*i+5)=s (8*i+4)+s (8*i+6) := mid 2
  have H7 : s (8*i+7)=s (8*i+6)+s (8*i+8) := mid 3
  interval_cases j <;> norm_num [H0,H1,H2,H3,H4,H5,H6,H7,H8,g0,g1,g2,g3,g4,g5,g6,g7,g8] <;> ring

end DiatomicPair

namespace DiatomicPair
open DiatomicLift

lemma contract (n : ℕ) : Jd n =
    32*s (n+1)+282*s (n+2)+476*s (n+3)+228*s (n+4)+34*s (n+5) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
  have g0 : s 0 = 0 := b0
  have g1 : s 1 = 1 := b1
  have g2 : s 2 = 1 := by simp [s,e2]
  have g3 : s 3 = 2 := b3
  have g4 : s 4 = 1 := by simp [s,e4]
  have g5 : s 5 = 3 := by simp [s,e5]
  have g6 : s 6 = 2 := by simp [s,e6]
  have g7 : s 7 = 3 := by simp [s,e7]
  have g8 : s 8 = 1 := by simp [s,e8]
  have e11 : s (8*n+11)=3*s (n+1)+2*s (n+2) := by
    rw [show 8*n+11=8*(n+1)+3 by omega, eight _ _ (by decide), show n+1+1=n+2 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e12 : s (8*n+12)=1*s (n+1)+1*s (n+2) := by
    rw [show 8*n+12=8*(n+1)+4 by omega, eight _ _ (by decide), show n+1+1=n+2 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e13 : s (8*n+13)=2*s (n+1)+3*s (n+2) := by
    rw [show 8*n+13=8*(n+1)+5 by omega, eight _ _ (by decide), show n+1+1=n+2 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e14 : s (8*n+14)=1*s (n+1)+2*s (n+2) := by
    rw [show 8*n+14=8*(n+1)+6 by omega, eight _ _ (by decide), show n+1+1=n+2 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e15 : s (8*n+15)=1*s (n+1)+3*s (n+2) := by
    rw [show 8*n+15=8*(n+1)+7 by omega, eight _ _ (by decide), show n+1+1=n+2 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e16 : s (8*n+16)=1*s (n+2)+0*s (n+3) := by
    rw [show 8*n+16=8*(n+2)+0 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e17 : s (8*n+17)=3*s (n+2)+1*s (n+3) := by
    rw [show 8*n+17=8*(n+2)+1 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e18 : s (8*n+18)=2*s (n+2)+1*s (n+3) := by
    rw [show 8*n+18=8*(n+2)+2 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e19 : s (8*n+19)=3*s (n+2)+2*s (n+3) := by
    rw [show 8*n+19=8*(n+2)+3 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e20 : s (8*n+20)=1*s (n+2)+1*s (n+3) := by
    rw [show 8*n+20=8*(n+2)+4 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e21 : s (8*n+21)=2*s (n+2)+3*s (n+3) := by
    rw [show 8*n+21=8*(n+2)+5 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e22 : s (8*n+22)=1*s (n+2)+2*s (n+3) := by
    rw [show 8*n+22=8*(n+2)+6 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e23 : s (8*n+23)=1*s (n+2)+3*s (n+3) := by
    rw [show 8*n+23=8*(n+2)+7 by omega, eight _ _ (by decide), show n+2+1=n+3 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e24 : s (8*n+24)=1*s (n+3)+0*s (n+4) := by
    rw [show 8*n+24=8*(n+3)+0 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e25 : s (8*n+25)=3*s (n+3)+1*s (n+4) := by
    rw [show 8*n+25=8*(n+3)+1 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e26 : s (8*n+26)=2*s (n+3)+1*s (n+4) := by
    rw [show 8*n+26=8*(n+3)+2 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e27 : s (8*n+27)=3*s (n+3)+2*s (n+4) := by
    rw [show 8*n+27=8*(n+3)+3 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e28 : s (8*n+28)=1*s (n+3)+1*s (n+4) := by
    rw [show 8*n+28=8*(n+3)+4 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e29 : s (8*n+29)=2*s (n+3)+3*s (n+4) := by
    rw [show 8*n+29=8*(n+3)+5 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e30 : s (8*n+30)=1*s (n+3)+2*s (n+4) := by
    rw [show 8*n+30=8*(n+3)+6 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e31 : s (8*n+31)=1*s (n+3)+3*s (n+4) := by
    rw [show 8*n+31=8*(n+3)+7 by omega, eight _ _ (by decide), show n+3+1=n+4 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e32 : s (8*n+32)=1*s (n+4)+0*s (n+5) := by
    rw [show 8*n+32=8*(n+4)+0 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e33 : s (8*n+33)=3*s (n+4)+1*s (n+5) := by
    rw [show 8*n+33=8*(n+4)+1 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e34 : s (8*n+34)=2*s (n+4)+1*s (n+5) := by
    rw [show 8*n+34=8*(n+4)+2 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e35 : s (8*n+35)=3*s (n+4)+2*s (n+5) := by
    rw [show 8*n+35=8*(n+4)+3 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e36 : s (8*n+36)=1*s (n+4)+1*s (n+5) := by
    rw [show 8*n+36=8*(n+4)+4 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e37 : s (8*n+37)=2*s (n+4)+3*s (n+5) := by
    rw [show 8*n+37=8*(n+4)+5 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e38 : s (8*n+38)=1*s (n+4)+2*s (n+5) := by
    rw [show 8*n+38=8*(n+4)+6 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  have e39 : s (8*n+39)=1*s (n+4)+3*s (n+5) := by
    rw [show 8*n+39=8*(n+4)+7 by omega, eight _ _ (by decide), show n+4+1=n+5 by omega]
    norm_num [g0,g1,g2,g3,g4,g5,g6,g7,g8]
  simp only [Jd,D,B,J,Nat.zero_add,Nat.mul_zero,Nat.add_assoc,Nat.reduceAdd,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39]
  ring

lemma contract_mod (n : ℕ) : (8:ℤ) ∣ Jd n - 4*(t (n+2)+t (n+3)) := by
  rw [contract]
  have h₁ := two (n+2)
  have h₂ := two (n+3)
  rw [show n+2+1=n+3 by omega,show n+2+2=n+4 by omega] at h₁
  rw [show n+3+1=n+4 by omega,show n+3+2=n+5 by omega] at h₂
  omega

lemma contract_list (u : List ℕ) : (8:ℤ) ∣ L Jd u u - 4*(Y u 1 + T u 1) := by
  let g := fun i => t (i+2)+t (i+3)
  have hd := diag u g
  have hh : (8:ℤ) ∣ L Jd u u - 4 * L g u u := by
    unfold L
    rw [←S_mul]
    apply modSum
    intro i
    rw [←S_mul]
    apply modSum
    intro j
    exact contract_mod (i+j)
  have he : (2:ℤ) ∣ S u (fun i => g (2*i)) - (Y u 1 + T u 1) := by
    rw [Y,T,←S_add]
    apply modSum
    intro i
    dsimp only [g]
    rw [show 2*i+2=2*(i+1) by omega,show 2*i+3=2*(i+1)+1 by omega,t_even,t_odd]
    omega
  omega

lemma difference {k : ℕ} {u v : List ℕ} (h : Pair k u v) :
    (energy (first u v) - energy (second u v)) % 8 = 4 := by
  rw [energyDiff]
  have ha := contract_list u
  have hb := contract_list v
  have hu := h.1.2.1
  have hv := h.2.1.2.1
  have he := h.2.2.1 1
  rw [b1] at he
  omega

end DiatomicPair

namespace DiatomicPair
open DiatomicLift

def val (h : ℕ) (u : List ℕ) (g : ℕ → ℤ) : ℤ :=
  S u (fun i => g ((i+1)*h)+g ((i+2)*h)+g ((i+3)*h)) + 2*g (2*h)

def q (n h : ℕ) (u : List ℕ) (i : Fin n) : ℤ :=
  val h u (fun j => if j=i.val then 1 else 0)

lemma support {k : ℕ} {u : List ℕ} (hu : peak k u) (g f : ℕ → ℤ)
    (he : ∀ i, i+4 ≤ 4*k → g i=f i) : S u g = S u f := by
  have hh := hu (fun i => g i-f i) (fun i hi => sub_eq_zero.mpr (he _ hi.le))
  rw [S_sub] at hh
  split_ifs at hh with hk
  · exact sub_eq_zero.mp hh
  · rw [he _ (by omega),sub_self] at hh
    exact sub_eq_zero.mp hh

lemma Vext {k h n : ℕ} {u : List ℕ} (hu : peak k u) (hk : 0 < k)
    (hn : (4*k-1)*h < n) (g f : ℕ → ℤ) (he : ∀ i < n, g i=f i) : val h u g = val h u f := by
  have hl : 2*h < n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hn
  rw [val,val,he _ hl]
  congr 1
  apply support hu
  intro i hi
  rw [he _ (lt_of_le_of_lt (Nat.mul_le_mul_right h (by omega)) hn),
      he _ (lt_of_le_of_lt (Nat.mul_le_mul_right h (by omega)) hn),
      he _ (lt_of_le_of_lt (Nat.mul_le_mul_right h (by omega)) hn)]

lemma Vsum {n : ℕ} (u : List ℕ) (h : ℕ) (g : ℕ → Fin n → ℤ) :
    val h u (fun i => ∑ j, g i j) = ∑ j, val h u (fun i => g i j) := by
  have hs (u : List ℕ) (f : ℕ → Fin n → ℤ) :
      S u (fun i => ∑ j, f i j) = ∑ j, S u (fun i => f i j) := by
    induction u with
    | nil => simp
    | cons i u ih => simp only [S_cons,ih,Finset.sum_add_distrib]
  simp only [val,S_add,hs,Finset.sum_add_distrib,Finset.mul_sum]

lemma Vmul (u : List ℕ) (h : ℕ) (c : ℤ) (g : ℕ → ℤ) :
    val h u (fun i => c*g i) = c * val h u g := by
  simp only [val,S_add,S_mul]
  ring

lemma eval {k h n : ℕ} {u : List ℕ} (hu : peak k u) (hk : 0 < k)
    (hn : (4*k-1)*h < n) (g : ℕ → ℤ) :
    ∑ j : Fin n, q n h u j * g j.val = val h u g := by
  let f (i : ℕ) (j : Fin n) : ℤ := g j.val * (if i=j.val then 1 else 0)
  have he (i : ℕ) (hi : i<n) : ∑ j, f i j = g i := by
    rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
    · simp [f]
    · intro j _ hj
      have hx : i ≠ j.val := by intro hh; exact hj (Fin.ext hh.symm)
      simp [f,hx]
    · simp
  rw [←Vext hu hk hn _ _ he,Vsum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f q
  rw [Vmul,mul_comm]

lemma last {k h n : ℕ} {u : List ℕ} (hu : peak k u) (hk : 0 < k) (hp : 0 < h)
    (hn : n=(4*k-1)*h+1) (j : Fin n) (hj : j.val+1=n) : q n h u j = 1 := by
  have hx (i : ℕ) (hi : i<4*k-1) : i*h ≠ j.val := by
    have hl := Nat.mul_lt_mul_of_pos_right hi hp
    omega
  rw [q,val, hu _ (by
    intro i hi
    simp only [if_neg (hx (i+1) (by omega)), if_neg (hx (i+2) (by omega)),
      if_neg (hx (i+3) (by omega)), add_zero])]
  rw [if_neg hk.ne',if_neg (hx _ (by omega)),if_neg (hx _ (by omega)),
    if_pos (show (4*k-4+3)*h=j.val by rw [show 4*k-4+3=4*k-1 by omega]; omega),
    if_neg (hx _ (by omega))]
  norm_num

def R (h : ℕ) (u : List ℕ) (i : ℕ) := val h u (fun j => s (i+j+h))
lemma base (u : List ℕ) (i : ℕ) : R 1 u i = 2*(T u (i+2) + s (i+3)) := by
  simp only [R,val,mul_one,T,mul_add,← S_mul]
  rw [show i+2+1=i+3 by omega]
  congr 1
  apply congrArg (S u)
  funext j
  rw [show i+(j+1)+1=j+(i+2) by omega, show i+(j+2)+1=j+(i+2)+1 by omega,
    show i+(j+3)+1=j+(i+2)+2 by omega,two]

lemma scaleR (a : ℕ) (u : List ℕ) (i : ℕ) : R (2^a) u (i*2^a) = R 1 u i := by
  have aux (j : ℕ) : s (i*2^a+j*2^a+2^a)=s (i+j+1) := by
    rw [show i*2^a+j*2^a+2^a=2^a*(i+j+1) by ring,scale]
  simp only [R,val,aux,mul_one]

lemma checkR {k : ℕ} {u : List ℕ} (hu : good k u) (b i : ℕ) (hi : i ≤ 4*k*2^b) :
    (4:ℤ) ∣ R (2^b) u i := by
  induction b generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [pow_zero,base]
    have hx := hu.2.2 (i+2) (by omega) (by omega)
    rw [show i+2+1=i+3 by omega] at hx
    omega
  | succ b ih =>
    rw [pow_succ, ←mul_assoc] at hi
    rw [pow_succ]
    obtain ⟨l,rfl|rfl⟩ : ∃ l, i=2*l ∨ i=2*l+1 := ⟨i/2,by omega⟩
    · have hx (j : ℕ) : s (2*l+j*(2^b*2)+2^b*2) = s (l+j*2^b+2^b) := by
        rw [show 2*l+j*(2^b*2)+2^b*2=2*(l+j*2^b+2^b) by ring,even]
      simp only [R,val,hx]
      exact ih l (by omega)
    · have hx (j : ℕ) : s (2*l+1+j*(2^b*2)+2^b*2) =
          s (l+j*2^b+2^b)+s (l+1+j*2^b+2^b) := by
        rw [show 2*l+1+j*(2^b*2)+2^b*2=2*(l+j*2^b+2^b)+1 by ring,odd,
          show l+j*2^b+2^b+1=l+1+j*2^b+2^b by omega]
      have hh : R (2^b*2) u (2*l+1) = R (2^b) u l+R (2^b) u (l+1) := by
        simp only [R,val,hx,S_add]
        ring
      rw [hh]
      exact dvd_add (ih l (by omega)) (ih (l+1) (by omega))
end DiatomicPair

namespace DiatomicPair
open DiatomicLift LUMoment

lemma expandR (u : List ℕ) (i : ℕ) :
    R 1 u (i+1)+R 1 u (i+2)+R 1 u (i+3) =
      S u (fun j => J (i+j)) + 4*t (i+4) := by
  have eq (l : ℕ) : R 1 u l =
      S u (fun j => s (l+j+2)+s (l+j+3)+s (l+j+4)) + 2*s (l+3) := by
    simp only [R,val,mul_one,Nat.add_assoc]
  have ej (j : ℕ) : s (i+1+j+2)+s (i+1+j+3)+s (i+1+j+4) +
      (s (i+2+j+2)+s (i+2+j+3)+s (i+2+j+4)) +
      (s (i+3+j+2)+s (i+3+j+3)+s (i+3+j+4)) = J (i+j) := by
    unfold J
    ring_nf
  rw [eq,eq,eq,show (fun j => J (i+j)) = _ from (funext ej).symm]
  simp only [S_add]
  have ht := two (i+4)
  rw [show i+1+3=i+4 by omega,show i+2+3=i+4+1 by omega,show i+3+3=i+4+2 by omega]
  linarith

lemma residue {u : List ℕ} {k : ℕ} (hk : 1 ≤ k) (hu : good k u) (b n : ℕ)
    (hn : (4*k-1)*2^b < n) :
    (8:ℤ) ∣ quad (2^b) (q n (2^b) u) - (energy u + 4) := by
  have hr (i : ℕ) : r (2^b) (q n (2^b) u) i = R (2^b) u i :=
    eval hu.1 hk hn (fun j => s (i+j+2^b))
  have he : quad (2^b) (q n (2^b) u) =
      energy u + 4*T u 4 + 2 * R 1 u 2 := by
    unfold quad
    simp only [hr]
    rw [eval hu.1 hk hn (R (2^b) u),val]
    simp only [scaleR,expandR,S_add,S_mul]
    rfl
  have hs : s 5 = 3 := by
    obtain ⟨_,_,_,_,_,e5,_⟩ := DiatomicBlocks.small
    simp [s,e5]
  have hx : (2:ℤ) ∣ T u 4 - s 5 := hu.2.2 4 (by omega) (by omega)
  have hy : (4:ℤ) ∣ R 1 u 2 := checkR hu 0 2 (by simp; omega)
  omega

def passes (b k : ℕ) :=
  (hankel (fun j => (sternDiatomic j : ℚ)) (2^b) ((4*k-1)*2^b+1)).det ≠ 0 ∧
  (hankel (fun j => (sternDiatomic j : ℚ)) (2^b) (4*k*2^b+1)).det ≠ 0

lemma certify {u : List ℕ} {k : ℕ} (hk : 1 ≤ k) (hu : good k u)
    (he : ¬(8:ℤ) ∣ energy u + 4) (b : ℕ) : passes b k := by
  let h : ℕ := 2^b
  have hp : 0 < h := pow_pos (by decide) _
  have hl : h ≤ 2^(b+1) := by rw [pow_succ]; change h ≤ h*2; omega
  have hm : (4*k-1)*h+h=4*(2^b*k) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
      (Nat.le_mul_of_pos_left _ (by omega : 0<4*k))]
    change 4*k*h=4*(h*k)
    ring
  have hi : 0 < (4*k-1)*h := Nat.mul_pos (by omega) hp
  have hh : 4*k*h=4*(2^b*k) := by change 4*k*h=4*(h*k); ring
  have hn : 2 ≤ (4*k-1)*h :=
    le_trans (show 2 ≤ 4*k-1 by omega) (Nat.le_mul_of_pos_right _ hp)
  have hclean (n : ℕ) (hn' : n+h=4*(2^b*k) ∨ n=4*(2^b*k)+2) : clean h n := by
    obtain ⟨d,rfl⟩ : ∃ d, n=d+2 := ⟨n-2,by omega⟩
    exact all_even _ _ (DiatomicBinary.regular b k hk h d hl (by omega))
  have hb (n : ℕ) (hn' : (4*k-1)*h < n) : ¬(8:ℤ) ∣ quad h (q n h u) := by
    have := residue hk hu b n hn'
    change (8:ℤ) ∣ quad h (q n h u) - (energy u + 4) at this
    omega
  have hv (n : ℕ) (hl' : (4*k-1)*h < n) (hr : n ≤ 4*k*h+1) : valid h (q n h u) := by
    intro i h'
    rw [r,eval hu.1 hk hl' (fun j => s (i+j+h))]
    exact checkR hu b i (show i ≤ 4*k*h by omega)
  constructor
  · apply criterion h ((4*k-1)*h+1) (by omega) _ (hv _ (by omega) (by omega)) (hb _ (by omega))
    left
    refine ⟨hclean _ (.inl (by omega)),?_⟩
    exact last hu.1 hk hp rfl
  · apply criterion h (4*k*h+1) (by omega) _ (hv _ (by omega) (by omega)) (hb _ (by omega))
    exact .inr (hclean _ (.inr (by omega)))

lemma paired (b m : ℕ) : passes b (8*m+3) ∨ passes b (8*m+5) := by
  obtain ⟨u,v,h⟩ := exists_pair m
  have hd := difference h
  by_cases hz : (8:ℤ) ∣ energy (first u v) + 4
  · exact .inr (certify (by omega) (second_good h) (by omega) b)
  · exact .inl (certify (by omega) (first_good h) hz b)

end DiatomicPair

theorem stern_diatomic_dyadic_complementary_lifts (b m : ℕ) :
    let h := 2^b
    let H := fun n : ℕ => (show Matrix (Fin n) (Fin n) ℚ from
      fun i j => (sternDiatomic (i.val + j.val + h) : ℚ)).det
    (H ((32*m+11)*h+1) ≠ 0 ∧ H ((32*m+12)*h+1) ≠ 0) ∨
    (H ((32*m+19)*h+1) ≠ 0 ∧ H ((32*m+20)*h+1) ≠ 0) := by
  have he := DiatomicPair.paired b m
  unfold DiatomicPair.passes at he
  rw [show 4*(8*m+3)-1=32*m+11 by omega,show 4*(8*m+3)=32*m+12 by omega,
    show 4*(8*m+5)-1=32*m+19 by omega,show 4*(8*m+5)=32*m+20 by omega] at he
  exact he
