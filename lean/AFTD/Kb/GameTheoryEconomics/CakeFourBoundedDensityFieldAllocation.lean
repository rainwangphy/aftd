import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourSeparatedRivalsCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourAdjacentRunnerField
import AFTD.Kb.GameTheoryEconomics.CakeFourStockGuestFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsShortAwardCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_bounded_density_field_allocation

Topic: fair_division   Node: f15286851d7e

Provenance: helper lemma. OP-4191, IN-2741, session 10. Four agents with one identical pair. See https://www.cs.toronto.edu/~nisarg/publication.html and state/campaigns/bounded_envy_free_two_intervals/session10d.md.

Let K be any linearly ordered field. Suppose B and C are increasing bijections of K fixing zero and one. For some natural M, on every subinterval of [0,1] its length is at most M times the increment of B and this increment is at most M times the length, and likewise for C. Then [0,1] admits a finite subdivision with ordered endpoints, with each subinterval assigned to one of four agents and at most two subintervals assigned to each, such that each agent weakly prefers its own award to each other award by summing increments of its own cumulative map. The four maps in order are B, C and two copies of the identity.
-/

namespace CakeLift
open CakeDuet CakeSlide CakeBorder Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Board (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  h : K
  k : K × K
  l : K × K
  t : K

namespace Board
variable (p : Board K)
def G (F : K → K) (i : Fin 4) : K :=
  ![F p.e-F p.d,F p.d-F p.c,F p.c-F p.b,F p.b-F p.a] i
def P (F : K → K) := F p.f-F p.e
def J (F : K → K) := F p.h-F p.f
def S (F : K → K) := max (price F p.k) (price F p.l)
def Amax (F : K → K) := max (p.G F 0) (p.G F 2)
structure Good : Prop where
  lay : layout p.a p.h p.k.1 p.k.2 p.l.1 p.l.2
  lo : 0 ≤ p.a
  ab : p.a ≤ p.b
  bc : p.b ≤ p.c
  cd : p.c ≤ p.d
  de : p.d ≤ p.e
  ef : p.e ≤ p.f
  fh : p.f ≤ p.h
  hi : p.h ≤ 1
  three : p.b - p.a = p.t
  two : p.c - p.b = p.t
  one : p.d - p.c = p.t
  zero : p.e - p.d = p.t
  whole : p.f - p.a = 1/4
  jlen : p.h - p.f = 1/4
  klen : price id p.k = 1/4
  llen : price id p.l = 1/4
end Board
def Ratio (M : K) (F : K → K) := ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
    y-x ≤ M*(F y-F x) ∧ F y-F x ≤ M*(y-x)
def Both (B C : K ≃o K) (T : (K ≃o K) → Prop) := ∀ F, F=B ∨ F=C → T F
def OddPair (i j : Fin 4) : Prop := (i=1 ∧ j=3) ∨ (i=3 ∧ j=1)

variable {p : Board K} {B C : K ≃o K} {i j : Fin 4}

namespace Flags
variable {M : ℕ} {δ x y z : K}

def Sm (δ x : K) := ∃ n : ℕ, x ≤ (n:K)*δ

lemma Sm.mono (h : Sm δ x) (e : y ≤ x) : Sm δ y :=
  match h with | ⟨n,u⟩ => ⟨n,e.trans u⟩
lemma Sm.add (h : Sm δ x) (g : Sm δ y) : Sm δ (x+y) := by
  obtain ⟨n,u⟩ := h
  obtain ⟨m,v⟩ := g
  exact ⟨n+m,by rw [Nat.cast_add,add_mul]; exact add_le_add u v⟩
lemma Sm.mul (h : Sm δ x) (n : ℕ) : Sm δ ((n:K)*x) := by
  obtain ⟨m,v⟩ := h
  exact ⟨n*m,by rw [Nat.cast_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)⟩
lemma Sm.mx (h : Sm δ x) (g : Sm δ y) (pos : 0 ≤ δ) : Sm δ (max x y) := by
  obtain ⟨n,u⟩ := h
  obtain ⟨m,v⟩ := g
  exact ⟨n+m,by rw [Nat.cast_add,add_mul]; exact max_le (u.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) pos))) (v.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) pos)))⟩
lemma selfSm : Sm δ δ := ⟨1,by simp⟩
lemma zeroSm : Sm δ 0 := ⟨0,by simp⟩
lemma outruns (h : ¬ Sm δ x) (g : Sm δ y) : y < x := lt_of_not_ge (fun t => h (g.mono t))

lemma swapBoth {T : (K ≃o K) → Prop} (h : Both B C T) : Both C B T :=
  fun F f => h F f.symm

lemma bv (g : p.Good) : 0 ≤ p.t := by linarith only [g.ab,g.three]
lemma fn (g : p.Good) : p.f ≤ 1 := g.fh.trans g.hi
lemma gap (g : p.Good) : p.e-p.a=4*p.t := by linarith only [g.three,g.two,g.one,g.zero]
lemma nz (g : p.Good) (F : K ≃o K) (i : Fin 4) : 0 ≤ p.G F i := by
  fin_cases i
  exacts [sub_nonneg.mpr (F.monotone g.de), sub_nonneg.mpr (F.monotone g.cd),
    sub_nonneg.mpr (F.monotone g.bc),sub_nonneg.mpr (F.monotone g.ab)]
lemma gu {m : K} (g : p.Good) (r : Ratio m B) (i : Fin 4) : p.G B i ≤ m*p.t := by
  have b := g.lo.trans g.ab
  have c := b.trans g.bc
  have d := c.trans g.cd
  have e := g.ef.trans (fn g)
  have d' := g.de.trans e
  have c' := g.cd.trans d'
  fin_cases i
  · rw [←g.zero]; exact (r _ _ d g.de e).2
  · rw [←g.one]; exact (r _ _ c g.cd d').2
  · rw [←g.two]; exact (r _ _ b g.bc c').2
  rw [←g.three]; exact (r _ _ g.lo g.ab (g.bc.trans c')).2

def Start (p : Board K) (B C : K ≃o K) : Prop :=
  Both B C fun F => p.J F < p.S F ∧ p.S F ≤ p.P F

lemma dom (h : Start p B C) : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F :=
  fun F f => ⟨(h F f).1.le,(h F f).2⟩
lemma weak (h : Start p B C) : Both B C fun F => p.S F ≤ p.P F ∧ p.J F ≤ p.P F :=
  fun F f => ⟨(h F f).2,(h F f).1.le.trans (h F f).2⟩

def alt (p : Board K) (F : K → K) := max (p.G F 1) (p.G F 3)
def excess (p : Board K) (F : K → K) := p.S F + alt p F - (p.P F + p.Amax F)
def full (p : Board K) (F : K → K) := p.S F + alt p F - (p.P F + p.G F 0)

lemma oddle (F : K → K) (h : i=1 ∨ i=3) : p.G F i ≤ alt p F := by
  rcases h with rfl|rfl
  exacts [le_max_left _ _,le_max_right _ _]
lemma evenle (F : K → K) (h : i=0 ∨ i=2) : p.G F i ≤ p.Amax F := by
  rcases h with rfl|rfl
  exacts [le_max_left _ _,le_max_right _ _]
lemma pick (p : Board K) (F : K → K) : ∃ i j, OddPair i j ∧ alt p F = p.G F i := by
  rcases max_choice (p.G F 1) (p.G F 3) with h|h
  exacts [⟨1,3,.inl ⟨rfl,rfl⟩,h⟩,⟨3,1,.inr ⟨rfl,rfl⟩,h⟩]
lemma others (ij : OddPair i j) (x : Fin 4) (ex : x=0 ∨ x=2) :
    ∃ y : Fin 4, (y=0 ∨ y=2) ∧ x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j := by
  unfold OddPair at ij
  revert i j
  exact (by revert x; decide)
lemma pairFlip (h : OddPair i j) : OddPair j i := h.symm.imp And.symm And.symm
lemma pairLeft (h : OddPair i j) : i=1 ∨ i=3 := h.imp And.left And.left
end Flags

def Board.lag (p : Board K) (F : K → K) (x y i j : Fin 4) :=
  max (p.J F+p.G F y) (max (price F p.k+p.G F i) (price F p.l+p.G F j)) -
    (p.P F+p.G F x)

namespace EvenMove

/-- Move equal lengths from all three long awards into the short one.
When the latter has gift 0 the new interval straddles the seam of 3 and 2. -/
def start (p : Board K) (x : A) (u : K) := if x=0 then p.d-u else p.e-u

def bits (p : Board K) (x : A) (u : K) : Row K :=
  if x=0 then
    ![(p.b-u,p.b+u),(p.c,p.d-u),(p.b+u,p.c),(p.a,p.b-u)]
  else
    ![(p.d,p.e-u),(p.c+u,p.d),(p.b-u,p.c+u),(p.a,p.b-u)]

def shortVal (p : Board K) (F : K → K) (x : A) (u : K) :=
  F p.f - F (start p x u) + price F (bits p x u x)

variable {x y : A} {u M : K}

lemma coverBits (g : p.Good) (hu : 0 ≤ u) (ut : u ≤ p.t) (ex : x=0 ∨ x=2) :
    cover p.a (start p x u) (bits p x u) := by
  have ab : p.a ≤ p.b-u := by linarith only [g.three,ut]
  rcases ex with rfl|rfl
  · have bc : p.b-u ≤ p.b+u := by linarith only [hu]
    have cd : p.b+u ≤ p.c := by linarith only [g.two,ut]
    have de : p.c ≤ p.d-u := by linarith only [g.one,ut]
    have h : cover p.a (p.d-u)
        ![(p.a,p.b-u),(p.b-u,p.b+u),(p.b+u,p.c),(p.c,p.d-u)] :=
      fun o => chain _ _ _ _ _ o ab bc cd de
    exact CakeSlide.switch h 1 3 2 0 (by decide)
  have bc : p.b-u ≤ p.c+u := by linarith only [g.bc,hu]
  have cd : p.c+u ≤ p.d := by linarith only [g.one,ut]
  have de : p.d ≤ p.e-u := by linarith only [g.zero,ut]
  have h : cover p.a (p.e-u)
      ![(p.a,p.b-u),(p.b-u,p.c+u),(p.c+u,p.d),(p.d,p.e-u)] :=
    fun o => chain _ _ _ _ _ o ab bc cd de
  exact CakeSlide.switch h 3 2 1 0 (by decide)

lemma lengths (g : p.Good) (ut : u ≤ p.t) (ex : x=0 ∨ x=2) :
    shortVal p id x u ≤ 1/4 + (p.t-u) ∧
    ∀ r : A, x ≠ r → price id (bits p x u r) = p.t-u := by
  constructor
  · rcases ex with rfl|rfl <;> simp +decide [shortVal,start,bits,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      linarith only [ut,g.whole,g.three,g.two,g.one,g.zero]
  intro r ne
  rcases ex with rfl|rfl <;> fin_cases r <;>
    (first | exact False.elim (ne rfl) | simp +decide [bits,price] <;> linarith only [g.three,g.two,g.one,g.zero])

lemma giftBound (g : p.Good) (h : Ratio M B) (r : A) :
    0 ≤ p.G B r ∧ p.G B r ≤ M*p.t := by
  have b0 := g.lo.trans g.ab
  have c0 := b0.trans g.bc
  have d0 := c0.trans g.cd
  have e1 := g.ef.trans (g.fh.trans g.hi)
  have d1 := g.de.trans e1
  have c1 := g.cd.trans d1
  fin_cases r
  · exact ⟨sub_nonneg.mpr (B.monotone g.de), (h _ _ d0 g.de e1).2.trans_eq (congrArg (M * ·) g.zero)⟩
  · exact ⟨sub_nonneg.mpr (B.monotone g.cd), (h _ _ c0 g.cd d1).2.trans_eq (congrArg (M * ·) g.one)⟩
  · exact ⟨sub_nonneg.mpr (B.monotone g.bc), (h _ _ b0 g.bc c1).2.trans_eq (congrArg (M * ·) g.two)⟩
  exact ⟨sub_nonneg.mpr (B.monotone g.ab), (h _ _ g.lo g.ab (g.bc.trans c1)).2.trans_eq
    (congrArg (M * ·) g.three)⟩

lemma costs (g : p.Good) (hu : 0 ≤ u) (ut : u ≤ p.t) (ex : x=0 ∨ x=2)
    (h : Ratio M B) :
    (p.P B+p.G B x ≤ shortVal p B x u ∧ shortVal p B x u ≤ p.P B+p.G B x+3*(M*u)) ∧
    ∀ r : A, x ≠ r →
      (p.G B r - price B (bits p x u r) ≤ M*u ∧
       u ≤ M*(p.G B r - price B (bits p x u r))) := by
  have edge (a b : K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (e : b-a=u) :
      0 ≤ B b-B a ∧ B b-B a ≤ M*u ∧ u ≤ M*(B b-B a) := by
    have l := h a b ha hab hb
    rw [e] at l
    exact ⟨sub_nonneg.mpr (B.monotone hab),l.2,l.1⟩
  have b0 := g.lo.trans g.ab
  have c0 := b0.trans g.bc
  have e1 := g.ef.trans (g.fh.trans g.hi)
  have d1 := g.de.trans e1
  have c1 := g.cd.trans d1
  obtain ⟨u3,v3,w3⟩ := edge (p.b-u) p.b
    (by linarith only [g.lo,g.three,ut]) (by linarith only [hu]) (g.bc.trans c1) (by ring)
  rcases ex with rfl|rfl
  · obtain ⟨u1,v1,w1⟩ := edge (p.d-u) p.d
      (by linarith only [c0,g.one,ut]) (by linarith only [hu]) d1 (by ring)
    obtain ⟨u2,v2,w2⟩ := edge p.b (p.b+u) b0 (by linarith only [hu])
      (by linarith only [g.two,ut,c1]) (by ring)
    constructor
    · simp +decide [Board.P,Board.G,shortVal,start,bits,price,Matrix.cons_val_two,Matrix.cons_val_three]
      constructor <;> linarith only [u1,v1,u2,v2,u3,v3]
    intro r ne
    fin_cases r <;> (first | exact False.elim (ne rfl) | simp +decide [bits,Board.G,price]) <;>
      constructor <;> linarith only [v1,w1,v2,w2,v3,w3]
  obtain ⟨u1,v1,w1⟩ := edge p.c (p.c+u) c0 (by linarith only [hu])
    (by linarith only [g.one,ut,d1]) (by ring)
  obtain ⟨u0,v0,w0⟩ := edge (p.e-u) p.e
    (by linarith only [c0,g.cd,g.zero,ut]) (by linarith only [hu]) e1 (by ring)
  constructor
  · simp +decide [Board.P,Board.G,shortVal,start,bits,price,Matrix.cons_val_two,Matrix.cons_val_three]
    constructor <;> linarith only [u1,v1,u0,v0,u3,v3]
  intro r ne
  fin_cases r <;> (first | exact False.elim (ne rfl) | simp +decide [bits,Board.G,price]) <;>
    constructor <;> linarith only [v1,w1,v0,w0,v3,w3]

lemma reverseReject {a₀ a b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : K}
    (no : ¬win ![a₀,a,a,a] ![b₀,b₁,b₂,b₃] ![c₀,c₁,c₂,c₃])
    (sa : a₀ ≤ a) (c1 : c₁ ≤ c₀) (c2 : c₂ ≤ c₀) (c3 : c₃ ≤ c₀) :
    b₁ ≤ b₀ ∧ b₂ ≤ b₀ ∧ b₃ ≤ b₀ := by
  have ng : ¬win ![a₀,a,a,a] ![c₀,c₁,c₂,c₃] ![b₀,b₁,b₂,b₃] := by
    rintro ⟨e,hc,hb,ha,hd⟩
    apply no
    refine ⟨(Equiv.swap 0 1).trans e,?_,?_,?_,?_⟩
    · simpa [Equiv.swap_apply_def] using hb
    · simpa [Equiv.swap_apply_def] using hc
    · simpa [Equiv.swap_apply_def] using ha
    · simpa [Equiv.swap_apply_def] using hd
  obtain ⟨u,v,w⟩ := CakeSlide.reject ng sa c1 c2 c3
  exact ⟨u.le,v.le,w.le⟩

lemma distinctPerm : ∀ x y i j : A, x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j →
    Function.Bijective (![x,y,i,j] : A → A) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

def scores (p : Board K) (F : K → K) (u : K) (x y i j : A) : A → K :=
  ![shortVal p F x u, p.J F + price F (bits p x u y),
    price F p.k + price F (bits p x u i),price F p.l + price F (bits p x u j)]

lemma rejected (g : p.Good) (hu : 0 ≤ u) (ut : u ≤ p.t)
    (bad : ¬Solved B C) (ex : x=0 ∨ x=2)
    (distinct : x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j) :
    ¬win (scores p id u x y i j) (scores p B u x y i j) (scores p C u x y i j) := by
  have tm : start p x u ≤ p.f := by
    rcases ex with rfl|rfl <;> simp +decide [start] <;> linarith only [hu,g.de,g.ef]
  let q := bits p x u
  let r : Row K := ![(start p x u,p.f),(p.f,p.h),p.k,p.l]
  let s : Row K := ![q x,q y,q i,q j]
  have eq (F : K → K) : total F r s = scores p F u x y i j := by
    funext z
    fin_cases z <;> rfl
  have cv : cover p.a (start p x u) s :=
    CakeSlide.switch (coverBits g hu ut ex) x y i j (distinctPerm x y i j distinct)
  intro w
  apply bad
  apply CakeSlide.table B C r s
  · unfold Deal
    rw [eq,eq,eq]
    exact w
  intro σ
  have t := outside g.lay σ (((cv σ).join (tileOne (start p x u,p.f) (σ 0) tm)).join
    (tileOne (p.f,p.h) (σ 1) g.fh))
  unfold r
  simp only [boxes,Prod.mk.eta] at t ⊢
  convert t using 1 <;> abel

end EvenMove

open EvenMove in
lemma compareEven {M : K} (m : 1 ≤ M) (g : p.Good) (hM : Both B C fun F => Ratio M F)
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (bad : ¬ Solved B C) (x y i j : Fin 4) (ex : x=0 ∨ x=2)
    (distinct : x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j) :
    p.lag B x y i j ≤ 4*M^2*max 0 (p.lag C x y i j) := by
  have m0 : 0 < M := by linarith only [m]
  have mb := hM B (.inl rfl)
  have mc := hM C (.inr rfl)
  let D := max 0 (p.lag C x y i j)
  let u := M*D
  have u0 : 0 ≤ u := mul_nonneg m0.le (le_max_left _ _)
  have term : 4*M^2*max 0 (p.lag C x y i j) = 4*(M*u) := by
    unfold u D
    ring
  rw [term]
  have cap : p.lag B x y i j ≤ M*p.t := by
    obtain ⟨js,sp⟩ := dom B (.inl rfl)
    have kl : price B p.k ≤ p.P B ∧ price B p.l ≤ p.P B := max_le_iff.mp sp
    have v := (giftBound g mb x).1
    unfold Board.lag
    apply sub_le_iff_le_add.mpr
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [js,sp,v,(giftBound g mb y).2]
    · linarith only [kl.1,v,(giftBound g mb i).2]
    linarith only [kl.2,v,(giftBound g mb j).2]
  by_cases ut : u ≤ p.t
  · have nb := rejected g u0 ut bad ex distinct
    obtain ⟨xy,xi,xj,_⟩ := distinct
    obtain ⟨len,len'⟩ := lengths g ut ex
    unfold scores at nb
    rw [show p.J id = 1/4 by exact g.jlen,g.klen,g.llen,len' y xy,len' i xi,len' j xj] at nb
    obtain ⟨cx,cl⟩ := costs g u0 ut ex mc
    obtain ⟨bx,bl⟩ := costs g u0 ut ex mb
    have cg : max (p.J C + p.G C y) (max (price C p.k + p.G C i) (price C p.l + p.G C j)) ≤
        D + (p.P C + p.G C x) := sub_le_iff_le_add.mp (le_max_right 0 (p.lag C x y i j))
    simp only [max_le_iff] at cg
    obtain ⟨cy,ci,cj⟩ := cg
    have pay (r : A) (ne : x ≠ r) : D ≤ p.G C r - price C (bits p x u r) :=
      le_of_mul_le_mul_left (cl r ne).2 m0
    obtain ⟨by',bi,bj⟩ := reverseReject nb len
      (by linarith only [cy,(pay y xy),cx.1])
      (by linarith only [ci,(pay i xi),cx.1])
      (by linarith only [cj,(pay j xj),cx.1])
    unfold Board.lag
    apply sub_le_iff_le_add.mpr
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [by',bx.2,(bl y xy).1]
    · linarith only [bi,bx.2,(bl i xi).1]
    linarith only [bj,bx.2,(bl j xj).1]
  have t := mul_le_mul_of_nonneg_left (le_of_not_ge ut) m0.le
  exact cap.trans (by linarith only [t,mul_nonneg m0.le u0])

/-- The four grants, numbered starting at the retained part. -/
def Board.grant (p : Board K) : Fin 4 → Cut K :=
  ![(p.d,p.e),(p.c,p.d),(p.b,p.c),(p.a,p.b)]

lemma grantValue (p : Board K) (F : K → K) (i : Fin 4) :
    price F (p.grant i) = p.G F i := by
  fin_cases i <;> rfl

lemma grantLength (g : p.Good) (i : Fin 4) : price id (p.grant i) = p.t := by
  fin_cases i
  · exact g.zero
  · exact g.one
  · exact g.two
  exact g.three

lemma grantCover (g : p.Good) :
    cover p.a p.e ![(p.a,p.b),(p.b,p.c),(p.c,p.d),(p.d,p.e)] := by
  intro σ
  have z := (((tileOne (p.a,p.b) (σ 0) g.ab).join (tileOne (p.b,p.c) (σ 1) g.bc)).join
    (tileOne (p.c,p.d) (σ 2) g.cd)).join (tileOne (p.d,p.e) (σ 3) g.de)
  simpa [CakeDuet.box,Fin.sum_univ_four,add_assoc] using z

lemma grantOrder (g : p.Good) : cover p.a p.e p.grant :=
  switch (grantCover g) 3 2 1 0 (by decide)

/-- Either row can be the one preferring the best ordinary main with grant i. -/
lemma defendChoice (g : p.Good)
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (bad : ¬ Solved B C)
    (hi : ∀ j : Fin 4, j ≠ i → p.P B + p.G B j ≤ p.S B + p.G B i)
    (j : Fin 4) (ji : j ≠ i) : p.P C + p.G C j < p.S C + p.G C i := by
  by_contra! hit
  apply bad
  obtain ⟨σ,sj,si⟩ := CakeRivals.pairPerm (show (0 : Fin 4) ≠ 1 by decide) ji
  let u := p.grant j
  let r := p.grant i
  let v := p.grant (σ 2)
  let w := p.grant (σ 3)
  have raw : lineUp p.a p.e r u v w := by
    have perm : Function.Bijective (![σ 0,σ 1,σ 2,σ 3] : A → A) := by
      have eq : (![σ 0,σ 1,σ 2,σ 3] : A → A) = σ := by funext x; fin_cases x <;> rfl
      rw [eq]
      exact σ.bijective
    have hh := switch (grantOrder g) (σ 0) (σ 1) (σ 2) (σ 3) perm
    rw [sj,si] at hh
    exact hh
  have bigB : p.P B + best B u v w ≤ p.S B + price B r := by
    have h₂ := hi (σ 2) (by rw [←si]; exact σ.injective.ne (by decide))
    have h₃ := hi (σ 3) (by rw [←si]; exact σ.injective.ne (by decide))
    simp only [best,u,v,w,r,grantValue]
    rcases max_choice (p.G B j) (max (p.G B (σ 2)) (p.G B (σ 3))) with z|z
    · rw [z]; exact hi j ji
    rw [z]
    rcases max_choice (p.G B (σ 2)) (p.G B (σ 3)) with e|e
    · rw [e]; exact h₂
    rw [e]; exact h₃
  have bigC : p.S C + price C r ≤ p.P C + best C u v w := by
    rw [show price C r = p.G C i from grantValue _ _ _]
    refine hit.trans (add_le_add le_rfl ?_)
    rw [← grantValue p C j]
    exact le_max_left _ _
  let J₀ : Cut K := (p.f,p.h)
  let take (m : Cut K) : Fee K := fun F => price F m + price F r
  have raw' (m q y : Cut K) (rec : ∀ z d n : Cut K, lineUp p.a p.e r z d n → ∀ τ : A → A,
      Tiles 0 1 (CakeDuet.box ![(p.e,p.f),m,q,y] τ + CakeDuet.box ![z,r,d,n] τ)) :
      menu B C (base p.e p.f) (take m) q y u v w := by
    have one (z d n : Cut K) (gg : lineUp p.a p.e r z d n) :
        made B C (base p.e p.f) (take m) q y z d n := by
      apply build ![(p.e,p.f),m,q,y] ![z,r,d,n]
      · intro F
        funext x
        fin_cases x <;> rfl
      intro τ
      exact rec z d n gg τ
    exact ⟨one u v w raw,one v w u (switch raw 2 1 3 0 (by decide)),
      one w u v (switch raw 3 1 0 2 (by decide))⟩
  have go (m q y : Cut K) (hm : price id m=1/4) (hq : price id q=1/4) (hy : price id y=1/4)
      (winB : price B m = p.S B) (bq : price B q ≤ p.P B) (by' : price B y ≤ p.P B)
      (cp : price C m ≤ p.S C) (cq : price C q ≤ p.P C) (cy : price C y ≤ p.P C)
      (mnu : menu B C (base p.e p.f) (take m) q y u v w) : Solved B C := by
    apply play mnu (s:=1/4) (t:=p.t)
    · refine ⟨?_,?_,hq,hy,grantLength g _,grantLength g _,grantLength g _⟩
      · change p.f-p.e ≤ (1:K)/4
        linarith only [g.whole,g.ab,g.bc,g.cd,g.de]
      simp only [take,r,hm,grantLength g,le_refl]
    right
    refine ⟨⟨cq,cy,?_⟩,⟨bq,by',?_⟩⟩
    · exact (add_le_add cp le_rfl).trans bigC
    exact bigB.trans_eq (congrArg (· + price B r) winB.symm)
  have common (z d n : Cut K) (gg : lineUp p.a p.e r z d n) (τ : A → A) :=
    ((gg τ).join (tileOne (p.e,p.f) (τ 0) g.ef)).join (tileOne (p.f,p.h) (τ 2) g.fh)
  obtain ⟨bj,bp⟩ := dom B (.inl rfl)
  obtain ⟨cj,cp⟩ := dom C (.inr rfl)
  have bj' : price B J₀ ≤ p.P B := bj.trans bp
  have cj' : price C J₀ ≤ p.P C := cj.trans cp
  rcases max_choice (price B p.k) (price B p.l) with z|z
  · apply go p.k J₀ p.l g.klen g.jlen g.llen z.symm bj' ((le_max_right _ _).trans bp)
      (le_max_left _ _) cj' ((le_max_right _ _).trans cp)
    apply raw'
    intro z d n gg τ
    have t' := outside g.lay ![τ 0,τ 2,τ 1,τ 3] (common z d n gg τ)
    simp only [boxes,Prod.mk.eta,J₀,
      show (![τ 0,τ 2,τ 1,τ 3] : A → A) 2 = τ 1 from rfl,
      show (![τ 0,τ 2,τ 1,τ 3] : A → A) 3 = τ 3 from rfl] at t' ⊢
    convert t' using 1 <;> abel
  apply go p.l J₀ p.k g.llen g.jlen g.klen z.symm bj' ((le_max_left _ _).trans bp)
    (le_max_right _ _) cj' ((le_max_left _ _).trans cp)
  apply raw'
  intro z d n gg τ
  have t' := outside g.lay ![τ 0,τ 2,τ 3,τ 1] (common z d n gg τ)
  simp only [boxes,Prod.mk.eta,J₀,
    show (![τ 0,τ 2,τ 3,τ 1] : A → A) 2 = τ 3 from rfl,
    show (![τ 0,τ 2,τ 3,τ 1] : A → A) 3 = τ 1 from rfl] at t' ⊢
  convert t' using 1 <;> abel

lemma firstChoice (g : p.Good) (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (eq : p.P B = p.S B) (bad : ¬ Solved B C) :
    ∃ i : Fin 4, Both B C fun F => ∀ j : Fin 4, j ≠ i → p.P F + p.G F j < p.S F + p.G F i := by
  obtain ⟨i,_,bestB⟩ := Finset.exists_max_image Finset.univ (p.G B) Finset.univ_nonempty
  have first : ∀ j : Fin 4, j ≠ i → p.P B + p.G B j ≤ p.S B + p.G B i :=
    fun j _ => add_le_add eq.le (bestB j (mem_univ j))
  have fc := defendChoice g dom bad first
  have rev : Both C B (fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F) :=
    fun F mem => dom F mem.symm
  have fb := defendChoice g rev (fun z => bad (reverseRivals z)) (i:=i) (fun j ne => (fc j ne).le)
  refine ⟨i,?_⟩
  intro F mem
  rcases mem with rfl|rfl
  · exact fb
  exact fc

/-- The second exchange is needed only when both marks are beyond the tip. -/
lemma rivalBorder (g : p.Good)
    (dom : Both B C fun F => p.S F ≤ p.P F ∧ p.J F ≤ p.P F)
    {x y : K} {r u v w : Cut K}
    (xy : x ≤ y) (len : y-x=2*p.t)
    (raw : lineUp p.a p.e r u v w) (lr : price id r=p.t)
    (lu : price id u=p.t) (lv : price id v=p.t) (lw : price id w=p.t)
    (part : ∀ F : K ≃o K, price F r ≤ F y - F x)
    (pairRaw : ∀ z, x ≤ z → z ≤ y → menu B C (plus y p.e p.f z)
      (minus x (p.f+p.t) p.h z) p.k p.l u v (p.f,p.f+p.t))
    (bot : B p.f ≤ borderMark B p.e p.h r u v w ∨ C p.f ≤ borderMark C p.e p.h r u v w) :
    Solved B C := by
  have fg : p.f ≤ p.f+p.t := by linarith only [g.ab,g.three]
  have gh : p.f+p.t ≤ p.h := by linarith only [g.three,g.bc,g.cd,g.de,g.ef,g.whole,g.jlen]
  have small : p.f-p.e+2*p.t ≤ (1:K)/4 := by
    linarith only [g.three,g.two,g.cd,g.de,g.whole]
  have ee : p.f+p.t-p.e ≤ (1:K)/4 := by linarith only [small,fg]
  have gv : p.h-(p.f+p.t) = 1/4-p.t := by linarith only [g.jlen]
  have lg : price id (p.f,p.f+p.t) = p.t := by simp [price]
  have above (F : K ≃o K) (mem : F=B ∨ F=C) :
      leading F p.e p.f p.k p.l ∧ F p.h-F (p.f+p.t) ≤ F p.f-F p.e := by
    obtain ⟨kl,jj⟩ := dom F mem
    have h : F p.h-F p.f ≤ F p.f-F p.e := jj
    exact ⟨(max_le_iff.mp kl), by linarith only [h,F.monotone fg]⟩
  by_cases good : borderMark B p.e p.h r u v w ≤ B (p.f+p.t) ∨
      borderMark C p.e p.h r u v w ≤ C (p.f+p.t)
  · exact borderPlay B C fg ee g.jlen g.klen g.llen lr lu lv lw
      (fun _ fx xg => asMenu B C g.lay (g.ef.trans fx) (xg.trans gh) raw)
      (above B (.inl rfl)).1 (above C (.inr rfl)).1 bot good
  push Not at good
  apply pairPlay (w:=(p.f,p.f+p.t)) B C xy len small gv g.klen g.llen lu lv lg pairRaw
  intro F mem
  obtain ⟨i,j⟩ := above F mem
  refine ⟨i,j,?_⟩
  have low : F (p.f+p.t) < borderMark F p.e p.h r u v w := by
    rcases mem with rfl|rfl
    · exact good.1
    exact good.2
  have uu : u.1 ≤ u.2 := by
    simp only [price,id_eq] at lu
    linarith only [lu,fg]
  exact gain F fg low (sub_nonneg.mpr (F.monotone uu)) (part F)

lemma initialBorder (g : p.Good) (dom : Both B C fun F => p.S F ≤ p.P F ∧ p.J F ≤ p.P F)
    (bad : ¬ Solved B C) (F : K ≃o K) (mem : F=B ∨ F=C) (i : Fin 4) :
    ∃ j : Fin 4, j ≠ i ∧ p.J F + p.G F i < p.P F + p.G F j := by
  by_contra! failed
  apply bad
  have bot (u v w : Fin 4) (ui : u ≠ i) (vi : v ≠ i) (wi : w ≠ i) :
      B p.f ≤ borderMark B p.e p.h (p.grant i) (p.grant u) (p.grant v) (p.grant w) ∨
      C p.f ≤ borderMark C p.e p.h (p.grant i) (p.grant u) (p.grant v) (p.grant w) := by
    have yes : F p.f ≤ borderMark F p.e p.h (p.grant i) (p.grant u) (p.grant v) (p.grant w) := by
      have hu := failed u ui
      have hv := failed v vi
      have hw := failed w wi
      simp only [Board.J,Board.P] at hu hv hw
      simp only [borderMark,best,grantValue]
      rcases max_choice (p.G F u) (max (p.G F v) (p.G F w)) with z|z
      · rw [z]; linarith only [hu]
      rw [z]
      rcases max_choice (p.G F v) (p.G F w) with z'|z' <;> rw [z'] <;> linarith only [hv,hw]
    rcases mem with rfl|rfl
    · exact .inl yes
    exact .inr yes
  have fg : p.f ≤ p.f+p.t := by linarith only [g.ab,g.three]
  have gh : p.f+p.t ≤ p.h := by linarith only [g.three,g.bc,g.cd,g.de,g.ef,g.whole,g.jlen]
  have len₁ : p.c-p.a=2*p.t := by linarith only [g.three,g.two]
  have len₂ : p.e-p.c=2*p.t := by linarith only [g.one,g.zero]
  have raw := grantCover g
  fin_cases i
  · exact rivalBorder (r:=(p.d,p.e)) (u:=(p.a,p.b)) (v:=(p.b,p.c)) (w:=(p.c,p.d))
      g dom (g.cd.trans g.de) len₂ (switch raw 0 3 1 2 (by decide))
      g.zero g.three g.two g.one
      (fun X => by simp only [price]; linarith only [X.monotone g.cd])
      (near B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
      (bot 3 2 1 (by decide) (by decide) (by decide))
  · exact rivalBorder (r:=(p.c,p.d)) (u:=(p.a,p.b)) (v:=(p.b,p.c)) (w:=(p.d,p.e))
      g dom (g.cd.trans g.de) len₂ (switch raw 0 2 1 3 (by decide))
      g.one g.three g.two g.zero
      (fun X => by simp only [price]; linarith only [X.monotone g.de])
      (near B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
      (bot 3 2 0 (by decide) (by decide) (by decide))
  · exact rivalBorder (r:=(p.b,p.c)) (u:=(p.c,p.d)) (v:=(p.d,p.e)) (w:=(p.a,p.b))
      g dom (g.ab.trans g.bc) len₁ (switch raw 2 1 3 0 (by decide))
      g.two g.one g.zero g.three
      (fun X => by simp only [price]; linarith only [X.monotone g.ab])
      (far B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
      (bot 1 0 3 (by decide) (by decide) (by decide))
  exact rivalBorder (r:=(p.a,p.b)) (u:=(p.c,p.d)) (v:=(p.d,p.e)) (w:=(p.b,p.c))
    g dom (g.ab.trans g.bc) len₁ (switch raw 2 0 3 1 (by decide))
    g.three g.one g.zero g.two
    (fun X => by simp only [price]; linarith only [X.monotone g.bc])
    (far B C g.lay g.ab g.bc g.cd g.de g.ef fg gh)
    (bot 1 0 2 (by decide) (by decide) (by decide))

namespace Flags

/-- Three grants have equal lengths. The fourth fits on the retained main
even after moving the whole tip of J onto that side. -/
structure Flex (p : Board K) (i j : Fin 4) : Prop where
  lay : layout p.a p.h p.k.1 p.k.2 p.l.1 p.l.2
  lo : 0 ≤ p.a
  ab : p.a ≤ p.b
  bc : p.b ≤ p.c
  cd : p.c ≤ p.d
  de : p.d ≤ p.e
  ef : p.e ≤ p.f
  fh : p.f ≤ p.h
  hi : p.h ≤ 1
  whole : p.f - p.a = 1/4
  jlen : p.h - p.f = 1/4
  klen : price id p.k = 1/4
  llen : price id p.l = 1/4
  nonneg : 0 ≤ p.t
  width : p.t ≤ 1/4
  keep : p.f-p.e+price id (p.grant j) ≤ 1/4
  main : price id (p.grant i)=p.t
  zero : price id (p.grant 0)=p.t
  two : price id (p.grant 2)=p.t

/-- Keep the other odd grant on the short side and move only its border with J. -/
lemma flexBorder (g : Flex p i j) (ij : OddPair i j)
    (low : Both B C fun F => p.S F + p.Amax F ≤ p.P F + p.G F j)
    (bot : p.P B + p.G B j ≤ p.J B + p.G B i)
    (top : p.J B + p.G B i ≤ p.P B + p.G B j + 2*(B (p.f+p.t)-B p.f)) : Solved B C := by
  let mark : (K ≃o K) → K := fun F => (F p.h+F p.e+p.G F i-p.G F j)/2
  have fg : p.f ≤ p.f+p.t := by linarith only [g.nonneg]
  have gh : p.f+p.t ≤ p.h := by linarith only [g.width,g.jlen]
  have lo : B p.f ≤ mark B := by
    simp only [Board.P,Board.J] at bot
    unfold mark
    linarith only [bot]
  have hi : mark B ≤ B (p.f+p.t) := by
    simp only [Board.P,Board.J] at top
    unfold mark
    linarith only [top]
  obtain ⟨x,fx,xg,turn⟩ := meet B C _ _ (mark B) (mark C) fg (.inl lo) (.inl hi)
  have cv : cover p.a p.e p.grant := by
    have chainG : cover p.a p.e ![(p.a,p.b),(p.b,p.c),(p.c,p.d),(p.d,p.e)] := by
      intro σ
      have z := (((tileOne (p.a,p.b) (σ 0) g.ab).join (tileOne (p.b,p.c) (σ 1) g.bc)).join
        (tileOne (p.c,p.d) (σ 2) g.cd)).join (tileOne (p.d,p.e) (σ 3) g.de)
      simpa [CakeDuet.box,Fin.sum_univ_four,add_assoc] using z
    exact switch chainG 3 2 1 0 (by decide)
  have raw : lineUp p.a p.e (p.grant i) (p.grant j) (p.grant 0) (p.grant 2) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact switch cv 3 1 0 2 (by decide)
    exact switch cv 1 3 0 2 (by decide)
  apply (asMenu B C g.lay (g.ef.trans fx) (xg.trans gh) raw).1
  let row (F : K → K) := CakeBorder.card (base p.e x) (other p.h x (p.grant i))
    p.k p.l (p.grant j) (p.grant 0) (p.grant 2) F
  have sizes : row id 0 ≤ row id 2 ∧ row id 1 ≤ row id 2 ∧ row id 3 = row id 2 := by
    change (x-p.e+price id (p.grant j) ≤ price id p.k + price id (p.grant 0)) ∧
      (p.h-x+price id (p.grant i) ≤ price id p.k + price id (p.grant 0)) ∧
      price id p.l + price id (p.grant 2) = price id p.k + price id (p.grant 0)
    rw [g.zero,g.two,g.main,g.klen,g.llen]
    exact ⟨by linarith only [xg,g.keep],by linarith only [fx,g.jlen],rfl⟩
  apply CakeBorder.choose sizes
  have pref (F : K ≃o K) (mem : F=B ∨ F=C) :
      (mark F ≤ F x → high (row F) 0) ∧ (F x ≤ mark F → high (row F) 1) := by
    have h₀ : price F p.k + p.G F 0 ≤ F x-F p.e + p.G F j := by
      calc
        _ ≤ p.S F + p.Amax F := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ ≤ p.P F + p.G F j := low F mem
        _ ≤ _ := add_le_add (sub_le_sub (F.monotone fx) (le_refl (F p.e))) le_rfl
    have h₂ : price F p.l + p.G F 2 ≤ F x-F p.e + p.G F j := by
      calc
        _ ≤ p.S F + p.Amax F := add_le_add (le_max_right _ _) (le_max_right _ _)
        _ ≤ p.P F + p.G F j := low F mem
        _ ≤ _ := add_le_add (sub_le_sub (F.monotone fx) (le_refl (F p.e))) le_rfl
    constructor
    · intro side
      have h : F p.h - F x + p.G F i ≤ F x-F p.e + p.G F j := by
        unfold mark at side
        linarith only [side]
      intro m
      fin_cases m
      · exact le_rfl
      · exact (show F p.h-F x + price F (p.grant i) ≤
            F x-F p.e + price F (p.grant j) by simpa only [grantValue] using h)
      · exact (show price F p.k + price F (p.grant 0) ≤
            F x-F p.e + price F (p.grant j) by simpa only [grantValue] using h₀)
      exact (show price F p.l + price F (p.grant 2) ≤
          F x-F p.e + price F (p.grant j) by simpa only [grantValue] using h₂)
    intro side
    have h : F x-F p.e + p.G F j ≤ F p.h - F x + p.G F i := by
      unfold mark at side
      linarith only [side]
    intro m
    fin_cases m
    · exact (show F x-F p.e + price F (p.grant j) ≤
          F p.h-F x + price F (p.grant i) by simpa only [grantValue] using h)
    · exact le_rfl
    · exact (show price F p.k + price F (p.grant 0) ≤
          F p.h-F x + price F (p.grant i) by simpa only [grantValue] using h₀.trans h)
    exact (show price F p.l + price F (p.grant 2) ≤
        F p.h-F x + price F (p.grant i) by simpa only [grantValue] using h₂.trans h)
  rcases turn with h|h
  · exact .inl ⟨(pref B (.inl rfl)).1 h.1,(pref C (.inr rfl)).2 h.2⟩
  exact .inr ⟨(pref C (.inr rfl)).1 h.1,(pref B (.inl rfl)).2 h.2⟩

end Flags

structure Board.Wide (p : Board K) : Prop where
  lay : layout p.a p.h p.k.1 p.k.2 p.l.1 p.l.2
  lo : 0 ≤ p.a
  ab : p.a ≤ p.b
  bc : p.b ≤ p.c
  cd : p.c ≤ p.d
  de : p.d ≤ p.e
  ef : p.e ≤ p.f
  fh : p.f ≤ p.h
  hi : p.h ≤ 1
  three : p.b - p.a = p.t
  two : p.t ≤ p.c - p.b
  one : p.d - p.c = p.t
  zero : p.e - p.d = p.t
  whole : p.f - p.a = 1/4
  jlen : p.h - p.f = 1/4
  klen : price id p.k = 1/4
  llen : price id p.l = 1/4
  small : p.f - p.e + (p.c-p.b) ≤ 1/4

lemma Board.Good.wide (g : p.Good) : p.Wide :=
  ⟨g.lay,g.lo,g.ab,g.bc,g.cd,g.de,g.ef,g.fh,g.hi,g.three,g.two.ge,g.one,g.zero,
    g.whole,g.jlen,g.klen,g.llen,by linarith [g.whole,g.ab,g.cd,g.de]⟩

namespace Contest

def Inner (p : Board K) (v w r u z : Cut K) :=
  ∀ σ : A → A, Tiles p.a p.h ({(σ 0,v)}+{(σ 0,w)}+{(σ 1,r)}+{(σ 2,u)}+
    {(σ 2,p.f,p.h)}+{(σ 3,z)})

lemma finish (g : p.Wide) (B C : K ≃o K) (v w r u z : Cut K)
    (inside : Inner p v w r u z)
    (vw : price id v + price id w ≤ 1/4 + p.t)
    (rr : price id r ≤ p.t) (uu : price id u = p.t) (zz : price id z = p.t)
    (bv : p.S B + price B r ≤ price B v + price B w)
    (bu : p.J B + price B u ≤ price B v + price B w)
    (bz : p.S B + price B z ≤ price B v + price B w)
    (cv : price C v + price C w ≤ p.S C + price C r)
    (cu : p.J C + price C u ≤ p.S C + price C r)
    (cz : p.S C + price C z ≤ p.S C + price C r) : Solved B C := by
  have go (k l : Cut K) (hk : price id k=1/4) (hl : price id l=1/4)
      (bk : price B k ≤ p.S B) (bl : price B l ≤ p.S B)
      (ck : price C k = p.S C) (cl : price C l ≤ p.S C)
      (lay : ∀ σ : A → A, Tiles 0 1
        (CakeDuet.box ![v,k,(p.f,p.h),l] σ + CakeDuet.box ![w,r,u,z] σ)) :
      Solved B C := by
    apply table B C ![v,k,(p.f,p.h),l] ![w,r,u,z] _ lay
    apply CakeBorder.choose
    · have je : price id (p.f,p.h) = 1/4 := g.jlen
      simp [total,hk,hl,je,uu,zz,rr]
      simpa using vw
    left
    constructor
    · intro n
      fin_cases n
      · exact le_rfl
      · exact (add_le_add bk le_rfl).trans bv
      · exact bu
      exact (add_le_add bl le_rfl).trans bz
    intro n
    fin_cases n
    · exact cv.trans_eq (congrArg (fun t => t + price C r) ck.symm)
    · exact le_rfl
    · exact cu.trans_eq (congrArg (fun t => t + price C r) ck.symm)
    exact ((add_le_add cl le_rfl).trans cz).trans_eq (congrArg (fun t => t + price C r) ck.symm)
  rcases max_choice (price C p.k) (price C p.l) with h|h
  · apply go p.k p.l g.klen g.llen (le_max_left _ _) (le_max_right _ _) h.symm (le_max_right _ _)
    intro σ
    have e := outside g.lay ![σ 0,σ 2,σ 1,σ 3] (inside σ)
    simp only [boxes,Prod.mk.eta,
      show (![σ 0,σ 2,σ 1,σ 3] : A → A) 2 = σ 1 from rfl,
      show (![σ 0,σ 2,σ 1,σ 3] : A → A) 3 = σ 3 from rfl] at e ⊢
    convert e using 1 <;> abel
  apply go p.l p.k g.llen g.klen (le_max_right _ _) (le_max_left _ _) h.symm (le_max_left _ _)
  intro σ
  have e := outside g.lay ![σ 0,σ 2,σ 3,σ 1] (inside σ)
  simp only [boxes,Prod.mk.eta,
    show (![σ 0,σ 2,σ 3,σ 1] : A → A) 2 = σ 3 from rfl,
    show (![σ 0,σ 2,σ 3,σ 1] : A → A) 3 = σ 1 from rfl] at e ⊢
  convert e using 1 <;> abel

def Ready (p : Board K) (i j : Fin 4) (m : Fee K) (B C : K ≃o K) :=
  (Both B C fun F => p.S F ≤ p.P F ∧ 0 ≤ m F ∧ p.J F+p.G F j ≤ p.P F+m F) ∧
  (p.P B+m B ≤ p.S B+p.G B i ∨ p.P C+m C ≤ p.S C+p.G C i)

def Accept (p : Board K) (m : Fee K) (B C : K ≃o K) (r s : Cut K) :=
  (p.S B+price B r ≤ p.P B+m B+price B s) ∧
  (p.P C+m C+price C s ≤ p.S C+price C r)

lemma leftMark {m : Fee K} (h : Ready p i j m B C) {a b : K}
    (ab : a ≤ b) (eq : ∀ F : K → K, p.G F i = F b-F a) :
    ∃ x, a ≤ x ∧ x ≤ b ∧
      (Accept p m B C (x,b) (a,x) ∨ Accept p m C B (x,b) (a,x)) := by
  let target (F : K → K) := F a + (p.S F + p.G F i - (p.P F+m F))/2
  have y : B a ≤ target B ∨ C a ≤ target C := by
    unfold target
    rcases h.2 with h|h
    · left; linarith
    right; linarith
  have z : target B ≤ B b := by
    obtain ⟨u,v,_⟩ := h.1 B (.inl rfl)
    unfold target
    linarith [B.monotone ab,eq B]
  obtain ⟨x,l,r,hx⟩ := meet B C a b (target B) (target C) ab y (.inl z)
  refine ⟨x,l,r,?_⟩
  rcases hx with h|h
  · left; simp only [Accept,price]; unfold target at h
    constructor <;> linarith [eq B,eq C]
  right; simp only [Accept,price]; unfold target at h
  constructor <;> linarith [eq B,eq C]

lemma rightMark {m : Fee K} (h : Ready p i j m B C) {a b : K}
    (ab : a ≤ b) (eq : ∀ F : K → K, p.G F i = F b-F a) :
    ∃ x, a ≤ x ∧ x ≤ b ∧
      (Accept p m B C (a,x) (x,b) ∨ Accept p m C B (a,x) (x,b)) := by
  let target (F : K → K) := F b - (p.S F + p.G F i - (p.P F+m F))/2
  have y : target B ≤ B b ∨ target C ≤ C b := by
    unfold target
    rcases h.2 with h|h
    · left; linarith
    right; linarith
  have z : B a ≤ target B := by
    obtain ⟨u,v,_⟩ := h.1 B (.inl rfl)
    unfold target
    linarith [B.monotone ab,eq B]
  obtain ⟨x,l,r,hx⟩ := meet B C a b (target B) (target C) ab (.inl z) y
  refine ⟨x,l,r,?_⟩
  rcases hx with h|h
  · right; simp only [Accept,price]; unfold target at h
    constructor <;> linarith [eq B,eq C]
  left; simp only [Accept,price]; unfold target at h
  constructor <;> linarith [eq B,eq C]

lemma grant (g : p.Wide) {m : Fee K} (h : Ready p i j m B C)
    {r s : Cut K} (pick : Accept p m B C r s)
    (v w u z : Cut K) (inside : Inner p v w r u z)
    (vw : price id v + price id w ≤ 1/4 + p.t)
    (rr : price id r ≤ p.t) (uu : price id u = p.t) (zz : price id z = p.t)
    (ss : s.1 ≤ s.2) (eq : ∀ F : K → K, price F u = p.G F j)
    (vb : price B v + price B w = p.P B + m B + price B s)
    (vc : price C v + price C w ≤ p.P C + m C + price C s)
    (zb : p.S B + price B z ≤ p.P B + m B)
    (zc : p.S C + price C z ≤ p.P C + m C) : Solved B C := by
  obtain ⟨_,_,b⟩ := h.1 B (.inl rfl)
  obtain ⟨_,_,c⟩ := h.1 C (.inr rfl)
  have b0 : 0 ≤ price B s := sub_nonneg.mpr (B.monotone ss)
  have c0 : 0 ≤ price C s := sub_nonneg.mpr (C.monotone ss)
  obtain ⟨y,t⟩ := pick
  apply finish g B C v w r u z inside vw rr uu zz
  · exact y.trans_eq vb.symm
  · rw [eq]; linarith
  · linarith
  · exact vc.trans t
  · rw [eq]; linarith
  linarith

lemma swapReady {m : Fee K} (h : Ready p i j m B C) : Ready p i j m C B :=
  ⟨fun F e => h.1 F e.symm,h.2.symm⟩

def Shape (p : Board K) (r s : Cut K) (j x y : Fin 4) :=
  ∃ v w u z : Cut K, Inner p v w r u z ∧
    price id v + price id w ≤ 1/4 + p.t ∧ price id r ≤ p.t ∧
    price id u = p.t ∧ price id z = p.t ∧ s.1 ≤ s.2 ∧
    ∀ F : K → K, price F v + price F w = p.P F + p.G F x + price F s ∧
      price F u = p.G F j ∧ price F z = p.G F y

lemma useShape (g : p.Wide) {m : Fee K} (h : Ready p i j m B C)
    {r s : Cut K} {x y : Fin 4} (pick : Accept p m B C r s)
    (raw : Shape p r s j x y)
    (vb : p.G B x = m B) (vc : p.G C x ≤ m C)
    (zb : p.S B + p.G B y ≤ p.P B + m B)
    (zc : p.S C + p.G C y ≤ p.P C + m C) : Solved B C := by
  obtain ⟨v,w,u,z,inside,vw,rr,uu,zz,ss,cost⟩ := raw
  apply grant g h pick v w u z inside vw rr uu zz ss (fun F => (cost F).2.1)
  · rw [(cost B).1,vb]
  · rw [(cost C).1]; exact add_le_add (add_le_add le_rfl vc) le_rfl
  · rw [(cost B).2.2]; exact zb
  rw [(cost C).2.2]; exact zc

def pairPrice (p : Board K) (x y : Fin 4) : Fee K := fun F => max (p.G F x) (p.G F y)

lemma bothChoices (g : p.Wide) {x y : Fin 4}
    (h : Ready p i j (pairPrice p x y) B C)
    {r s : Cut K} (pick : Accept p (pairPrice p x y) B C r s)
    (one : Shape p r s j x y) (two : Shape p r s j y x) : Solved B C := by
  have b := (h.1 B (.inl rfl)).1
  have c := (h.1 C (.inr rfl)).1
  rcases max_choice (p.G B x) (p.G B y) with e|e
  · exact useShape g h pick one e.symm (le_max_left _ _)
      (add_le_add b (le_max_right _ _)) (add_le_add c (le_max_right _ _))
  exact useShape g h pick two e.symm (le_max_right _ _)
    (add_le_add b (le_max_left _ _)) (add_le_add c (le_max_left _ _))

lemma decidePair (g : p.Wide) {x y : Fin 4}
    (h : Ready p i j (pairPrice p x y) B C) {r s : Cut K}
    (pick : Accept p (pairPrice p x y) B C r s ∨ Accept p (pairPrice p x y) C B r s)
    (one : Shape p r s j x y) (two : Shape p r s j y x) : Solved B C := by
  rcases pick with v|v
  · exact bothChoices g h v one two
  exact reverseRivals (bothChoices g (swapReady h) v one two)

lemma decideWide (g : p.Wide) (h : Ready p i j (fun F => p.G F 2) B C)
    (zero : Both B C fun F => p.S F + p.G F 0 ≤ p.P F + p.G F 2) {r s : Cut K}
    (pick : Accept p (fun F => p.G F 2) B C r s ∨ Accept p (fun F => p.G F 2) C B r s)
    (raw : Shape p r s j 2 0) : Solved B C := by
  have b := zero B (.inl rfl)
  have c := zero C (.inr rfl)
  rcases pick with v|v
  · exact useShape g h v raw rfl le_rfl b c
  exact reverseRivals (useShape g (swapReady h) v raw rfl le_rfl c b)

lemma shape130 (g : p.Good) {x : K} (lx : p.c ≤ x) (xr : x ≤ p.d) :
    Shape p (x,p.d) (p.c,x) 3 0 2 := by
  refine ⟨(p.c,x),(p.d,p.f),(p.a,p.b),(p.b,p.c),?_,?_,?_,?_,?_, lx,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 3) g.bc)
    have t2 := t1.join (tileOne (p.c,x) (σ 0) lx)
    have t3 := t2.join (tileOne (x,p.d) (σ 1) xr)
    have t4 := t3.join (tileOne (p.d,p.f) (σ 0) (g.de.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.one]
  · exact g.three
  · exact g.two
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape132 (g : p.Wide) {x : K} (lx : p.c ≤ x) (xr : x ≤ p.d) :
    Shape p (x,p.d) (p.c,x) 3 2 0 := by
  refine ⟨(p.b,x),(p.e,p.f),(p.a,p.b),(p.d,p.e),?_,?_,?_,?_,?_, lx,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,x) (σ 0) (g.bc.trans lx))
    have t2 := t1.join (tileOne (x,p.d) (σ 1) xr)
    have t3 := t2.join (tileOne (p.d,p.e) (σ 3) g.de)
    have t4 := t3.join (tileOne (p.e,p.f) (σ 0) g.ef)
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.small]
  · simp only [price,id_eq]
    linarith [g.one]
  · exact g.three
  · exact g.zero
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape310 (g : p.Good) {x : K} (lx : p.a ≤ x) (xr : x ≤ p.b) :
    Shape p (p.a,x) (x,p.b) 1 0 2 := by
  refine ⟨(x,p.b),(p.d,p.f),(p.c,p.d),(p.b,p.c),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,x) (σ 1) lx
    have t1 := t0.join (tileOne (x,p.b) (σ 0) xr)
    have t2 := t1.join (tileOne (p.b,p.c) (σ 3) g.bc)
    have t3 := t2.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t4 := t3.join (tileOne (p.d,p.f) (σ 0) (g.de.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.three]
  · exact g.one
  · exact g.two
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape312 (g : p.Wide) {x : K} (lx : p.a ≤ x) (xr : x ≤ p.b) :
    Shape p (p.a,x) (x,p.b) 1 2 0 := by
  refine ⟨(x,p.c),(p.e,p.f),(p.c,p.d),(p.d,p.e),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,x) (σ 1) lx
    have t1 := t0.join (tileOne (x,p.c) (σ 0) (xr.trans g.bc))
    have t2 := t1.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t3 := t2.join (tileOne (p.d,p.e) (σ 3) g.de)
    have t4 := t3.join (tileOne (p.e,p.f) (σ 0) g.ef)
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.small]
  · simp only [price,id_eq]
    linarith [g.three]
  · exact g.one
  · exact g.zero
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape012 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 1 2 3 := by
  refine ⟨(p.b,p.c),(x,p.f),(p.c,p.d),(p.a,p.b),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 3) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 0) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.one
  · exact g.three
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape013 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 1 3 2 := by
  refine ⟨(p.a,p.b),(x,p.f),(p.c,p.d),(p.b,p.c),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 0) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 3) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.one
  · exact g.two
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape021 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 2 1 3 := by
  refine ⟨(p.c,p.d),(x,p.f),(p.b,p.c),(p.a,p.b),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 3) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 2) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 0) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.two
  · exact g.three
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape023 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 2 3 1 := by
  refine ⟨(p.a,p.b),(x,p.f),(p.b,p.c),(p.c,p.d),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 0) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 2) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 3) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.two
  · exact g.one
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape031 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 3 1 2 := by
  refine ⟨(p.c,p.d),(x,p.f),(p.a,p.b),(p.b,p.c),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 3) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 0) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.three
  · exact g.two
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape032 (g : p.Good) {x : K} (lx : p.d ≤ x) (xr : x ≤ p.e) :
    Shape p (p.d,x) (x,p.e) 3 2 1 := by
  refine ⟨(p.b,p.c),(x,p.f),(p.a,p.b),(p.c,p.d),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,p.c) (σ 0) g.bc)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 3) g.cd)
    have t3 := t2.join (tileOne (p.d,x) (σ 1) lx)
    have t4 := t3.join (tileOne (x,p.f) (σ 0) (xr.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.zero]
  · exact g.three
  · exact g.one
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape210 (g : p.Good) {x : K} (lx : p.b ≤ x) (xr : x ≤ p.c) :
    Shape p (x,p.c) (p.b,x) 1 0 3 := by
  refine ⟨(p.b,x),(p.d,p.f),(p.c,p.d),(p.a,p.b),?_,?_,?_,?_,?_, lx,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 3) g.ab
    have t1 := t0.join (tileOne (p.b,x) (σ 0) lx)
    have t2 := t1.join (tileOne (x,p.c) (σ 1) xr)
    have t3 := t2.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t4 := t3.join (tileOne (p.d,p.f) (σ 0) (g.de.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.two]
  · exact g.one
  · exact g.three
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape213 (g : p.Good) {x : K} (lx : p.b ≤ x) (xr : x ≤ p.c) :
    Shape p (x,p.c) (p.b,x) 1 3 0 := by
  refine ⟨(p.a,x),(p.e,p.f),(p.c,p.d),(p.d,p.e),?_,?_,?_,?_,?_, lx,?_⟩
  · intro σ
    have t0 := tileOne (p.a,x) (σ 0) (g.ab.trans lx)
    have t1 := t0.join (tileOne (x,p.c) (σ 1) xr)
    have t2 := t1.join (tileOne (p.c,p.d) (σ 2) g.cd)
    have t3 := t2.join (tileOne (p.d,p.e) (σ 3) g.de)
    have t4 := t3.join (tileOne (p.e,p.f) (σ 0) g.ef)
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.two]
  · exact g.one
  · exact g.zero
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape230 (g : p.Good) {x : K} (lx : p.b ≤ x) (xr : x ≤ p.c) :
    Shape p (p.b,x) (x,p.c) 3 0 1 := by
  refine ⟨(x,p.c),(p.d,p.f),(p.a,p.b),(p.c,p.d),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,x) (σ 1) lx)
    have t2 := t1.join (tileOne (x,p.c) (σ 0) xr)
    have t3 := t2.join (tileOne (p.c,p.d) (σ 3) g.cd)
    have t4 := t3.join (tileOne (p.d,p.f) (σ 0) (g.de.trans g.ef))
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.two]
  · exact g.three
  · exact g.one
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma shape231 (g : p.Good) {x : K} (lx : p.b ≤ x) (xr : x ≤ p.c) :
    Shape p (p.b,x) (x,p.c) 3 1 0 := by
  refine ⟨(x,p.d),(p.e,p.f),(p.a,p.b),(p.d,p.e),?_,?_,?_,?_,?_, xr,?_⟩
  · intro σ
    have t0 := tileOne (p.a,p.b) (σ 2) g.ab
    have t1 := t0.join (tileOne (p.b,x) (σ 1) lx)
    have t2 := t1.join (tileOne (x,p.d) (σ 0) (xr.trans g.cd))
    have t3 := t2.join (tileOne (p.d,p.e) (σ 3) g.de)
    have t4 := t3.join (tileOne (p.e,p.f) (σ 0) g.ef)
    have t5 := t4.join (tileOne (p.f,p.h) (σ 2) g.fh)
    convert t5 using 1 <;> abel
  · simp only [price,id_eq]
    linarith [g.whole,g.ab,g.bc,g.cd,g.de,g.three,g.zero,g.one,g.two]
  · simp only [price,id_eq]
    linarith [g.two]
  · exact g.three
  · exact g.zero
  intro F
  refine ⟨?_,rfl,rfl⟩
  simp [price,Board.P,Board.G] <;> ring

lemma giftNonneg (g : p.Good) (F : K ≃o K) (m : Fin 4) : 0 ≤ p.G F m := by
  fin_cases m
  · exact sub_nonneg.mpr (F.monotone g.de)
  · exact sub_nonneg.mpr (F.monotone g.cd)
  · exact sub_nonneg.mpr (F.monotone g.bc)
  exact sub_nonneg.mpr (F.monotone g.ab)

end Contest

open Contest in
lemma contest (g : p.Good) (ij : OddPair i j)
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (low : Both B C fun F => p.J F + p.G F j ≤ p.P F + p.Amax F)
    (hit : p.P B+p.Amax B ≤ p.S B+p.G B i ∨ p.P C+p.Amax C ≤ p.S C+p.G C i) :
    Solved B C := by
  have q : Ready p i j (pairPrice p 0 2) B C :=
    ⟨fun F h => ⟨(dom F h).2,(giftNonneg g F 0).trans (le_max_left _ _),low F h⟩,hit⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,l,r,t⟩ := leftMark q g.cd (fun _ => rfl)
    exact decidePair g.wide q t (shape130 g l r) (shape132 g.wide l r)
  obtain ⟨x,l,r,t⟩ := rightMark q g.ab (fun _ => rfl)
  exact decidePair g.wide q t (shape310 g l r) (shape312 g.wide l r)

open Contest in
lemma wideContest (g : p.Wide) (ij : OddPair i j)
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (low : Both B C fun F => p.J F + p.G F j ≤ p.P F + p.G F 2)
    (zero : Both B C fun F => p.S F+p.G F 0 ≤ p.P F+p.G F 2)
    (hit : p.P B+p.G B 2 ≤ p.S B+p.G B i ∨ p.P C+p.G C 2 ≤ p.S C+p.G C i) :
    Solved B C := by
  have q : Ready p i j (fun F => p.G F 2) B C :=
    ⟨fun F h => ⟨(dom F h).2,sub_nonneg.mpr (F.monotone g.bc),low F h⟩,hit⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,l,r,t⟩ := leftMark q g.cd (fun _ => rfl)
    exact decideWide g q zero t (shape132 g l r)
  obtain ⟨x,l,r,t⟩ := rightMark q g.ab (fun _ => rfl)
  exact decideWide g q zero t (shape312 g l r)

def Board.Other (p : Board K) (F : K → K) (i j : Fin 4) :=
  if i=0 then
    if j=1 then max (p.G F 2) (p.G F 3)
    else if j=2 then max (p.G F 1) (p.G F 3)
    else max (p.G F 1) (p.G F 2)
  else if j=1 then max (p.G F 0) (p.G F 3)
  else max (p.G F 0) (p.G F 1)

open Contest in
lemma generalContest (g : p.Good) (ij : (i=0 ∧ j≠0) ∨ (i=2 ∧ (j=1 ∨ j=3)))
    (dom : Both B C fun F => p.J F ≤ p.S F ∧ p.S F ≤ p.P F)
    (low : Both B C fun F => p.J F+p.G F j ≤ p.P F+p.Other F i j)
    (hit : p.P B+p.Other B i j ≤ p.S B+p.G B i ∨ p.P C+p.Other C i j ≤ p.S C+p.G C i) :
    Solved B C := by
  have pos (F : K ≃o K) : 0 ≤ p.Other F i j := by
    unfold Board.Other
    split_ifs <;> exact (giftNonneg g F _).trans (le_max_left _ _)
  have q : Ready p i j (fun F => p.Other F i j) B C :=
    ⟨fun F h => ⟨(dom F h).2,pos F,low F h⟩,hit⟩
  rcases ij with ⟨rfl,hj⟩|⟨rfl,rfl|rfl⟩
  · have alt : j=1 ∨ j=2 ∨ j=3 := by omega
    obtain ⟨x,l,r,t⟩ := rightMark q g.de (fun _ => rfl)
    rcases alt with rfl|rfl|rfl
    · exact decidePair (x:=2) (y:=3) g.wide q t (shape012 g l r) (shape013 g l r)
    · exact decidePair (x:=1) (y:=3) g.wide q t (shape021 g l r) (shape023 g l r)
    exact decidePair (x:=1) (y:=2) g.wide q t (shape031 g l r) (shape032 g l r)
  · obtain ⟨x,l,r,t⟩ := leftMark q g.bc (fun _ => rfl)
    exact decidePair (x:=0) (y:=3) g.wide q t (shape210 g l r) (shape213 g l r)
  obtain ⟨x,l,r,t⟩ := rightMark q g.bc (fun _ => rfl)
  exact decidePair (x:=0) (y:=1) g.wide q t (shape230 g l r) (shape231 g l r)

namespace Flags
variable {M : ℕ} {δ : K} {x y : Fin 4}

structure Bad (p : Board K) (B C : K ≃o K) (M : ℕ) : Prop where
  m : (1:K) ≤ M
  good : p.Good
  slopes : Both B C fun F => Ratio (M:K) F
  start : Start p B C
  bad : ¬ Solved B C

lemma Bad.flip (u : Bad p B C M) : Bad p C B M :=
  ⟨u.m,u.good,swapBoth u.slopes,swapBoth u.start,fun h => u.bad (reverseRivals h)⟩

lemma Bad.push (u : Bad p B C M) (pos : 0 ≤ δ) (ex : x=0 ∨ x=2)
    (all : x≠y ∧ x≠i ∧ x≠j ∧ y≠i ∧ y≠j ∧ i≠j)
    (big : ¬ Sm δ (p.lag B x y i j)) : ¬ Sm δ (p.lag C x y i j) := by
  intro h
  have k := ((zeroSm.mx h pos).mul M).mul M
  have r := k.mul 4
  apply big
  apply r.mono
  refine (compareEven u.m u.good u.slopes (dom u.start) u.bad x y i j ex all).trans ?_
  push_cast
  exact le_of_eq (by ring)

lemma Bad.peak (u : Bad p B C M) (pos : 0 ≤ δ)
    (ex : x=0 ∨ x=2)
    (big : ¬ Sm δ (p.S B + alt p B - (p.P B+p.G B x))) :
    ¬ Sm δ (p.S C + max (alt p C) (p.Amax C) - (p.P C+p.G C x)) := by
  obtain ⟨i,j,ij,eq⟩ := pick p B
  obtain ⟨y,ey,all⟩ := others ij x ex
  have kk : price C p.k ≤ p.S C := le_max_left _ _
  have ll : price C p.l ≤ p.S C := le_max_right _ _
  have js := (u.start C (.inr rfl)).1
  have yi : p.G C y ≤ max (alt p C) (p.Amax C) :=
    (evenle C ey).trans (le_max_right _ _)
  have ii : p.G C i ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft ij)).trans (le_max_left _ _)
  have jj : p.G C j ≤ max (alt p C) (p.Amax C) :=
    (oddle C (pairLeft (pairFlip ij))).trans (le_max_left _ _)
  intro h
  rw [eq] at big
  rcases max_choice (price B p.k) (price B p.l) with k|l
  · refine u.push pos ex all (fun s => big (s.mono ?_)) (h.mono ?_)
    · unfold Board.lag Board.S
      rw [k]
      exact sub_le_sub (le_max_of_le_right (le_max_left _ _)) le_rfl
    · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk ii) (add_le_add ll jj))) le_rfl
  have all' : x≠y ∧ x≠j ∧ x≠i ∧ y≠j ∧ y≠i ∧ j≠i :=
    ⟨all.1,all.2.2.1,all.2.1,all.2.2.2.2.1,all.2.2.2.1,all.2.2.2.2.2.symm⟩
  refine u.push pos ex all' (fun s => big (s.mono ?_)) (h.mono ?_)
  · unfold Board.lag Board.S
    rw [l]
    exact sub_le_sub (le_max_of_le_right (le_max_right _ _)) le_rfl
  · exact sub_le_sub (max_le (add_le_add js.le yi) (max_le (add_le_add kk jj) (add_le_add ll ii))) le_rfl

lemma Bad.excessBack (u : Bad p B C M) (pos : 0 ≤ δ)
    (small : Sm δ (excess p C)) : Sm δ (excess p B) := by
  by_contra b
  obtain ⟨x,ex,e⟩ : ∃ x : Fin 4, (x=0 ∨ x=2) ∧ p.Amax C = p.G C x := by
    rcases max_choice (p.G C 0) (p.G C 2) with r|r
    exacts [⟨0,.inl rfl,r⟩,⟨2,.inr rfl,r⟩]
  apply u.peak pos ex (fun h => b (h.mono (sub_le_sub le_rfl (add_le_add le_rfl (evenle B ex)))))
  rw [←e]
  rcases max_choice (alt p C) (p.Amax C) with r|r
  · rw [r]; exact small
  rw [r]
  exact zeroSm.mono (sub_nonpos.mpr (add_le_add (u.start C (.inr rfl)).2 le_rfl))

lemma Bad.fullBack (u : Bad p B C M) (pos : 0 ≤ δ)
    (high : p.Amax C ≤ alt p C) (small : Sm δ (full p C)) : Sm δ (full p B) := by
  by_contra b
  apply u.peak pos (x:=0) (.inl rfl) b
  rw [max_eq_left high]
  exact small

lemma Bad.seam (u : Bad p B C M) (ij : OddPair i j) :
    p.J B + p.G B i < p.P B + max (p.G B j) (p.Amax B) := by
  obtain ⟨k,ne,r⟩ := initialBorder u.good (weak u.start) u.bad B (.inl rfl) i
  have h : k=j ∨ k=0 ∨ k=2 := by unfold OddPair at ij; omega
  apply lt_of_lt_of_le r
  apply add_le_add le_rfl
  rcases h with rfl|h
  · exact le_max_left _ _
  exact (evenle B h).trans (le_max_right _ _)

end Flags

namespace Flags

/-- If two different grants are best after setting aside 2, the two rivals
can take their own favorites with different main pieces. -/
lemma Bad.separate {M : ℕ} (u : Bad p B C M) (eq : p.P B = p.S B)
    (ij : OddPair i j) (bi : p.G B j < p.G B i)
    (cj : p.G C 0 < p.G C j) (ci : p.G C i < p.G C j) : False := by
  have g := u.good
  have sp := (u.start C (.inr rfl)).2
  have cheap : p.J C + p.G C 2 ≤ p.P C + p.G C j := by
    obtain ⟨y,ne,h⟩ := initialBorder g (weak u.start) u.bad C (.inr rfl) 2
    have cases : y = j ∨ y = i ∨ y = 0 := by unfold OddPair at ij; omega
    apply h.le.trans
    apply add_le_add le_rfl
    rcases cases with rfl|rfl|rfl
    · exact le_rfl
    · exact ci.le
    exact cj.le
  have play (v w : Fin 4) (raw : lineUp p.a p.e (p.grant 2) (p.grant j) (p.grant v) (p.grant w))
      (cv : p.G C v ≤ p.G C j) (cw : p.G C w ≤ p.G C j) :
      price B p.k + p.G B v < p.P B + p.G B j ∧
      price B p.l + p.G B w < p.P B + p.G B j := by
    have no := fun z => u.flip.bad ((asMenu C B g.lay g.ef g.fh raw).1 z)
    have sa : p.P id + p.t ≤ 1/4 + p.t := by
      change p.f-p.e + p.t ≤ 1/4 + p.t
      linarith only [g.whole,g.ab,g.bc,g.cd,g.de]
    change ¬ win
      ![p.P id + price id (p.grant j),p.J id + price id (p.grant 2),
        price id p.k + price id (p.grant v),price id p.l + price id (p.grant w)]
      ![p.P C + price C (p.grant j),p.J C + price C (p.grant 2),
        price C p.k + price C (p.grant v),price C p.l + price C (p.grant w)]
      ![p.P B + price B (p.grant j),p.J B + price B (p.grant 2),
        price B p.k + price B (p.grant v),price B p.l + price B (p.grant w)] at no
    have jl : p.J id = 1/4 := g.jlen
    simp only [grantLength g,jl,g.klen,g.llen] at no
    have c₁ : p.J C + price C (p.grant 2) ≤ p.P C + price C (p.grant j) := by
      simpa only [grantValue] using cheap
    have c₂ : price C p.k + price C (p.grant v) ≤ p.P C + price C (p.grant j) := by
      simp only [grantValue]
      exact add_le_add ((le_max_left _ _).trans sp) cv
    have c₃ : price C p.l + price C (p.grant w) ≤ p.P C + price C (p.grant j) := by
      simp only [grantValue]
      exact add_le_add ((le_max_right _ _).trans sp) cw
    simpa only [grantValue] using (CakeSlide.reject no sa c₁ c₂ c₃).2
  have raw : lineUp p.a p.e (p.grant 2) (p.grant j) (p.grant i) (p.grant 0) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact switch (grantOrder g) 3 2 1 0 (by decide)
    exact switch (grantOrder g) 1 2 3 0 (by decide)
  have h₁ := (play i 0 raw ci.le cj.le).1
  have h₂ := (play 0 i (switch raw 0 1 3 2 (by decide)) cj.le ci.le).2
  rcases max_choice (price B p.k) (price B p.l) with z|z
  · exact (not_lt_of_ge (add_le_add (eq.trans z).le bi.le)) h₁
  exact (not_lt_of_ge (add_le_add (eq.trans z).le bi.le)) h₂

lemma Bad.forced {M : ℕ} (u : Bad p B C M)
    (high : ∀ m : Fin 4, m ≠ i → p.P B + p.G B m < p.S B + p.G B i)
    (ij : (i=0 ∧ j≠0) ∨ (i=2 ∧ (j=1 ∨ j=3))) :
    p.Other B i j < p.G B j ∨ p.Other C i j < p.G C j := by
  by_contra! no
  apply u.bad
  refine generalContest u.good ij (dom u.start) ?_ (.inl ?_)
  · intro F mem
    apply add_le_add (weak u.start F mem).2
    rcases mem with rfl|rfl
    · exact no.1
    exact no.2
  have mx (x y : Fin 4) (xi : x ≠ i) (yi : y ≠ i) :
      p.P B + max (p.G B x) (p.G B y) ≤ p.S B + p.G B i := by
    rcases max_choice (p.G B x) (p.G B y) with z|z
    · rw [z]; exact (high _ xi).le
    rw [z]; exact (high _ yi).le
  rcases ij with ⟨rfl,_⟩|⟨rfl,_⟩
  · unfold Board.Other
    rw [if_pos rfl]
    split_ifs <;> apply mx <;> decide
  unfold Board.Other
  rw [if_neg (by decide : (2:Fin 4) ≠ 0)]
  split_ifs <;> apply mx <;> decide

lemma kickoffFirst {M : ℕ} (u : Bad p B C M) (eq : p.P B = p.S B) :
    ∃ i : Fin 4, (i=1 ∨ i=3) ∧ Both B C (fun F =>
      ∀ j : Fin 4, j ≠ i → p.P F + p.G F j < p.S F + p.G F i) := by
  obtain ⟨i,first⟩ := firstChoice u.good (dom u.start) eq u.bad
  have h := first B (.inl rfl)
  have odd : i = 1 ∨ i = 3 := by
    by_contra no
    have even : i = 0 ∨ i = 2 := by omega
    rcases even with rfl|rfl
    · have h₁ := u.forced h (j:=1) (.inl ⟨rfl,by decide⟩)
      have h₂ := u.forced h (j:=2) (.inl ⟨rfl,by decide⟩)
      have h₃ := u.forced h (j:=3) (.inl ⟨rfl,by decide⟩)
      simp +decide [Board.Other,max_lt_iff] at h₁ h₂ h₃
      rcases h₁ with a|a <;> rcases h₂ with b|b <;> rcases h₃ with c|c <;>
        linarith only [a.1,a.2,b.1,b.2,c.1,c.2]
    have h₁ := u.forced h (j:=1) (.inr ⟨rfl,.inl rfl⟩)
    have h₃ := u.forced h (j:=3) (.inr ⟨rfl,.inr rfl⟩)
    simp +decide [Board.Other,max_lt_iff] at h₁ h₃
    rcases h₁ with a|a <;> rcases h₃ with b|b
    · exact lt_asymm a.2 b.2
    · exact u.separate eq (.inl ⟨rfl,rfl⟩ : OddPair 1 3) a.2 b.1 b.2
    · exact u.separate eq (.inr ⟨rfl,rfl⟩ : OddPair 3 1) b.2 a.1 a.2
    exact lt_asymm a.2 b.2
  exact ⟨i,odd,first⟩

lemma kickoff {M : ℕ} (u : Bad p B C M) (eq : p.P B = p.S B) :
    p.Amax B ≤ alt p B ∧ p.Amax C ≤ alt p C ∧ 0 ≤ excess p B := by
  obtain ⟨i,odd,first⟩ := kickoffFirst u eq
  have hi (F : K ≃o K) (mem : F=B ∨ F=C) : p.Amax F ≤ alt p F := by
    have a := first F mem 0 (by omega)
    have b := first F mem 2 (by omega)
    have c := (u.start F mem).2
    exact (max_le (show p.G F 0 ≤ p.G F i by linarith only [a,c])
      (show p.G F 2 ≤ p.G F i by linarith only [b,c])).trans (oddle F odd)
  have b := hi B (.inl rfl)
  exact ⟨b,hi C (.inr rfl),sub_nonneg.mpr (add_le_add eq.le b)⟩

lemma kickoffStrong {M : ℕ} (u : Bad p B C M) (eq : p.P B = p.S B) :
    ∃ i j, OddPair i j ∧ Both B C (fun F =>
      p.P F+p.G F j ≤ p.S F+p.G F i ∧ alt p F = p.G F i) := by
  obtain ⟨i,odd,first⟩ := kickoffFirst u eq
  obtain ⟨j,ij⟩ : ∃ j, OddPair i j := by
    rcases odd with rfl|rfl
    · exact ⟨3,.inl ⟨rfl,rfl⟩⟩
    exact ⟨1,.inr ⟨rfl,rfl⟩⟩
  refine ⟨i,j,ij,?_⟩
  intro F mem
  have h := first F mem j (by unfold OddPair at ij; omega)
  have m : p.G F j ≤ p.G F i := by linarith only [h,(u.start F mem).2]
  refine ⟨h.le,?_⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact max_eq_left m
  exact max_eq_right m

end Flags

namespace Flags
variable {M : ℕ} {δ s : K}

/-- The favorite travels with the neighboring main. Widen it and both
even grants. The gain on the favorite is a single interval in either case. -/
def tilt (p : Board K) (i : Fin 4) (s : K) : Board K :=
  if i=1 then { p with b := p.b-s, d := p.d+s, e := p.e+2*s, t := p.t+s }
  else { p with b := p.b+s, c := p.c+2*s, e := p.e+s, t := p.t+s }

lemma tiltFlex (g : p.Good) (ij : OddPair i j) (sp : 0 ≤ s)
    (st : 2*s ≤ p.t) (se : 2*s ≤ p.f-p.e) :
    Flex (tilt p i s) i j := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,g.whole,g.jlen,g.klen,g.llen,
      ?_,?_,?_,?_,?_,?_⟩
    all_goals simp +decide [tilt,Board.grant,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      linarith only [sp,st,se,g.whole,g.three,g.two,g.one,g.zero]
  refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,g.whole,g.jlen,g.klen,g.llen,
    ?_,?_,?_,?_,?_,?_⟩
  all_goals simp +decide [tilt,Board.grant,price,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    linarith only [sp,st,se,g.whole,g.three,g.two,g.one,g.zero]

lemma tiltCosts (g : p.Good) (ij : OddPair i j) (sp : 0 ≤ s)
    (st : 2*s ≤ p.t) (se : 2*s ≤ p.f-p.e) (r : Ratio (M:K) B) :
    let q := tilt p i s
    let w := (M:K)*(2*s)
    p.P B ≤ q.P B+w ∧ q.P B ≤ p.P B ∧
    p.G B j ≤ q.G B j+w ∧ q.G B j ≤ p.G B j ∧
    s ≤ (M:K)*(q.G B i-p.G B i) ∧ q.G B i ≤ p.G B i+w ∧
    q.Amax B ≤ p.Amax B+w := by
  have b0 := g.lo.trans g.ab
  have c0 := b0.trans g.bc
  have d0 := c0.trans g.cd
  have e0 := d0.trans g.de
  have f1 := fn g
  have e1 := g.ef.trans f1
  have d1 := g.de.trans e1
  have c1 := g.cd.trans d1
  have b1 := g.bc.trans c1
  have ms : (M:K)*s ≤ (M:K)*(2*s) :=
    mul_le_mul_of_nonneg_left (by linarith only [sp]) (Nat.cast_nonneg _)
  have even₀ : B p.e-B p.d ≤ p.Amax B := le_max_left (p.G B 0) (p.G B 2)
  have even₂ : B p.c-B p.b ≤ p.Amax B := le_max_right (p.G B 0) (p.G B 2)
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hb : 0 ≤ p.b-s := by linarith only [g.lo,g.three,st,sp]
    have hd : p.d+s ≤ 1 := by linarith only [d1,e1,g.zero,sp,st]
    have he : p.e+2*s ≤ 1 := by linarith only [f1,se]
    have wb := r _ _ hb (sub_le_self _ sp) b1
    have wd := r _ _ d0 (le_add_of_nonneg_right sp) hd
    have we := r _ _ e0 (by linarith only [sp] : p.e ≤ p.e+2*s) he
    rw [show p.b-(p.b-s)=s by ring] at wb
    rw [show p.d+s-p.d=s by ring] at wd
    rw [show p.e+2*s-p.e=2*s by ring] at we
    have pay : s ≤ (M:K)*((B (p.d+s)-B p.c)-(B p.d-B p.c)) := by
      rw [sub_sub_sub_cancel_right]
      exact wd.1
    have mb := B.monotone (show p.b-s ≤ p.b by linarith only [sp])
    have md := B.monotone (show p.d ≤ p.d+s by linarith only [sp])
    have me := B.monotone (show p.e ≤ p.e+2*s by linarith only [sp])
    refine ⟨?_,?_,?_,?_,pay,?_,max_le ?_ ?_⟩
    all_goals simp +decide [tilt,Board.P,Board.G,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      linarith only [sp,mb,md,me,wb.2,wd.2,we.2,ms,even₀,even₂]
  have hb : p.b+s ≤ 1 := by linarith only [g.two,c1,sp,st]
  have hc : p.c+2*s ≤ 1 := by linarith only [g.one,d1,st]
  have he : p.e+s ≤ 1 := by linarith only [f1,se,sp]
  have wb := r _ _ b0 (le_add_of_nonneg_right sp) hb
  have wc := r _ _ c0 (by linarith only [sp] : p.c ≤ p.c+2*s) hc
  have we := r _ _ e0 (le_add_of_nonneg_right sp) he
  rw [show p.b+s-p.b=s by ring] at wb
  rw [show p.c+2*s-p.c=2*s by ring] at wc
  rw [show p.e+s-p.e=s by ring] at we
  have pay : s ≤ (M:K)*((B (p.b+s)-B p.a)-(B p.b-B p.a)) := by
    rw [sub_sub_sub_cancel_right]
    exact wb.1
  have mb := B.monotone (show p.b ≤ p.b+s by linarith only [sp])
  have mc := B.monotone (show p.c ≤ p.c+2*s by linarith only [sp])
  have me := B.monotone (show p.e ≤ p.e+s by linarith only [sp])
  refine ⟨?_,?_,?_,?_,pay,?_,max_le ?_ ?_⟩
  all_goals simp +decide [tilt,Board.P,Board.G,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    linarith only [mb,mc,me,wb.2,wc.2,we.2,ms,even₀,even₂]

/-- If the neighbor with i still beats the short award with the best
even grant by a large amount, j is better than both even grants in both rows. -/
lemma bothHigh (u : Bad p B C M) (pos : 0 ≤ δ) (ij : OddPair i j)
    (big : ¬ Sm δ (p.J B+p.G B i-(p.P B+p.Amax B))) :
    Both B C fun F => ¬ Sm δ (p.G F j-p.Amax F) := by
  intro F mem low
  rcases mem with eF|eF <;> subst F
  · have a := u.seam ij
    apply big
    apply (low.mx zeroSm pos).mono
    have l := le_max_left (p.G B j-p.Amax B) 0
    have r := le_max_right (p.G B j-p.Amax B) 0
    rcases max_choice (p.G B j) (p.Amax B) with e|e <;> rw [e] at a <;>
      linarith only [a,l,r]
  obtain ⟨x,ex,e⟩ : ∃ x : Fin 4, (x=0 ∨ x=2) ∧ p.Amax C = p.G C x := by
    rcases max_choice (p.G C 0) (p.G C 2) with r|r
    exacts [⟨0,.inl rfl,r⟩,⟨2,.inr rfl,r⟩]
  obtain ⟨y,ey,xy,xi,xj,yi,yj,ine⟩ := others ij x ex
  have sp := (u.start C (.inr rfl)).2
  have l := u.flip.seam ij
  have r := evenle (p:=p) C ey
  have k : price C p.k ≤ p.S C := le_max_left _ _
  have v : price C p.l ≤ p.S C := le_max_right _ _
  have m := low.mx zeroSm pos
  have sm : Sm δ (p.lag C x i j y) := by
    apply m.mono
    unfold Board.lag
    rw [←e]
    have a := le_max_left (p.G C j-p.Amax C) 0
    have b := le_max_right (p.G C j-p.Amax C) 0
    apply sub_le_iff_le_add.mpr
    refine max_le ?_ (max_le ?_ ?_)
    · rcases max_choice (p.G C j) (p.Amax C) with z|z <;> rw [z] at l <;> linarith only [l,a,b]
    · linarith only [a,k,sp]
    linarith only [b,v,r,sp]
  refine u.push pos ex ⟨xi,xj,xy,ine,yi.symm,yj.symm⟩ (fun t => big (t.mono ?_)) sm
  exact sub_le_sub (le_max_left _ _) (add_le_add le_rfl (evenle B ex))

lemma smallExcess (u : Bad p B C M) (pos : 0 < δ)
    (bound : Sm δ (p.S B-p.J B)) (ij : OddPair i j)
    (first : p.P B+p.G B j ≤ p.S B+p.G B i)
    (best : alt p B = p.G B i) : Sm δ (excess p B) := by
  by_contra huge
  have big : ¬ Sm δ (p.J B+p.G B i-(p.P B+p.Amax B)) := by
    intro h
    apply huge
    unfold excess
    rw [best]
    exact (bound.add h).mono (by linarith)
  have high := bothHigh u pos.le ij big
  have g := u.good
  obtain ⟨js,sp⟩ := u.start B (.inl rfl)
  have slope := u.slopes B (.inl rfl)
  have thick : ¬ Sm δ p.t := by
    intro h
    have a : 0 ≤ p.Amax B := (nz g B 0).trans (le_max_left _ _)
    exact big ((h.mul M).mono (by linarith only [a,js,sp,gu g slope i]))
  have room : ¬ Sm δ (p.f-p.e) := by
    intro h
    have e0 := (((g.lo.trans g.ab).trans g.bc).trans g.cd).trans g.de
    have pp : Sm δ (p.P B) := (h.mul M).mono (slope _ _ e0 g.ef (fn g)).2
    have jj : Sm δ (p.J B) := pp.mono (js.le.trans sp)
    apply thick
    have t : p.h-p.f ≤ M*p.J B := (slope _ _ (e0.trans g.ef) g.fh g.hi).1
    exact (jj.mul M).mono (by linarith only [g.jlen,t,gap g,g.whole,g.ef,bv g])
  let s : K := M*(p.S B-p.J B)
  have ss : Sm δ s := bound.mul M
  have m0 : (0:K) < M := lt_of_lt_of_le zero_lt_one u.m
  have ns : 0 ≤ s := mul_nonneg m0.le (sub_nonneg.mpr js.le)
  have ds : Sm δ (2*s) := by rw [two_mul]; exact ss.add ss
  have st := (outruns thick ds).le
  have se := (outruns room ds).le
  let q := tilt p i s
  have g' : Flex q i j := tiltFlex g ij ns st se
  have qj (F : K → K) : q.J F = p.J F := by
    unfold Board.J
    by_cases h : i=1 <;> simp [q,tilt,h]
  have qs (F : K → K) : q.S F = p.S F := by
    unfold Board.S
    by_cases h : i=1 <;> simp [q,tilt,h]
  have qt : q.t = p.t+s := by by_cases h : i=1 <;> simp [q,tilt,h]
  have w := ds.mul M
  have low : Both B C fun F => q.S F + q.Amax F ≤ q.P F + q.G F j := by
    intro F mem
    have a := outruns (high F mem) ((w.add w).add w)
    have b := (u.start F mem).2
    obtain ⟨c,_,d,_,_,_,e⟩ := tiltCosts g ij ns st se (u.slopes F mem)
    rw [qs]
    change p.P F ≤ q.P F + (M:K)*(2*s) at c
    change p.G F j ≤ q.G F j + (M:K)*(2*s) at d
    change q.Amax F ≤ p.Amax F + (M:K)*(2*s) at e
    linarith only [a,b,c,d,e]
  obtain ⟨a,b,c,d,k,l,_⟩ := tiltCosts g ij ns st se slope
  change p.P B ≤ q.P B + (M:K)*(2*s) at a
  change q.P B ≤ p.P B at b
  change p.G B j ≤ q.G B j + (M:K)*(2*s) at c
  change q.G B j ≤ p.G B j at d
  change (M:K)*(p.S B-p.J B) ≤ (M:K)*(q.G B i-p.G B i) at k
  change q.G B i ≤ p.G B i + (M:K)*(2*s) at l
  have gain := le_of_mul_le_mul_left k m0
  have strong : p.Amax B ≤ p.G B j := by
    have t := outruns (high B (.inl rfl)) zeroSm
    linarith only [t]
  have seam := u.seam ij
  rw [max_eq_left strong] at seam
  have fg : q.f ≤ q.f+q.t := le_add_of_nonneg_right g'.nonneg
  have gh : q.f+q.t ≤ q.h := by linarith only [g'.jlen,g'.width]
  have f0 := (((((g'.lo.trans g'.ab).trans g'.bc).trans g'.cd).trans g'.de).trans g'.ef)
  have cost : ¬ Sm δ (B (q.f+q.t)-B q.f) := by
    intro v
    apply thick
    exact (v.mul M).mono (by linarith only [qt,ns,(slope _ _ f0 fg (gh.trans g'.hi)).1])
  apply u.bad
  apply flexBorder g' ij low
  · rw [qj]
    linarith only [b,d,gain,first]
  rw [qj]
  have hi := outruns cost ((w.add w).add w)
  have pp := outruns cost zeroSm
  linarith only [hi,pp,a,c,l,seam]
end Flags

namespace Flags
variable {M : ℕ} {δ s r : K}

def shift (w : Bool) (s : K) := if w then s else 3*s
def move (p : Board K) (w : Bool) (s : K) : Board K :=
  {p with b := p.b-s, c := p.c-shift w s+s, d := p.d-shift w s, e := p.e-shift w s-s, t := p.t-s}

lemma zeroMove (p : Board K) (w : Bool) : move p w 0 = p := by
  cases w <;> simp [move,shift]

lemma shiftBounds (w : Bool) (h : 0 ≤ s) : s ≤ shift w s ∧ shift w s ≤ 3*s := by
  cases w <;> simp [shift] <;> linarith

lemma moveWide (g : p.Good) (w : Bool) (l : 0 ≤ s) (t : s ≤ p.t) :
    (move p w s).Wide := by
  obtain ⟨q,u⟩ := shiftBounds w l
  refine ⟨g.lay,g.lo,?_,?_,?_,?_,?_,g.fh,g.hi,?_,?_,?_,?_,g.whole,g.jlen,g.klen,g.llen,?_⟩ <;>
    simp only [move] <;> linarith only [l,t,q,u,g.zero,g.one,g.two,g.three,g.ef,g.whole]

lemma moveGood (g : p.Good) (l : 0 ≤ s) (t : s ≤ p.t) :
    (move p false s).Good := by
  have a := moveWide g false l t
  refine ⟨a.lay,a.lo,a.ab,a.bc,a.cd,a.de,a.ef,a.fh,a.hi,a.three,?_,a.one,a.zero,
    a.whole,a.jlen,a.klen,a.llen⟩
  simp only [move,shift, Bool.false_eq_true, ↓reduceIte]
  linarith only [g.two]

lemma rises (w : Bool) (l : 0 ≤ s) (F : K ≃o K) :
    p.P F ≤ (move p w s).P F := by
  exact sub_le_sub_left (F.monotone (show p.e-shift w s-s ≤ p.e by
    linarith only [l,(shiftBounds w l).1])) _

lemma moveStart (a : Start p B C) (w : Bool) (l : 0 ≤ s) :
    Start (move p w s) B C :=
  fun F f => ⟨(a F f).1,(a F f).2.trans (rises w l F)⟩

lemma distant (g : p.Good) (sl : Ratio (M:K) B) (s₀ : Sm δ s) (l : 0 ≤ s)
    (t : s ≤ p.t) (close : Sm δ (excess p B)) (far : ¬ Sm δ (full p B)) :
    (move p true s).Amax B = (move p true s).G B 2 := by
  have a := moveWide g true l t
  have lo : 0 ≤ p.d-s := a.lo.trans (a.ab.trans (a.bc.trans a.cd))
  have hi := g.de.trans (g.ef.trans (fn g))
  have u := (sl _ _ lo (sub_le_self p.d l) hi).2
  have v : B (p.e-shift true s-s) ≤ B p.e :=
    B.monotone (by change p.e-s-s ≤ p.e; linarith only [l])
  have z := B.monotone (sub_le_self p.b l)
  have h := outruns far (close.add (s₀.mul M))
  unfold full excess at h
  have q : p.G B 0 < p.Amax B := by linarith only [h,mul_nonneg (Nat.cast_nonneg M) l]
  have m : p.Amax B = p.G B 2 := by
    rcases max_choice (p.G B 0) (p.G B 2) with e|e
    · exact False.elim (q.ne e.symm)
    exact e
  rw [m] at h
  apply max_eq_right
  change B (p.e-shift true s-s) - B (p.d-s) ≤ B (p.c-s+s)-B (p.b-s)
  rw [sub_add_cancel]
  change p.S B + alt p B - (p.P B+(B p.e-B p.d)) >
    p.S B + alt p B - (p.P B+(B p.c-B p.b)) + M*s at h
  rw [sub_sub_cancel] at u
  linarith only [h,u,v,z]

structure Track (p : Board K) (F : K ≃o K) (w : Bool) (δ : K) : Prop where
  near : Sm δ (excess p F)
  wide : w = true → ¬ Sm δ (full p F)
  thin : w = false → Sm δ (full p F)

def cap (p : Board K) (w : Bool) (F : K ≃o K) :=
  if w then excess p F else full p F

lemma capSm {w : Bool} (a : Track p B w δ) : Sm δ (cap p w B) := by
  cases w
  · exact a.thin rfl
  exact a.near

lemma stepBound (g : p.Good) (sl : Ratio (M:K) B) (w : Bool)
    (s₀ : 0 ≤ s) (l : s ≤ r) (t : r ≤ p.t) :
    (move p w r).P B + (move p w r).Amax B - (move p w r).G B 3 ≤
    (move p w s).P B + (move p w s).Amax B - (move p w s).G B 3 + 8*M*(r-s) := by
  let x := move p w s
  let y := move p w r
  have f : x.Wide := moveWide g w s₀ (l.trans t)
  have h : y.Wide := moveWide g w (s₀.trans l) t
  have eb : x.e ≤ 1 := f.ef.trans (f.fh.trans f.hi)
  have db := f.de.trans eb
  have cb := f.cd.trans db
  have bb := f.bc.trans cb
  have by' := h.lo.trans h.ab
  have cy := by'.trans h.bc
  have dy := cy.trans h.cd
  have ey := dy.trans h.de
  have E : y.e ≤ x.e ∧ x.e-y.e ≤ 4*(r-s) := by
    constructor <;> cases w <;> simp [x,y,move,shift] <;> linarith only [l]
  have D : y.d ≤ x.d ∧ x.d-y.d ≤ 3*(r-s) := by
    constructor <;> cases w <;> simp [x,y,move,shift] <;> linarith only [l]
  have C : y.c ≤ x.c := by
    cases w <;> simp [x,y,move,shift] <;> linarith only [l]
  have A : y.b ≤ x.b := sub_le_sub_left l _
  have z : x.b-y.b = r-s := by simp only [x,y,move]; ring
  have eb' := (sl _ _ ey E.1 eb).2.trans (mul_le_mul_of_nonneg_left E.2 (Nat.cast_nonneg M))
  have db' := (sl _ _ dy D.1 db).2.trans (mul_le_mul_of_nonneg_left D.2 (Nat.cast_nonneg M))
  have bb' := (sl _ _ by' A bb).2
  rw [z] at bb'
  have up : y.P B ≤ x.P B + 4*M*(r-s) := by
    change B p.f - B y.e ≤ B p.f - B x.e + _
    linarith only [eb']
  have mid : y.Amax B ≤ x.Amax B + 3*M*(r-s) := by
    apply max_le
    · have b := evenle (p:=x) B (i:=0) (.inl rfl)
      change B x.e-B x.d ≤ x.Amax B at b
      change B y.e-B y.d ≤ _
      linarith only [b,db',B.monotone E.1]
    have b := evenle (p:=x) B (i:=2) (.inr rfl)
    change B x.c-B x.b ≤ x.Amax B at b
    change B y.c-B y.b ≤ _
    linarith only [b,bb',B.monotone C,mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr l)]
  have down : x.G B 3 ≤ y.G B 3 + M*(r-s) := by
    change B x.b-B p.a ≤ B y.b-B p.a + _
    linarith only [bb']
  change y.P B + y.Amax B - y.G B 3 ≤ x.P B + x.Amax B - x.G B 3 + _
  linarith only [up,mid,down]

lemma stopBound (g : p.Good) (sl : Ratio (M:K) B) (w : Bool)
    (a : Track p B w δ) (l : 0 ≤ s) (t : s ≤ p.t)
    (large : (move p w s).P B + (move p w s).Amax B < (move p w s).J B + (move p w s).G B 3)
    (j : p.J B < p.S B) : s ≤ M * cap p w B := by
  let x := move p w s
  have f : x.Wide := moveWide g w l t
  have h := (sl _ _ (f.lo.trans f.ab) (sub_le_self p.b l)
    (g.bc.trans (g.cd.trans (g.de.trans (g.ef.trans (fn g)))))).1
  have q : s ≤ M * (p.G B 3 - x.G B 3) := by
    change s ≤ M * (B p.b-B p.a-(B (p.b-s)-B p.a))
    rw [sub_sub_sub_cancel_right]
    change p.b-(p.b-s) ≤ M*(B p.b-B (p.b-s)) at h
    rw [sub_sub_cancel] at h
    exact h
  refine q.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  have o := oddle (p:=p) B (i:=3) (.inr rfl)
  change x.P B+x.Amax B < p.J B + x.G B 3 at large
  have e : p.P B + p.G B 0 ≤ x.P B + x.Amax B := by
    refine le_trans ?_ (add_le_add le_rfl (evenle (p:=x) B (i:=0) (.inl rfl)))
    change B p.f - B p.e + (B p.e - B p.d) ≤ B p.f - B x.e + (B x.e-B x.d)
    have d : x.d ≤ p.d := sub_le_self _ (l.trans (shiftBounds w l).1)
    linarith only [B.monotone d]
  cases w
  · change _ ≤ full p B
    unfold full
    linarith only [o,e,large,j]
  change _ ≤ excess p B
  have e' : p.P B + p.G B 2 ≤ x.P B + x.Amax B := by
    apply add_le_add (rises true l B)
    refine le_trans ?_ (evenle (p:=x) B (i:=2) (.inr rfl))
    change B p.c-B p.b ≤ B (p.c-s+s)-B (p.b-s)
    rw [sub_add_cancel]
    exact sub_le_sub_left (B.monotone (sub_le_self _ l)) _
  unfold excess
  rw [show p.Amax B = max (p.G B 0) (p.G B 2) from rfl]
  rcases max_choice (p.G B 0) (p.G B 2) with z|z
  · rw [z]
    linarith only [o,e,large,j]
  rw [z]
  linarith only [o,e',large,j]

def Hit (p : Board K) (B C : K ≃o K) (i : Fin 4) :=
  p.P B+p.Amax B ≤ p.S B+p.G B i ∨ p.P C+p.Amax C ≤ p.S C+p.G C i

def Block (p : Board K) (B C : K ≃o K) (i : Fin 4) :=
  ∃ F : K ≃o K, (F=B ∨ F=C) ∧ p.P F+p.Amax F < p.J F+p.G F i

lemma counter {x : Board K} (ij : OddPair i j)
    (g : x.Wide) (a : Start x B C) (b : ¬ Solved B C)
    (ok : x.Good ∨ Both B C fun F => x.Amax F = x.G F 2)
    (hit : Hit x B C i) : Block x B C j := by
  by_contra q
  have h : Both B C fun F => x.J F+x.G F j ≤ x.P F+x.Amax F :=
    fun F f => le_of_not_gt fun k => q ⟨F,f,k⟩
  apply b
  rcases ok with t|t
  · exact contest t ij (dom a) h hit
  apply wideContest g ij (dom a)
  · intro F f
    rw [←t F f]
    exact h F f
  · intro F f
    rw [←t F f]
    exact add_le_add (a F f).2 (le_max_left _ _)
  rw [←t B (.inl rfl),←t C (.inr rfl)]
  exact hit

lemma threeBlock {x : Board K}
    (g : x.Wide) (a : Start x B C) (b : ¬ Solved B C)
    (ok : x.Good ∨ Both B C fun F => x.Amax F = x.G F 2)
    (hit : Hit x B C 1 ∨ Hit x B C 3) : Block x B C 3 := by
  apply counter (i:=1) (.inl ⟨rfl,rfl⟩) g a b ok
  rcases hit with t|t
  · exact t
  obtain ⟨F,f,r⟩ := counter (j:=1) (.inr ⟨rfl,rfl⟩) g a b ok t
  have u := r.le.trans (add_le_add (a F f).1.le le_rfl)
  rcases f with rfl|rfl
  exacts [.inl u,.inr u]

lemma continueWalk (u : Bad p B C M) (w : Bool) (pos : 0 < δ)
    (bnd : Both B C fun F => δ ≤ p.S F-p.J F) (s₀ : 0 ≤ s) (t : s ≤ p.t)
    (hit : Block (move p w s) B C 3)
    (r₀ : 0 ≤ r) (size : 8*(M:K)*r = δ) :
    s+r ≤ p.t ∧ Hit (move p w (s+r)) B C 3 := by
  obtain ⟨F,f,h⟩ := hit
  have a := moveStart u.start w s₀ F f
  have sl := u.slopes F f
  have g := moveWide u.good w s₀ t
  let x := move p w s
  have cheap : 0 ≤ x.Amax F := le_trans (sub_nonneg.mpr (F.monotone g.de)) (le_max_left _ _)
  have gap : δ ≤ x.S F-x.J F := bnd F f
  change x.P F+x.Amax F < x.J F+x.G F 3 at h
  have split : x.P F + x.Amax F - x.G F 3 + δ ≤ x.S F := by
    linarith only [h,gap]
  have fit : s+r ≤ p.t := by
    have price3 : x.G F 3 ≤ M*(p.t-s) := by
      rw [←show x.b-x.a = p.t-s from g.three]
      exact (sl _ _ g.lo g.ab (g.bc.trans (g.cd.trans (g.de.trans (g.ef.trans (g.fh.trans g.hi)))))).2
    have total : δ ≤ M*(p.t-s) := by
      have d : x.S F ≤ x.P F := a.2
      linarith only [price3,cheap,d,split]
    apply le_of_not_gt
    intro q
    have mr := mul_lt_mul_of_pos_left (show p.t-s < r by linarith only [q])
      (lt_of_lt_of_le zero_lt_one u.m)
    linarith only [total,mr,size,pos]
  refine ⟨fit,?_⟩
  have step := stepBound u.good sl w s₀ (le_add_of_nonneg_right r₀) fit
  rw [add_sub_cancel_left,size] at step
  let y := move p w (s+r)
  have gg : y.P F + y.Amax F - y.G F 3 ≤ y.S F := step.trans split
  have r' := sub_le_iff_le_add.mp gg
  rcases f with rfl|rfl
  exacts [.inl r',.inr r']

lemma walk (u : Bad p B C M) (w : Bool) (pos : 0 < δ)
    (bnd : Both B C fun F => δ ≤ p.S F-p.J F)
    (track : Both B C fun F => Track p F w δ) (hit : 0 ≤ excess p B) : False := by
  let r := δ / (8*(M:K))
  have m : (0:K) < M := lt_of_lt_of_le zero_lt_one u.m
  have ep : (0:K) < 8*M := by positivity
  have rp : 0 < r := div_pos pos ep
  have size : 8*(M:K)*r = δ := mul_div_cancel₀ _ ep.ne'
  have rs : Sm δ r := selfSm.mono (by
    have e := mul_le_mul_of_nonneg_right u.m rp.le
    linarith only [e,size,rp])
  have state (n : ℕ) (t : n*r ≤ p.t) (q : Hit (move p w (n*r)) B C 1 ∨
      Hit (move p w (n*r)) B C 3) : Block (move p w (n*r)) B C 3 := by
    have l : 0 ≤ (n:K)*r := mul_nonneg (Nat.cast_nonneg _) rp.le
    apply threeBlock (moveWide u.good w l t) (moveStart u.start w l) u.bad _ q
    cases w
    · exact .inl (moveGood u.good l t)
    right
    intro F f
    exact distant u.good (u.slopes F f) (rs.mul n) l t (track F f).near ((track F f).wide rfl)
  have alive (n : ℕ) : n*r ≤ p.t ∧ Block (move p w (n*r)) B C 3 := by
    induction n with
    | zero =>
      have t : ((0:ℕ):K)*r ≤ p.t := by simpa using bv u.good
      refine ⟨t,state 0 t ?_⟩
      rw [Nat.cast_zero,zero_mul,zeroMove]
      unfold excess alt at hit
      rcases max_choice (p.G B 1) (p.G B 3) with e|e <;> rw [e] at hit
      exacts [.inl (.inl (sub_nonneg.mp hit)),.inr (.inl (sub_nonneg.mp hit))]
    | succ n ih =>
      obtain ⟨a,b⟩ := continueWalk u w pos bnd
        (mul_nonneg (Nat.cast_nonneg _) rp.le) ih.1 ih.2 rp.le size
      have e : (↑(n+1):K)*r = (n:K)*r+r := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [←e] at a b
      exact ⟨a,state _ a (.inr b)⟩
  let v := max (cap p w B) (cap p w C)
  have sv : Sm δ v :=
    (capSm (track B (.inl rfl))).mx (capSm (track C (.inr rfl))) pos.le
  obtain ⟨k,b⟩ := sv.mul M
  let n := k*8*M+1
  have e : (n:K)*r = (k:K)*δ + r := by
    dsimp [n]
    push_cast
    rw [←size]
    ring
  obtain ⟨t,F,f,a⟩ := alive n
  have h := stopBound u.good (u.slopes F f) w (track F f) (mul_nonneg (Nat.cast_nonneg _) rp.le)
    t a (u.start F f).1
  have hv : cap p w F ≤ v := by
    rcases f with rfl|rfl
    exacts [le_max_left _ _,le_max_right _ _]
  have d := h.trans ((mul_le_mul_of_nonneg_left hv m.le).trans b)
  linarith only [e,d,rp]

lemma impossible {M : ℕ} (u : Bad p B C M) (eq : p.P B = p.S B) : False := by
  obtain ⟨b,c,h⟩ := kickoff u eq
  obtain ⟨i,j,ij,fav⟩ := kickoffStrong u eq
  let δ := min (p.S B-p.J B) (p.S C-p.J C)
  have pos : 0 < δ := lt_min (sub_pos.mpr (u.start B (.inl rfl)).1)
    (sub_pos.mpr (u.start C (.inr rfl)).1)
  have bnd : Both B C fun F => δ ≤ p.S F-p.J F := by
    rintro F (rfl|rfl)
    exacts [min_le_left _ _,min_le_right _ _]
  have s : Sm δ (excess p B) := by
    rcases min_choice (p.S B-p.J B) (p.S C-p.J C) with r|r
    · have a := fav B (.inl rfl)
      exact smallExcess u pos (selfSm.mono r.ge) ij a.1 a.2
    have a := fav C (.inr rfl)
    exact u.excessBack pos.le (smallExcess u.flip pos (selfSm.mono r.ge) ij a.1 a.2)
  have t := u.flip.excessBack pos.le s
  by_cases z : Sm δ (full p B)
  · refine walk u false pos bnd ?_ h
    have y := u.flip.fullBack pos.le b z
    rintro F (rfl|rfl)
    exacts [⟨s,by simp,fun _ => z⟩,⟨t,by simp,fun _ => y⟩]
  refine walk u true pos bnd ?_ h
  have y : ¬ Sm δ (full p C) := fun r => z (u.fullBack pos.le c r)
  rintro F (rfl|rfl)
  exacts [⟨s,fun _ => z,by simp⟩,⟨t,fun _ => y,by simp⟩]
end Flags

namespace Application
open CakeThin CakeApart
variable {M : ℕ}

/-- With no shared runner-up condition, keep the longer suffix proposed
by the two rivals and choose the numbering so the first rival marked it. -/
lemma preparePair (m : (1:K) ≤ M) (slopes : Both B C fun F => Ratio (M:K) F)
    (a f h : K) (k l : Cut K)
    (o : layout a h k.1 k.2 l.1 l.2) (lo : 0 ≤ a) (hi : h ≤ 1)
    (af : a ≤ f) (fh : f ≤ h)
    (hf : f-a=1/4) (fv : h-f=1/4) (lk : price id k=1/4) (ll : price id l=1/4)
    (bb : topMain B f h k l ≤ B f-B a) (cc : topMain C f h k l ≤ C f-C a) :
    CakeBorder.Solved B C := by
  by_cases runner : B h-B f = topMain B f h k l ∨ C h-C f = topMain C f h k l
  · exact CakeBorder.prepare B C (k:=k) (l:=l) o af fh hf fv lk ll bb cc runner
  push Not at runner
  have take (F : K ≃o K) (ht : topMain F f h k l ≤ F f-F a) :
      ∃ x, a ≤ x ∧ x ≤ f ∧ F f-F x=topMain F f h k l := by
    let y := F.symm (F f-topMain F f h k l)
    have z : F y = F f-topMain F f h k l := F.apply_symm_apply _
    have pos : F h-F f ≤ topMain F f h k l := le_max_left _ _
    refine ⟨y,(F.le_iff_le).mp ?_,(F.le_iff_le).mp ?_,?_⟩ <;> linarith only [z,pos,ht,F.monotone fh]
  have sep (F : K ≃o K) (n : F h-F f ≠ topMain F f h k l) :
      F h-F f < max (price F k) (price F l) := by
    by_contra! w
    exact n (max_eq_left w).symm
  have tb := sep B runner.1
  have tc := sep C runner.2
  obtain ⟨x,ax,xf,xt⟩ := take B bb
  obtain ⟨y,ay,yf,yt⟩ := take C cc
  have solve (U V : K ≃o K) (sl : Both U V fun F => Ratio (M:K) F)
      (su : U h-U f < max (price U k) (price U l))
      (sv : V h-V f < max (price V k) (price V l))
      (z : K) (az : a ≤ z) (zf : z ≤ f) (i : U f-U z=topMain U f h k l)
      (j : topMain V f h k l ≤ V f-V z) : CakeBorder.Solved U V := by
    let t := (z-a)/4
    let b : Board K := ⟨a,a+t,a+2*t,a+3*t,z,f,h,k,l,t⟩
    have gd : b.Good := by
      refine ⟨o,lo,?_,?_,?_,?_,zf,fh,hi,?_,?_,?_,?_,hf,fv,lk,ll⟩ <;>
        dsimp only [b,t] <;> linarith only [az]
    have eq : b.P U = b.S U := i.trans (max_eq_right su.le)
    have st : Flags.Start b U V := by
      rintro F (rfl|rfl)
      · exact ⟨su,eq.ge⟩
      exact ⟨sv,(le_max_right _ _).trans j⟩
    by_contra bad
    exact Flags.impossible (M:=M) ⟨m,gd,sl,st,bad⟩ eq
  rcases le_total x y with xy|yx
  · exact solve B C slopes tb tc x ax xf xt (by linarith only [yt,C.monotone xy])
  exact reverseRivals (solve C B (Flags.swapBoth slopes) tc tb y ay yf yt
    (by linarith only [xt,B.monotone yx]))

/-- On the original equal quarters, any rival maxima can be assigned
if they occur on different quarters. -/
lemma commonTop (E : Fin 4 → K ≃o K) (dup : copy E)
    (bad : ¬ CakeBack.Solved (fun i => ⇑(E i))) :
    ∃ H, Lead (n:=2) (CakeApart.value E) H := by
  let x := CakeThin.marks (K:=K) 4
  obtain ⟨lo,hi,inc⟩ := mesh (K:=K) (N:=4) (by decide)
  obtain ⟨H,_,best⟩ := (univ : Finset (Fin 4)).exists_max_image (CakeApart.value E 0) ⟨0,mem_univ _⟩
  have eq (F : K → K) (j : Fin 4) : CakeSign.pay (n:=2) x (id : Fin 4 → Fin 4) F j =
      F (x (j.val+1)) - F (x j.val) := by
    simp [CakeSign.pay]
  have width (j : Fin 4) : CakeSign.pay (n:=2) x (id : Fin 4 → Fin 4) id j = 1/4 := by
    rw [eq]
    simp [x,CakeThin.marks]
    ring
  have dup' : ∀ j : Fin 2, ⇑(E j.succ.succ) = id := fun j => by rw [dup j]; rfl
  have rule := CakeSign.rule (n:=2) (F:=fun i => ⇑(E i)) dup' bad
  rcases rule 4 x id lo hi (fun l _ => inc l)
    (by decide) H (fun y _ z => (width z).trans_le (width y).ge) with high|low
  · refine ⟨H,?_⟩
    intro i hi j ne
    have v := high i hi j ne
    rw [eq,eq] at v
    exact v
  obtain ⟨j,hj⟩ := low 0 (.inl rfl)
  rw [eq,eq] at hj
  exact absurd hj (not_lt.mpr (best j (mem_univ _)))

lemma rightPair (E : Fin 4 → K ≃o K) (dup : copy E) (H J : Fin 4)
    (top : Lead (n:=2) (CakeApart.value E) H) (succ : H.val+1=J.val)
    (m : (1:K) ≤ M) (slopes : Both (E 0) (E 1) fun F => Ratio (M:K) F) :
    CakeBack.Solved (fun i => ⇑(E i)) := by
  have eq : (fun i => ⇑(E i)) = (![⇑(E 0),⇑(E 1),id,id] : Fin 4 → K → K) := by
    funext i y
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun f : K ≃o K => f y) (dup 0)
    exact congrArg (fun f : K ≃o K => f y) (dup 1)
  rw [eq]
  let x := CakeThin.marks (K:=K) 4
  have inc (z : ℕ) := (mesh (K:=K) (N:=4) (by decide)).2.2 z
  have width (z : ℕ) : x (z+1)-x z=1/4 := by simp [x,CakeThin.marks]; ring
  have main (U V : Fin 4) (u : U≠H) (v : V≠H) (j : J≠H)
      (ok : CakeBorder.layout (x H.val) (x (J.val+1)) (x U.val) (x (U.val+1))
        (x V.val) (x (V.val+1))) :
      CakeBorder.Solved (E 0) (E 1) := by
    have b (i : Fin 4) (hi : rival (n:=2) i) :
        max (CakeApart.value E i J) (max (CakeApart.value E i U) (CakeApart.value E i V)) ≤ CakeApart.value E i H :=
      max_le (top i hi J j).le (max_le (top i hi U u).le (top i hi V v).le)
    have b₀ := b 0 (.inl rfl)
    have b₁ := b 1 (.inr rfl)
    unfold CakeApart.value scores at b₀ b₁
    rw [succ] at b₀ b₁
    have lo : 0 ≤ x H.val := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hi : x (J.val+1) ≤ 1 := (div_le_one (by positivity : (0:K) < ((4:ℕ):K))).mpr
      (by exact_mod_cast (show J.val+1 ≤ 4 by omega))
    exact preparePair m slopes (x H.val) (x J.val) (x (J.val+1))
      (x U.val,x (U.val+1)) (x V.val,x (V.val+1)) ok lo hi
      (by rw [←succ]; exact inc _) (inc _)
      (by rw [←succ]; exact width _) (width _) (width _) (width _) b₀ b₁
  have z : x 0 = 0 := (mesh (K:=K) (N:=4) (by decide)).1
  have y : x 4 = 1 := (mesh (K:=K) (N:=4) (by decide)).2.1
  have idx : H=0 ∧ J=1 ∨ H=1 ∧ J=2 ∨ H=2 ∧ J=3 := by omega
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact main 2 3 (by decide) (by decide) (by decide)
      ⟨inc 2,inc 3,.inl ⟨z,rfl,rfl,y⟩⟩
  · exact main 0 3 (by decide) (by decide) (by decide)
      ⟨inc 0,inc 3,.inr (.inl ⟨z,rfl,rfl,y⟩)⟩
  exact main 0 1 (by decide) (by decide) (by decide)
    ⟨inc 0,inc 1,.inr (.inr (.inl ⟨z,rfl,rfl,y⟩))⟩

lemma reflectRatio (F : K ≃o K) (h : Ratio (M:K) F) : Ratio (M:K) (reflected F) := by
  intro x y x0 xy y1
  have r := h (1-y) (1-x) (by linarith) (by linarith) (by linarith)
  have d : reflected F y - reflected F x = F (1-x) - F (1-y) := by
    change (1-F (1-y))-(1-F (1-x)) = _
    ring
  rw [d]
  rwa [show (1-x)-(1-y)=y-x by ring] at r

lemma applyPair (E : Fin 4 → K ≃o K) (dup : copy E)
    (m : (1:K) ≤ M) (slopes : Both (E 0) (E 1) fun F => Ratio (M:K) F) :
    CakeBack.Solved (fun i => ⇑(E i)) := by
  by_contra bad
  obtain ⟨H,top⟩ := commonTop E dup bad
  by_cases hasNext : H.val+1<4
  · exact bad (rightPair E dup H ⟨_,hasNext⟩ top rfl m slopes)
  have last : H=3 := by exact (by decide : ∀ x : Fin 4, ¬(x.val+1<4) → x=3) H hasNext
  subst H
  let D := fun i => reflected (E i)
  have dup' : copy D := by
    intro j
    ext x
    simp [D,dup j,reflected]
  have val (i z : Fin 4) : CakeApart.value D i z = CakeApart.value E i z.rev := by
    change (1-E i (1-CakeThin.marks 4 (z.val+1))) - (1-E i (1-CakeThin.marks 4 z.val)) =
      E i (CakeThin.marks 4 (z.rev.val+1))-E i (CakeThin.marks 4 z.rev.val)
    have a : 1-CakeThin.marks (K:=K) 4 (z.val+1)=CakeThin.marks 4 z.rev.val := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    have b : 1-CakeThin.marks (K:=K) 4 z.val=CakeThin.marks 4 (z.rev.val+1) := by
      fin_cases z <;> norm_num [CakeThin.marks,Fin.rev]
    rw [a,b]; ring
  apply bad
  apply turn E
  refine rightPair D dup' 0 1 ?_ rfl m ?_
  · intro i hi j ne
    rw [val,val]
    have r : ∀ j : Fin 4, j ≠ 0 → j.rev ≠ 3 := by decide
    exact top i hi j.rev (r j ne)
  rintro F (rfl|rfl)
  · exact reflectRatio (E 0) (slopes _ (.inl rfl))
  exact reflectRatio (E 1) (slopes _ (.inr rfl))

end Application
end
end CakeLift

theorem cake_four_bounded_density_field_allocation
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C : K ≃o K) (M : ℕ)
    (fix : ∀ E : K ≃o K, E = B ∨ E = C → E 0 = 0 ∧ E 1 = 1)
    (ratio : ∀ E : K ≃o K, E = B ∨ E = C → ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
      y-x ≤ M*(E y - E x) ∧ E y - E x ≤ M*(y-x)) :
    let F : Fin 4 → K → K := ![⇑B,⇑C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then F i (x (r.val+1)) - F i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then F i (x (r.val+1)) - F i (x r.val) else 0 := by
  intro F
  have m : (1:K) ≤ M := by
    have e := (ratio B (.inl rfl) 0 1 le_rfl zero_le_one le_rfl).1
    simpa only [(fix B (.inl rfl)).1,(fix B (.inl rfl)).2,sub_zero,mul_one] using e
  let E : Fin 4 → K ≃o K := ![B,C,OrderIso.refl K,OrderIso.refl K]
  have copies : CakeApart.copy E := by intro i; fin_cases i <;> rfl
  have h := CakeLift.Application.applyPair E copies m ratio
  have e : (fun i => ⇑(E i)) = F := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h
