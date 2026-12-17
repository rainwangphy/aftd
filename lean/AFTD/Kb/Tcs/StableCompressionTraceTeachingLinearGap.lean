import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.ParityStableCompressionGap
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Bit

/-!
# stable_compression_trace_teaching_linear_gap

Topic: learning   Node: 13ffb3c83d56

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Take all words having exactly two ones in each of p disjoint four-coordinate blocks. Search for lower bounds by assigning payments to restrictions that a certificate makes predict its whole sample. The optimal small witness found uses six equally likely tests per block. Choose a directed edge of a triangle, label its tail true and its head false, and independently label the fourth axis. Keeping no edge label requires guessing which of three pairwise incompatible edges was used from the extra bit and the other blocks. Dropping the bit requires guessing it from the edge and the other blocks. At most five of these twelve guesses succeed, so a block costs at least seven labels over the six tests. Swap one block and a fresh test to average across the product. Give explicit teaching maps on each projection of one block and combine them. A shattered pair per block gives the opposite teaching inequality.

For every natural number p there exists a binary class H on Fin p × Fin 4 with the following properties. H has projected no-clash teaching budget p. For every natural q for which H has projected no-clash teaching budget q one has p ≤ q. For every natural k for which H has a stable learner of size k one has 7p ≤ 6k. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace LayerGap
abbrev Axis := Fin 4
abbrev Word := Axis → Bool
abbrev Lit := Axis × Bool
abbrev Data := Finset Lit
abbrev Predictor := Data → Word
abbrev Shape := Fin 3 × Bool

-- All words of Hamming weight two on four coordinates.
def row (i : Fin 6) (x : Axis) := (![3,5,6,9,10,12] i : ℕ).testBit x.val

-- The three directed edges of a triangle are pairwise inconsistent.
def edge (j : Fin 3) : Data :=
  {(![0,1,2] j,true),(![1,2,0] j,false)}
def bit (b : Bool) : Data := {(3,b)}
def pattern (s : Shape) := edge s.1 ∪ bit s.2

set_option maxRecDepth 4096 in
lemma real (s : Shape) : is_realizable_sample (Set.range row) (pattern s) := by
  have c : ∀ s : Shape, ∃ i : Fin 6, ∀ e : Lit, e∈pattern s → row i e.1=e.2 := by
    decide +kernel
  obtain ⟨i,g⟩ := c s
  exact ⟨_,⟨i,rfl⟩,g⟩

open scoped Classical

def canGuess (P : Predictor) (S T : Data) := ∀ e∈T,P S e.1=e.2
noncomputable def saved (P : Predictor) (s : Shape) : ℕ :=
  (if canGuess P (bit s.2) (edge s.1) then 1 else 0) +
    (if canGuess P (edge s.1) (bit s.2) then 1 else 0)

lemma one_guess {J : Type} [Fintype J] (P : Predictor) (S : Data) (T : J → Data)
    (c : ∀ i j, i≠j → ∃ y : Axis, ((y,true)∈T i ∧ (y,false)∈T j) ∨
      ((y,false)∈T i ∧ (y,true)∈T j)) :
    (∑ i, if canGuess P S (T i) then 1 else 0 : ℕ) ≤ 1 := by
  classical
  rw [←card_filter,card_le_one_iff]
  intro i j u v
  have a := (mem_filter.mp u).2
  have b := (mem_filter.mp v).2
  by_contra h
  obtain ⟨y,⟨f,g⟩|⟨f,g⟩⟩ := c i j h
  · exact (Ne.symm Bool.false_ne_true) ((a (y,true) f).symm.trans (b (y,false) g))
  exact Bool.false_ne_true ((a (y,false) f).symm.trans (b (y,true) g))

lemma total (P : Predictor) : ∑ s : Shape,saved P s ≤ 5 := by
  classical
  have a (b : Bool) := one_guess P (bit b) edge (by decide +kernel)
  have d (j : Fin 3) := one_guess P (edge j) bit (by decide +kernel)
  have u := sum_le_sum (s:=univ) (fun b _ => a b)
  have v := sum_le_sum (s:=univ) (fun j _ => d j)
  rw [sum_comm] at u
  rw [Fintype.sum_prod_type]
  unfold saved
  simp only [sum_add_distrib]
  exact (Nat.add_le_add u v).trans (by simp)
end LayerGap

open Finset
namespace LayerGap
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

def big (I : Type) : Set (I × Axis → Bool) :=
  {h | ∀ i : I, (fun a => h (i,a)) ∈ Set.range row}
abbrev Trial (I : Type) := I → Shape
abbrev Point (I : Type) := (I × Axis) × Bool
abbrev Test (I : Type) := Finset (Point I)

lemma resample (i : I) (g : Trial I → ℕ) :
    (∑ q : Trial I, ∑ s, g (Function.update q i s)) = 6 * ∑ q : Trial I,g q := by
  let f := fun w : Trial I × Shape => (Function.update w.1 i w.2,w.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨q,s⟩
    simp [f]
  let e := Function.Involutive.toPerm f inv
  calc
    _ = ∑ w : Trial I × Shape,g (Function.update w.1 i w.2) := by rw [Fintype.sum_prod_type]
    _ = ∑ w : Trial I × Shape,g w.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type,Shape,mul_sum]

lemma average (cost : Trial I → I → ℕ) (k : ℕ)
    (b : ∀ q, ∑ i,cost q i ≤ k)
    (w : ∀ q i,7 ≤ ∑ s,cost (Function.update q i s) i) :
    7 * Fintype.card I ≤ 6*k := by
  have d (i : I) : Fintype.card (Trial I) * 7 ≤ 6 * ∑ q : Trial I,cost q i := by
    rw [←resample i (fun q => cost q i)]
    simpa using sum_le_sum (s:=univ) (fun q _ => w q i)
  have u := sum_le_sum (s:=univ) (fun i _ => d i)
  rw [←mul_sum,←mul_sum,sum_comm] at u
  simp only [sum_const,card_univ,smul_eq_mul] at u
  have t : (∑ q : Trial I,∑ i,cost q i) ≤ Fintype.card (Trial I)*k := by
    simpa using sum_le_sum (s:=univ) (fun q _ => b q)
  have l := u.trans (Nat.mul_le_mul_left _ t)
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card (Trial I) by
    have : Nonempty (Trial I) := ⟨fun _ => 0⟩
    exact Fintype.card_pos)
  nlinarith only [l]

def test (q : Trial I) : Test I :=
  univ.filter (fun e => (e.1.2,e.2) ∈ pattern (q e.1.1))

@[simp] lemma mem_test {q : Trial I} {e : Point I} :
    e∈test q ↔ (e.1.2,e.2)∈pattern (q e.1.1) := by simp [test]

lemma legal (q : Trial I) : is_realizable_sample (big I) (test q) := by
  have d (i : I) : ∃ h∈Set.range row,∀ e∈pattern (q i),h e.1=e.2 := real _
  choose h m b using d
  exact ⟨fun x => h x.1 x.2,m,fun e he => b e.1.1 (e.1.2,e.2) (mem_test.mp he)⟩

def replace (q : Trial I) (i : I) (S : Data) : Test I :=
  univ.filter (fun a => if a.1.1=i then (a.1.2,a.2)∈S else (a.1.2,a.2)∈pattern (q a.1.1))

def piece (C : Test I) (i : I) := C.filter (fun a => a.1.1=i)

def localPred (A : Test I → I × Axis → Bool) (q : Trial I) (i : I) : Predictor :=
  fun S x => A (replace q i S) (i,x)

lemma retain {A : Test I → I × Axis → Bool} {C : Test I}
    {q : Trial I} {i : I} {s : Shape}
    (c : C⊆test (Function.update q i s))
    (p : ∀ e∈test (Function.update q i s),A (test (Function.update q i s)) e.1=e.2)
    (a : ∀ R,C⊆R → R⊆test (Function.update q i s) → A R=A (test (Function.update q i s)))
    (S T : Data) (u : S⊆pattern s) (v : T⊆pattern s)
    (d : ∀ a∈piece C i, (a.1.2,a.2)∈S) :
    canGuess (localPred A q i) S T := by
  have l : C ⊆ replace q i S := by
    intro b t
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    split
    · exact d b (mem_filter.mpr ⟨t,by assumption⟩)
    next n => simpa [Function.update_of_ne n] using (mem_test.mp (c t))
  have r : replace q i S ⊆ test (Function.update q i s) := by
    intro b t
    have h := (mem_filter.mp t).2
    apply mem_test.mpr
    by_cases w : b.1.1=i
    · rw [if_pos w] at h
      rw [w,Function.update_self]
      exact u h
    rw [Function.update_of_ne w]
    rwa [if_neg w] at h
  intro y m
  unfold localPred
  rw [a _ l r]
  exact p ((i,y.1),y.2) (by simpa using v m)

lemma pointwise {A : Test I → I × Axis → Bool} {C : Test I}
    {q : Trial I} {i : I} {s : Shape}
    (c : C⊆test (Function.update q i s))
    (p : ∀ e∈test (Function.update q i s),A (test (Function.update q i s)) e.1=e.2)
    (a : ∀ R,C⊆R → R⊆test (Function.update q i s) → A R=A (test (Function.update q i s))) :
    2 ≤ (piece C i).card + saved (localPred A q i) s := by
  have l : edge s.1 ⊆ pattern s := subset_union_left
  have r : bit s.2 ⊆ pattern s := subset_union_right
  by_cases h : (piece C i).card=0
  · have a₁ := retain c p a _ _ r l (by rw [card_eq_zero.mp h];simp)
    have a₂ := retain c p a _ _ l r (by rw [card_eq_zero.mp h];simp)
    rw [saved,if_pos a₁,if_pos a₂]
    omega
  by_cases k : (piece C i).card=1
  · obtain ⟨b,t⟩ := card_eq_one.mp k
    have m : b∈piece C i := by rw [t];simp
    obtain ⟨v,e⟩ := mem_filter.mp m
    have u : (b.1.2,b.2)∈pattern s := by simpa [e] using mem_test.mp (c v)
    rcases mem_union.mp u with f|f
    · have a₂ := retain c p a _ _ l r (by rw [t];simpa using f)
      rw [saved,if_pos a₂]
      omega
    have a₁ := retain c p a _ _ r l (by rw [t];simpa using f)
    rw [saved,if_pos a₁]
    omega
  omega

lemma product_lower (I : Type) [Fintype I] (k : ℕ)
    (h : has_stable_sample_compression (big I) k) : 7*Fintype.card I ≤ 6*k := by
  obtain ⟨A,a⟩ := h
  have t (q : Trial I) := (a _ (legal q)).2
  choose C c b r using t
  refine average (fun q i => (piece (C q) i).card) k ?_ ?_
  · intro q
    have e := card_eq_sum_card_fiberwise (s:=C q) (t:=univ) (f:=fun x => x.1.1)
      (fun _ _ => mem_univ _)
    exact e.ge.trans (b q)
  intro q i
  have t (s : Shape) := pointwise (q:=q) (s:=s) (i:=i) (A:=A)
    (c _) (a _ (legal _)).1 (r _)
  have h := sum_le_sum (s:=univ) (fun s _ => t s)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  have n : Fintype.card Shape=6 := by simp [Shape]
  have e := total (localPred A q i)
  omega
end
end LayerGap

open Finset
namespace LayerGap
variable {I : Type} [Fintype I]

def table (a b c d : Bool) : Fin 6 → Axis :=
  if d then
    if c then
      if b then ![3,1,2,2,1,3]
      else if a then ![3,2,0,0,2,3] else ![3,2,2,2,2,3]
    else if b then
      if a then ![1,3,0,0,3,1] else ![1,3,1,1,3,1]
    else if a then ![0,0,3,3,0,0] else ![3,3,3,3,3,3]
  else if c then
    if b then
      if a then ![1,0,2,2,0,1] else ![1,1,2,2,1,1]
    else if a then ![0,2,0,0,2,0] else ![2,2,2,2,2,2]
  else if b then
    if a then ![1,0,0,0,0,1] else ![1,1,1,1,1,1]
  else ![0,0,0,0,0,0]

set_option maxRecDepth 4096 in
lemma teaching (p : Axis → Bool) :
    ∃ t : Fin 6 → Axis, ∀ i j x, p x=true → row i x≠row j x →
      ∃ y, (y=t i ∨ y=t j) ∧ p y=true ∧ row i y≠row j y := by
  have h : ∀ a b c d : Bool, ∀ i j x, (![a,b,c,d] : Axis → Bool) x=true → row i x≠row j x →
      ∃ y, (y=table a b c d i ∨ y=table a b c d j) ∧
        (![a,b,c,d] : Axis → Bool) y=true ∧ row i y≠row j y := by decide +kernel
  have e : p= ![p 0,p 1,p 2,p 3] := by funext i;fin_cases i <;> rfl
  rw [e]
  exact ⟨_,h _ _ _ _⟩

lemma product_teach (I : Type) [Fintype I] :
    has_trace_no_clash_teaching (big I) (Fintype.card I) := by
  classical
  intro U
  have r (g : U → Bool) : ∃ z : I → Fin 6, g ∈ U.restrict '' big I →
      ∀ i x (m : (i,x)∈U),row (z i) x = g ⟨(i,x),m⟩ := by
    by_cases q : g∈U.restrict '' big I
    · obtain ⟨h,a,rfl⟩ := q
      have c (i : I) : ∃ j,row j=(fun x => h (i,x)) := a i
      choose z d using c
      exact ⟨z,fun _ i x _ => congrFun (d i) x⟩
    exact ⟨fun _ => 0,fun a => (q a).elim⟩
  choose z w using r
  have c (i : I) := teaching (fun x => decide ((i,x)∈U))
  choose t b using c
  let chosen (g : U → Bool) (i : I) := (i,t i (z g i))
  let ok (g : U → Bool) := univ.filter (fun i => chosen g i ∈ U)
  let f (g : U → Bool) (i : ok g) : U := ⟨chosen g i.val,(mem_filter.mp i.property).2⟩
  refine ⟨fun g => univ.image (f g),?_,?_⟩
  · intro g _
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    exact (card_le_card (filter_subset _ _)).trans (le_of_eq card_univ)
  intro g hg h hh n
  obtain ⟨⟨⟨i,x⟩,m⟩,d⟩ := Function.ne_iff.mp n
  have l : row (z g i) x ≠ row (z h i) x := by
    rw [w g hg i x m,w h hh i x m];exact d
  obtain ⟨y,u,v,k⟩ := b i _ _ x (decide_eq_true m) l
  have e := of_decide_eq_true v
  refine ⟨⟨(i,y),e⟩,?_,?_⟩
  · have p (a : U → Bool) (q : y=t i (z a i)) : (⟨(i,y),e⟩ : U) ∈ univ.image (f a) := by
      have m : i∈ok a := mem_filter.mpr ⟨mem_univ _,by simpa [chosen,q] using e⟩
      exact mem_image.mpr ⟨⟨i,m⟩,mem_univ _,Subtype.ext (Prod.ext rfl q.symm)⟩
    exact u.imp (p g) (p h)
  rw [←w g hg i y e,←w h hh i y e]
  exact k

lemma product_exact (q : ℕ) (u : has_trace_no_clash_teaching (big I) q) :
    Fintype.card I ≤ q := by
  classical
  let U := (univ : Finset I) ×ˢ ({0,2} : Finset Axis)
  have e : ∀ a b : Bool, ∃ j,row j 0=a ∧ row j 2=b := by decide +kernel
  have all (g : U → Bool) : g ∈ U.restrict '' big I := by
    have y (i : I) := e (g ⟨(i,0),by simp [U]⟩) (g ⟨(i,2),by simp [U]⟩)
    choose z w using y
    refine ⟨fun a => row (z a.1) a.2,fun i => ⟨z i,rfl⟩,?_⟩
    funext a
    rcases a with ⟨⟨i,x⟩,m⟩
    simp [U] at m
    rcases m with rfl|rfl
    · exact (w i).1
    exact (w i).2
  obtain ⟨T,t,d⟩ := u U
  have l := StablePuncture.fullTeaching T (fun g => t _ (all g)) (fun g h => d g (all g) h (all h))
  have size : Fintype.card U = Fintype.card I * 2 := by rw [Fintype.card_coe];simp [U]
  rw [size] at l
  omega
end LayerGap

theorem stable_compression_trace_teaching_linear_gap (p : ℕ) :
    ∃ H : Set (Fin p × Fin 4 → Bool), has_trace_no_clash_teaching H p ∧
      (∀ q,has_trace_no_clash_teaching H q → p ≤ q) ∧
      ∀ k,has_stable_sample_compression H k → 7*p ≤ 6*k := by
  refine ⟨LayerGap.big (Fin p),?_,?_,?_⟩
  · simpa using LayerGap.product_teach (Fin p)
  · intro q h
    simpa using LayerGap.product_exact q h
  intro k h
  simpa using LayerGap.product_lower (Fin p) k h
