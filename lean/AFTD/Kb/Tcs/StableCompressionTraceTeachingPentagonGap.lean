import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.ParityStableCompressionGap
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F

/-!
# stable_compression_trace_teaching_pentagon_gap

Topic: learning   Node: a07515695449

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Take the six words given by the five edges of a pentagon and the all-ones word. A table handles teaching on each projection and two axes are shattered. On 25 indexed samples place 30 edges joining incompatible samples. At every vertex the differences from distinct neighbors are pairwise disjoint. Stability forces the certificate at one end of each edge to contain a labeled example absent from the other end, since otherwise the common intersection has to predict both. This injects the edges into the examples retained across all vertices. In the product of p blocks apply this to each block with all other samples fixed, then average by swapping a block with a fresh sample.

For every natural number p there exists a class H of functions Fin p × Fin 5 → Bool with the following properties. H has projected no-clash teaching budget p. For each natural q for which H has projected no-clash teaching budget q one has p ≤ q. For every natural k for which H has a stable learner of size k one has 6p ≤ 5k. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace PentagonGap
abbrev Axis := Fin 5
abbrev Lit := Axis × Bool
abbrev Data := Finset Lit
abbrev Shape := Fin 25
abbrev Edge := Fin 30
def row (i : Fin 6) (x : Axis) := (![3,6,12,24,17,31] i : ℕ).testBit x.val

-- Two copies of each rotation of 11.0. and 0110., then each rotation of 1111.
def pattern (s : Shape) : Data :=
  let i : Fin 5 := ⟨s.val%5,by omega⟩
  if s.val < 10 then {(i,true),(i+1,true),(i+3,false)}
  else if s.val < 20 then {(i,true),(i+1,true),(i+2,false),(i+4,false)}
  else {(i,true),(i+1,true),(i+2,true),(i+3,true)}

def ends : Edge → Shape × Shape :=
  ![(0,14),(0,11),(0,20),(5,19),(5,16),(5,23),(1,10),(1,12),(1,21),(6,15),(6,17),(6,24),(2,11),(2,13),(2,22),(7,16),(7,18),(7,20),(3,12),(3,14),(3,23),(8,17),(8,19),(8,21),(4,13),(4,10),(4,24),(9,18),(9,15),(9,22)]

def charge (j : Edge) (s : Shape) (e : Lit) : Prop :=
  (s=(ends j).1 ∧ e ∉ pattern (ends j).2) ∨ (s=(ends j).2 ∧ e ∉ pattern (ends j).1)

set_option maxRecDepth 8192 in
lemma real (s : Shape) : is_realizable_sample (Set.range row) (pattern s) := by
  have c : ∀ s : Shape, ∃ i : Fin 6, ∀ e : Lit, e∈pattern s → row i e.1=e.2 := by
    decide +kernel
  obtain ⟨i,g⟩ := c s
  exact ⟨_,⟨i,rfl⟩,g⟩

set_option maxRecDepth 8192 in
lemma conflict (j : Edge) :
    ∃ x : Axis, ∃ b : Bool, (x,b)∈pattern (ends j).1 ∧ (x,!b)∈pattern (ends j).2 := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma unique (s : Shape) (e : Lit) (u : e∈pattern s) (j k : Edge)
    (a : charge j s e) (b : charge k s e) : j=k := by
  have h : ∀ s : Shape, ∀ e : Lit,e∈pattern s → ∀ j k : Edge, charge j s e → charge k s e → j=k := by
    unfold charge
    intro s
    fin_cases s <;> decide +kernel
  exact h _ _ u _ _ a b
end PentagonGap

open Finset
namespace PentagonGap
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

def big (I : Type) : Set (I × Axis → Bool) :=
  {h | ∀ i : I, (fun a => h (i,a)) ∈ Set.range row}
abbrev Trial (I : Type) := I → Shape
abbrev Point (I : Type) := (I × Axis) × Bool
abbrev Test (I : Type) := Finset (Point I)

lemma resample (i : I) (g : Trial I → ℕ) :
    (∑ q : Trial I, ∑ s, g (Function.update q i s)) = 25 * ∑ q : Trial I,g q := by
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
    (w : ∀ q i,30 ≤ ∑ s,cost (Function.update q i s) i) :
    30 * Fintype.card I ≤ 25*k := by
  have d (i : I) : Fintype.card (Trial I) * 30 ≤ 25 * ∑ q : Trial I,cost q i := by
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

def piece (C : Test I) (i : I) := C.filter (fun a => a.1.1=i)

lemma local_cost (q : Trial I) (i : I) (A : Test I → I × Axis → Bool) (C : Trial I → Test I)
    (c : ∀ r,C r⊆test r)
    (a : ∀ r,∀ e∈test r,A (test r) e.1=e.2)
    (stable : ∀ r R,C r ⊆ R → R ⊆ test r → A R = A (test r)) :
    30 ≤ ∑ s,(piece (C (Function.update q i s)) i).card := by
  let r (s : Shape) := Function.update q i s
  let D (s : Shape) := piece (C (r s)) i
  have pay (j : Edge) : ∃ s, ∃ e∈D s,charge j s (e.1.2,e.2) := by
    let u := (ends j).1
    let v := (ends j).2
    by_contra! h
    have sub (s t : Shape) (o : (s=u ∧ t=v) ∨ (s=v ∧ t=u)) : C (r s) ⊆ test (r t) := by
      intro e m
      apply mem_test.mpr
      by_cases w : e.1.1=i
      · rw [w]
        change (e.1.2,e.2) ∈ pattern (Function.update q i t i)
        rw [Function.update_self]
        by_contra k
        refine h s e (mem_filter.mpr ⟨m,w⟩) ?_
        rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,k⟩
        exact Or.inr ⟨rfl,k⟩
      simpa [r,Function.update_of_ne w] using mem_test.mp (c _ m)
    have eq : A (test (r u))=A (test (r v)) :=
      (stable (r u) _ (subset_inter (c _) (sub u v (Or.inl ⟨rfl,rfl⟩))) inter_subset_left).symm.trans
        (stable (r v) _ (subset_inter (sub v u (Or.inr ⟨rfl,rfl⟩)) (c _)) inter_subset_right)
    obtain ⟨x,b,t,w⟩ := conflict j
    have f := a (r u) ((i,x),b) (mem_test.mpr (by simpa [r,u] using t))
    have g := a (r v) ((i,x),!b) (mem_test.mpr (by simpa [r,v] using w))
    rw [eq] at f
    have z : b=(!b) := f.symm.trans g
    cases b <;> contradiction
  choose s e m d using pay
  let F : Edge → Σ _ : Shape, Point I := fun j => ⟨s j,e j⟩
  have inj : Function.Injective F := by
    intro j k y
    have u : s j=s k := congrArg Sigma.fst y
    have v : e j=e k := congrArg (fun x : Σ _ : Shape,Point I => x.2) y
    have l := mem_filter.mp (m j)
    have t : (e j).1.1=i := l.2
    have b : ((e j).1.2,(e j).2)∈pattern (s j) := by
      simpa [t,r] using mem_test.mp (c _ l.1)
    exact unique _ _ b _ _ (d j) (by rw [u,v];exact d k)
  have z : (univ : Finset Edge).card ≤ (univ.sigma D).card :=
    card_le_card_of_injOn F (fun j _ => mem_sigma.mpr ⟨mem_univ _,m j⟩) inj.injOn
  rw [card_sigma,card_univ,Fintype.card_fin] at z
  exact z

lemma product_lower (I : Type) [Fintype I] (k : ℕ)
    (h : has_stable_sample_compression (big I) k) : 6*Fintype.card I ≤ 5*k := by
  obtain ⟨A,a⟩ := h
  have t (q : Trial I) := (a _ (legal q)).2
  choose C c b r using t
  suffices 30*Fintype.card I ≤ 25*k by omega
  refine average (fun q i => (piece (C q) i).card) k ?_ ?_
  · intro q
    have e := card_eq_sum_card_fiberwise (s:=C q) (t:=univ) (f:=fun x => x.1.1)
      (fun _ _ => mem_univ _)
    exact e.ge.trans (b q)
  exact fun q i => local_cost q i A C c (fun j => (a _ (legal j)).1) r
end
end PentagonGap

open Finset
namespace PentagonGap
variable {I : Type} [Fintype I]

def table (a b c d e : Bool) : Fin 6 → Axis :=
  if e then
    if d then
      if c then
        if b then
          if a then
            ![0,1,2,0,1,4]
          else ![1,2,1,2,3,3]
        else if a then
            ![0,3,4,0,4,2]
          else ![2,3,4,3,4,2]
      else if b then
          if a then
            ![0,1,4,0,1,3]
          else ![1,1,4,1,3,3]
        else if a then
            ![0,3,4,0,4,3]
          else ![3,3,4,3,4,3]
    else if c then
        if b then
          if a then
            ![0,1,2,0,1,4]
          else ![1,2,1,2,2,4]
        else if a then
            ![0,4,4,0,4,2]
          else ![2,4,4,4,4,2]
      else if b then
          if a then
            ![0,1,4,0,1,4]
          else ![1,1,4,1,1,4]
        else if a then
            ![0,4,4,0,4,4]
          else ![4,4,4,4,4,4]
  else if d then
      if c then
        if b then
          if a then
            ![1,0,1,2,0,2]
          else ![1,2,1,2,3,3]
        else if a then
            ![0,3,0,2,0,2]
          else ![2,3,2,3,2,2]
      else if b then
          if a then
            ![0,1,0,0,1,3]
          else ![1,1,1,1,3,3]
        else if a then
            ![0,3,0,0,0,3]
          else ![3,3,3,3,3,3]
    else if c then
        if b then
          if a then
            ![1,0,1,2,0,2]
          else ![1,2,1,2,2,2]
        else if a then
            ![0,0,0,2,0,2]
          else ![2,2,2,2,2,2]
      else if b then
          if a then
            ![0,1,0,0,1,0]
          else ![1,1,1,1,1,1]
        else if a then
            ![0,0,0,0,0,0]
          else ![0,0,0,0,0,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma teaching (p : Axis → Bool) :
    ∃ t : Fin 6 → Axis, ∀ i j x, p x=true → row i x≠row j x →
      ∃ y, (y=t i ∨ y=t j) ∧ p y=true ∧ row i y≠row j y := by
  have h : ∀ a b c d e : Bool, ∀ i j x, (![a,b,c,d,e] : Axis → Bool) x=true → row i x≠row j x →
      ∃ y, (y=table a b c d e i ∨ y=table a b c d e j) ∧
        (![a,b,c,d,e] : Axis → Bool) y=true ∧ row i y≠row j y := by decide +kernel
  have e : p= ![p 0,p 1,p 2,p 3,p 4] := by funext i;fin_cases i <;> rfl
  rw [e]
  exact ⟨_,h _ _ _ _ _⟩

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
  let U := (univ : Finset I) ×ˢ ({0,1} : Finset Axis)
  have e : ∀ a b : Bool, ∃ j,row j 0=a ∧ row j 1=b := by decide +kernel
  have all (g : U → Bool) : g ∈ U.restrict '' big I := by
    have y (i : I) := e (g ⟨(i,0),by simp [U]⟩) (g ⟨(i,1),by simp [U]⟩)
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
end PentagonGap

theorem stable_compression_trace_teaching_pentagon_gap (p : ℕ) :
    ∃ H : Set (Fin p × Fin 5 → Bool), has_trace_no_clash_teaching H p ∧
      (∀ q,has_trace_no_clash_teaching H q → p ≤ q) ∧
      ∀ k,has_stable_sample_compression H k → 6*p ≤ 5*k := by
  refine ⟨PentagonGap.big (Fin p),?_,?_,?_⟩
  · simpa using PentagonGap.product_teach (Fin p)
  · intro q h
    simpa using PentagonGap.product_exact q h
  intro k h
  simpa using PentagonGap.product_lower (Fin p) k h
