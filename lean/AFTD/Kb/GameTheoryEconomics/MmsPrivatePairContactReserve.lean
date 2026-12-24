import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPinCore
import AFTD.Kb.GameTheoryEconomics.MmsPinFill
import AFTD.Kb.GameTheoryEconomics.MmsPinTwoTests

/-!
# mms_private_pair_contact_reserve

Topic: fair_division   Node: a6520e920043

Provenance: original. Related work: OP-4106 IN-2718. Preselection for arbitrary numbers of fixed agents, motivated by arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms/session8.md. Compare mms_private_reserve and mms_private_fan_obstruction.

Let k fixed finite classes with monotone self-dual rules each have a win contained in its class and disjoint from all other fixed classes and be colored with two colors, classes of the same color disjoint. There is a nonempty finite family of at least k alternatives, each with a monotone self-dual rule on its own private set (disjoint from all fixed classes) plus a set that can meet only a designated pair of fixed classes of opposite colors and misses every fixed private win. Each alternative wins on its private set. Each added set has a designated pair even if one contact is empty. The added sets are pairwise disjoint and each misses its own private set. There is an alternative chosen before any tests such that for every family of at least k+2 disjoint finite tests, two allocations of pairwise disjoint wins for the k fixed rules and this same alternative have occupied unions with disjoint traces on some test. The private sets of different alternatives may overlap.
-/

set_option maxHeartbeats 1800000
namespace MmsPins
open Finset
open scoped Classical
noncomputable section

variable {ι β α τ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ]

structure Board (ι β α : Type) [DecidableEq α] [Fintype ι] where
  C : ι → Finset α
  P : ι → Finset α
  W : ι → Finset α → Prop
  c : ι → Bool
  p : β → Finset α
  ends : β → Finset ι
  Q : β → Finset α
  Z : β → Finset α → Prop
  dual : ∀ x, mms_self_dual (C x) (W x)
  own : ∀ x, P x ⊆ C x ∧ W x (P x)
  apart : Pairwise fun x y => Disjoint (P x) (C y)
  paint : ∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)
  sep : Pairwise fun e f => Disjoint (p e) (p f)
  stay : ∀ e x, Disjoint (p e) (P x)
  pq : ∀ e, Disjoint (p e) (Q e)
  free : ∀ e x, Disjoint (Q e) (C x)
  guest : ∀ e, mms_self_dual (p e ∪ Q e) (Z e)
  ready : ∀ e, Z e (Q e)

variable (B : Board ι β α)

structure Sparse (B : Board ι β α) : Prop where
  pair : ∀ e, (B.ends e).card = 2
  across : ∀ e x y, x ∈ B.ends e → y ∈ B.ends e → B.c x = B.c y → x = y
  restrict : ∀ e x, x ∉ B.ends e → Disjoint (B.p e) (B.C x)

def works (e : β) (D : τ → Finset α) :=
  ∃ (j : τ) (S T : Option ι → Finset α),
    (∀ x, B.W x (S (some x)) ∧ B.W x (T (some x))) ∧ B.Z e (S none) ∧ B.Z e (T none) ∧
    (Pairwise fun x y => Disjoint (S x) (S y)) ∧
    (Pairwise fun x y => Disjoint (T x) (T y)) ∧
    Disjoint ((univ.biUnion S) ∩ D j) (univ.biUnion T)

def choices (W : Finset α → Prop) (U H D : Finset α) (c : Bool) :=
  ∃ S : Bool → Finset α, (∀ b, W (S b)) ∧ (∀ b, S b ⊆ U) ∧
    (∀ b, b ≠ c → S b ⊆ H) ∧ S false ∩ D ⊆ H ∧ Disjoint (S false ∩ D) (S true)

lemma single {W : Finset α → Prop} {U H D S : Finset α} {c : Bool}
    (p : W H) (q : W S) (a : H ⊆ U) (b : S ⊆ U)
    (r : Disjoint (S ∩ D) H) (s : c = false → Disjoint S D) : choices W U H D c := by
  refine ⟨fun i => if i = c then S else H,?_,?_,?_,?_,?_⟩
  · intro i
    dsimp only
    split <;> assumption
  · intro i
    dsimp only
    split <;> assumption
  · intro i n
    simp [n]
  · cases c
    · have d := s rfl
      simp only [subset_iff,mem_inter,disjoint_left,↓reduceIte] at d ⊢
      grind
    simp
  cases c <;> simp [disjoint_left] at r ⊢ <;> grind

lemma plain {W : Finset α → Prop} {U P D : Finset α} (c : Bool)
    (p : W P) (m : P ⊆ U) (q : W (U \ D)) : choices W U P D c :=
  single p q m sdiff_subset (by simp [disjoint_left]) (fun _ => sdiff_disjoint)

omit [DecidableEq β] [DecidableEq τ] [Fintype τ] in
lemma finish {e : β} {D : τ → Finset α} (j : τ)
    (U H : ι → Finset α) (c : ι → Bool) (A : Finset α) (b : Bool)
    (fix : ∀ x, choices (B.W x) (U x) (H x) (D j) (c x))
    (extra : choices (B.Z e) A (B.Q e) (D j) b)
    (pri : Pairwise fun x y => Disjoint (H x) (U y))
    (old : ∀ x y, x ≠ y → c x = c y → Disjoint (U x) (U y))
    (clean : ∀ x, Disjoint (H x) A)
    (out : ∀ x, U x ⊆ B.C x)
    (side : ∀ x, c x = b → Disjoint (U x) A) : works B e D := by
  let V : Option ι → Finset α := fun i => Option.elim i A U
  let G : Option ι → Finset α := fun i => Option.elim i (B.Q e) H
  let t : Option ι → Bool := fun i => Option.elim i b c
  let W : Option ι → Finset α → Prop := fun i => Option.elim i (B.Z e) B.W
  have valid : ∀ i, choices (W i) (V i) (G i) (D j) (t i) := by
    rintro (_|x)
    · exact extra
    exact fix x
  have sep : Pairwise fun x y => Disjoint (G x) (V y) := by
    rintro (_|x) (_|y) n
    · exact (n rfl).elim
    · exact (B.free e y).mono_right (out y)
    · exact clean x
    exact pri (show x ≠ y from fun k => n (congrArg some k))
  have same : ∀ x y, x ≠ y → t x = t y → Disjoint (V x) (V y) := by
    rintro (_|x) (_|y) n w
    · exact (n rfl).elim
    · exact (side y w.symm).symm
    · exact side x w
    exact old x y (fun k => n (congrArg some k)) w
  unfold choices at valid
  choose S p q r s u using valid
  have dis (i : Bool) : Pairwise fun x y => Disjoint (S x i) (S y i) := by
    intro x y n
    by_cases a : i = t x
    · by_cases z : i = t y
      · exact (same x y n (a.symm.trans z)).mono (q _ _) (q _ _)
      exact ((sep n.symm).mono (r y i z) (q x i)).symm
    exact (sep n).mono (r x i a) (q y i)
  refine ⟨j,fun i => S i false,fun i => S i true,fun x => ⟨p (some x) _,p (some x) _⟩,
    p none _,p none _,dis false,dis true,?_⟩
  apply disjoint_left.mpr
  intro v l k
  obtain ⟨w,m⟩ := mem_inter.mp l
  obtain ⟨x,_,a⟩ := mem_biUnion.mp w
  obtain ⟨y,_,d⟩ := mem_biUnion.mp k
  by_cases n : x = y
  · subst y
    exact disjoint_left.mp (u x) (mem_inter.mpr ⟨a,m⟩) d
  exact disjoint_left.mp (sep n) (s x (mem_inter.mpr ⟨a,m⟩)) (q y _ d)

variable {B} {e : β} {D : τ → Finset α}
variable {x : ι}

lemma reduce {C S : Finset α} {W : Finset α → Prop} (h : mms_self_dual C W)
    (q : ¬ W S) : W (C \ S) := not_not.mp (mt (h.2 _).mpr q)

omit [Fintype τ] in
lemma uniqueLoss {C : Finset α} {W : Finset α → Prop} (h : mms_self_dual C W)
    (d : Pairwise fun i j => Disjoint (D i) (D j))
    {i j : τ} (p : ¬ W (C \ D i)) (q : ¬ W (C \ D j)) : i = j := by
  by_contra n
  apply ((h.2 _).mp ((h.2 _).mpr p))
  apply h.1 _ _ _ ((mms_self_dual_local h _).mpr ((h.2 _).mpr q))
  have a := d n
  simp only [disjoint_left,subset_iff,mem_inter,mem_sdiff] at a ⊢
  grind

omit [DecidableEq ι] [Fintype ι] in
lemma leave (V : Finset ι) (bad : ι → τ → Prop)
    (h : ∀ x ∈ V, ∀ i j, bad x i → bad x j → i = j) :
    ∃ T : Finset τ, T.card ≤ V.card ∧ ∀ j ∉ T, ∀ x ∈ V, ¬ bad x j := by
  classical
  let U := V.filter fun x => ∃ j, bad x j
  let f : U → τ := fun x => Classical.choose (mem_filter.mp x.property).2
  refine ⟨univ.image f, card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_coe]
    exact card_filter_le ..
  intro j a x m b
  let y : U := ⟨x,mem_filter.mpr ⟨m,⟨j,b⟩⟩⟩
  have p : bad x (f y) := Classical.choose_spec (mem_filter.mp y.property).2
  exact a (mem_image.mpr ⟨y,mem_univ _,h x m _ _ p b⟩)

omit [DecidableEq ι] in
lemma pick (size : Fintype.card ι + 2 ≤ Fintype.card τ) (bad : Option ι → τ → Prop)
    (h : ∀ x, ∀ i j, bad x i → bad x j → i = j) :
    ∃ j, ∀ x, ¬ bad x j := by
  obtain ⟨T,c,t⟩ := leave univ bad (fun x _ => h x)
  have lt : T.card < (univ : Finset τ).card := by
    simp only [card_univ,Fintype.card_option] at c ⊢
    omega
  obtain ⟨j,_,m⟩ := not_subset.mp (show ¬ univ ⊆ T from fun a => lt.not_ge (card_le_card a))
  exact ⟨j,fun x => t j m x (mem_univ _)⟩

def hot (V : Finset α → Prop) (H P : Finset α) (E : τ → Finset α) :=
  ∃ i j, i ≠ j ∧ V (H ∪ (P ∩ E i)) ∧ V (H ∪ (P ∩ E j))

omit [Fintype τ] in
lemma hot.next {V : Finset α → Prop} {H P : Finset α} {E : τ → Finset α}
    (w : hot V H P E) (k : τ) : ∃ i, i ≠ k ∧ V (H ∪ (P ∩ E i)) := by
  obtain ⟨i,j,n,p,q⟩ := w
  by_cases m : i = k
  · exact ⟨j,m ▸ n.symm,q⟩
  exact ⟨i,m,p⟩

lemma activate (ch : Sparse B) (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (d : Pairwise fun i j => Disjoint (D i) (D j))
    (bad : ¬ works B e D) (mem : x ∈ B.ends e) (H : Finset α)
    (no : ¬ hot (B.W x) (B.p e \ H) (B.P x) D) :
    hot (B.Z e) (B.p e ∩ H) (B.Q e) D := by
  by_contra noZ
  let U (y : ι) := if y = x then B.C y \ (B.p e \ H) else B.C y
  let t (y : ι) := decide (B.c y = B.c x)
  let fail : Option ι → τ → Prop
    | none, j => B.Z e ((B.p e ∩ H) ∪ (B.Q e ∩ D j))
    | some y, j => if y = x then B.W x ((B.p e \ H) ∪ (B.P x ∩ D j))
                   else ¬ B.W y (B.C y \ D j)
  have uniq : ∀ y, ∀ i j, fail y i → fail y j → i = j := by
    rintro (_|y) i j p q
    · exact Classical.byContradiction (fun n => noZ ⟨i,j,n,p,q⟩)
    by_cases z : y = x
    · simp only [fail,if_pos z] at p q
      exact Classical.byContradiction (fun n => no ⟨i,j,n,p,q⟩)
    simp only [fail,if_neg z] at p q
    exact uniqueLoss (B.dual y) d p q
  obtain ⟨j,p⟩ := pick size fail uniq
  have out (y) : U y ⊆ B.C y := by
    unfold U
    split
    · exact sdiff_subset
    exact Subset.rfl
  have avail (y) : choices (B.W y) (U y) (B.P y) (D j) (t y) := by
    have r := p (some y)
    by_cases z : y = x
    · subst y
      simp only [fail,if_pos rfl] at r
      have a := B.stay e x
      have w := reduce (B.dual x) r
      refine single (B.own x).2 w ?_ ?_ ?_ (by simp [t])
      all_goals
        have q := (B.own x).1
        simp only [U,if_pos rfl,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at a q ⊢
        grind
    simp only [fail,if_neg z,not_not] at r
    rw [show U y = B.C y from if_neg z]
    exact plain _ (B.own y).2 (B.own y).1 r
  let A := (B.p e \ H) ∪ B.Q e
  have ag : choices (B.Z e) A (B.Q e) (D j) true := by
    have r := p none
    simp only [fail] at r
    refine single (B.ready e) (reduce (B.guest e) r) subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff]
      grind
  refine bad (finish B j U B.P t A true avail ag
    (fun i k n => (B.apart n).mono_right (out k)) ?_ ?_ out ?_)
  · intro i k n a
    have w : B.c i = B.c k := by
      have v : ∀ a b c : Bool, decide (a = c) = decide (b = c) → a = b := by decide
      exact v _ _ _ a
    exact (B.paint i k n w).mono (out i) (out k)
  · intro y
    exact disjoint_union_right.mpr ⟨(B.stay e y).symm.mono_right sdiff_subset,
      (B.free e y).symm.mono_left (B.own y).1⟩
  intro y a
  have same : B.c y = B.c x := of_decide_eq_true a
  refine disjoint_union_right.mpr ⟨?_,(B.free e y).symm.mono_left (out y)⟩
  by_cases z : y = x
  · rw [show U y = B.C y \ (B.p e \ H) from if_pos z]
    exact sdiff_disjoint
  exact (ch.restrict e y (fun h => z (ch.across e y x h mem same))).symm.mono (out y) sdiff_subset

def absent (B : Board ι β α) (e : β) (E : τ → Finset α) (H : Finset α) :=
  ∃ x ∈ B.ends e, ¬ hot (B.W x) (B.p e \ H) (B.P x) E

lemma exception (ch : Sparse B) (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    {E : τ → Finset α} (d : Pairwise fun i j => Disjoint (D i) (D j))
    (t : Pairwise fun i j => Disjoint (E i) (E j))
    (bad : ¬ works B e E) {i j : τ}
    (u : absent B e E (D i)) (v : absent B e E (D j)) : i = j := by
  by_contra n
  obtain ⟨x,p,r⟩ := u
  obtain ⟨y,q,s⟩ := v
  obtain ⟨l,_,_,a,_⟩ := activate ch size t bad p _ r
  obtain ⟨k,m,b⟩ := (activate ch size t bad q _ s).next l
  have w := d n
  have z := t m
  have sep := B.pq e
  apply ((B.guest e).2 _).mp a
  apply (B.guest e).1 _ _ _ ((mms_self_dual_local (B.guest e) _).mpr b)
  simp only [subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at w z sep ⊢
  grind

def cost (B : Board ι β α) (a : β) (D : τ → Finset α) (i j : τ) :=
  B.Z a ((B.p a ∩ D i) ∪ (B.Q a ∩ D j))
def sharedRow (B : Board ι β α) (a : β) (D : τ → Finset α) :=
  ∀ i j k l, cost B a D i j → cost B a D k l → i = k
def expensive (B : Board ι β α) (a : β) (D : τ → Finset α) (j : τ) :=
  if sharedRow B a D then ∃ k, cost B a D j k else ∃ k, cost B a D k j

omit [DecidableEq ι] [DecidableEq β] [DecidableEq τ] [Fintype τ] in
lemma avoid {a : β} {i j : τ} (x : ¬ expensive B a D i) (y : ¬ expensive B a D j) :
    ¬ cost B a D i j := by
  intro h
  unfold expensive at x y
  by_cases z : sharedRow B a D
  · rw [if_pos z] at x
    exact x ⟨j,h⟩
  rw [if_neg z] at y
  exact y ⟨i,h⟩

omit [DecidableEq ι] [DecidableEq β] [Fintype τ] in
lemma pay {a : β} (d : Pairwise fun i j => Disjoint (D i) (D j))
    {i j : τ} (x : expensive B a D i) (y : expensive B a D j) : i = j := by
  have claim {p q r s} (l : cost B a D p q) (m : cost B a D r s) (e : p ≠ r) (f : q ≠ s) : False := by
    have k := d e
    have h := d f
    have t := B.pq a
    apply ((B.guest a).2 _).mp l
    apply (B.guest a).1 _ _ _ ((mms_self_dual_local (B.guest a) _).mpr m)
    simp only [subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at k h t ⊢
    grind
  unfold expensive at x y
  by_cases h : sharedRow B a D
  · rw [if_pos h] at x y
    obtain ⟨p,u⟩ := x
    obtain ⟨q,v⟩ := y
    exact h _ _ _ _ u v
  rw [if_neg h] at x y
  obtain ⟨p,u⟩ := x
  obtain ⟨q,v⟩ := y
  by_contra n
  have w : p = q := Classical.byContradiction (fun l => claim u v l n)
  have l {m r} (g : cost B a D m r) : m = p := by
    by_contra o
    have t : r = i := Classical.byContradiction (claim g u o)
    exact claim g v (by grind) (by grind)
  exact h (fun _ _ _ _ a b => (l a).trans (l b).symm)

def eligible (B : Board ι β α) (L : Finset β) (a : β)
    (E : β → τ → Finset α) (D : τ → Finset α) (j : τ) :=
  (¬ expensive B a D j) ∧ (∀ f ∈ L, f ≠ a → ¬ absent B f (E f) (D j)) ∧
    ∀ x ∉ L.biUnion B.ends, B.W x (B.C x \ D j)

lemma twoTests (ch : Sparse B) (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    {E : β → τ → Finset α} (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ∀ e, ¬ works B e (E e)) {L : Finset β} {a : β} (ha : a ∈ L)
    (eq : (L.biUnion B.ends).card = L.card) :
    ∃ i j, i ≠ j ∧ eligible B L a E (E a) i ∧ eligible B L a E (E a) j := by
  let T := L.biUnion B.ends
  obtain ⟨X,b,u⟩ := leave (univ \ T) (fun x j => ¬ B.W x (B.C x \ E a j))
    (fun x _ i j => uniqueLoss (B.dual x) (ds a))
  let costly := fun f j => if f = a then expensive B a (E a) j else absent B f (E f) (E a j)
  obtain ⟨Y,c,v⟩ := leave L costly (by
    intro f _ i j
    by_cases h : f = a
    · simp only [costly,if_pos h]
      exact pay (ds a)
    simp only [costly,if_neg h]
    exact exception ch size (ds a) (ds f) (bad f))
  have z : (X ∪ Y).card + 2 ≤ (univ : Finset τ).card := by
    have h := card_union_le X Y
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at b
    have t := card_le_univ T
    change T.card = _ at eq
    rw [card_univ]
    omega
  have l : 1 < (univ \ (X ∪ Y)).card := by rw [card_sdiff_of_subset (subset_univ _)]; omega
  have ok (j) (m : j ∈ univ \ (X ∪ Y)) : eligible B L a E (E a) j := by
    have h := (mem_sdiff.mp m).2
    have r := v j (fun p => h (mem_union_right _ p))
    refine ⟨by simpa [costly] using r a ha,fun f p q => ?_,fun x q => not_not.mp
      (u _ (fun e => h (mem_union_left _ e)) _ (mem_sdiff.mpr ⟨mem_univ _,q⟩))⟩
    simpa [costly,q] using r f p
  obtain ⟨i,r,j,s,n⟩ := one_lt_card.mp l
  exact ⟨i,j,n,ok _ r,ok _ s⟩

def grant (B : Board ι β α) (L : Finset β) (e : β) (x : ι) (T : Finset α) :=
  B.C x \ (((L.erase e).biUnion B.p) \ T)

omit [DecidableEq τ] [Fintype τ] in
lemma trade (ch : Sparse B) {L : Finset β} {e f : β} {i j : τ}
    (n : i ≠ j) (d : Pairwise fun i j => Disjoint (D i) (D j))
    (deg : (L.filter fun g => x ∈ B.ends g).card = 2)
    (a : e ∈ L) (b : f ∈ L) (l : e ≠ f) (u : x ∈ B.ends e) (v : x ∈ B.ends f) :
    B.W x (grant B L e x (D j) \ D i) ∨ B.W x (grant B L f x (D i) \ D j) := by
  have two : L.filter (fun g => x ∈ B.ends g) = {e,f} :=
    (eq_of_subset_of_card_le (show ({e,f} : Finset β) ⊆ L.filter (fun g => x ∈ B.ends g)
      from by simp [subset_iff,a,b,u,v]) (by simp [deg,l])).symm
  by_cases p : B.W x (grant B L e x (D j) \ D i)
  · exact Or.inl p
  right
  apply (B.dual x).1 _ _ _ (reduce (B.dual x) p)
  intro z w
  obtain ⟨y,h⟩ := mem_sdiff.mp w
  have no (g) (r : g ∈ L) (q : z ∈ B.p g) : g = e ∨ g = f := by
    have t : g ∈ L.filter (fun k => x ∈ B.ends k) :=
      mem_filter.mpr ⟨r,Classical.byContradiction (fun m => disjoint_left.mp (ch.restrict g x m) q y)⟩
    simpa [two] using t
  have c := disjoint_left.mp (d n)
  have t := disjoint_left.mp (B.sep l)
  have r : z ∈ (L.erase e).biUnion B.p → z ∈ B.p f := by
    intro s
    obtain ⟨g,k,m⟩ := mem_biUnion.mp s
    rwa [← (no g (mem_erase.mp k).2 m).resolve_left (mem_erase.mp k).1]
  have s : z ∈ (L.erase f).biUnion B.p → z ∈ B.p e := by
    intro h'
    obtain ⟨g,k,m⟩ := mem_biUnion.mp h'
    rwa [← (no g (mem_erase.mp k).2 m).resolve_right (mem_erase.mp k).1]
  simp only [grant,mem_sdiff] at h ⊢
  grind

variable {L : Finset β} {a : β} {R : Finset ι} {f : ι → β}

structure Assignment (B : Board ι β α) (L : Finset β) (a e : β) (R : Finset ι) (f : ι → β) : Prop where
  ha : a ∈ L
  he : e ∈ L
  sub : R ⊆ B.ends e
  num : R.card = if e = a then 1 else 2
  inj : Set.InjOn f (↑(L.biUnion B.ends \ R))
  use : ∀ x ∈ L.biUnion B.ends \ R, f x ∈ L ∧ f x ≠ a ∧ f x ≠ e ∧ x ∈ B.ends (f x)

def pool (B : Board ι β α) (x : ι) (e : β) :=
  B.C x ∩ (B.p e ∪ B.P x)
def cutPool (B : Board ι β α) (x : ι) (e : β) (T : Finset α) :=
  B.C x ∩ ((B.p e \ T) ∪ B.P x)
def given (B : Board ι β α) (L : Finset β) (e : β) (R : Finset ι) (f : ι → β) (T : Finset α) (x : ι) :=
  if x ∈ L.biUnion B.ends \ R then pool B x (f x) else grant B L e x T
def keep (B : Board ι β α) (L : Finset β) (R : Finset ι) (f : ι → β) (T : Finset α) (x : ι) :=
  if x ∈ L.biUnion B.ends \ R then cutPool B x (f x) T else B.P x

variable {T : Finset α}
lemma inOld (x) : given B L e R f T x ⊆ B.C x := by
  unfold given
  split
  · exact inter_subset_left
  exact sdiff_subset

lemma Assignment.privateOld (h : Assignment B L a e R f) (T : Finset α) :
    Pairwise fun x y => Disjoint (keep B L R f T x) (given B L e R f T y) := by
  intro x y n
  have r := (B.apart n).mono_right (inOld (e:=e) (L:=L) (R:=R) (f:=f) (T:=T) y)
  unfold keep
  split
  · next s =>
    apply disjoint_left.mpr
    intro z w v
    have u := (mem_union.mp (mem_inter.mp w).2).resolve_right
      (fun k => disjoint_left.mp r k v)
    obtain ⟨g,t⟩ := mem_sdiff.mp u
    unfold given at v
    split at v
    · next p =>
      have sep := B.sep (show f x ≠ f y from fun m => n (h.inj s p m))
      exact (mem_union.mp (mem_inter.mp v).2).elim (disjoint_left.mp sep g)
        (disjoint_left.mp (B.stay _ _) g)
    exact (mem_sdiff.mp v).2 (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f x,
      mem_erase.mpr ⟨(h.use _ s).2.2.1,(h.use _ s).1⟩,g⟩,t⟩)
  exact r

lemma Assignment.noGuest (h : Assignment B L a e R f) (T : Finset α) (x) :
    Disjoint (keep B L R f T x) (B.p a ∪ B.Q a) := by
  have p := disjoint_union_right.mpr
    ⟨(B.stay a x).symm,(B.free a x).symm.mono_left (B.own x).1⟩
  unfold keep
  split
  · next s =>
    refine disjoint_union_right.mpr ⟨?_,(B.free a x).symm.mono_left inter_subset_left⟩
    exact (disjoint_union_left.mpr ⟨(B.sep (h.use x s).2.1).mono_left sdiff_subset,
      (B.stay a x).symm⟩).mono_left inter_subset_right
  exact p

lemma Assignment.only (ch : Sparse B) (h : Assignment B L a e R f) {x : ι} {z : α}
    (t : z ∈ given B L e R f T x) (p : z ∈ B.p a) :
    x ∈ R ∧ (e = a ∨ z ∈ T) := by
  have v : x ∈ B.ends a := Classical.byContradiction fun m =>
    disjoint_left.mp (ch.restrict a x m) p (inOld _ t)
  have inside : x ∈ L.biUnion B.ends := mem_biUnion.mpr ⟨a,h.ha,v⟩
  unfold given at t
  split at t
  · next s =>
    exact ((mem_union.mp (mem_inter.mp t).2).elim
      (disjoint_left.mp (B.sep (h.use x s).2.1).symm p)
      (disjoint_left.mp (B.stay a x) p)).elim
  · next m =>
    refine ⟨Classical.byContradiction (fun r => m (mem_sdiff.mpr ⟨inside,r⟩)),?_⟩
    by_contra! k
    exact (mem_sdiff.mp t).2 (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨k.1.symm,h.ha⟩,p⟩,k.2⟩)

omit [DecidableEq ι] [DecidableEq β] in
lemma doubleGrant (color : Bool) {i j : τ} {E : τ → Finset α}
    (d : Pairwise fun i j => Disjoint (E i) (E j))
    (u : hot (B.W x) (B.p e \ D i) (B.P x) E)
    (v : hot (B.W x) (B.p e \ D j) (B.P x) E) :
    choices (B.W x) (pool B x e) (cutPool B x e (D j)) (D i) (color) := by
  obtain ⟨r,_,_,p,_⟩ := u
  obtain ⟨s,n,q⟩ := v.next r
  let A := B.C x ∩ ((B.p e \ D i) ∪ (B.P x ∩ E r))
  let H := B.C x ∩ ((B.p e \ D j) ∪ (B.P x ∩ E s))
  have a : B.W x A := (mms_self_dual_local (B.dual x) _).mpr p
  have b : B.W x H := (mms_self_dual_local (B.dual x) _).mpr q
  have k := d n
  have l := B.stay e x
  have sub : H ⊆ cutPool B x e (D j) :=
    inter_subset_inter Subset.rfl (union_subset_union Subset.rfl inter_subset_left)
  have left : A ⊆ pool B x e :=
    inter_subset_inter Subset.rfl (union_subset_union sdiff_subset inter_subset_left)
  have right : H ⊆ pool B x e :=
    inter_subset_inter Subset.rfl (union_subset_union sdiff_subset inter_subset_left)
  refine ⟨fun b => if b = color then A else H,?_,?_,?_,?_,?_⟩
  · intro t
    dsimp only
    split <;> assumption
  · intro t
    dsimp only
    split <;> assumption
  · intro t m
    simp only [if_neg m]
    exact sub
  · dsimp only
    split
    · simp only [A,cutPool,subset_iff,mem_inter,mem_union,mem_sdiff]
      grind
    exact inter_subset_left.trans sub
  cases h : color <;>
    simp only [A,H,disjoint_left,mem_inter,mem_union,mem_sdiff, Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte] at l k ⊢ <;> grind

lemma Assignment.run (ch : Sparse B) {E : β → τ → Finset α} {i j : τ}
    (h : Assignment B L a e R f)
    (ds : ∀ v, Pairwise fun i j => Disjoint (E v i) (E v j))
    (bad : ¬ works B a (E a))
    (hi : eligible B L a E (E a) i) (hj : eligible B L a E (E a) j)
    (yes : ∀ x ∈ R, B.W x (grant B L e x (E a j) \ E a i)) : False := by
  let T := E a j
  let U := given B L e R f T
  let H := keep B L R f T
  have avail (x) : choices (B.W x) (U x) (H x) (E a i) (B.c x) := by
    unfold U H given keep
    by_cases m : x ∈ L.biUnion B.ends \ R
    · rw [if_pos m,if_pos m]
      obtain ⟨ef,ea,_,r⟩ := h.use x m
      apply doubleGrant (B.c x) (D := E a) (i:=i) (j:=j) (ds (f x))
      · exact Classical.byContradiction (fun no => hi.2.1 _ ef ea ⟨x,r,no⟩)
      exact Classical.byContradiction (fun no => hj.2.1 _ ef ea ⟨x,r,no⟩)
    rw [if_neg m,if_neg m]
    apply plain _ (B.own x).2
    · intro z w
      refine mem_sdiff.mpr ⟨(B.own x).1 w,fun q => ?_⟩
      obtain ⟨t,_,p⟩ := mem_biUnion.mp (mem_sdiff.mp q).1
      exact disjoint_left.mp (B.stay t x) p w
    by_cases r : x ∈ R
    · exact yes x r
    have l : x ∉ L.biUnion B.ends := fun z => m (mem_sdiff.mpr ⟨z,r⟩)
    apply (B.dual x).1 _ _ _ (hi.2.2 x l)
    intro z p
    obtain ⟨u,k⟩ := mem_sdiff.mp p
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨u,?_⟩,k⟩
    intro v
    obtain ⟨t,w,g⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
    exact disjoint_left.mp (ch.restrict t x
      (fun y => l (mem_biUnion.mpr ⟨t,(mem_erase.mp w).2,y⟩))) g u
  have old (x y) (n : x ≠ y) (c : B.c x = B.c y) : Disjoint (U x) (U y) :=
    (B.paint x y n c).mono (inOld x) (inOld y)
  by_cases ae : e = a
  · obtain ⟨x,r⟩ := card_eq_one.mp (show R.card = 1 by simpa [ae] using h.num)
    have w : B.Z a ((B.p a ∪ B.Q a) \ E a i) := by
      have no := avoid hi.1 hi.1
      unfold cost at no
      apply (B.guest a).1 _ _ _ (reduce (B.guest a) no)
      simp only [subset_iff,mem_sdiff,mem_union,mem_inter]
      grind
    refine bad (finish B i U H B.c (B.p a ∪ B.Q a) (!(B.c x)) avail
      (plain _ (B.ready a) subset_union_right w) (h.privateOld T) old (h.noGuest T)
      (fun y => inOld y) ?_)
    intro y c
    apply disjoint_union_right.mpr
    refine ⟨disjoint_left.mpr ?_,(B.free a y).symm.mono_left (inOld y)⟩
    intro z t p
    have l : y = x := by simpa [r] using (h.only ch t p).1
    simp [l] at c
  let A := (B.p a \ E a j) ∪ B.Q a
  have sub : A ⊆ B.p a ∪ B.Q a := union_subset_union sdiff_subset Subset.rfl
  have ag : choices (B.Z a) A (B.Q a) (E a i) true := by
    have no := avoid hj.1 hi.1
    unfold cost at no
    refine single (B.ready a) (reduce (B.guest a) no) subset_union_right ?_ ?_ (by simp)
    all_goals
      simp only [A,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff]
      grind
  refine bad (finish B i U H B.c A true avail ag (h.privateOld T) old
    (fun y => (h.noGuest T y).mono_right sub) (fun y => inOld y) ?_)
  intro x _
  apply disjoint_union_right.mpr
  refine ⟨disjoint_left.mpr ?_,(B.free a x).symm.mono_left (inOld x)⟩
  intro z t p
  exact (mem_sdiff.mp p).2 ((h.only ch t (mem_sdiff.mp p).1).2.resolve_left ae)

lemma close (ch : Sparse B) [Fintype β] (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (q : Fintype.card ι ≤ Fintype.card β) (pos : 0 < Fintype.card β) :
    ∃ a, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) → works B a D := by
  by_contra! deny
  choose E ds bad using deny
  obtain ⟨L,num,eq,small,deg⟩ := mms_pin_core B.ends ch.pair pos q
  obtain ⟨a,ha⟩ := num
  obtain ⟨i,j,ne,s,t⟩ := twoTests ch size ds bad ha eq
  let k : Bool → τ := fun b => if b then j else i
  let P (x : ι) (e : β) (b : Bool) := B.W x (grant B L e x (E a (k (!b))) \ E a (k b))
  have step (x e f) (he : e ∈ L) (hf : f ∈ L) (n : e ≠ f) (u : x ∈ B.ends e)
      (v : x ∈ B.ends f) : P x e false ∨ P x f true :=
    trade ch ne (ds a) (deg x (mem_biUnion.mpr ⟨e,he,u⟩)) he hf n u v
  have finishAt (e) (he : e ∈ L) (R : Finset ι) (sub : R ⊆ B.ends e)
      (num : R.card = if e = a then 1 else 2) (b : Bool) (r : ∀ x ∈ R, P x e b) : False := by
    obtain ⟨f,inj,use⟩ := mms_pin_fill B.ends L eq small a e ha he (ch.pair e) R sub num
    have h : Assignment B L a e R f := ⟨ha,he,sub,num,inj,use⟩
    cases b
    · exact h.run ch ds (bad a) s t r
    exact h.run ch ds (bad a) t s r
  rcases mms_pin_two_tests B.ends L a ha eq (fun x _ => ch.pair x) deg P step with
    ⟨x,u,b,w⟩|⟨e,he,v,b,r⟩
  · exact finishAt a ha {x} (singleton_subset_iff.mpr u) (by simp) b (by simpa using w)
  exact finishAt e he (B.ends e) Subset.rfl (by simpa [v] using ch.pair e) b r

end
end MmsPins

theorem mms_private_pair_contact_reserve {ι β α τ : Type}
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (F : β → Finset ι) (Q : β → Finset α) (Z : β → Finset α → Prop) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    Fintype.card ι ≤ Fintype.card β → 0 < Fintype.card β →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e, (F e).card = 2) →
    (∀ e x y, x ∈ F e → y ∈ F e → c x = c y → x = y) →
    (∀ e x, x ∉ F e → Disjoint (p e) (C x)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    ∃ e, ∀ D : τ → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  intro size q pos dual own apart paint sep pair across restrict stay pq free guest ready
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,F,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  exact MmsPins.close (B := B) ⟨pair,across,restrict⟩ size q pos
