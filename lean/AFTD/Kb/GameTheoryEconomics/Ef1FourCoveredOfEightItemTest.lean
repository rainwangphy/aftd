import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourMarkerSwapParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourUnpad
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourFlagCrossing
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# ef1_four_covered_of_eight_item_test

Topic: fair_division   Node: a817658200cd

Provenance: original. Related work: Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Four-slot parity approach and local tests from the AFTD campaign on ef1_arbitrary_valuations_four_agents, state/campaigns/ef1_arbitrary_valuations_four_agents/four-erasure-test.md.

A fixed finite test suffices for a shared shortening with arbitrary item counts. An available seating assigns three observers different slots of a four-slot partition. Each observer must pass EF1 against all four slots with one deletion in total per comparison. The fourth slot is spare. A shortening keeps the bundle intact or deletes a single item. Assume the local implication EfEight.Ranked for three strict rankings of the 256 subsets of eight items and a bit per subset. Four private items stand for fixed bases and four markers may move or be deleted. Whenever all possible spares and their marker shortenings are low and all occupied slots and their marker shortenings are high, the test requires preservation under specified marker swaps of a four-color flag with different upper labels at three and four holes. The lower color is the majority favorite or missing slot. The upper color uses the majority loser among one or two low bases, otherwise the unique possible spare when there is one. Then, for three arbitrary real valuations on any finite number of items, there are two available seatings, possibly equal, in which an occupied slot of the first and the spare of the second have a common shortening. The finite implication is a hypothesis.
-/

namespace EfCover
open EfBox EfTests EfCycle EfCoverSum Finset
open EfPaint (part translatePart paint paints)
open EfVacant (Bag TripleProfile Test Short Available possible)
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n : ℕ}

/-- Select a repeated vote or, for three distinct votes, the missing label. -/
def votes (a b c : Col) : Col :=
  if a = b ∨ a = c then a else if b = c then b else move a (move b c)

noncomputable def lowerColor (v : TripleProfile (n+7)) (p : B n) : Col :=
  votes (paint (v 0) p) (paint (v 1) p) (paint (v 2) p)

lemma lower_paints (v : TripleProfile (n+7)) : Paints (lowerColor v) := by
  intro g p live
  have eq : ∀ g a b c : Col, votes (move g a) (move g b) (move g c) =
      move g (votes a b c) := by decide +kernel
  simp only [lowerColor, paints _ g p live,eq]

/-- The completed bundles in physical coordinates. -/
def whole (G : Pos n) : Col → Bag (n+7) := part (mark G ∅)

def accepts (p : B n) (u : Bag (n+7) → ℝ) (A B' : Bag (n+7)) :=
  u B' ≤ u A ∨ ∃ x ∈ A ∪ B', p x = none ∧ u (B'.erase x) ≤ u (A.erase x)

/-- A local seating can delete only one of the pending items in each comparison. -/
structure Seated (v : TripleProfile (n+7)) (p : B n) (G : Pos n)
    (r : Fin 3 → Col) (t : Col) : Prop where
  fits : ∀ x, p x = none ∨ p x = some (G x)
  inj : Function.Injective r
  vacant : ∀ i, r i ≠ t
  ok : ∀ i j, accepts p (v i) (whole G (r i)) (whole G j)

def Spare (v : TripleProfile (n+7)) (p : B n) (t : Col) :=
  ∃ G r, Seated v p G r t

def Few (low : Bag (n+7) → Prop) (p : B n) :=
  (∃ s, low (part p s)) ∧
    ∀ s t u, low (part p s) → low (part p t) → low (part p u) →
      s = t ∨ s = u ∨ t = u

def Tag (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop) (p : B n) (s : Col) :=
  low (part p s) ∧ ∀ t, t ≠ s → low (part p t) →
    ∃ i j, i ≠ j ∧ v i (part p s) < v i (part p t) ∧ v j (part p s) < v j (part p t)

/-- For one or two low bases take the majority loser among them. Otherwise
use the unique locally possible spare, when such a spare exists. -/
def Rule (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop) (p : B n) (s : Col) :=
  (Few low p ∧ Tag v low p s) ∨ (¬ Few low p ∧ Spare v p s)

noncomputable def upperColor (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop)
    (p : B n) : Col := by
  classical
  exact if h : ∃! s, Rule v low p s then h.choose else refColor p

variable {v : TripleProfile (n+7)} {low : Bag (n+7) → Prop} {p : B n} {s : Col}

lemma upper_eq (h : ∃! t, Rule v low p t) (hs : Rule v low p s) :
    upperColor v low p = s := by
  classical
  rw [upperColor,dif_pos h]
  exact h.unique h.choose_spec.1 hs

private lemma spare_shift (g : Col) (h : Spare v p s) : Spare v (shift g p) (move g s) := by
  obtain ⟨G,r,seat⟩ := h
  have inj : Function.Injective (move g) := (perm g).injective
  refine ⟨move g ∘ G,move g ∘ r,?_,inj.comp seat.inj,fun i => inj.ne (seat.vacant i),?_⟩
  · intro x
    rcases seat.fits x with hx|hx <;> simp [shift,hx]
  intro i j
  obtain ⟨t,ht⟩ := (perm g).surjective j
  change move g t = j at ht
  rw [← ht]
  simp only [whole,Function.comp_apply,mark_shift,translatePart]
  rcases seat.ok i t with a|⟨x,hx,hp,a⟩
  · exact Or.inl a
  exact Or.inr ⟨x,hx,by simp [shift,hp],a⟩

private lemma few_shift (g : Col) (h : Few low p) : Few low (shift g p) := by
  obtain ⟨⟨s,hs⟩,h⟩ := h
  refine ⟨⟨move g s,by rwa [translatePart]⟩,?_⟩
  intro a b c
  have sur : Function.Surjective (move g) := (perm g).surjective
  have inj : Function.Injective (move g) := (perm g).injective
  obtain ⟨x,rfl⟩ := sur a
  obtain ⟨y,rfl⟩ := sur b
  obtain ⟨z,rfl⟩ := sur c
  simp only [translatePart,inj.eq_iff]
  exact h x y z

private lemma shift_back (g : Col) (p : B n) : shift g (shift g p) = p := by
  funext i
  simp only [shift]
  cases p i <;> simp [invol]

private lemma rule_shift (g : Col) (h : Rule v low p s) :
    Rule v low (shift g p) (move g s) := by
  rcases h with ⟨few,base,votes⟩|⟨many,spare⟩
  · refine Or.inl ⟨few_shift g few,by rwa [translatePart],?_⟩
    have sur : Function.Surjective (move g) := (perm g).surjective
    have inj : Function.Injective (move g) := (perm g).injective
    intro t
    obtain ⟨u,rfl⟩ := sur t
    simp only [translatePart,ne_eq,inj.eq_iff]
    exact votes u
  refine Or.inr ⟨fun h => many ?_,spare_shift g spare⟩
  simpa only [shift_back] using few_shift g h

private lemma unique_shift (g : Col) (h : ∃! t, Rule v low p t) :
    ∃! t, Rule v low (shift g p) t := by
  obtain ⟨t,ht,uniq⟩ := h
  refine ⟨move g t,rule_shift g ht,fun j hj => ?_⟩
  have r := rule_shift g hj
  rw [shift_back] at r
  have eq := congrArg (move g) (uniq _ r)
  rwa [invol] at eq

theorem upper_paints (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop) :
    Paints (upperColor v low) := by
  classical
  intro g p live
  by_cases h : ∃! t, Rule v low p t
  · have sel : Rule v low p (upperColor v low p) := by
      rw [upperColor,dif_pos h]
      exact h.choose_spec.1
    exact upper_eq (unique_shift g h) (rule_shift g sel)
  have no : ¬ ∃! t, Rule v low (shift g p) t := by
    intro h'
    exact h (by simpa only [shift_back] using unique_shift g h')
  simp only [upperColor,dif_neg h,dif_neg no]
  exact refPaints g p live

/-- At every local seating the spare and its shortenings are low.
Each occupied bundle and all its shortenings are high. -/
def Separated (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop) (p : B n) :=
  ∀ G r t, Seated v p G r t →
    (∀ y, Short y (whole G t) → low y) ∧
    (∀ i y, Short y (whole G (r i)) → ¬ low y)

def rainbow (L : B n → Col) (G : Pos n) (I : Col → Item n) :=
  lowerStep L G (I 3) (I 2) (I 1) ≠ 0

def label (U : B n → Col) (G : Pos n) (I : Col → Item n) :=
  U (mark G {I 1,I 2,I 3})

def preserved (L U : B n → Col) (G : Pos n) (I : Col → Item n)
    (H : Pos n) (J : Col → Item n) :=
  rainbow L H J ∧ label U H J = label U G I

/-- The only local input. Four items are free. A lower rainbow with a
three-hole label different from the four-hole label must survive the
specified exchanges of item identities, with its three-hole label unchanged. -/
def Tests (n : ℕ) :=
  ∀ (v : TripleProfile (n+7)) (low : Bag (n+7) → Prop), (∀ i, Function.Injective (v i)) →
  ∀ (G : Pos n) (I : Col → Item n), Function.Injective I →
  (∀ s, (part (mark G (univ.image I)) s).Nonempty) →
  Separated v low (mark G (univ.image I)) →
  rainbow (lowerColor v) G I →
  label (upperColor v low) G I ≠ upperColor v low (mark G (univ.image I)) →
    (¬ Function.Injective (physical G ∘ I) →
      again (physical G ∘ I) ≠ 0 ∧
      preserved (lowerColor v) (upperColor v low) G I G
        (I ∘ Equiv.swap 0 (again (physical G ∘ I)))) ∧
    (Function.Injective (physical G ∘ I) →
      ∀ (i : Fin 3) (H : Pos n), mark H (univ.image I) = mark G (univ.image I) →
      physical H ∘ (I ∘ adj i) = physical G ∘ I →
      preserved (lowerColor v) (upperColor v low) G I H (I ∘ adj i))

variable {L U : B n → Col} {e f : Item n} {G H F : Pos n}
  {I J : Col → Item n} {S : Finset (Item n)}

private lemma axes (I : Col → Item n) :
    univ.image I = {I 0,I 1,I 2,I 3} := by
  rw [show (univ : Finset Col) = {0,1,2,3} by decide +kernel]
  simp only [image_insert,image_singleton]

private lemma mark_more (h : mark H S = mark G S) (x : Item n) :
    mark H (insert x S) = mark G (insert x S) := by
  funext y
  by_cases hy : y = x
  · simp [mark,hy]
  simpa only [mark,mem_insert,hy,false_or] using congrFun h y

private lemma upper_form (U : B n → Col) (e f : Item n) (G : Pos n)
    (h : univ.image I = S) :
    upper U G (I 3) (I 2) (I 1) (I 0) e f =
    full (label U G I) (U (mark G S)) (U (mark G (insert e S)))
      (U (mark G (insert f (insert e S)))) := by
  rw [← h,axes]
  rfl

private lemma nonzero (h : univ.image I = S) (ht : term L U e f G I ≠ 0) :
    rainbow L G I ∧ label U G I ≠ U (mark G S) := by
  rw [term,upper_form U e f G h] at ht
  refine ⟨left_ne_zero_of_mul ht,?_⟩
  intro same
  apply ht
  simp [full,same]

private lemma lift_term (hi : univ.image I = S) (hj : univ.image J = S)
    (hg : mark H S = mark G S) (ht : term L U e f G I ≠ 0)
    (hp : preserved L U G I H J) : term L U e f H J ≠ 0 := by
  rw [term,upper_form U e f G hi] at ht
  rw [term,upper_form U e f H hj,hp.2,mark_more (mark_more hg e) f,mark_more hg e,hg]
  exact mul_ne_zero hp.1 (right_ne_zero_of_mul ht)

lemma local_law (tests : Tests n) (inj : ∀ i, Function.Injective (v i))
    (bases : ∀ s, (part (mark F S) s).Nonempty)
    (sep : Separated v low (mark F S)) :
    SwapLaw (lowerColor v) (upperColor v low) e f F S := by
  constructor
  · intro G I hG hI hs ht bad
    have w := nonzero hs ht
    have eq : mark G (univ.image I) = mark F S := by rw [hs,hG]
    have lab : label (upperColor v low) G I ≠ upperColor v low (mark G (univ.image I)) :=
      by rw [hs]; exact w.2
    have localTest := tests v low inj G I hI (by rw [eq];exact bases)
      (by rw [eq];exact sep) w.1 lab
    obtain ⟨ne,good⟩ := localTest.1 bad
    refine ⟨ne,lift_term hs ?_ rfl ht good⟩
    rw [← image_image,image_univ_equiv,hs]
  intro G I hG hI hs ht good i H hH dest
  have w := nonzero hs ht
  have eq : mark G (univ.image I) = mark F S := by rw [hs,hG]
  have lab : label (upperColor v low) G I ≠ upperColor v low (mark G (univ.image I)) :=
    by rw [hs]; exact w.2
  have localTest := tests v low inj G I hI (by rw [eq];exact bases)
    (by rw [eq];exact sep) w.1 lab
  have fixed := hH.trans hG.symm
  have survived := localTest.2 good i H (by rw [hs];exact fixed) dest
  refine lift_term hs ?_ fixed ht survived
  rw [← image_image,image_univ_equiv,hs]

lemma available (G : Pos n) (r : Fin 3 → Col) (t : Col) (h : Seated v p G r t) :
    Available v (whole G t) (whole G ∘ r) := by
  have test (i j) : Test (v i) (whole G (r i)) (whole G j) := by
    rcases h.ok i j with ok|⟨x,hx,_,ok⟩
    · exact Or.inl ok
    exact Or.inr ⟨x,hx,ok⟩
  refine ⟨⟨whole G,?_,r,h.inj,t,h.vacant,rfl,fun _ => rfl⟩,fun i => test i t,
    fun i j => test i (r j)⟩
  intro x
  refine ⟨physical G x,?_,?_⟩
  · simp [whole,EfPaint.mem]
  intro s hs
  exact ((EfPaint.mem G ∅ s x).mp hs).2.symm

def Covered {m : ℕ} (v : TripleProfile m) :=
  ∃ X R, Available v X R ∧ ∃ i y, Short y (R i) ∧ possible v y

lemma separated (v : TripleProfile (n+7)) (no : ¬ Covered v) (p : B n) :
    Separated v (possible v) p := by
  intro G r t h
  have ha := available G r t h
  exact ⟨fun y hy => ⟨_,_,ha,hy⟩,
    fun i y hy can => no ⟨_,_,ha,i,y,hy,can⟩⟩

theorem strict_case (tests : Tests n) (hm : 28 ≤ n+7)
    (v : TripleProfile (n+7)) (inj : ∀ i, Function.Injective (v i)) : Covered v := by
  by_contra no
  obtain ⟨a,b,c,d,e,f,F,card,coeff,bad⟩ :=
    violation (lowerColor v) (upperColor v (possible v)) (lower_paints v)
      (upper_paints v (possible v))
  refine bad (local_law tests inj ?_ (separated v no _))
  intro s
  obtain ⟨i,_,outside,value⟩ := EfCycle.guard hm F _ card.le coeff s
  refine ⟨i,(EfPaint.mem F _ s i).mpr ⟨fun h => outside ?_,value⟩⟩
  exact mem_insert_of_mem (mem_insert_of_mem h)

open EfUnpad (realPart real_mem real_erase dummy_erase project refine_values)
variable {m : ℕ}

private lemma proj_short {X Y : Bag (m+28)} (h : Short X Y) :
    Short (realPart X) (realPart Y) := by
  rcases h with rfl|⟨g,hg,rfl⟩
  · exact Or.inl rfl
  by_cases eg : ∃ x : Fin m, Fin.castAdd 28 x = g
  · obtain ⟨x,rfl⟩ := eg
    exact Or.inr ⟨x,(real_mem _ _).mpr hg,real_erase Y x⟩
  exact Or.inl (dummy_erase Y g eg)

private lemma proj_available {v : TripleProfile m} {w : TripleProfile (m+28)}
    (weak : ∀ i X Y, w i X ≤ w i Y → v i (realPart X) ≤ v i (realPart Y))
    {X : Bag (m+28)} {R : Fin 3 → Bag (m+28)} (h : Available w X R) :
    Available v (realPart X) (realPart ∘ R) := by
  obtain ⟨⟨A,part,r,inj,t,ne,hx,hr⟩,one,two⟩ := h
  refine ⟨⟨realPart ∘ A,?_,r,inj,t,ne,congrArg realPart hx,
    fun i => congrArg realPart (hr i)⟩,
    fun i => project _ _ (weak i) _ _ (one i),
    fun i j => project _ _ (weak i) _ _ (two i j)⟩
  intro g
  simpa only [Function.comp_apply,real_mem] using part (Fin.castAdd 28 g)

theorem conditional (tests : Tests (m+21)) (v : TripleProfile m) : Covered v := by
  have ex (i : Fin 3) := refine_values (fun X : Bag (m+28) => v i (realPart X))
  choose w inj weak using ex
  obtain ⟨X,R,h,i,y,hy,Y,Q,h',hy'⟩ := strict_case tests (by omega) w inj
  exact ⟨_,_,proj_available weak h,i,realPart y,proj_short hy,_,_,proj_available weak h',
    proj_short hy'⟩
end EfCover

namespace EfEight
open EfBox EfTests EfCycle EfCoverSum EfCover Finset
open EfPaint (part paint)
open EfVacant (Bag TripleProfile Short)
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

/-- Slots zero through three of the compressed item set are the pending items.
The last four items each stand for a whole private base. -/
def front (i : Col) : Item 1 := Fin.castAdd 4 i
def back (i : Col) : Item 1 := Fin.natAdd 4 i

def SmallHoles (p : B 1) := ∀ x, p x = none → ∃ i, front i = x

def SmallShort (p : B 1) (Y Z : Bag 8) :=
  Y = Z ∨ ∃ x ∈ Z, p x = none ∧ Y = Z.erase x

/-- Only a pending item may be deleted in the finite test. Deleting a
single compressed base would correspond to deleting an entire original core. -/
def SmallSeparated (v : TripleProfile 8) (low : Bag 8 → Prop) (p : B 1) :=
  ∀ G r t, Seated v p G r t →
    (∀ y, SmallShort p y (whole G t) → low y) ∧
    (∀ i y, SmallShort p y (whole G (r i)) → ¬ low y)

def Correct (v : TripleProfile 8) (low : Bag 8 → Prop) (L U : B 1 → Col) :=
  (∀ p, (∀ s, (part p s).Nonempty) →
    ∃ w : Fin 3 → Col, (∀ i, EfFlag.best (fun s => v i (part p s)) (w i)) ∧
      L p = votes (w 0) (w 1) (w 2)) ∧
  (∀ p, SmallHoles p → (∃! s, Rule v low p s) → Rule v low p (U p))

/-- A single local implication on eight items. Every base is represented by
one private item. The unconstrained labels permit any fallback convention. -/
def Eight :=
  ∀ (v : TripleProfile 8) (low : Bag 8 → Prop), (∀ i, Function.Injective (v i)) →
  ∀ (L U : B 1 → Col), Correct v low L U →
  ∀ (G : Pos 1), (∀ s, physical G (back s) = s) →
  SmallSeparated v low (mark G (univ.image front)) →
  rainbow L G front → label U G front ≠ U (mark G (univ.image front)) →
    (¬ Function.Injective (physical G ∘ front) →
      again (physical G ∘ front) ≠ 0 ∧
      preserved L U G front G (front ∘ Equiv.swap 0 (again (physical G ∘ front)))) ∧
    (Function.Injective (physical G ∘ front) →
      ∀ (i : Fin 3) (H : Pos 1), mark H (univ.image front) = mark G (univ.image front) →
      physical H ∘ (front ∘ adj i) = physical G ∘ front →
      preserved L U G front H (front ∘ adj i))

variable {n : ℕ} {I : Col → Item n} {π : Item n → Item 1}

structure Compression (I : Col → Item n) (π : Item n → Item 1) : Prop where
  onto : Function.Surjective π
  single : ∀ x i, π x = front i ↔ x = I i

def expand (π : Item n → Item 1) (A : Bag 8) : Bag (n+7) :=
  univ.filter fun x => π x ∈ A

lemma mem_expand (π : Item n → Item 1) (A : Bag 8) (x : Item n) :
    x ∈ expand π A ↔ π x ∈ A := by simp [expand]

lemma expand_inj (c : Compression I π) : Function.Injective (expand π) := by
  intro A B eq
  ext y
  obtain ⟨x,rfl⟩ := c.onto y
  rw [← mem_expand,← mem_expand,eq]

lemma expand_erase (c : Compression I π) (A : Bag 8) (i : Col) :
    expand π (A.erase (front i)) = (expand π A).erase (I i) := by
  ext x
  simp only [mem_expand,mem_erase,ne_eq,c.single]

def offset {k : ℕ} (x : Fin k) : Col := ⟨x.val % 4,Nat.mod_lt _ (by decide)⟩
def twist {j k : ℕ} (x : Fin j) (y : Fin k) (a : Col) :=
  move (move a (offset x)) (offset y)

lemma right_invol : ∀ a b : Col, move (move a b) b = a := by decide +kernel

lemma twist_back {j k : ℕ} (x : Fin j) (y : Fin k) (a : Col) :
    twist y x (twist x y a) = a := by
  simp only [twist,right_invol]

def inflate (π : Item n → Item 1) (G : Pos 1) : Pos n :=
  fun x => twist (π x) x (G (π x))

def inflateB (π : Item n → Item 1) (p : B 1) : B n :=
  fun x => (p (π x)).map (twist (π x) x)

lemma physical_eq (π : Item n → Item 1) (G : Pos 1) (x : Item n) :
    physical (inflate π G) x = physical G (π x) := by
  change move (move (move (G (π x)) (offset (π x))) (offset x)) (offset x) =
    move (G (π x)) (offset (π x))
  rw [right_invol]

lemma front_eq (c : Compression I π) (i : Col) : π (I i) = front i :=
  (c.single _ _).mpr rfl

lemma dest_eq (c : Compression I π) (G : Pos 1) :
    physical (inflate π G) ∘ I = physical G ∘ front := by
  funext i
  rw [Function.comp_apply,physical_eq,front_eq c,Function.comp_apply]

lemma part_eq (π : Item n → Item 1) (p : B 1) (s : Col) :
    part (inflateB π p) s = expand π (part p s) := by
  ext x
  rw [mem_expand]
  have undo : ∀ a b c d : Col, move (move a b) c = move d c ↔ a = move d b :=
    by decide +kernel
  have m {k : ℕ} (q : B k) (s : Col) (i : Item k) :
      i ∈ part q s ↔ q i = some (move s (offset i)) := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [m,m]
  simp only [inflateB]
  cases p (π x) with
  | none => simp
  | some a =>
    change some (move (move a (offset (π x))) (offset x)) = some (move s (offset x)) ↔
      some a = some (move s (offset (π x)))
    simp only [Option.some.injEq,undo]

lemma mark_eq (c : Compression I π) (G : Pos 1) (T : Finset Col) :
    inflateB π (mark G (T.image front)) = mark (inflate π G) (T.image I) := by
  funext x
  have he : π x ∈ T.image front ↔ x ∈ T.image I := by
    simp only [mem_image]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,((c.single x i).mp h.symm).symm⟩
    rintro ⟨i,hi,h⟩
    exact ⟨i,hi,((c.single x i).mpr h.symm).symm⟩
  by_cases hx : x ∈ T.image I <;> simp [inflateB,inflate,mark,he,hx]

lemma whole_eq (c : Compression I π) (G : Pos 1) (s : Col) :
    whole (inflate π G) s = expand π (whole G s) := by
  have h := mark_eq c G ∅
  rw [image_empty,image_empty] at h
  rw [whole,whole,← h,part_eq]

private lemma halves : ∀ x : Item 1, (∃ i, front i = x) ∨ (∃ i, back i = x) :=
  by decide +kernel

lemma compress (G : Pos n) (hi : Function.Injective I)
    (full : ∀ s, (part (mark G (univ.image I)) s).Nonempty) :
    ∃ π : Item n → Item 1, ∃ Q : Pos 1, Compression I π ∧
      (∀ s, physical Q (back s) = s) ∧ G = inflate π Q := by
  let π : Item n → Item 1 := fun x => if x ∈ univ.image I then
    front (Function.invFun I x) else back (physical G x)
  let D : Item 1 → Col := Fin.append (m := 4) (n := 4) (physical G ∘ I) (id : Col → Col)
  let Q : Pos 1 := fun y => move (D y) (offset y)
  have df (i : Col) : D (front i) = physical G (I i) := by
    exact Fin.append_left (m := 4) (n := 4) (physical G ∘ I) (id : Col → Col) i
  have db (i : Col) : D (back i) = i := by
    exact Fin.append_right (m := 4) (n := 4) (physical G ∘ I) (id : Col → Col) i
  have front_inj : Function.Injective front := by
    intro a b h
    exact (show ∀ i j, front i = front j → i = j by decide +kernel) a b h
  have disj : ∀ i j, back i ≠ front j := by decide +kernel
  have onI (i : Col) : π (I i) = front i := by
    simp only [π,if_pos (mem_image_of_mem I (mem_univ i)),Function.leftInverse_invFun hi i]
  have offI (x : Item n) (h : x ∉ univ.image I) : π x = back (physical G x) := by
    simp only [π,if_neg h]
  have onto : Function.Surjective π := by
    intro y
    rcases halves y with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨I i,onI i⟩
    obtain ⟨x,hx⟩ := full i
    obtain ⟨h,f⟩ := (EfPaint.mem _ _ _ _).mp hx
    exact ⟨x,(offI _ h).trans (congrArg back f)⟩
  have single (x i) : π x = front i ↔ x = I i := by
    constructor
    · intro eq
      by_cases h : x ∈ univ.image I
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        rw [onI] at eq
        exact congrArg I (front_inj eq)
      rw [offI _ h] at eq
      exact (disj _ _ eq).elim
    rintro rfl
    exact onI i
  refine ⟨π,Q,⟨onto,single⟩,?_,?_⟩
  · intro s
    change move (move (D (back s)) (offset (back s))) (offset (back s)) = s
    rw [right_invol,db]
  funext x
  have val : D (π x) = physical G x := by
    by_cases h : x ∈ univ.image I
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [onI,df]
    rw [offI _ h,db]
  change G x = move (move (move (D (π x)) (offset (π x))) (offset (π x))) (offset x)
  rw [right_invol,val]
  exact (right_invol (G x) (offset x)).symm

def scores (π : Item n → Item 1) (v : TripleProfile (n+7)) : TripleProfile 8 :=
  fun i X => v i (expand π X)

variable {p : B 1} {v : TripleProfile (n+7)} {low : Bag (n+7) → Prop}

lemma none_iff (π : Item n → Item 1) (p : B 1) (x : Item n) :
    inflateB π p x = none ↔ p (π x) = none := by
  cases h : p (π x) <;> simp [inflateB,h]

lemma accepts_iff (c : Compression I π) (small : SmallHoles p)
    (u : Bag (n+7) → ℝ) (A B' : Bag 8) :
    accepts (inflateB π p) u (expand π A) (expand π B') ↔
      accepts p (u ∘ expand π) A B' := by
  have mem (x : Item n) : x ∈ expand π A ∪ expand π B' ↔ π x ∈ A ∪ B' := by
    simp only [mem_union,mem_expand]
  constructor
  · rintro (h|⟨x,hx,free,h⟩)
    · exact Or.inl h
    have hp := (none_iff π p x).mp free
    obtain ⟨i,hi⟩ := small _ hp
    have eq := (c.single x i).mp hi.symm
    refine Or.inr ⟨π x,(mem x).mp hx,hp,?_⟩
    simp only [Function.comp_apply,← hi,expand_erase c,← eq]
    exact h
  rintro (h|⟨x,hx,free,h⟩)
  · exact Or.inl h
  obtain ⟨i,rfl⟩ := small _ free
  refine Or.inr ⟨I i, (mem _).mpr (by rwa [front_eq c]), (none_iff _ _ _).mpr
    (by rwa [front_eq c]),?_⟩
  simpa only [Function.comp_apply,expand_erase c] using h

lemma inflate_seat (c : Compression I π) (small : SmallHoles p)
    {Q : Pos 1} {r : Fin 3 → Col} {t : Col} (h : Seated (scores π v) p Q r t) :
    Seated v (inflateB π p) (inflate π Q) r t := by
  refine ⟨?_,h.inj,h.vacant,?_⟩
  · intro x
    rcases h.fits (π x) with a|a <;> simp [inflateB,inflate,a]
  intro i j
  rw [whole_eq c,whole_eq c,accepts_iff c small]
  exact h.ok i j

lemma recover (c : Compression I π) (small : SmallHoles p) (H : Pos n)
    (fits : ∀ x, inflateB π p x = none ∨ inflateB π p x = some (H x)) :
    ∃ Q : Pos 1, (∀ y, p y = none ∨ p y = some (Q y)) ∧ H = inflate π Q := by
  let f := Function.invFun π
  let Q (y : Item 1) := (p y).getD (twist (f y) y (H (f y)))
  refine ⟨Q,?_,?_⟩
  · intro y
    cases h : p y <;> simp [Q,h]
  funext x
  cases h : p (π x) with
  | none =>
    obtain ⟨i,hi⟩ := small _ h
    have back : π (f (π x)) = π x := Function.invFun_eq ⟨x,rfl⟩
    have eq : f (π x) = x :=
      ((c.single _ i).mp (back.trans hi.symm)).trans ((c.single _ i).mp hi.symm).symm
    simp [inflate,Q,h,eq,twist_back]
  | some a =>
    have eq := fits x
    simp only [inflateB,h,Option.map_some,reduceCtorEq,false_or,Option.some.injEq] at eq
    simpa only [inflate,Q,h,Option.getD_some] using eq.symm

lemma spare_iff (c : Compression I π) (small : SmallHoles p) (s : Col) :
    Spare v (inflateB π p) s ↔ Spare (scores π v) p s := by
  constructor
  · rintro ⟨H,r,h⟩
    obtain ⟨Q,fits,rfl⟩ := recover c small H h.fits
    refine ⟨Q,r,fits,h.inj,h.vacant,?_⟩
    intro i j
    have eq := h.ok i j
    rw [whole_eq c,whole_eq c,accepts_iff c small] at eq
    exact eq
  rintro ⟨Q,r,h⟩
  exact ⟨_,_,inflate_seat c small h⟩

lemma rule_iff (c : Compression I π) (small : SmallHoles p) (s : Col) :
    Rule v low (inflateB π p) s ↔ Rule (scores π v) (low ∘ expand π) p s := by
  simp only [Rule,Few,Tag,spare_iff c small,part_eq,scores,Function.comp_apply]

lemma correct (c : Compression I π) (inj : ∀ i, Function.Injective (v i))
    (low : Bag (n+7) → Prop) :
    Correct (scores π v) (low ∘ expand π)
      (lowerColor v ∘ inflateB π) (upperColor v low ∘ inflateB π) := by
  constructor
  · intro p hp
    have bases (s : Col) : (part (inflateB π p) s).Nonempty := by
      obtain ⟨x,hx⟩ := hp s
      obtain ⟨i,rfl⟩ := c.onto x
      rw [part_eq]
      exact ⟨i,(mem_expand _ _ _).mpr hx⟩
    refine ⟨fun i => paint (v i) (inflateB π p),?_,rfl⟩
    intro i
    have h : EfFlag.best (fun s => v i (part (inflateB π p) s))
        (paint (v i) (inflateB π p)) :=
      EfPaint.wins (v i) (inj i) _ bases (Equiv.refl Col)
    simpa only [part_eq,scores] using h
  intro p small h
  have uniq : ∃! s, Rule v low (inflateB π p) s := by
    simpa only [ExistsUnique,rule_iff c small] using h
  apply (rule_iff c small _).mp
  rw [Function.comp_apply,upper_eq uniq uniq.choose_spec.1]
  exact uniq.choose_spec.1

lemma expand_short (c : Compression I π) (small : SmallHoles p) {Y Z : Bag 8}
    (h : SmallShort p Y Z) : Short (expand π Y) (expand π Z) := by
  rcases h with rfl|⟨x,hx,free,rfl⟩
  · exact Or.inl rfl
  obtain ⟨i,rfl⟩ := small x free
  exact Or.inr ⟨I i,by rw [mem_expand,front_eq c];exact hx,expand_erase c Z i⟩

lemma restrict_sep (c : Compression I π) (small : SmallHoles p)
    (sep : Separated v low (inflateB π p)) :
    SmallSeparated (scores π v) (low ∘ expand π) p := by
  intro Q r t h
  obtain ⟨free,used⟩ := sep _ _ _ (inflate_seat c small h)
  simp only [whole_eq c] at free used
  exact ⟨fun y hy => free _ (expand_short c small hy),
    fun i y hy => used i _ (expand_short c small hy)⟩

private lemma small_mark (Q : Pos 1) : SmallHoles (mark Q (univ.image front)) := by
  intro y hy
  by_cases h : y ∈ univ.image front
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,hi⟩
  simp [mark,h] at hy

private lemma mark_again {k : ℕ} (G H : Pos k) (S : Finset (Item k)) :
    mark H S = mark G S ↔
      ∀ x, mark G S x = none ∨ mark G S x = some (H x) := by
  constructor
  · intro h x
    rw [← h]
    by_cases hx : x ∈ S <;> simp [mark,hx]
  intro h
  funext x
  by_cases hx : x ∈ S
  · simp [mark,hx]
  simpa [mark,hx] using ((h x).resolve_left (by simp [mark,hx])).symm

lemma completion (c : Compression I π) (Q : Pos 1) (H : Pos n)
    (h : mark H (univ.image I) = mark (inflate π Q) (univ.image I)) :
    ∃ P : Pos 1, mark P (univ.image front) = mark Q (univ.image front) ∧ H = inflate π P := by
  rw [mark_again,← mark_eq c Q univ] at h
  obtain ⟨P,hp,hh⟩ := recover c (small_mark Q) H h
  exact ⟨P,(mark_again _ _ _).mpr hp,hh⟩

lemma three_marks (c : Compression I π) (G : Pos 1) (a b d : Col) :
    inflateB π (mark G {front a,front b,front d}) =
      mark (inflate π G) {I a,I b,I d} := by
  simpa only [image_insert,image_singleton] using mark_eq c G {a,b,d}

lemma label_eq (c : Compression I π) (U : B n → Col) (Q : Pos 1) :
    label (U ∘ inflateB π) Q front = label U (inflate π Q) I := by
  simp only [label,Function.comp_apply,three_marks c]

lemma rainbow_iff (c : Compression I π) (L : B n → Col) (Q : Pos 1) (σ : Col → Col) :
    rainbow (L ∘ inflateB π) Q (front ∘ σ) ↔ rainbow L (inflate π Q) (I ∘ σ) := by
  have h0 := mark_eq c Q ∅
  have h1 := mark_eq c Q {σ 3}
  have h2 := mark_eq c Q {σ 2,σ 3}
  simp only [image_empty,image_insert,image_singleton] at h0 h1 h2
  simp only [rainbow,lowerStep,R,Function.comp_apply,h0,h1,h2,three_marks c]

lemma preserve (c : Compression I π) (L U : B n → Col) (Q P : Pos 1) (σ : Col → Col) :
    preserved (L ∘ inflateB π) (U ∘ inflateB π) Q front P (front ∘ σ) →
    preserved L U (inflate π Q) I (inflate π P) (I ∘ σ) := by
  rintro ⟨rain,lab⟩
  refine ⟨(rainbow_iff c L P σ).mp rain,?_⟩
  simpa only [label,Function.comp_apply,three_marks c] using lab

theorem reduce (eight : Eight) (n : ℕ) : Tests n := by
  intro v low inj G I hi live sep rain diff
  obtain ⟨π,Q,c,core,rfl⟩ := compress G hi live
  let L := lowerColor v
  let U := upperColor v low
  have hsep : SmallSeparated (scores π v) (low ∘ expand π) (mark Q (univ.image front)) :=
    restrict_sep c (small_mark Q) (by rw [mark_eq c];exact sep)
  have r : rainbow (L ∘ inflateB π) Q front := (rainbow_iff c L Q id).mpr rain
  have d : label (U ∘ inflateB π) Q front ≠ (U ∘ inflateB π) (mark Q (univ.image front)) := by
    rw [label_eq c,Function.comp_apply,mark_eq c]
    exact diff
  obtain ⟨repeatCase,distinctCase⟩ := eight _ _
    (fun i => (inj i).comp (expand_inj c)) _ _ (correct c inj low) Q core hsep r d
  rw [dest_eq c Q]
  constructor
  · intro bad
    obtain ⟨ne,keep⟩ := repeatCase bad
    exact ⟨ne,preserve c L U Q Q _ keep⟩
  intro good i H h eq
  obtain ⟨P,hp,rfl⟩ := completion c Q H h
  have goal : physical P ∘ (front ∘ adj i) = physical Q ∘ front := by
    rw [← Function.comp_assoc,← dest_eq c P]
    exact eq
  exact preserve c L U Q P (adj i) (distinctCase good i P hp goal)

/-- The fixed finite test suffices irrespective of the item count. -/
theorem conditional {m : ℕ} (eight : Eight) (v : TripleProfile m) : Covered v :=
  EfCover.conditional (reduce eight (m+21)) v
end EfEight

namespace EfEight
open EfBox EfTests EfCycle EfCoverSum EfCover Finset
open EfVacant (Bag TripleProfile)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

abbrev Ranks := Fin 3 → Bag 8 → Fin 256

def asReal (r : Ranks) : TripleProfile 8 := fun i X => ((r i X).val : ℝ)

def SameOrder (v w : TripleProfile 8) :=
  ∀ i X Y, v i X < v i Y ↔ w i X < w i Y

/-- For a strict order the lower segment cardinality is a distinct integer
between zero and 255 for every bundle. -/
lemma ranks_exist (v : TripleProfile 8) (inj : ∀ i, Function.Injective (v i)) :
    ∃ r : Ranks, (∀ i, Function.Injective (r i)) ∧ SameOrder (asReal r) v := by
  classical
  let below (i : Fin 3) (X : Bag 8) := univ.filter (fun Y => v i Y < v i X)
  have bound (i X) : (below i X).card < 256 := by
    have h : (below i X).card < (univ : Finset (Bag 8)).card := by
      apply card_lt_card
      refine ⟨filter_subset _ _,fun h => ?_⟩
      exact (lt_irrefl (v i X)) (mem_filter.mp (h (mem_univ X))).2
    rw [card_univ,Fintype.card_finset,Fintype.card_fin] at h
    exact h
  let r : Ranks := fun i X => ⟨_,bound i X⟩
  have sub (i X Y) (h : v i X ≤ v i Y) : below i X ⊆ below i Y := by
    intro Z hz
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  have eq : SameOrder (asReal r) v := by
    intro i X Y
    change ((below i X).card : ℝ) < ((below i Y).card : ℝ) ↔ _
    rw [Nat.cast_lt]
    constructor
    · intro h
      exact lt_of_not_ge (fun le => h.not_ge (card_le_card (sub i Y X le)))
    intro h
    apply card_lt_card
    refine ⟨sub _ _ _ h.le,fun back => ?_⟩
    have hx : X ∈ below i Y := mem_filter.mpr ⟨mem_univ _,h⟩
    exact (lt_irrefl (v i X)) (mem_filter.mp (back hx)).2
  refine ⟨r,?_,eq⟩
  intro i X Y h
  have he : asReal r i X = asReal r i Y := by simp only [asReal,h]
  apply inj i
  exact le_antisymm
    (le_of_not_gt (fun lt => ((eq i Y X).mpr lt).ne he.symm))
    (le_of_not_gt (fun lt => ((eq i X Y).mpr lt).ne he))

variable {v w : TripleProfile 8}

lemma SameOrder.weak (e : SameOrder v w) (i X Y) :
    v i X ≤ v i Y ↔ w i X ≤ w i Y := by
  rw [← not_lt,← not_lt,e i Y X]

lemma SameOrder.seat (e : SameOrder v w) (p : B 1) (G : Pos 1)
    (r : Fin 3 → Col) (t : Col) :
    Seated v p G r t ↔ Seated w p G r t := by
  have pass (i : Fin 3) (A B' : Bag 8) :
      accepts p (v i) A B' ↔ accepts p (w i) A B' := by
    simp only [accepts,e.weak]
  constructor
  · intro h
    exact ⟨h.fits,h.inj,h.vacant,fun i j => (pass i _ _).mp (h.ok i j)⟩
  intro h
  exact ⟨h.fits,h.inj,h.vacant,fun i j => (pass i _ _).mpr (h.ok i j)⟩

lemma SameOrder.spare (e : SameOrder v w) (p : B 1) (t : Col) :
    Spare v p t ↔ Spare w p t := by
  simp only [Spare,e.seat]

lemma SameOrder.rule (e : SameOrder v w) (low : Bag 8 → Prop) (p : B 1) (t : Col) :
    Rule v low p t ↔ Rule w low p t := by
  have lt : ∀ i X Y, v i X < v i Y ↔ w i X < w i Y := e
  simp only [Rule,Tag,e.spare,lt]

lemma SameOrder.correct (e : SameOrder v w) (low : Bag 8 → Prop) (L U : B 1 → Col) :
    Correct v low L U ↔ Correct w low L U := by
  have lt : ∀ i X Y, v i X < v i Y ↔ w i X < w i Y := e
  simp only [Correct,EfFlag.best,ExistsUnique,e.rule,lt]

lemma SameOrder.separated (e : SameOrder v w) (low : Bag 8 → Prop) (p : B 1) :
    SmallSeparated v low p ↔ SmallSeparated w low p := by
  simp only [SmallSeparated,e.seat]

/-- A fixed finite input with three rankings, a bit on each bundle and two
color maps on the partial boards of eight items. -/
def Ranked :=
  ∀ (r : Ranks) (low : Bag 8 → Bool), (∀ i, Function.Injective (r i)) →
  ∀ (L U : B 1 → Col), Correct (asReal r) (fun X => low X = true) L U →
  ∀ (G : Pos 1), (∀ s, physical G (back s) = s) →
  SmallSeparated (asReal r) (fun X => low X = true) (mark G (univ.image front)) →
  rainbow L G front → label U G front ≠ U (mark G (univ.image front)) →
    (¬ Function.Injective (physical G ∘ front) →
      again (physical G ∘ front) ≠ 0 ∧
      preserved L U G front G (front ∘ Equiv.swap 0 (again (physical G ∘ front)))) ∧
    (Function.Injective (physical G ∘ front) →
      ∀ (i : Fin 3) (H : Pos 1), mark H (univ.image front) = mark G (univ.image front) →
      physical H ∘ (front ∘ adj i) = physical G ∘ front →
      preserved L U G front H (front ∘ adj i))

theorem ranked_iff : Ranked ↔ Eight := by
  classical
  constructor
  · intro test v low inj L U good G tail sep
    obtain ⟨r,hi,eq⟩ := ranks_exist v inj
    let b := fun X => decide (low X)
    have hb : (fun X => b X = true) = low := by funext X; simp [b]
    have correct := (eq.correct low L U).mpr good
    have small := (eq.separated low _).mpr sep
    rw [← hb] at correct small
    exact test r b hi L U correct G tail small
  intro test r low hi
  have real_inj (i : Fin 3) : Function.Injective (asReal r i) := by
    intro A B h
    apply hi i
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) h
  exact test (asReal r) (fun X => low X = true) real_inj

theorem finite_conditional {m : ℕ} (test : Ranked) (v : TripleProfile m) : Covered v :=
  EfEight.conditional (ranked_iff.mp test) v
end EfEight

open EfVacant in
theorem ef1_four_covered_of_eight_item_test (test : EfEight.Ranked) {m : ℕ} (v : TripleProfile m) :
    ∃ X R, Available v X R ∧ ∃ i y, Short y (R i) ∧ possible v y := EfEight.finite_conditional test v
