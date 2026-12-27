import AFTD.Prelude

/-!
# half_bundle_price_forest_decomposition

Topic: fair_division   Node: 844fcd2711ce

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

In a tree of rows rooted at a leaf, every internal row has three incident goods and each leaf has one incident good and a private good. Goods are counted by occurrence. For any real good prices there is a decomposition by the specified recursive cuts into paths of one to three rows, with two neighboring goods per row. The sum over paths of five minus the number of rows times the cheapest price on the path is at most the sum of the good prices of the tree.
-/

noncomputable section
namespace HalfForest

/-!
Rows are the vertices of a tree. A leaf row has a private good and a shared
good, an internal row has three shared goods. Root the tree at an exterior
leaf. A branch excludes its incoming good. The types below keep all row and
good labels in the resulting paths.
-/

inductive Branch (I G : Type) where
  | leaf (i : I) (a : G)
  | node (i : I) (x y : G) (left right : Branch I G)

/-- A path written in order, with each row incident to its two adjacent goods. -/
inductive Track (I G : Type) where
  | one (i : I) (a b : G)
  | two (i j : I) (a b c : G)
  | three (i j k : I) (a b c d : G)

/-- The last row reserves a slot for the incoming good. -/
inductive Arm (I G : Type) where
  | one (i : I) (a : G)
  | two (i j : I) (a b : G)

variable {I G : Type}

def closeArm (x : G) : Arm I G → Track I G
  | .one i a => .one i a x
  | .two i j a b => .two i j a b x

def extendArm (k : I) (x y : G) : Arm I G → Track I G
  | .one i a => .two i k a x y
  | .two i j a b => .three i j k a b x y

/-- A closed branch drops the incoming incidence. An open one keeps it.
Each node keeps two of its three incidences and every good is used.
The constructors give sufficient choices for the price bound. -/
inductive Plan : Branch I G → Option (Arm I G) → List (Track I G) → Prop where
  | leaf (i : I) (a : G) :
      Plan (.leaf i a) (some (.one i a)) []
  | cherry (i j k : I) (x y a b : G) :
      Plan (.node i x y (.leaf j a) (.leaf k b)) none [.three j i k a x y b]
  | takeLeft (i : I) (x y : G) {T U : Branch I G} {A : Arm I G}
      {L R : List (Track I G)} :
      Plan T (some A) L → Plan U none R →
      Plan (.node i x y T U) none (extendArm i x y A :: (L ++ R))
  | takeRight (i : I) (x y : G) {T U : Branch I G} {A : Arm I G}
      {L R : List (Track I G)} :
      Plan T none L → Plan U (some A) R →
      Plan (.node i x y T U) none (extendArm i y x A :: (L ++ R))
  | dropLeft (i : I) (x y : G) {T U : Branch I G} {A : Arm I G}
      {L R : List (Track I G)} :
      Plan T (some A) L → Plan U none R →
      Plan (.node i x y T U) (some (.one i y)) (closeArm x A :: (L ++ R))
  | dropRight (i : I) (x y : G) {T U : Branch I G} {A : Arm I G}
      {L R : List (Track I G)} :
      Plan T none L → Plan U (some A) R →
      Plan (.node i x y T U) (some (.one i x)) (closeArm y A :: (L ++ R))
  | keepLeftLeaf (i j : I) (x y a : G) {U : Branch I G} {A : Arm I G}
      {R : List (Track I G)} :
      Plan U (some A) R →
      Plan (.node i x y (.leaf j a) U) (some (.two j i a x)) (closeArm y A :: R)
  | keepRightLeaf (i k : I) (x y b : G) {T : Branch I G} {A : Arm I G}
      {L : List (Track I G)} :
      Plan T (some A) L →
      Plan (.node i x y T (.leaf k b)) (some (.two k i b y)) (closeArm x A :: L)

/-- The exterior row i has private good a and shares x with the branch T. -/
inductive Decomposition (i : I) (a x : G) (T : Branch I G) : List (Track I G) → Prop where
  | separate {L : List (Track I G)} :
      Plan T none L → Decomposition i a x T (.one i a x :: L)
  | join {A : Arm I G} {L : List (Track I G)} :
      Plan T (some A) L → Decomposition i a x T (extendArm i x a A :: L)

def budget (f : G → ℝ) : Branch I G → ℝ
  | .leaf _ a => f a
  | .node _ x y T U => f x + f y + budget f T + budget f U

/-- A path of k rows pays (5−k) times its cheapest good. -/
def toll (f : G → ℝ) : Track I G → ℝ
  | .one _ a b => 4 * min (f a) (f b)
  | .two _ _ a b c => 3 * min (min (f a) (f b)) (f c)
  | .three _ _ _ a b c d => 2 * min (min (f a) (f b)) (min (f c) (f d))

def bill (f : G → ℝ) (L : List (Track I G)) : ℝ :=
  (L.map (toll f)).sum

/-- The largest charge when appending an extra row to this arm. -/
def reserve (f : G → ℝ) : Arm I G → ℝ
  | .one _ a => 3 * f a
  | .two _ _ a b => 2 * min (f a) (f b)

lemma bill_nil (f : G → ℝ) : bill (I := I) f [] = 0 := by simp [bill]

lemma bill_cons (f : G → ℝ) (p : Track I G) (L : List (Track I G)) :
    bill f (p :: L) = toll f p + bill f L := by simp [bill]

lemma bill_append (f : G → ℝ) (L R : List (Track I G)) :
    bill f (L ++ R) = bill f L + bill f R := by simp [bill]

lemma close_le (f : G → ℝ) (x : G) (A : Arm I G) :
    toll f (closeArm x A) ≤ reserve f A + f x := by
  cases A with
  | one i a =>
    simp only [toll, closeArm, reserve]
    linarith only [min_le_left (f a) (f x), min_le_right (f a) (f x)]
  | two i j a b =>
    simp only [toll, closeArm, reserve]
    linarith only [min_le_left (min (f a) (f b)) (f x),
      min_le_right (min (f a) (f b)) (f x)]

lemma extend_le (f : G → ℝ) (i : I) (x y : G) (A : Arm I G) :
    toll f (extendArm i x y A) ≤ reserve f A := by
  cases A with
  | one j a =>
    simp only [toll, extendArm, reserve]
    linarith only [min_le_left (min (f a) (f x)) (f y), min_le_left (f a) (f x)]
  | two j k a b =>
    simp only [toll, extendArm, reserve]
    linarith only [min_le_left (min (f a) (f b)) (min (f x) (f y))]

lemma triple_le (x y z : ℝ) : 3 * min (min x y) z ≤ x + y + z := by
  linarith only [min_le_left x y, min_le_right x y, min_le_left (min x y) z,
    min_le_right (min x y) z]

/-- The saving on the closed plan pays the potential excess on the open plan. -/
structure Balance (f : G → ℝ) (T : Branch I G) (s : ℝ) : Prop where
  closed : ∃ L, Plan T none L ∧ bill f L ≤ budget f T - s
  attached : ∃ A L, Plan T (some A) L ∧ bill f L + reserve f A ≤ budget f T + s

lemma cherry_balance (f : G → ℝ) (i j k : I) (x y a b : G) :
    ∃ s, Balance f (.node i x y (.leaf j a) (.leaf k b)) s := by
  refine ⟨2 * min (min (f a) (f x)) (min (f y) (f b)), ?_⟩
  have h₁ := min_le_left (f a) (f x)
  have h₂ := min_le_right (f a) (f x)
  have h₃ := min_le_left (f y) (f b)
  have h₄ := min_le_right (f y) (f b)
  constructor
  · refine ⟨_, Plan.cherry i j k x y a b, ?_⟩
    simp only [bill_cons, bill_nil, toll, budget]
    linarith only [h₁,h₂,h₃,h₄,min_le_left (min (f a) (f x)) (min (f y) (f b)),
      min_le_right (min (f a) (f x)) (min (f y) (f b))]
  · rcases le_total (min (f a) (f x)) (min (f y) (f b)) with h|h
    · refine ⟨_,_,Plan.keepRightLeaf i k x y b (Plan.leaf j a),?_⟩
      simp only [bill_cons, bill_nil, toll, closeArm, budget, reserve]
      rw [min_comm (f b) (f y), min_eq_left h]
      linarith only [h₁,h₂,h₃,h₄]
    · refine ⟨_,_,Plan.keepLeftLeaf i j x y a (Plan.leaf k b),?_⟩
      simp only [bill_cons, bill_nil, toll, closeArm, budget, reserve]
      rw [min_comm (f b) (f y), min_eq_right h]
      linarith only [h₁,h₂,h₃,h₄]

lemma left_leaf_balance (f : G → ℝ) (i j : I) (x y a : G) {U : Branch I G}
    {s : ℝ} (h : Balance f U s) :
    Balance f (.node i x y (.leaf j a) U) s := by
  constructor
  · obtain ⟨R,hR,cR⟩ := h.closed
    refine ⟨_,Plan.takeLeft i x y (Plan.leaf j a) hR,?_⟩
    simp only [bill_cons, bill_append, bill_nil, toll, extendArm, budget]
    linarith only [cR,triple_le (f a) (f x) (f y)]
  · obtain ⟨A,R,hR,cR⟩ := h.attached
    refine ⟨_,_,Plan.keepLeftLeaf i j x y a hR,?_⟩
    simp only [bill_cons, budget, reserve]
    linarith only [cR, close_le f y A, min_le_left (f a) (f x), min_le_right (f a) (f x)]

lemma right_leaf_balance (f : G → ℝ) (i k : I) (x y b : G) {T : Branch I G}
    {s : ℝ} (h : Balance f T s) :
    Balance f (.node i x y T (.leaf k b)) s := by
  constructor
  · obtain ⟨L,hL,cL⟩ := h.closed
    refine ⟨_,Plan.takeRight i x y hL (Plan.leaf k b),?_⟩
    simp only [bill_cons, bill_append, bill_nil, toll, extendArm, budget]
    linarith only [cL,triple_le (f b) (f y) (f x)]
  · obtain ⟨A,L,hL,cL⟩ := h.attached
    refine ⟨_,_,Plan.keepRightLeaf i k x y b hL,?_⟩
    simp only [bill_cons, budget, reserve]
    linarith only [cL, close_le f x A, min_le_left (f b) (f y), min_le_right (f b) (f y)]

lemma internal_balance (f : G → ℝ) (i : I) (x y : G) {T U : Branch I G}
    {s t : ℝ} (h : Balance f T s) (h' : Balance f U t) :
    Balance f (.node i x y T U) (f x + f y) := by
  obtain ⟨L,hL,cL⟩ := h.closed
  obtain ⟨R,hR,cR⟩ := h'.closed
  obtain ⟨A,L',hL',cL'⟩ := h.attached
  obtain ⟨B,R',hR',cR'⟩ := h'.attached
  constructor
  · rcases le_total s t with hst|hst
    · refine ⟨_,Plan.takeLeft i x y hL' hR,?_⟩
      rw [bill_cons, bill_append, budget]
      linarith only [cL', cR, extend_le f i x y A, hst]
    · refine ⟨_,Plan.takeRight i x y hL hR',?_⟩
      rw [bill_cons, bill_append, budget]
      linarith only [cL, cR', extend_le f i y x B, hst]
  · rcases le_total (s + f y) (t + f x) with hst|hst
    · refine ⟨_,_,Plan.dropLeft i x y hL' hR,?_⟩
      rw [bill_cons, bill_append, budget, reserve]
      linarith only [cL', cR, close_le f x A, hst]
    · refine ⟨_,_,Plan.dropRight i x y hL hR',?_⟩
      rw [bill_cons, bill_append, budget, reserve]
      linarith only [cL, cR', close_le f y B, hst]

lemma branch_balance (f : G → ℝ) (T : Branch I G) :
    (∃ i a, T = .leaf i a) ∨ ∃ s, Balance f T s := by
  induction T with
  | leaf i a => exact Or.inl ⟨i,a,rfl⟩
  | node i x y T U ihT ihU =>
    right
    rcases ihT with ⟨j,a,rfl⟩ | ⟨s,hs⟩
    · rcases ihU with ⟨k,b,rfl⟩ | ⟨t,ht⟩
      · exact cherry_balance f i j k x y a b
      · exact ⟨t,left_leaf_balance f i j x y a ht⟩
    · rcases ihU with ⟨k,b,rfl⟩ | ⟨t,ht⟩
      · exact ⟨s,right_leaf_balance f i k x y b hs⟩
      · exact ⟨_,internal_balance f i x y hs ht⟩

end HalfForest
end

open HalfForest

theorem half_bundle_price_forest_decomposition
    {I G : Type} (f : G → ℝ) (i : I) (a x : G) (T : Branch I G) :
    ∃ L, Decomposition i a x T L ∧ bill f L ≤ f a + f x + budget f T := by
  rcases branch_balance f T with ⟨j,b,rfl⟩ | ⟨s,hs⟩
  · refine ⟨_,Decomposition.join (Plan.leaf j b),?_⟩
    simp only [bill_cons, bill_nil, toll, extendArm, budget]
    linarith only [HalfForest.triple_le (f b) (f x) (f a)]
  · rcases le_total s (f a + f x) with h|h
    · obtain ⟨A,L,hL,cL⟩ := hs.attached
      refine ⟨_,Decomposition.join hL,?_⟩
      rw [bill_cons]
      linarith only [cL, extend_le f i x a A, h]
    · obtain ⟨L,hL,cL⟩ := hs.closed
      refine ⟨_,Decomposition.separate hL,?_⟩
      rw [bill_cons,toll]
      linarith only [cL,h,min_le_left (f a) (f x),min_le_right (f a) (f x)]
