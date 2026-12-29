import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionTwinObstruction
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# not_matching_retention_block_budget

Topic: combinatorics   Node: b8ac2f9c2d5a

Provenance: helper lemma. IN-3377, OP-4566. Proposed obstruction to matching_retention_block_budget. See recursive.md and experiments 91321–91322.

There is a saturated family for which no partition into winning parts pays the block budget, so the proposed intermediate universal bound fails. This would leave open the original upper bound on maximum matching retention.
-/

/-!
IN-3377, OP-4566. The finite checks for the three-cell core on 21 points.
Experiments 91350 and 91363. Points are numbered from 0 to 6.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 800000
namespace Retain.Seven
open Finset

abbrev Cell := Finset (Fin 7)

def lines : Finset Cell :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

def win (I : Cell) : Prop := ∃ L ∈ lines, L ⊆ I

instance decWin (I : Cell) : Decidable (win I) := by
  unfold win
  infer_instance

theorem line_data :
    lines.card = 7 ∧
    (∀ L ∈ lines, L.card = 3) ∧
    (∀ L ∈ lines, ∀ K ∈ lines, L ≠ K → (L ∩ K).card = 1 ∧ (L ∪ K).card = 5) ∧
    (∀ p : Fin 7, (lines.filter fun L => p ∈ L).card = 3) := by
  decide +kernel

theorem win_dual : ∀ I : Cell, win Iᶜ ↔ ¬ win I := by decide +kernel

theorem win_mono : Monotone win := by
  rintro I J hIJ ⟨L, hL, hLI⟩
  exact ⟨L, hL, hLI.trans hIJ⟩

theorem win_small : ∀ I : Cell, win I →
    3 ≤ I.card ∧ (I.card = 3 ↔ I ∈ lines) ∧
    (I.card ≤ 4 → (lines.filter fun L => L ⊆ I).card = 1) := by
  decide +kernel

def fours : Finset Cell := (univ.powersetCard 4 : Finset Cell).filter win
def pairs : Finset Cell := univ.powersetCard 2

def removable (A : Cell) : Cell := A.filter fun i => win (A.erase i)

def pool : Multiset Cell :=
  Multiset.replicate 7 (∅ : Cell) +
  (4 : ℕ) • ((univ : Finset (Fin 7)).val.map (fun i => ({i} : Cell))) +
  (3 : ℕ) • (lines.val.map fun L => Lᶜ) +
  ((univ : Cell).powersetCard 6).val + {univ}

theorem pool_eq : (univ.filter win).val.map removable = pool := by
  decide +kernel

def keptSize (I : Cell) : ℕ := (pool.filter fun B => B ⊆ I).card

structure Row where
  s : ℕ
  q : ℕ
  a : ℕ
  c : ℕ
  deriving DecidableEq

def profile (I : Cell) : Row :=
  ⟨I.card, (lines.filter fun L => L ⊆ I).card, (I.powerset.filter win).card,
    keptSize I - (I.powerset.filter win).card⟩

def table : List Row :=
  [⟨0, 0, 0, 7⟩, ⟨1, 0, 0, 11⟩, ⟨2, 0, 0, 15⟩, ⟨3, 0, 0, 19⟩,
   ⟨3, 1, 1, 18⟩, ⟨4, 0, 0, 26⟩, ⟨4, 1, 2, 21⟩, ⟨5, 2, 7, 23⟩,
   ⟨6, 4, 23, 18⟩, ⟨7, 7, 64, 0⟩]

theorem profile_mem : ∀ I : Cell, profile I ∈ table := by decide +kernel

def Row.b (x : Row) := 2 ^ x.s - x.a
def size (x y z : Row) := x.s + y.s + z.s
def minimalCount (x y z : Row) := x.q * y.q + y.q * z.q + z.q * x.q
def extraCount (x y z : Row) := x.q * y.q * z.s + y.q * z.q * x.s + z.q * x.q * y.s
def winnerCount (x y z : Row) :=
  x.a * y.a * z.a + x.a * y.a * z.b + y.a * z.a * x.b + z.a * x.a * y.b

def traceCount (x y z : Row) :=
  winnerCount x y z +
  (x.c * y.c + x.a * y.c + y.a * x.c) * z.b +
  (y.c * z.c + y.a * z.c + z.a * y.c) * x.b +
  (z.c * x.c + z.a * x.c + x.a * z.c) * y.b

def gamma (x y z : Row) := traceCount x y z + winnerCount x y z - 2 ^ size x y z

def tests (x y z : Row) : Prop :=
  let s := size x y z
  let m := minimalCount x y z
  let r := extraCount x y z
  let g := gamma x y z
  (0 < m → s ≤ 16 → 1721 + 37 * m + 1 ≤ (m + r) * 2 ^ (21 - s)) ∧
  (0 < m → s ≤ 19 → 2160 ≤ g) ∧
  (0 < m → 17 ≤ s → s ≤ 19 → 28 ≤ m ∧ 3 * m ≤ r ∧ 20736 ≤ g) ∧
  (m = 0 → 13 ≤ s → 33054 ≤ g)

theorem scalar_tests : ∀ x ∈ table, ∀ y ∈ table, ∀ z ∈ table, tests x y z := by
  unfold tests
  decide +kernel

theorem profile_tests (I J K : Cell) : tests (profile I) (profile J) (profile K) :=
  scalar_tests _ (profile_mem I) _ (profile_mem J) _ (profile_mem K)

end Retain.Seven

/- The majority core on three seven-point cells. -/
namespace Retain.Seven
open Finset Retain.Twins

abbrev Ground := Fin 7 ⊕ (Fin 7 ⊕ Fin 7)
abbrev Mask := Finset Ground

def join (A B C : Cell) : Mask := A.disjSum (B.disjSum C)

def majority (a b c : Prop) : Prop := (a ∧ b) ∨ (b ∧ c) ∨ (c ∧ a)

def G (X : Mask) : Prop :=
  majority (win X.toLeft) (win X.toRight.toLeft) (win X.toRight.toRight)

/-- Each component contains at most three points. -/
def tight (X : Mask) : Prop :=
  X.toLeft.card ≤ 3 ∧ X.toRight.toLeft.card ≤ 3 ∧ X.toRight.toRight.card ≤ 3

def M (X : Mask) : Prop := G X ∧ X.card = 6
def D (X : Mask) : Prop := G X ∧ X.card ≤ 7 ∧ tight X
def F (X : Mask) : Prop := G X ∧ X.card ≤ 8 ∧ (7 < X.card → tight X)

lemma join_parts (X : Mask) : join X.toLeft X.toRight.toLeft X.toRight.toRight = X := by
  simp only [join, toLeft_disjSum_toRight]

lemma parts_card (X : Mask) :
    X.toLeft.card + (X.toRight.toLeft.card + X.toRight.toRight.card) = X.card := by
  rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight]

lemma left_compl {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Finset (α ⊕ β)) : Xᶜ.toLeft = X.toLeftᶜ := by ext; simp

lemma right_compl {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Finset (α ⊕ β)) : Xᶜ.toRight = X.toRightᶜ := by ext; simp

lemma G_dual (X : Mask) : G Xᶜ ↔ ¬ G X := by
  simp only [G, majority, left_compl, right_compl, win_dual]
  tauto

lemma G_mono : Monotone G := by
  intro X Y h
  have a := win_mono (toLeft_subset_toLeft h)
  have b := win_mono (toLeft_subset_toLeft (toRight_subset_toRight h))
  have c := win_mono (toRight_subset_toRight (toRight_subset_toRight h))
  rintro (⟨x,y⟩|⟨y,z⟩|⟨z,x⟩)
  · exact Or.inl ⟨a x,b y⟩
  · exact Or.inr (Or.inl ⟨b y,c z⟩)
  · exact Or.inr (Or.inr ⟨c z,a x⟩)

lemma tight_down {X Y : Mask} (h : X ⊆ Y) (t : tight Y) : tight X :=
  ⟨(card_le_card (toLeft_subset_toLeft h)).trans t.1,
    (card_le_card (toLeft_subset_toLeft (toRight_subset_toRight h))).trans t.2.1,
    (card_le_card (toRight_subset_toRight (toRight_subset_toRight h))).trans t.2.2⟩

lemma G_shape {X : Mask} (h : G X) :
    6 ≤ X.card ∧ (X.card = 6 →
      (X.toLeft.card = 0 ∨ X.toLeft.card = 3) ∧
      (X.toRight.toLeft.card = 0 ∨ X.toRight.toLeft.card = 3) ∧
      (X.toRight.toRight.card = 0 ∨ X.toRight.toRight.card = 3)) := by
  have n := parts_card X
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    have u := (win_small _ a).1 <;> have v := (win_small _ b).1 <;> omega

lemma M_to_D {X : Mask} (h : M X) : D X := by
  have p := (G_shape h.1).2 h.2
  have n := h.2
  exact ⟨h.1, by omega, by unfold tight; omega⟩

lemma G_contains {X : Mask} (h : G X) : ∃ Y ⊆ X, M Y := by
  have sub {I : Cell} (a : win I) : ∃ J ⊆ I, win J ∧ J.card = 3 := by
    obtain ⟨L,l,k⟩ := a
    exact ⟨L,k,⟨L,l,Subset.refl _⟩,line_data.2.1 _ l⟩
  rcases h with ⟨a,b⟩|⟨b,c⟩|⟨c,a⟩
  · obtain ⟨A,u,p,np⟩ := sub a
    obtain ⟨B,v,q,nq⟩ := sub b
    refine ⟨join A B ∅,disjSum_subset.mpr ⟨u,disjSum_subset.mpr ⟨v,empty_subset _⟩⟩,?_,?_⟩
    · simp only [G,join,toLeft_disjSum,toRight_disjSum]
      exact Or.inl ⟨p,q⟩
    · simp [join,np,nq]
  · obtain ⟨B,v,q,nq⟩ := sub b
    obtain ⟨C,w,r,nr⟩ := sub c
    refine ⟨join ∅ B C,disjSum_subset.mpr ⟨empty_subset _,disjSum_subset.mpr ⟨v,w⟩⟩,?_,?_⟩
    · simp only [G,join,toLeft_disjSum,toRight_disjSum]
      exact Or.inr (Or.inl ⟨q,r⟩)
    · simp [join,nq,nr]
  · obtain ⟨C,w,r,nr⟩ := sub c
    obtain ⟨A,u,p,np⟩ := sub a
    refine ⟨join A ∅ C,disjSum_subset.mpr ⟨u,disjSum_subset.mpr ⟨empty_subset _,w⟩⟩,?_,?_⟩
    · simp only [G,join,toLeft_disjSum,toRight_disjSum]
      exact Or.inr (Or.inr ⟨r,p⟩)
    · simp [join,nr,np]

lemma strict_of_card {X Y : Mask} (h : X ⊆ Y) (k : X.card < Y.card) : X ⊂ Y :=
  ⟨h, fun e => (not_le.mpr k) (card_le_card e)⟩

lemma M_spec (X : Mask) : M X ↔ G X ∧ ∀ Y, Y ⊂ X → ¬ G Y := by
  constructor
  · rintro ⟨g,n⟩
    refine ⟨g,fun Y h u => ?_⟩
    have l := card_lt_card h
    have b := (G_shape u).1
    omega
  · rintro ⟨g,h⟩
    obtain ⟨Y,hy,gy,ny⟩ := G_contains g
    have e := (G_shape g).1
    refine ⟨g,?_⟩
    by_contra b
    exact h Y (strict_of_card hy (by omega)) gy

/-- A minimal winner uses either zero or three points of each component. If all
one-point extensions in X are tight and X has at most two additional points,
then X is tight as well. -/
lemma cap {I J : Cell} (a : I.card = 0 ∨ I.card = 3) (b : J.card ≤ I.card + 2)
    (h : ∀ x ∈ J, (insert x I).card ≤ 3) : J.card ≤ 3 := by
  rcases a with a|a
  · omega
  · have sub : J ⊆ I := by
      intro x hx
      by_contra e
      have v := h x hx
      rw [card_insert_of_notMem e] at v
      omega
    exact (card_le_card sub).trans a.le

lemma tight_of_extensions {A X : Mask} (h : A ⊆ X) (m : M A) (n : X.card ≤ 8)
    (k : ∀ x ∈ X, tight (insert x A)) : tight X := by
  obtain ⟨l,u,v⟩ := (G_shape m.1).2 m.2
  have a := card_le_card (toLeft_subset_toLeft h)
  have b := card_le_card (toLeft_subset_toLeft (toRight_subset_toRight h))
  have c := card_le_card (toRight_subset_toRight (toRight_subset_toRight h))
  have p := parts_card A
  have q := parts_card X
  have e := m.2
  refine ⟨cap l (by omega) ?_,cap u (by omega) ?_,cap v (by omega) ?_⟩
  · intro x hx
    simpa using (k (.inl x) (mem_toLeft.mp hx)).1
  · intro x hx
    simpa using (k (.inr (.inl x)) (mem_toRight.mp (mem_toLeft.mp hx))).2.1
  · intro x hx
    simpa using (k (.inr (.inr x)) (mem_toRight.mp (mem_toRight.mp hx))).2.2

lemma F_spec (X : Mask) : F X ↔ G X ∧ ∀ Y, Y ⊂ X → G Y → D Y := by
  constructor
  · rintro ⟨g,n,t⟩
    refine ⟨g,fun Y h y => ?_⟩
    have l := card_lt_card h
    by_cases a : 7 < X.card
    · exact ⟨y,by omega,tight_down h.1 (t a)⟩
    · have b := (G_shape y).1
      exact M_to_D ⟨y,by omega⟩
  · rintro ⟨g,h⟩
    obtain ⟨A,a,m⟩ := G_contains g
    have p := m.2
    have n : X.card ≤ 8 := by
      by_contra b
      obtain ⟨Y,u,v,e⟩ := exists_subsuperset_card_eq a (show A.card ≤ 8 by omega) (by omega)
      have k := (h _ (strict_of_card v (by omega)) (G_mono u m.1)).2.1
      omega
    refine ⟨g,n,fun l => tight_of_extensions a m n ?_⟩
    intro x hx
    have c := card_insert_le x A
    exact (h _ (strict_of_card (insert_subset hx a) (by omega))
      (G_mono (subset_insert x A) m.1)).2.2

lemma D_spare {X : Mask} (h : D X) : ∃ Y, X ⊂ Y ∧ F Y := by
  have ext3 {I : Cell} (t : I.card ≤ 3) : ∃ J, I ⊆ J ∧ J.card = 3 := by
    obtain ⟨J,a,_,b⟩ := exists_subsuperset_card_eq (subset_univ I) t (by simp)
    exact ⟨J,a,b⟩
  obtain ⟨A,a,p⟩ := ext3 h.2.2.1
  obtain ⟨B,b,q⟩ := ext3 h.2.2.2.1
  obtain ⟨C,c,r⟩ := ext3 h.2.2.2.2
  have sub : X ⊆ join A B C := subset_disjSum.mpr ⟨a,subset_disjSum.mpr ⟨b,c⟩⟩
  have n := h.2.1
  obtain ⟨Y,u,v,e⟩ := exists_subsuperset_card_eq sub (show X.card ≤ 8 by omega)
    (by simp [join,p,q,r])
  refine ⟨Y,strict_of_card u (by omega),G_mono u h.1,e.le,fun _ => tight_down v ?_⟩
  simp [tight,join,p,q,r]

def system : Core Ground where
  G := G
  M := M
  D := D
  F := F
  n := by simp [Ground]
  grows := G_mono
  dual := G_dual
  m_iff := M_spec
  m_size := fun h => h.2
  g_size := fun h => (G_shape h).1
  md := M_to_D
  df := fun h => ⟨h.1,le_trans h.2.1 (by decide),fun k => False.elim (not_lt_of_ge h.2.1 k)⟩
  fg := fun h => h.1
  f_size := fun h => h.2.1
  no_spare := F_spec
  spare := D_spare

lemma split_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : Finset (α ⊕ β) → ℤ) :
    ∑ X, f X = ∑ A : Finset α, ∑ B : Finset β, f (A.disjSum B) := by
  let e : (Finset α × Finset β) ≃ Finset (α ⊕ β) := Finset.sumEquiv.toEquiv.symm
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

lemma num_join (P : Mask → Prop) :
    num P = ∑ A : Cell, ∑ B : Cell, ∑ C : Cell, Retain.Twins.bit (P (join A B C)) := by
  unfold num
  rw [split_sum]
  exact sum_congr rfl fun A _ => split_sum (fun B => Retain.Twins.bit (P (A.disjSum B)))

/- Separate cell counts. The five entries count empties, singletons, pairs,
lines and winning four-sets. Summing each entry over a collection first lets
us count the three families on any product of three collections. -/
structure Load where
  e : ℤ
  u : ℤ
  t : ℤ
  l : ℤ
  f : ℤ
  deriving DecidableEq

def polyM (a b c : Load) :=
  a.l * b.l * c.e + a.l * b.e * c.l + a.e * b.l * c.l

def polyD (a b c : Load) :=
  polyM a b c + a.l * b.l * c.u + a.l * b.u * c.l + a.u * b.l * c.l

def polyF (a b c : Load) :=
  polyD a b c + a.l * b.l * c.t + a.l * b.t * c.l + a.t * b.l * c.l +
  a.l * b.f * c.e + a.l * b.e * c.f + a.f * b.l * c.e +
  a.f * b.e * c.l + a.e * b.l * c.f + a.e * b.f * c.l

abbrev Tag := Fin 8 × Bool

def label (A : Cell) : Tag :=
  (⟨A.card,by have h := card_le_card (subset_univ A); rw [card_univ,Fintype.card_fin] at h; omega⟩,decide (win A))

abbrev hit (x : Tag) : Prop := 3 ≤ x.1.val ∧ x.2 = true
abbrev pass (x y z : Tag) : Prop :=
  (hit x ∧ hit y) ∨ (hit y ∧ hit z) ∨ (hit z ∧ hit x)
def width (x y z : Tag) := x.1.val + (y.1.val + z.1.val)
abbrev narrow (x y z : Tag) := x.1.val ≤ 3 ∧ y.1.val ≤ 3 ∧ z.1.val ≤ 3

def digit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
lemma digit_bit (p : Prop) [Decidable p] : digit p = Retain.Twins.bit p := by
  by_cases e : p <;> simp [digit,Retain.Twins.bit,e]

def loadTag (x : Tag) : Load :=
  ⟨digit (x.1.val = 0),digit (x.1.val = 1),digit (x.1.val = 2),
    digit (hit x ∧ x.1.val = 3),digit (hit x ∧ x.1.val = 4)⟩

def atom (A : Cell) : Load := loadTag (label A)

lemma hit_label (A : Cell) : hit (label A) ↔ win A := by
  simp only [hit,label,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(win_small _ h).1,h⟩⟩

lemma label_val (A : Cell) : (label A).1.val = A.card := rfl

set_option maxHeartbeats 1500000 in
theorem load_check : ∀ x y z : Tag,
    digit (pass x y z ∧ width x y z = 6) =
      polyM (loadTag x) (loadTag y) (loadTag z) ∧
    digit (pass x y z ∧ width x y z ≤ 7 ∧ narrow x y z) =
      polyD (loadTag x) (loadTag y) (loadTag z) ∧
    digit (pass x y z ∧ width x y z ≤ 8 ∧ (7 < width x y z → narrow x y z)) =
      polyF (loadTag x) (loadTag y) (loadTag z) := by
  decide +kernel

lemma atom_check (A B C : Cell) :
    Retain.Twins.bit (M (join A B C)) = polyM (atom A) (atom B) (atom C) ∧
    Retain.Twins.bit (D (join A B C)) = polyD (atom A) (atom B) (atom C) ∧
    Retain.Twins.bit (F (join A B C)) = polyF (atom A) (atom B) (atom C) := by
  have h := load_check (label A) (label B) (label C)
  simp only [digit_bit] at h
  simpa only [M,D,F,G,tight,majority,join,card_disjSum,toLeft_disjSum,toRight_disjSum,
    pass,width,narrow,hit_label,label_val,atom] using h

def tally (U : Finset Cell) : Load :=
  ⟨∑ A ∈ U, (atom A).e, ∑ A ∈ U, (atom A).u, ∑ A ∈ U, (atom A).t,
    ∑ A ∈ U, (atom A).l, ∑ A ∈ U, (atom A).f⟩

def box (U V W : Finset Cell) (X : Mask) : Prop :=
  X.toLeft ∈ U ∧ X.toRight.toLeft ∈ V ∧ X.toRight.toRight ∈ W

lemma num_box (P : Mask → Prop) (U V W : Finset Cell) :
    num (fun X => P X ∧ box U V W X) =
      ∑ A ∈ U, ∑ B ∈ V, ∑ C ∈ W, Retain.Twins.bit (P (join A B C)) := by
  rw [num_join]
  have allU (T : Finset Cell) : T = univ.filter (fun X => X ∈ T) := by ext; simp
  conv_rhs => rw [allU U,allU V,allU W]
  simp only [sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases a : A ∈ U
  · rw [if_pos a]
    refine sum_congr rfl fun B _ => ?_
    by_cases b : B ∈ V
    · rw [if_pos b]
      refine sum_congr rfl fun C _ => ?_
      by_cases c : C ∈ W
      · have t : box U V W (join A B C) := by
          simp only [box,join,toLeft_disjSum,toRight_disjSum,a,b,c,and_true]
        simp only [t,and_true,if_pos c]
      · simp [box,join,c,Retain.Twins.bit]
    · simp [box,join,b,Retain.Twins.bit]
  · simp [box,join,a,Retain.Twins.bit]

lemma num_box_M (U V W : Finset Cell) :
    num (fun X => M X ∧ box U V W X) = polyM (tally U) (tally V) (tally W) := by
  rw [num_box]
  simp only [fun A B C => (atom_check A B C).1,polyM,tally,sum_add_distrib,← mul_sum,← sum_mul]

lemma num_box_D (U V W : Finset Cell) :
    num (fun X => D X ∧ box U V W X) = polyD (tally U) (tally V) (tally W) := by
  rw [num_box]
  simp only [fun A B C => (atom_check A B C).2.1,polyD,polyM,tally,sum_add_distrib,
    ← mul_sum,← sum_mul]

lemma num_box_F (U V W : Finset Cell) :
    num (fun X => F X ∧ box U V W X) = polyF (tally U) (tally V) (tally W) := by
  rw [num_box]
  simp only [fun A B C => (atom_check A B C).2.2,polyF,polyD,polyM,tally,sum_add_distrib,
    ← mul_sum,← sum_mul]

def fullLoad : Load := ⟨1,7,21,7,28⟩
def subLoad (x : Row) : Load :=
  ⟨1,x.s,(x.s.choose 2 : ℕ),x.q,(x.q * (x.s - 3) : ℕ)⟩

lemma tally_full : tally univ = fullLoad := by decide +kernel

lemma tally_sub : ∀ I : Cell, tally I.powerset = subLoad (profile I) := by
  decide +kernel

lemma box_sub (I J K : Cell) (X : Mask) :
    box I.powerset J.powerset K.powerset X ↔ X ⊆ join I J K := by
  simp only [box,mem_powerset,join,subset_disjSum]

lemma sub_M (I J K : Cell) :
    num (fun X => M X ∧ X ⊆ join I J K) =
      (minimalCount (profile I) (profile J) (profile K) : ℤ) := by
  have h := num_box_M I.powerset J.powerset K.powerset
  simp only [box_sub,tally_sub] at h
  rw [h]
  simp only [polyM,subLoad,minimalCount,Nat.cast_mul,Nat.cast_add]
  ring

lemma sub_D (I J K : Cell) :
    num (fun X => D X ∧ X ⊆ join I J K) =
      ((minimalCount (profile I) (profile J) (profile K) +
        extraCount (profile I) (profile J) (profile K) : ℕ) : ℤ) := by
  have h := num_box_D I.powerset J.powerset K.powerset
  simp only [box_sub,tally_sub] at h
  rw [h]
  simp only [polyD,polyM,subLoad,minimalCount,extraCount,Nat.cast_mul,Nat.cast_add]
  ring

lemma num_M : num system.M = 147 := by
  change num M = _
  have h := num_box_M univ univ univ
  simp only [box,mem_univ,and_true,tally_full] at h
  rw [h]
  decide +kernel

lemma num_D : num system.D = 1176 := by
  change num D = _
  have h := num_box_D univ univ univ
  simp only [box,mem_univ,and_true,tally_full] at h
  rw [h]
  decide +kernel

lemma num_F : num system.F = 5439 := by
  change num F = _
  have h := num_box_F univ univ univ
  simp only [box,mem_univ,and_true,tally_full] at h
  rw [h]
  decide +kernel

def containsPoint (p : Fin 7) : Finset Cell := univ.filter (fun X => p ∈ X)
def pointLoad : Load := ⟨0,1,6,3,16⟩

lemma tally_point : ∀ p : Fin 7, tally (containsPoint p) = pointLoad := by
  decide +kernel

lemma point_counts (p : Ground) :
    num (fun X => system.M X ∧ p ∈ X) = 42 ∧
    num (fun X => system.D X ∧ p ∈ X) = 385 ∧
    num (fun X => system.F X ∧ p ∈ X) = 1953 := by
  change num (fun X => M X ∧ p ∈ X) = _ ∧
    num (fun X => D X ∧ p ∈ X) = _ ∧ num (fun X => F X ∧ p ∈ X) = _
  have eqs (U V W : Finset Cell) :=
    And.intro (num_box_M U V W) (And.intro (num_box_D U V W) (num_box_F U V W))
  rcases p with p|p|p
  · have h := eqs (containsPoint p) univ univ
    rw [tally_point,tally_full] at h
    simp only [box,containsPoint,mem_filter,mem_univ,true_and,and_true,mem_toLeft] at h
    rw [h.1,h.2.1,h.2.2]
    decide +kernel
  · have h := eqs univ (containsPoint p) univ
    rw [tally_point,tally_full] at h
    simp only [box,containsPoint,mem_filter,mem_univ,true_and,and_true,mem_toLeft,mem_toRight] at h
    rw [h.1,h.2.1,h.2.2]
    decide +kernel
  · have h := eqs univ univ (containsPoint p)
    rw [tally_point,tally_full] at h
    simp only [box,containsPoint,mem_filter,mem_univ,true_and,and_true,mem_toRight] at h
    rw [h.1,h.2.1,h.2.2]
    decide +kernel

def above (I : Cell) : Finset Cell := univ.filter (fun J => I ⊆ J)
def lineLoad : Load := ⟨0,0,0,1,4⟩

lemma tally_above_line : ∀ I ∈ lines, tally (above I) = lineLoad := by
  decide +kernel

lemma tally_above {I : Cell} (w : win I) (e : I.card = 3) :
    tally (above I) = lineLoad :=
  tally_above_line _ ((win_small _ w).2.1.mp e)

lemma tally_above_zero {I : Cell} (e : I.card = 0) : tally (above I) = fullLoad := by
  have h : above I = univ := by ext; simp [above,card_eq_zero.mp e]
  rw [h,tally_full]

lemma box_above (A X : Mask) :
    box (above A.toLeft) (above A.toRight.toLeft) (above A.toRight.toRight) X ↔ A ⊆ X := by
  calc
    _ ↔ join A.toLeft A.toRight.toLeft A.toRight.toRight ⊆ X := by
      simp [box,above,join,disjSum_subset]
    _ ↔ _ := by rw [join_parts]

lemma extensions {A : Mask} (h : system.M A) :
    num (fun X => system.F X ∧ A ⊆ X) = 37 := by
  change M A at h
  change num (fun X => F X ∧ A ⊆ X) = _
  have k := num_box_F (above A.toLeft) (above A.toRight.toLeft) (above A.toRight.toRight)
  simp only [box_above] at k
  rw [k]
  have s := parts_card A
  have n := h.2
  rcases h.1 with ⟨a,b⟩|⟨b,c⟩|⟨c,a⟩
  · have u := (win_small _ a).1
    have v := (win_small _ b).1
    rw [tally_above a (by omega),tally_above b (by omega),
      tally_above_zero (I := A.toRight.toRight) (by omega)]
    decide +kernel
  · have u := (win_small _ b).1
    have v := (win_small _ c).1
    rw [tally_above b (by omega),tally_above c (by omega),
      tally_above_zero (I := A.toLeft) (by omega)]
    decide +kernel
  · have u := (win_small _ c).1
    have v := (win_small _ a).1
    rw [tally_above c (by omega),tally_above a (by omega),
      tally_above_zero (I := A.toRight.toLeft) (by omega)]
    decide +kernel

end Retain.Seven

namespace Retain.Seven
open Finset Retain.Twins

namespace GammaCalc

def quiet (I A : Cell) : Prop := ∀ i ∈ A, i ∉ I → ¬ win (A.erase i)
def kept (I A : Cell) : Prop := win A ∧ quiet I A

instance decKept (I A : Cell) : Decidable (kept I A) := by
  unfold kept quiet
  infer_instance

/- A cell winner with no removable point outside I is either within I
or an extension by one of the distinct minimal traces. -/
lemma quiet_iff (I A : Cell) : quiet I A ↔ removable A ⊆ I := by
  constructor
  · intro h i hi
    obtain ⟨ha,hw⟩ := mem_filter.mp hi
    by_contra e
    exact h i ha e hw
  · intro h i hi e w
    exact e (h (mem_filter.mpr ⟨hi,w⟩))

lemma kept_eq (I : Cell) : (univ.filter (kept I)).card = keptSize I := by
  have h : univ.filter (kept I) = (univ.filter win).filter (fun A => removable A ⊆ I) := by
    ext A
    simp only [mem_filter,mem_univ,true_and,kept,quiet_iff]
  rw [h,keptSize,← pool_eq,Multiset.filter_map,Multiset.card_map] <;> rfl

theorem kept_check (I : Cell) :
    (univ.filter (kept I)).card = (profile I).a + (profile I).c := by
  have sub : I.powerset.filter win ⊆ univ.filter (kept I) := by
    intro A h
    obtain ⟨s,g⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,g,fun i hi e => False.elim (e ((mem_powerset.mp s) hi))⟩
  have le := card_le_card sub
  change _ = (I.powerset.filter win).card + (keptSize I - (I.powerset.filter win).card)
  rw [kept_eq] at le ⊢
  omega

open scoped Classical

def insideWin (I A : Cell) : Prop := A ⊆ I ∧ win A
def insideLoss (I A : Cell) : Prop := A ⊆ I ∧ ¬ win A

lemma yes_count (I : Cell) : num (insideWin I) = ((profile I).a : ℤ) := by
  have h : univ.filter (insideWin I) = I.powerset.filter win := by
    ext A
    simp [insideWin]
  rw [num_eq,h] <;> rfl

lemma no_count (I : Cell) : num (insideLoss I) = ((profile I).b : ℤ) := by
  have h : univ.filter (insideLoss I) = I.powerset.filter (fun A => ¬ win A) := by
    ext A
    simp [insideLoss]
  have s := Finset.card_filter_add_card_filter_not (s := I.powerset) win
  rw [card_powerset] at s
  have e : (I.powerset.filter (fun A => ¬ win A)).card = (profile I).b := by
    change _ = 2 ^ I.card - (I.powerset.filter win).card
    exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact s)
  rw [num_eq,h,e]

lemma kept_count (I : Cell) :
    num (kept I) = ((profile I).a : ℤ) + (profile I).c := by
  rw [num_eq,kept_check,Nat.cast_add]

/-- Independent factors in the three cells. -/
lemma product_count (P Q R : Cell → Prop) :
    (∑ A : Cell, ∑ B : Cell, ∑ C : Cell, Retain.Twins.bit (P A) * Retain.Twins.bit (Q B) * Retain.Twins.bit (R C)) =
      num P * num Q * num R := by
  unfold num
  rw [Finset.sum_mul _ _ (∑ B : Cell, Retain.Twins.bit (Q B)),Finset.sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum _ _ (Retain.Twins.bit (P A)),Finset.sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [Finset.mul_sum]

lemma bit_and (p q : Prop) : Retain.Twins.bit (p ∧ q) = Retain.Twins.bit p * Retain.Twins.bit q := by
  by_cases h : p <;> simp [Retain.Twins.bit,h]

lemma bit_zero : Retain.Twins.bit False = 0 := by simp [Retain.Twins.bit]
lemma bit_one : Retain.Twins.bit True = 1 := by simp [Retain.Twins.bit]

lemma part_G (A B C : Cell) :
    G (join A B C) ↔ majority (win A) (win B) (win C) := by
  simp only [G,join,toLeft_disjSum,toRight_disjSum]

lemma within_bits (I J K A B C : Cell) :
    Retain.Twins.bit (join A B C ⊆ join I J K ∧ G (join A B C)) =
      Retain.Twins.bit (insideWin I A) * Retain.Twins.bit (insideWin J B) * Retain.Twins.bit (insideWin K C) +
      Retain.Twins.bit (insideWin I A) * Retain.Twins.bit (insideWin J B) * Retain.Twins.bit (insideLoss K C) +
      Retain.Twins.bit (insideLoss I A) * Retain.Twins.bit (insideWin J B) * Retain.Twins.bit (insideWin K C) +
      Retain.Twins.bit (insideWin I A) * Retain.Twins.bit (insideLoss J B) * Retain.Twins.bit (insideWin K C) := by
  have sub : join A B C ⊆ join I J K ↔ A ⊆ I ∧ B ⊆ J ∧ C ⊆ K := by
    simp only [join,disjSum_subset,toLeft_disjSum,toRight_disjSum]
  rw [sub,part_G]
  by_cases a : win A <;> by_cases b : win B <;> by_cases c : win C <;>
    simp [insideWin,insideLoss,majority,a,b,c,bit_and,bit_zero,bit_one,mul_assoc]

lemma within_count (I J K : Cell) :
    num (fun X => X ⊆ join I J K ∧ G X) =
      (winnerCount (profile I) (profile J) (profile K) : ℤ) := by
  rw [num_join]
  simp only [within_bits,Finset.sum_add_distrib]
  rw [product_count (insideWin I) (insideWin J) (insideWin K),product_count (insideWin I) (insideWin J) (insideLoss K),
    product_count (insideLoss I) (insideWin J) (insideWin K),product_count (insideWin I) (insideLoss J) (insideWin K)]
  simp only [yes_count,no_count,winnerCount,Nat.cast_mul,Nat.cast_add]
  ring

def stable (S X : Mask) : Prop := G X ∧ ∀ i ∈ X, i ∉ S → ¬ G (X.erase i)

/-- Test one cell with the truth values on the other two cells held fixed. -/
def stop (I A : Cell) (b c : Prop) : Prop :=
  ∀ i ∈ A, i ∉ I → ¬ majority (win (A.erase i)) b c

lemma stop_both (I A : Cell) : stop I A True True ↔ A ⊆ I := by
  simp [stop,majority,Finset.subset_iff]

lemma stop_first (I A : Cell) : stop I A True False ↔ quiet I A := by
  simp [stop,majority,quiet]

lemma stop_second (I A : Cell) : stop I A False True ↔ quiet I A := by
  simp [stop,majority,quiet]

lemma rotate (a b c : Prop) : majority a b c ↔ majority b c a := by
  unfold majority
  tauto

lemma erase_left (A B C : Cell) (i : Fin 7) :
    (join A B C).erase (.inl i) = join (A.erase i) B C := by
  ext x
  rcases x with x | x | x <;> simp [join]

lemma erase_mid (A B C : Cell) (i : Fin 7) :
    (join A B C).erase (.inr (.inl i)) = join A (B.erase i) C := by
  ext x
  rcases x with x | x | x <;> simp [join]

lemma erase_right (A B C : Cell) (i : Fin 7) :
    (join A B C).erase (.inr (.inr i)) = join A B (C.erase i) := by
  ext x
  rcases x with x | x | x <;> simp [join]

lemma stable_join (I J K A B C : Cell) :
    stable (join I J K) (join A B C) ↔
      majority (win A) (win B) (win C) ∧
      stop I A (win B) (win C) ∧ stop J B (win C) (win A) ∧ stop K C (win A) (win B) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨(part_G A B C).mp g,?_,?_,?_⟩
    · intro i hi ni
      have t := h (.inl i) (by simpa [join] using hi) (by simpa [join] using ni)
      rw [erase_left,part_G] at t
      exact t
    · intro i hi ni
      have t := h (.inr (.inl i)) (by simpa [join] using hi) (by simpa [join] using ni)
      rw [erase_mid,part_G] at t
      exact fun q => t ((rotate _ _ _).mpr q)
    · intro i hi ni
      have t := h (.inr (.inr i)) (by simpa [join] using hi) (by simpa [join] using ni)
      rw [erase_right,part_G] at t
      exact fun q => t ((rotate _ _ _).mp q)
  · rintro ⟨g,a,b,c⟩
    refine ⟨(part_G A B C).mpr g,?_⟩
    intro i hi ni
    rcases i with i | i | i
    · simp [join] at hi ni
      rw [erase_left,part_G]
      exact a i hi ni
    · simp [join] at hi ni
      rw [erase_mid,part_G]
      exact fun q => b i hi ni ((rotate _ _ _).mp q)
    · simp [join] at hi ni
      rw [erase_right,part_G]
      exact fun q => c i hi ni ((rotate _ _ _).mpr q)

/-- Three wins force every selected point inside the prescribed set.
With exactly two wins, the losing cell must be inside, and both winning
cells must have no removable point outside. -/
lemma stable_bits (I J K A B C : Cell) :
    Retain.Twins.bit (stable (join I J K) (join A B C)) =
      Retain.Twins.bit (insideWin I A) * Retain.Twins.bit (insideWin J B) * Retain.Twins.bit (insideWin K C) +
      Retain.Twins.bit (kept I A) * Retain.Twins.bit (kept J B) * Retain.Twins.bit (insideLoss K C) +
      Retain.Twins.bit (insideLoss I A) * Retain.Twins.bit (kept J B) * Retain.Twins.bit (kept K C) +
      Retain.Twins.bit (kept I A) * Retain.Twins.bit (insideLoss J B) * Retain.Twins.bit (kept K C) := by
  rw [stable_join]
  by_cases a : win A <;> by_cases b : win B <;> by_cases c : win C <;>
    simp [insideWin,insideLoss,kept,majority,a,b,c,stop_both,stop_first,stop_second,
      bit_and,bit_zero,bit_one,mul_assoc]

lemma stable_count (I J K : Cell) :
    num (stable (join I J K)) = (traceCount (profile I) (profile J) (profile K) : ℤ) := by
  rw [num_join]
  simp only [stable_bits,Finset.sum_add_distrib]
  rw [product_count (insideWin I) (insideWin J) (insideWin K),product_count (kept I) (kept J) (insideLoss K),
    product_count (insideLoss I) (kept J) (kept K),product_count (kept I) (insideLoss J) (kept K)]
  simp only [yes_count,no_count,kept_count,traceCount,winnerCount,Nat.cast_mul,Nat.cast_add]
  ring

lemma disjoint_iff (S X : Mask) :
    (∃ U ⊆ X, (U ∩ Sᶜ).Nonempty ∧ G (X \ U)) ↔ G X ∧ ¬ stable S X := by
  constructor
  · rintro ⟨U,u,⟨i,hi⟩,g⟩
    obtain ⟨iu,is'⟩ := mem_inter.mp hi
    refine ⟨G_mono sdiff_subset g,fun h => h.2 i (u iu) (mem_compl.mp is') (G_mono ?_ g)⟩
    intro j hj
    obtain ⟨jx,ju⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨fun e => ju (e.symm ▸ iu),jx⟩
  · rintro ⟨g,h⟩
    by_contra bad
    apply h
    refine ⟨g,fun i hi ni t => ?_⟩
    apply bad
    refine ⟨{i}, singleton_subset_iff.mpr hi, ⟨i,mem_inter.mpr ⟨mem_singleton_self _,mem_compl.mpr ni⟩⟩,?_⟩
    rwa [Finset.sdiff_singleton_eq_erase]

lemma disjoint_count (S : Mask) :
    num (fun X => ∃ U ⊆ X, (U ∩ Sᶜ).Nonempty ∧ G (X \ U)) + num (stable S) = num G := by
  unfold num
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [disjoint_iff]
  by_cases h : stable S X
  · simp [Retain.Twins.bit,h,h.1]
  · simp [Retain.Twins.bit,h]

lemma reflected_count (S : Mask) :
    num (fun X => (X ∩ Sᶜ).Nonempty ∧ G Xᶜ) + num (fun X => X ⊆ S) =
      num G + num (fun X => X ⊆ S ∧ G X) := by
  have h : num (fun X => (X ∩ Sᶜ).Nonempty ∧ G Xᶜ) + num (fun X => X ⊆ S) =
      num (fun X => G Xᶜ) + num (fun X => X ⊆ S ∧ G X) := by
    unfold num
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    dsimp only
    rw [← Finset.sdiff_eq_inter_compl, Finset.sdiff_nonempty, G_dual]
    by_cases a : X ⊆ S <;> by_cases b : G X <;> simp [Retain.Twins.bit,a,b]
  rwa [mass G] at h

lemma subsets_count (I J K : Cell) :
    num (fun X => X ⊆ join I J K) = (2 : ℤ) ^ size (profile I) (profile J) (profile K) := by
  let S := join I J K
  have eq : univ.filter (fun X : Mask => X ⊆ join I J K) = S.powerset := by
    ext X
    simp [S]
  have k : S.card = size (profile I) (profile J) (profile K) := by
    simp only [S,join,card_disjSum,size,profile,add_assoc]
  rw [num_eq,eq,card_powerset,k] <;> norm_num

end GammaCalc

theorem gamma_eq (I J K : Cell) :
    excess (fun X => (X ∩ (join I J K)ᶜ).Nonempty) G =
      (traceCount (profile I) (profile J) (profile K) : ℤ) +
      (winnerCount (profile I) (profile J) (profile K) : ℤ) -
      2 ^ size (profile I) (profile J) (profile K) := by
  have r := GammaCalc.reflected_count (join I J K)
  have d := GammaCalc.disjoint_count (join I J K)
  rw [GammaCalc.subsets_count,GammaCalc.within_count] at r
  rw [GammaCalc.stable_count] at d
  unfold excess
  dsimp only
  omega

end Retain.Seven

namespace Retain.Seven
open Finset Retain.Twins
open scoped Classical

lemma profile_core (I J K : Cell) :
    let S := join I J K
    let a := profile I
    let b := profile J
    let c := profile K
    let m := minimalCount a b c
    let r := extraCount a b c
    let g := gamma a b c
    S.card = size a b c ∧ (system.G S ↔ 0 < m) ∧
      num (fun X => system.M X ∧ X ⊆ S) = (m : ℤ) ∧
      num (fun X => system.D (X ∩ S)) = ((m : ℤ) + r) * 2 ^ (21 - S.card) ∧
      num (fun X => system.oppExtra (X ∩ S)) = (r : ℤ) * 2 ^ (21 - S.card) ∧
      system.oppGamma S = (g : ℤ) := by
  intro S a b c m r g
  have mh : restricted system.M S = (m : ℤ) := sub_M I J K
  have dh : restricted system.D S = (m : ℤ) + r := by
    rw [← Nat.cast_add]; exact sub_D I J K
  have rh : restricted system.oppExtra S + restricted system.M S = restricted system.D S := by
    unfold restricted num
    rw [← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : system.M X
    · simp [Twins.Core.oppExtra,Retain.Twins.bit,h,system.md h]
    · simp [Twins.Core.oppExtra,Retain.Twins.bit,h]
  have eq : restricted system.oppExtra S = (r : ℤ) := by omega
  refine ⟨?_,?_,mh,?_,?_,?_⟩
  · simp [S,join,size,a,b,c,profile,add_assoc]
  · have z : (0:ℤ) < restricted system.M S ↔ system.G S := by
      unfold restricted
      rw [num_eq,Int.natCast_pos,card_pos]
      constructor
      · rintro ⟨X,hx⟩
        obtain ⟨_,m,s⟩ := mem_filter.mp hx
        exact system.grows s (system.fg (system.M_to_F m))
      · intro h
        obtain ⟨X,u,m⟩ := system.minimal_inside h
        exact ⟨X,mem_filter.mpr ⟨mem_univ _,m,u⟩⟩
    rw [mh,Int.natCast_pos] at z
    exact z.symm
  · rw [cylinder,dh,card_compl,system.n]
  · rw [cylinder,eq,card_compl,system.n]
  · have gh : system.oppGamma S =
        (traceCount a b c : ℤ) + (winnerCount a b c : ℤ) - 2 ^ size a b c := gamma_eq I J K
    have z := system.oppGamma_nonneg S
    rw [gh] at z ⊢
    unfold g gamma
    rw [Nat.cast_sub (by exact_mod_cast (sub_nonneg.mp z)),Nat.cast_add,Nat.cast_pow]
    norm_num

lemma all_profiles (S : Mask) :
    (system.G S → S.card ≤ 16 →
      1721 ≤ num (fun X => system.D (X ∩ S)) - 37 * num (fun m => system.M m ∧ m ⊆ S) - 1) ∧
    (system.G S → S.card ≤ 19 → 2160 ≤ system.oppGamma S) ∧
    (system.G S → 17 ≤ S.card → S.card ≤ 19 →
      336 ≤ num (fun X => system.oppExtra (X ∩ S)) ∧ 20736 ≤ system.oppGamma S) ∧
    (¬ system.G S → 13 ≤ S.card → 33054 ≤ system.oppGamma S) := by
  obtain ⟨I,J,K,rfl⟩ : ∃ I J K, S = join I J K := ⟨_,_,_,(join_parts S).symm⟩
  obtain ⟨s,g,m,d,r,z⟩ := profile_core I J K
  rw [g,m,d,r,z,s]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := profile_tests I J K
  refine ⟨fun a b => ?_, fun a b => ?_,fun a b c => ?_,fun a b => ?_⟩
  · have e := h₁ a b
    have zz : (1721:ℤ) + 37 * minimalCount (profile I) (profile J) (profile K) + 1 ≤
       ((minimalCount (profile I) (profile J) (profile K) : ℤ) +
        extraCount (profile I) (profile J) (profile K)) *
         2 ^ (21 - size (profile I) (profile J) (profile K)) := by exact_mod_cast e
    omega
  · exact_mod_cast h₂ a b
  · obtain ⟨ma,mb,mc⟩ := h₃ a b c
    refine ⟨?_,by exact_mod_cast mc⟩
    have q : 4 ≤ (2 : ℤ) ^ (21 - size (profile I) (profile J) (profile K)) :=
      calc
        (4:ℤ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans (by norm_num : (336:ℤ) ≤ 84*4) (mul_le_mul (by omega) q (by norm_num) (by omega))
  · exact_mod_cast h₄ (by omega) b

lemma fullData : system.OppData where
  massM := num_M
  extensions := fun _ h => (extensions h).le
  small := fun S => (all_profiles S).1
  win := fun S => (all_profiles S).2.1
  large := fun S => (all_profiles S).2.2.1
  lose := fun S => (all_profiles S).2.2.2

end Retain.Seven

open Finset Retain Retain.Pure in
/-- There is a saturated family for which no partition into winning parts pays the block budget, so the proposed intermediate universal bound fails. This would leave open the original upper bound on maximum matching retention. -/
theorem not_matching_retention_block_budget :
    ¬ ∀ {V : Type} [DecidableEq V] (p : ℕ)
    (H : Finset (Finset V)) (W : Finset V)
    (hne : ∀ a ∈ H, a.Nonempty) (hpos : 0 < p) (hp : ¬ Pack H W (p+1))
    (hs : ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) p),
    ∃ B : Fin p → Finset V, (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ W) ∧ (∀ v ∈ W, ∃ i, v ∈ B i) ∧ (∀ i, Pack H (B i) 1) ∧
      let A := W.powerset.filter fun X => Pack H X p
      let Z := A \ univ.biUnion (avoidsOne H B W)
      let J := A \ univ.biUnion (fun i : Fin p => good H B W (univ.erase i))
      2^p * (2*(good H B W univ).card + (∑ i, (blank H B W univ i).card) +
        Z.card + J.card) ≤ 2*2^W.card := by
  intro budget
  apply matching_retention_twin_obstruction Retain.Seven.system Retain.Seven.fullData
    Retain.Seven.num_D Retain.Seven.num_F (fun i => (Retain.Seven.point_counts i).2.1)
    (fun i => (Retain.Seven.point_counts i).2.2) (fun X h => h.2.1)
  exact budget 2 Retain.Seven.system.family univ Retain.Seven.system.family_ne (by decide)
    Retain.Seven.system.rank Retain.Seven.system.strong
