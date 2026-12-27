import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFivePair
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_five_34

Topic: fair_division   Node: 049ed854102a

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/prices.md. Compare the six-way guarantee in https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4106/. Experiments 81227, 81247, 81270, 81293.

Let m be any natural number at most 34. Five agents have normalized monotone subadditive real valuations on subsets of the m goods. Normalization means value zero for the empty set. A complete allocation exists giving each of the five agents at least half of their own five-way maximin share.
-/

namespace MmsCheap
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop}

def Offer (W : Fin 5 → Finset α → Prop) (i : Fin 5) (X : Finset α) (t : ℕ) :=
  ∃ S : Finset α, W i S ∧ Disjoint S X ∧ S.card ≤ t

namespace Greedy

-- The assigned agents are J, and every bundle assigned so far lies in X.
def Stage (W : Fin 5 → Finset α → Prop) (J : Finset (Fin 5)) (X : Finset α) :=
  ∃ F : Fin 5 → Finset α, (∀ i ∈ J, W i (F i) ∧ F i ⊆ X) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)

variable {J : Finset (Fin 5)} {X : Finset α} {i : Fin 5} {k b t : ℕ}

omit [Fintype α] in
theorem takeOne (s : Stage W J X) (c : J.card = k) (u : X.card ≤ b)
    (ni : i ∉ J) (o : Offer W i X t) :
    ∃ K Y, J ⊆ K ∧ Stage W K Y ∧ K.card = k + 1 ∧ Y.card ≤ b + t := by
  obtain ⟨F,hF,dF⟩ := s
  obtain ⟨S,w,d,sz⟩ := o
  let G (j : Fin 5) := if j = i then S else F j
  have gi : G i = S := if_pos rfl
  have old {j : Fin 5} (hj : j ∈ J) : G j = F j := if_neg (fun e : j = i => ni (e ▸ hj))
  refine ⟨insert i J,X ∪ S,subset_insert _ _,⟨G,?_,?_⟩,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with e | hj
    · subst j
      rw [gi]
      exact ⟨w,subset_union_right⟩
    rw [old hj]
    exact ⟨(hF j hj).1,(hF j hj).2.trans subset_union_left⟩
  · intro j hj l hl jl
    rcases mem_insert.mp hj with e | hj
    · subst j
      have q := (mem_insert.mp hl).resolve_left jl.symm
      rw [gi,old q]
      exact d.mono_right (hF l q).2
    rcases mem_insert.mp hl with e | hl
    · subst l
      rw [old hj,gi]
      exact d.symm.mono_left (hF j hj).2
    rw [old hj,old hl]
    exact dF j hj l hl jl
  · rw [card_insert_of_notMem ni,c]
  exact (card_union_le _ _).trans (Nat.add_le_add u sz)

theorem anyOne (s : Stage W J X) (c : J.card = k) (u : X.card ≤ b) (lt : k < 5)
    (offers : ∀ i ∉ J, Offer W i X t) :
    ∃ K Y, J ⊆ K ∧ Stage W K Y ∧ K.card = k + 1 ∧ Y.card ≤ b + t := by
  have low : J.card < (univ : Finset (Fin 5)).card := by
    rw [c,card_univ,Fintype.card_fin]
    exact lt
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card low
  exact takeOne s c u hi (offers i hi)

theorem finish (s : Stage W J X) (c : J.card = 4)
    (offers : ∀ i ∉ J, Offer W i X (Fintype.card α)) :
    ∃ F : Fin 5 → Finset α, (∀ i, W i (F i)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  obtain ⟨K,Y,_,p,hK,_⟩ := anyOne s c le_rfl (by decide) offers
  have eq : K = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hK])
  have allIn (i : Fin 5) : i ∈ K := by simp [eq]
  obtain ⟨F,w,d⟩ := p
  refine ⟨F,fun i => (w i (allIn i)).1,?_⟩
  intro i j ne
  exact d i (allIn i) j (allIn j) ne

end Greedy

end MmsCheap
namespace MmsCheap
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {W : Fin 5 → Finset α → Prop}
    {C : Fin 5 → Fin 5 → Finset α} {i : Fin 5} {S X Y : Finset α} {t : ℕ}

def Cut (W : Fin 5 → Finset α → Prop) (i : Fin 5) (S : Finset α) :=
  ∀ A, W i (S ∩ A) ∨ W i (S \ A)

omit [Fintype α] in
theorem bound {F : Fin 5 → Finset α} (d : Pairwise fun a b => Disjoint (F a) (F b))
    (s : ∀ i, F i ⊆ X) :
    (F 0).card + (F 1).card + (F 2).card + (F 3).card + (F 4).card ≤ X.card := by
  have sub : univ.biUnion F ⊆ X := biUnion_subset.mpr fun i _ => s i
  have count := card_le_card sub
  rw [card_biUnion (fun a _ b _ ab => d ab)] at count
  simpa [Fin.sum_univ_succ,add_assoc] using count

theorem hits (h : mms_cut_blocks W C) (i : Fin 5) (X : Finset α) :
    (C i 0 ∩ X).card + (C i 1 ∩ X).card + (C i 2 ∩ X).card + (C i 3 ∩ X).card +
      (C i 4 ∩ X).card ≤ X.card :=
  bound (F := fun a => C i a ∩ X)
    (fun _ _ ab => Disjoint.mono inter_subset_left inter_subset_left ((h i).1 ab))
    (fun _ => inter_subset_right)

theorem total (h : mms_cut_blocks W C) (i : Fin 5) (m : Fintype.card α ≤ 34) :
    (C i 0).card + (C i 1).card + (C i 2).card + (C i 3).card + (C i 4).card ≤ 34 :=
  (bound (h i).1 (fun _ => subset_univ _)).trans (by simpa using m)

omit [Fintype α] in
theorem remain (h : Cut W i S) (no : ¬ Offer W i X t)
    (r : ℕ) (small : ∀ T ⊆ S, W i T → r ≤ T.card) :
    t + r ≤ S.card ∨ r ≤ (S ∩ X).card := by
  by_cases ok : t ≤ (S \ X).card
  · obtain ⟨B,b,k⟩ := exists_subset_card_eq ok
    have u := b.trans sdiff_subset
    have w : W i (S \ B) := (h B).resolve_left (by
      rw [inter_eq_right.mpr u]
      exact fun z => no ⟨B,z,sdiff_disjoint.mono_left b,k.le⟩)
    have g := small _ sdiff_subset w
    rw [card_sdiff_of_subset u] at g
    have l := card_le_card u
    left
    omega
  exact Or.inr (small _ inter_subset_left ((h X).resolve_right fun z =>
    no ⟨_,z,sdiff_disjoint,le_of_not_ge ok⟩))

omit [Fintype α] in
theorem entire (h : Cut W i S) (no : ¬ Offer W i X t) (z : (S ∩ X).card = 0) :
    2*t+1 ≤ S.card := by
  have off : Disjoint S X := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)
  obtain ⟨B,b,k⟩ := exists_subset_card_eq (min_le_right t S.card)
  have w : W i (S \ B) := (h B).resolve_left (by
    rw [inter_eq_right.mpr b]
    exact fun w => no ⟨_,w,off.mono_left b,k.le.trans (min_le_left _ _)⟩)
  have g : t < (S \ B).card :=
    lt_of_not_ge fun le => no ⟨_,w,off.mono_left sdiff_subset,le⟩
  rw [card_sdiff_of_subset b] at g
  omega

omit [Fintype α] in
theorem previous (no : ¬ Offer W i X 3) (z : (S ∩ X).card = 0) :
    ∀ T ⊆ S, W i T → 4 ≤ T.card := by
  intro T u w
  have off : Disjoint S X := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)
  by_contra! low
  exact no ⟨_,w,off.mono_left u,by omega⟩

omit [Fintype α] in
theorem minsize (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card) : 5 ≤ S.card := by
    obtain ⟨B,b,e⟩ := exists_subset_card_eq (min_le_right 2 S.card)
    have w := (h B).resolve_left (by
      rw [inter_eq_right.mpr b]
      exact fun w => by have := small B w; omega)
    have g := small _ w
    rw [card_sdiff_of_subset b] at g
    omega

end
end MmsCheap
namespace MmsCheap
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

def Flex (W : Fin 5 → Finset α → Prop) (i : Fin 5) (X : Finset α) (t : ℕ) :=
  ∃ S : Finset α, Disjoint S X ∧ S.card = t + 1 ∧ ∀ x ∈ S, W i (S.erase x)

def Two (W : Fin 5 → Finset α → Prop) (i j : Fin 5) (X : Finset α) :=
  ∃ S T : Finset α, W i S ∧ W j T ∧ Disjoint S X ∧ Disjoint T X ∧ Disjoint S T

theorem flexible {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {i j : Fin 5} {X : Finset α} {t : ℕ}
    (h : mms_cut_blocks W C) (small : ∀ i T, W i T → 3 ≤ T.card)
    (k : X.card + t ≤ 15) (big : 5 ≤ t) (f : Flex W i X t) : Two W i j X := by
  obtain ⟨S,off,size,win⟩ := f
  by_contra no
  have used (l : Fin 5) (x : α) (hx : x ∈ S) :
      3 ≤ (C j l ∩ (X ∪ S.erase x)).card := by
    apply small j
    exact ((h j).2 l (X ∪ S.erase x)).resolve_right fun w =>
      no ⟨_,_,win x hx,w,off.mono_left (erase_subset _ _),
        sdiff_disjoint.mono_right subset_union_left,disjoint_sdiff.mono_left subset_union_right⟩
  -- A class touching S contributes at least four hits on the union.
  -- Otherwise it contributes at least three hits on X itself.
  have weight (l : Fin 5) :
      12 ≤ 3 * (C j l ∩ (X ∪ S)).card + (C j l ∩ X).card := by
    by_cases touch : ∃ x ∈ S, x ∈ C j l
    · obtain ⟨x,hx,xc⟩ := touch
      have sub : C j l ∩ (X ∪ S.erase x) ⊆ C j l ∩ (X ∪ S) :=
        inter_subset_inter (Subset.refl _) (union_subset_union (Subset.refl _) (erase_subset _ _))
      have strict : C j l ∩ (X ∪ S.erase x) ⊂ C j l ∩ (X ∪ S) :=
        (ssubset_iff_of_subset sub).mpr ⟨x,mem_inter.mpr ⟨xc,mem_union_right _ hx⟩,by
          simp [disjoint_left.mp off hx]⟩
      have lt := card_lt_card strict
      have lo := used l x hx
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have sub : C j l ∩ (X ∪ S.erase x) ⊆ C j l ∩ X := by
      intro y hy
      obtain ⟨yc,ys⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨yc,(mem_union.mp ys).resolve_right
        (fun z => touch ⟨y,(mem_erase.mp z).2,yc⟩)⟩
    have lo := (used l x hx).trans (card_le_card sub)
    have inc : C j l ∩ X ⊆ C j l ∩ (X ∪ S) :=
      inter_subset_inter (Subset.refl _) subset_union_left
    have le := card_le_card inc
    omega
  have hx := hits h j X
  have hu := hits h j (X ∪ S)
  have cap := card_union_le X S
  have w0 := weight 0
  have w1 := weight 1
  have w2 := weight 2
  have w3 := weight 3
  have w4 := weight 4
  omega

end MmsCheap
namespace MmsCheap
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α] {W : Fin 5 → Finset α → Prop}
    {C : Fin 5 → Fin 5 → Finset α} {i j : Fin 5} {X Y S : Finset α} {t : ℕ}

omit [Fintype α] in
theorem room (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (no : ¬ Flex W i X t) (sz : S.card ≤ t + 2) :
    S.card < t + 1 + (S ∩ X).card := by
  by_contra! far
  have e : (S \ X).card + (S ∩ X).card = S.card := card_sdiff_add_card_inter _ _
  obtain ⟨T,u,c⟩ := exists_subset_card_eq (show t+1 ≤ (S \ X).card by omega)
  apply no
  refine ⟨T,sdiff_disjoint.mono_left u,c,?_⟩
  intro x hx
  have s : T.erase x ⊆ S := (erase_subset _ _).trans (u.trans sdiff_subset)
  rcases h (T.erase x) with w|w
  · rwa [inter_eq_right.mpr s] at w
  have b := small _ w
  rw [card_sdiff_of_subset s,card_erase_of_mem hx] at b
  omega

theorem fourCost (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (no : ¬ Offer W i X 4) :
    8 ≤ S.card + (S ∩ X).card ∧
    (S.card + (S ∩ X).card = 8 → (S ∩ X).card = 1 ∨ (S ∩ X).card = 3) := by
  have a := minsize h small
  have b := entire h no
  have c := remain h no 3 fun T _ => small T
  omega

theorem fiveCost (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (no : ¬ Offer W i X 3) (bad : ¬ Offer W i Y 5) :
    10 ≤ S.card + (S ∩ X).card + (S ∩ Y).card ∧
    (S.card + (S ∩ X).card + (S ∩ Y).card = 10 → (S ∩ X).card ≤ 1) := by
  have a := minsize h small
  have b := entire h bad
  have c := remain h bad 3 fun T _ => small T
  have r := remain h no 3 fun T _ => small T
  by_cases z : (S ∩ X).card = 0
  · have g := entire h no z
    have k := remain h bad 4 (previous no z)
    omega
  omega

theorem fourSum (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (no : ¬ Offer W i X 3) (bad : ¬ Offer W i Y 4) :
    16 ≤ 2*S.card + (S ∩ X).card + (S ∩ Y).card := by
  have a := minsize h small
  have b := entire h bad
  have c := remain h bad 3 fun T _ => small T
  have r := remain h no 3 fun T _ => small T
  by_cases z : (S ∩ X).card = 0
  · have g := entire h no z
    have k := remain h bad 4 (previous no z)
    omega
  omega


theorem noFiveFlex (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (no : ¬ Offer W i X 3) (bad : ¬ Offer W i Y 4) (nf : ¬ Flex W i Y 5) :
    9 ≤ S.card + (S ∩ Y).card ∨ 3 ≤ (S ∩ X).card := by
  have a := fourCost h small bad
  have b := remain h no 3 fun T _ => small T
  have k := room h small nf
  omega

theorem noSixFlex (h : Cut W i S) (small : ∀ T, W i T → 3 ≤ T.card)
    (bad : ¬ Offer W i Y 5) (nf : ¬ Flex W i Y 6) :
    11 ≤ S.card + 2*(S ∩ Y).card := by
  have a := minsize h small
  have b := entire h bad
  have c := remain h bad 3 fun T _ => small T
  have k := room h small nf
  omega

theorem used (h : mms_cut_blocks W C) (no : ¬ Offer W i X (Fintype.card α)) (j : Fin 5) :
    W i (C i j ∩ X) :=
  ((h i).2 j X).resolve_right fun w => no ⟨_,w,sdiff_disjoint,card_le_univ _⟩

theorem oneThen (o : Offer W i X t) (last : ∀ Y : Finset α, Y.card ≤ X.card + t →
    Offer W j Y (Fintype.card α)) : Two W i j X := by
  obtain ⟨S,w,off,n⟩ := o
  obtain ⟨T,u,v,_⟩ := last _ ((card_union_le X S).trans (Nat.add_le_add (le_refl _) n))
  exact ⟨S,T,w,u,off,v.mono_right subset_union_left,(v.mono_right subset_union_right).symm⟩

end MmsCheap
namespace MmsCheap
open Finset Greedy
variable {α : Type} [DecidableEq α] [Fintype α] {W : Fin 5 → Finset α → Prop}
    {J : Finset (Fin 5)} {X : Finset α}

omit [DecidableEq α] [Fintype α] in
theorem endTwo (s : Stage W J X) (c : J.card = 3)
    (two : ∀ i ∉ J, ∀ j ∉ J, Two W i j X) :
    ∃ F : Fin 5 → Finset α, (∀ i, W i (F i)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  have k : (univ \ J).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c]
  obtain ⟨i,j,ij,d⟩ := card_eq_two.mp k
  have ni := (mem_sdiff.mp (show i ∈ univ \ J by rw [d]; simp)).2
  have nj := (mem_sdiff.mp (show j ∈ univ \ J by rw [d]; simp)).2
  obtain ⟨S,T,u,v,dx,dy,st⟩ := two i ni j nj
  obtain ⟨F,w,g⟩ := s
  let G (a) := if a = i then S else if a = j then T else F a
  have gi : G i = S := by simp [G]
  have gj : G j = T := by simp [G,ij.symm]
  have old {a} (aJ : a ∈ J) : G a = F a := by
    simp [G,show a ≠ i from fun e => ni (e ▸ aJ),show a ≠ j from fun e => nj (e ▸ aJ)]
  have cases (a) : a = i ∨ a = j ∨ a ∈ J := by
    by_cases h : a ∈ J
    · exact .inr (.inr h)
    have r : a ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,h⟩
    rw [d,mem_insert,mem_singleton] at r
    tauto
  refine ⟨G,?_,?_⟩
  · intro a
    rcases cases a with rfl|rfl|r
    · rwa [gi]
    · rwa [gj]
    rw [old r]
    exact (w _ r).1
  intro a b ab
  rcases cases a with rfl|rfl|p <;> rcases cases b with rfl|rfl|q
  · exact (ab rfl).elim
  · rw [gi,gj]; exact st
  · rw [gi,old q]; exact dx.mono_right (w _ q).2
  · rw [gj,gi]; exact st.symm
  · exact (ab rfl).elim
  · rw [gj,old q]; exact dy.mono_right (w _ q).2
  · rw [old p,gi]; exact dx.symm.mono_left (w _ p).2
  · rw [old p,gj]; exact dy.symm.mono_left (w _ p).2
  rw [old p,old q]
  exact g _ p _ q ab

theorem order
    («first» : ∀ i, Offer W i ∅ 3)
    (four : ∀ (i : Fin 5) (X : Finset α), X.card ≤ 6 → Offer W i X 4)
    (nine : ∀ (i j : Fin 5) (X : Finset α), X.card ≤ 9 → Two W i j X)
    (ten : ∀ (i j : Fin 5) (X Y : Finset α), X.card ≤ 6 → ¬ Offer W i X 3 →
      ¬ Offer W j X 3 → Y.card ≤ 10 → Two W i j Y)
    (strong : ∀ (i : Fin 5) (X : Finset α), X.card ≤ 3 → ¬ Offer W i X 3 →
      (∀ Y : Finset α, Y.card ≤ 7 → Offer W i Y 4) ∧
      (∀ Y : Finset α, Y.card ≤ 11 → Offer W i Y 5) ∧
      (∀ Y : Finset α, Y.card ≤ 16 → Offer W i Y (Fintype.card α))) :
    ∃ F : Fin 5 → Finset α, (∀ i, W i (F i)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  classical
  have start : Stage W ∅ ∅ := by
    refine ⟨fun _ => ∅,?_,?_⟩ <;> simp
  obtain ⟨J₁,X₁,_,s₁,c₁,u₁⟩ := takeOne (k := 0) (b := 0) (i := 0)
    start (by simp) (by simp) (by simp) («first» 0)
  by_cases second : ∃ i ∉ J₁, Offer W i X₁ 3
  · obtain ⟨i,hi,o⟩ := second
    obtain ⟨J₂,X₂,_,s₂,c₂,u₂⟩ := takeOne s₁ c₁ u₁ hi o
    by_cases third : ∃ j ∉ J₂, Offer W j X₂ 3
    · obtain ⟨j,hj,p⟩ := third
      obtain ⟨J₃,X₃,_,s₃,c₃,u₃⟩ := takeOne s₂ c₂ u₂ hj p
      exact endTwo s₃ c₃ (fun a _ b _ => nine a b X₃ u₃)
    obtain ⟨J₃,X₃,sub,s₃,c₃,u₃⟩ := anyOne (t := 4) s₂ c₂ u₂ (by decide)
      (fun k _ => four k X₂ u₂)
    exact endTwo s₃ c₃ (fun a ha b hb => ten a b X₂ X₃ u₂ (fun p => third ⟨a,fun v => ha (sub v),p⟩) (fun p => third ⟨b,fun v => hb (sub v),p⟩) u₃)
  -- All four remaining agents have the stronger guarantee after the first offer.
  have improved (j) (hj : j ∉ J₁) := strong j X₁ u₁ (fun p => second ⟨j,hj,p⟩)
  obtain ⟨J₂,X₂,a,s₂,c₂,u₂⟩ := anyOne (t := 4) s₁ c₁ u₁ (by decide)
    (fun k _ => four k X₁ (by omega))
  obtain ⟨J₃,X₃,b,s₃,c₃,u₃⟩ := anyOne (t := 4) s₂ c₂ u₂ (by decide)
    (fun k hk => (improved k (fun h => hk (a h))).1 X₂ (by omega))
  obtain ⟨J₄,X₄,c,s₄,c₄,u₄⟩ := anyOne (t := 5) s₃ c₃ u₃ (by decide)
    (fun k hk => (improved k (fun h => hk (b (a h)))).2.1 X₃ u₃)
  exact finish s₄ c₄ (fun k hk => (improved k (fun h => hk (c (b (a h))))).2.2 X₄ u₄)

end MmsCheap
namespace MmsCheap
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α] {W : Fin 5 → Finset α → Prop}
    {C : Fin 5 → Fin 5 → Finset α} {i j : Fin 5} {X Y S : Finset α} {t : ℕ}

theorem guarantee (h : mms_cut_blocks W C) (m : Fintype.card α ≤ 34)
    (small : ∀ i T, W i T → 3 ≤ T.card) :
    ∃ F : Fin 5 → Finset α, (∀ i, W i (F i)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  have last (i : Fin 5) (X : Finset α) (k : X.card ≤ 14) :
      Offer W i X (Fintype.card α) := by
    by_contra no
    have hx := hits h i X
    have u0 := small i _ (used h no 0)
    have u1 := small i _ (used h no 1)
    have u2 := small i _ (used h no 2)
    have u3 := small i _ (used h no 3)
    have u4 := small i _ (used h no 4)
    omega
  have four (i : Fin 5) (X : Finset α) (k : X.card ≤ 6) : Offer W i X 4 := by
    by_contra no
    have hx := hits h i X
    have hm := total h i m
    have u0 := fourCost ((h i).2 0) (small i) no
    have u1 := fourCost ((h i).2 1) (small i) no
    have u2 := fourCost ((h i).2 2) (small i) no
    have u3 := fourCost ((h i).2 3) (small i) no
    have u4 := fourCost ((h i).2 4) (small i) no
    omega
  have five (i : Fin 5) (X Y : Finset α) (k : X.card + Y.card ≤ 16)
      (l : X.card + Y.card ≤ 15 ∨ Y.card ≤ 10) (no : ¬ Offer W i X 3) : Offer W i Y 5 := by
    by_contra bad
    have hx := hits h i X
    have hy := hits h i Y
    have hm := total h i m
    have u0 := fiveCost ((h i).2 0) (small i) no bad
    have u1 := fiveCost ((h i).2 1) (small i) no bad
    have u2 := fiveCost ((h i).2 2) (small i) no bad
    have u3 := fiveCost ((h i).2 3) (small i) no bad
    have u4 := fiveCost ((h i).2 4) (small i) no bad
    omega
  have stronger (i : Fin 5) (X Z : Finset α) (no : ¬ Offer W i X 3)
      (bad : ¬ Offer W i Z (Fintype.card α)) (j : Fin 5) :
      4 ≤ (C i j ∩ X).card + (C i j ∩ Z).card := by
    have w := used h bad j
    by_cases z : (C i j ∩ X).card = 0
    · rw [z,zero_add]
      exact previous no z _ inter_subset_left w
    have w' := small _ _ w
    omega
  refine order ?_ four ?_ ?_ ?_
  · intro i
    by_contra no
    have hm := total h i m
    have u0 := entire ((h i).2 0) no (by simp)
    have u1 := entire ((h i).2 1) no (by simp)
    have u2 := entire ((h i).2 2) no (by simp)
    have u3 := entire ((h i).2 3) no (by simp)
    have u4 := entire ((h i).2 4) no (by simp)
    omega
  · intro i j X k
    by_cases o : Offer W i X 5
    · exact oneThen o (fun Y y => last j Y (by omega))
    by_cases f : Flex W i X 6
    · exact flexible h small (by omega) (by decide) f
    have hx := hits h i X
    have hm := total h i m
    have u0 := noSixFlex ((h i).2 0) (small i) o f
    have u1 := noSixFlex ((h i).2 1) (small i) o f
    have u2 := noSixFlex ((h i).2 2) (small i) o f
    have u3 := noSixFlex ((h i).2 3) (small i) o f
    have u4 := noSixFlex ((h i).2 4) (small i) o f
    omega
  · intro i j X Y k no r l
    by_cases o : Offer W i Y 4
    · exact oneThen o (fun Z z => last j Z (by omega))
    by_cases f : Flex W i Y 5
    · exact flexible h small (by omega) (by decide) f
    obtain ⟨S,T,u,v,us,vt,st⟩ := oneThen (j := i) (five j X Y (by omega) (by omega) r) (by
      intro Z z
      by_contra bad
      have hx := hits h i X
      have hy := hits h i Y
      have hz := hits h i Z
      have hm := total h i m
      have low (j : Fin 5) : 22 ≤
          2*((C i j).card + (C i j ∩ Y).card) + (C i j ∩ X).card + (C i j ∩ Z).card := by
        have a := stronger i X Z no bad j
        have b := noFiveFlex ((h i).2 j) (small i) no o f
        have c := fourCost ((h i).2 j) (small i) o
        have d := small i _ (used h bad j)
        omega
      have u0 := low 0
      have u1 := low 1
      have u2 := low 2
      have u3 := low 3
      have u4 := low 4
      omega)
    exact ⟨T,S,v,u,vt,us,st.symm⟩
  intro i X k no
  refine ⟨?_,?_,?_⟩
  · intro Y l
    by_contra bad
    have hx := hits h i X
    have hy := hits h i Y
    have hm := total h i m
    have u0 := fourSum ((h i).2 0) (small i) no bad
    have u1 := fourSum ((h i).2 1) (small i) no bad
    have u2 := fourSum ((h i).2 2) (small i) no bad
    have u3 := fourSum ((h i).2 3) (small i) no bad
    have u4 := fourSum ((h i).2 4) (small i) no bad
    omega
  · exact fun Y l => five i X Y (by omega) (.inl (by omega)) no
  intro Y l
  by_contra bad
  have hx := hits h i X
  have hy := hits h i Y
  have u0 := stronger i X Y no bad 0
  have u1 := stronger i X Y no bad 1
  have u2 := stronger i X Y no bad 2
  have u3 := stronger i X Y no bad 3
  have u4 := stronger i X Y no bad 4
  omega
end MmsCheap

open Finset MmsCheap

theorem subadditive_half_mms_five_34 (m : ℕ) (hm : m ≤ 34)
    (v : Fin 5 → Finset (Fin m) → ℝ) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i) := by
  classical
  let W (i : Fin 5) (S : Finset (Fin m)) := (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
  by_cases h : ∃ (i : Fin 5) (S : Finset (Fin m)), S.card ≤ 2 ∧ W i S
  · exact subadditive_half_mms_five_pair m v hv h
  have lo (i : Fin 5) (S : Finset (Fin m)) (w : W i S) : 3 ≤ S.card :=
    Nat.le_of_not_lt fun k => h ⟨i,S,by omega,w⟩
  obtain ⟨C,cut⟩ := mms_share_blocks (d := 5) (by decide) v (fun i => (hv i).2.2)
  obtain ⟨F,w,d⟩ := MmsCheap.guarantee cut (by simpa using hm) lo
  have chooseOne (x : Fin m) : ∃ i, ∀ j, x ∈ F j → i = j := by
    by_cases a : ∃ j, x ∈ F j
    · obtain ⟨i,u⟩ := a
      exact ⟨i,fun j z => Classical.byContradiction fun ne => disjoint_left.mp (d ne) u z⟩
    exact ⟨0,fun j z => (a ⟨j,z⟩).elim⟩
  choose σ s using chooseOne
  exact ⟨σ,fun i => (w i).trans ((hv i).2.1.2 _ _ (fun x q =>
    mem_filter.mpr ⟨mem_univ _,s x i q⟩))⟩
