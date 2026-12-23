import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankStrictRefinement
import AFTD.Kb.GameTheoryEconomics.CondorcetRankForcedCone

/-!
# condorcet_rank_local_radius

Topic: social_choice   Node: 6f0d1d55682c

Provenance: helper lemma. OP-4157, IN-2610. New estimates for the local rule approach to the election problem at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/forced_ranks.md and nested_anchors.md.

Fix a finite number of ranks, a cap for the secondary score, an upper bound r below one for the fraction of nonforcing marks among eligible marks, and a positive tolerance. Some radius works uniformly over all finite acyclic diagrams of outdegree at most four. Two systems on the same marked vertex set agreeing on children, local rules and eligible mark sets through that radius have refined root scores differing on at most the specified fraction of assignments. The system assumptions include that a change from below threshold to reaching it at inputs at most the threshold must pass from a lower input to the threshold itself with an eligible mark. Ordered cutoff rules with independent constant redraws satisfy this requirement.
-/

open Finset RankForcing
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
namespace RankForcing
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {n : ℕ} {r : ℝ}

structure System (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (n : ℕ) (r : ℝ) where
  C : X → Finset X
  degree : ∀ x, (C x).card ≤ 4
  height : X → ℕ
  dag : ∀ x, ∀ y ∈ C x, height y < height x
  S : (X → Y) → X → ℕ
  bounded : ∀ u x, S u x < n
  g : X → Y → ℕ → ℕ
  gate : ∀ u x, S u x = g x (u x) ((C x).sup (S u))
  A : ℕ → X → Finset Y
  B : ℕ → X → Finset Y
  upper : ∀ j<n, ∀ x z m, max j (g x z m) = max j (g x z (max j m))
  pass : ∀ j<n, ∀ x, ∀ z ∈ A j x, g x z j = j
  force : ∀ j<n, ∀ x, ∀ z ∈ A j x, z ∉ B j x → ∀ m ≤ j, g x z m = j
  live : ∀ j<n, ∀ x, (A j x).Nonempty
  small : ∀ j<n, ∀ x, ((B j x).card : ℝ) ≤ r*(A j x).card
  changeAt : ∀ j<n, ∀ x z a b, max j a = max j b →
    g x z a < j → j ≤ g x z b → a < j ∧ b=j ∧ z ∈ A j x

variable (P Q : System X Y n r)

def agree : ℕ → X → Prop
  | 0, _ => True
  | d+1, x => P.C x = Q.C x ∧ (P.g x = Q.g x ∧ ∀ j, P.A j x = Q.A j x) ∧ ∀ y ∈ P.C x, agree d y

lemma agree_symm (d : ℕ) (x : X) (e : agree P Q d x) : agree Q P d x := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    rw [agree] at e ⊢
    obtain ⟨c,g,a⟩ := e
    exact ⟨c.symm,⟨g.1.symm,fun j => (g.2 j).symm⟩,fun y hy => ih y (a y (c.symm ▸ hy))⟩

def near (bad : X → Finset (X → Y)) : ℕ → X → Finset (X → Y)
  | 0, x => bad x
  | d+1, x => bad x ∪ (P.C x).biUnion (near bad d)

lemma near_size (bad : X → Finset (X → Y)) (b : ℝ) (hb : 0 ≤ b)
    (d h : ℕ) (x : X) (e : agree P Q (h+d) x)
    (init : ∀ y, agree P Q d y → ((bad y).card : ℝ) ≤ b) :
    ((near P bad h x).card : ℝ) ≤ 5^h*b := by
  induction h generalizing x with
  | zero => simpa [near] using init x (by simpa using e)
  | succ h ih =>
    have less (l : ℕ) (z : X) (h : ℕ) (p : agree P Q (h+l) z) : agree P Q l z := by
      induction l generalizing z with
      | zero => trivial
      | succ l a =>
        rw [Nat.add_succ,agree] at p
        rw [agree]
        exact ⟨p.1,p.2.1,fun y hy => a y (p.2.2 _ hy)⟩
    have bx := init x (less d x (h+1) e)
    rw [Nat.succ_add,agree] at e
    have l : ((near P bad (h+1) x).card : ℝ) ≤ ((bad x).card : ℝ) +
        ∑ y ∈ P.C x, ((near P bad h y).card:ℝ) := by
      rw [near]
      exact_mod_cast ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_biUnion_le (s:=P.C x) (t:=near P bad h)) _))
    have g : (∑ y ∈ P.C x, ((near P bad h y).card:ℝ)) ≤ (P.C x).card*(5^h*b) := by
      simpa [nsmul_eq_mul] using
        (sum_le_sum (s:=P.C x) (g:=fun _ => (5:ℝ)^h*b) fun y hy => ih y (e.2.2 y hy))
    have sz : ((P.C x).card:ℝ) ≤ 4 := by exact_mod_cast P.degree x
    have q : (1:ℝ) ≤ 5^h := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith only [l,g,bx,mul_le_mul_of_nonneg_right sz (show 0 ≤ (5:ℝ)^h*b by positivity),
      mul_le_mul_of_nonneg_right q hb]

noncomputable def large (j h : ℕ) (x : X) := univ.filter fun u : X → Y =>
     P.S u x < j ∧ h ≤ (cone P.C (safe j P.C (P.A j) P.S u) x).card
def disagree (j : ℕ) (x : X) := univ.filter fun u : X → Y =>
    max j (P.S u x) ≠ max j (Q.S u x)

lemma descend (j : ℕ) (jn : j<n) (h d : ℕ) (x : X) (u : X → Y)
    (e : agree P Q (h+d) x) (lo : P.S u x < j) (hi : j ≤ Q.S u x)
    (outside : u ∉ near P (disagree P Q j) h x) :
    h ≤ (cone P.C (safe j P.C (P.A j) P.S u) x).card := by
  induction h generalizing x with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [Nat.succ_add,agree] at e
    rw [near] at outside
    have away (y : X) (hy : y ∈ P.C x) :
        u ∉ near P (disagree P Q j) h y :=
      fun hu => outside (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hu⟩))
    have agreeY (y : X) (hy : y ∈ P.C x) : max j (P.S u y) = max j (Q.S u y) := by
      by_contra hne
      have m : u ∈ disagree P Q j y := mem_filter.mpr ⟨mem_univ _,hne⟩
      apply away y hy
      cases h with
      | zero => exact m
      | succ k => exact mem_union_left _ m
    have q := high_sup (s:=P.C x) agreeY
    rw [P.gate u x] at lo
    rw [Q.gate u x,←e.1,←e.2.1.1] at hi
    obtain ⟨p,b,a⟩ := P.changeAt j jn x (u x) _ _ q lo hi
    have existsY : ∃ y ∈ P.C x, j ≤ Q.S u y := by
      by_contra! hm
      have le : (P.C x).sup (Q.S u) ≤ j-1 := Finset.sup_le_iff.mpr fun y hy =>
        Nat.le_sub_one_of_lt (hm y hy)
      omega
    obtain ⟨y,hy,hiy⟩ := existsY
    have loy : P.S u y < j := lt_of_le_of_lt (le_sup hy) p
    have sm := ih y (e.2.2 y hy) loy hiy (away y hy)
    have gr := cone_increase P.C (safe j P.C (P.A j) P.S u) P.height P.dag
      x y ⟨p.le,a⟩ hy
    exact Nat.succ_le_of_lt (lt_of_le_of_lt sm gr)

lemma large_size (j h : ℕ) (jn : j<n) (hr : 0 ≤ r) (hr' : r ≤ 1) (x : X) :
    ((large P j h x).card:ℝ) ≤ r^h*Fintype.card (X → Y) :=
  condorcet_rank_forced_cone j h P.C (P.A j) (P.B j) P.S P.g P.height P.dag P.gate
    (P.upper j jn) (P.pass j jn) (P.force j jn) r hr hr' (P.live j jn) (P.small j jn) x

noncomputable def danger (j h : ℕ) (x : X) :=
   large P j h x ∪ near P (disagree P Q j) h x

lemma root_near (j h : ℕ) (x : X) :
    disagree P Q j x ⊆ near P (disagree P Q j) h x := by
  cases h with
  | zero => exact Subset.rfl
  | succ h => exact subset_union_left

lemma danger_side (j h d : ℕ) (jn : j<n) (x : X) (e : agree P Q (h+d) x)
    (u : X → Y) (lo : P.S u x < j) (hi : j ≤ Q.S u x) :
    u ∈ danger P Q j h x := by
  by_cases m : u ∈ near P (disagree P Q j) h x
  · exact mem_union_right _ m
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lo,descend P Q j jn h d x u e lo hi m⟩)

lemma next_bound (j h d : ℕ) (jn : j+1<n) (x : X) (e : agree P Q (h+d) x) :
    disagree P Q j x ⊆ danger P Q (j+1) h x ∪ danger Q P (j+1) h x := by
  intro u hu
  have m := (mem_filter.mp hu).2
  by_cases he : max (j+1) (P.S u x) = max (j+1) (Q.S u x)
  · rcases (show (P.S u x < j+1 ∧ j+1 ≤ Q.S u x) ∨ (Q.S u x < j+1 ∧ j+1 ≤ P.S u x)
        by omega) with ⟨lo,hi⟩|⟨lo,hi⟩
    · exact mem_union_left _ (danger_side P Q (j+1) h d jn x e u lo hi)
    exact mem_union_right _ (danger_side Q P (j+1) h d jn x (agree_symm P Q _ _ e) u lo hi)
  exact mem_union_left _ (mem_union_right _ (root_near P Q (j+1) h x
    (mem_filter.mpr ⟨mem_univ _,he⟩)))

lemma danger_size (j h d : ℕ) (jn : j<n) (x : X) (e : agree P Q (h+d) x)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (init : ∀ y, agree P Q d y → ((disagree P Q j y).card : ℝ) ≤ b) :
    ((danger P Q j h x).card : ℝ) ≤ r^h*Fintype.card (X → Y) + 5^h*b := by
  refine le_trans ?_ (add_le_add (large_size P j h jn hr hr' x)
    (near_size P Q (disagree P Q j) b hb d h x e init))
  unfold danger
  exact_mod_cast card_union_le _ _

lemma uniform_radius (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (k j : ℕ) (top : n ≤ j+k+1) (ε : ℝ) (eps : 0 < ε) :
    ∃ d : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (P Q : System X Y n r) (x : X), agree P Q d x →
      ((disagree P Q j x).card : ℝ) ≤ ε*Fintype.card (X → Y) := by
  induction k generalizing j ε with
  | zero =>
    refine ⟨0,?_⟩
    intro X Y _ _ _ _ P Q x _
    have emp : disagree P Q j x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u m
      have a := (mem_filter.mp m).2
      have b := P.bounded u x
      have c := Q.bounded u x
      omega
    rw [emp,card_empty,Nat.cast_zero]
    positivity
  | succ k ih =>
    by_cases jn : j+1<n
    · obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity) hr'
      let η := ε/(4*5^h)
      have hp : 0 < η := by unfold η; positivity
      obtain ⟨d,hd⟩ := ih (j+1) (by omega) η hp
      refine ⟨h+d,?_⟩
      intro X Y _ _ _ _ P Q x e
      let b := η * Fintype.card (X → Y)
      have bp : 0 ≤ b := by unfold b; positivity
      have l := danger_size P Q (j+1) h d jn x e hr hr'.le b bp (hd P Q)
      have m := danger_size Q P (j+1) h d jn x (agree_symm P Q _ _ e)
        hr hr'.le b bp (hd Q P)
      have s : ((disagree P Q j x).card : ℝ) ≤
        ((danger P Q (j+1) h x).card : ℝ) + ((danger Q P (j+1) h x).card : ℝ) := by
        exact_mod_cast ((card_le_card (next_bound P Q j h d jn x e)).trans (card_union_le _ _))
      have t : (5:ℝ)^h*b = ε/4 * Fintype.card (X → Y) := by
        unfold b η
        field_simp
      linarith only [s,l,m,t,mul_le_mul_of_nonneg_right hh.le
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card (X → Y)))]
    exact ih j (by omega) ε eps

lemma cone_rec (C : X → Finset X) (K : X → Prop) (x : X) :
    cone C K x = if K x then insert x ((C x).biUnion fun y => cone C K y) else ∅ := by
  ext z
  rw [cone_mem]
  split
  next h =>
    rw [mem_insert,mem_biUnion]
    constructor
    · rintro ⟨p,k⟩
      rcases Relation.ReflTransGen.cases_head p with e|⟨y,⟨_,hy⟩,m⟩
      · exact Or.inl e.symm
      exact Or.inr ⟨y,hy,(cone_mem _ _ _ _).mpr ⟨m,k⟩⟩
    rintro (e|⟨y,hy,l⟩)
    · subst z
      exact ⟨Relation.ReflTransGen.refl,h⟩
    obtain ⟨m,k⟩ := (cone_mem _ _ _ _).mp l
    exact ⟨Relation.ReflTransGen.head ⟨h,hy⟩ m,k⟩
  next h =>
    simp only [notMem_empty,iff_false]
    rintro ⟨p,k⟩
    rcases Relation.ReflTransGen.cases_head p with e|⟨_,⟨l,_⟩,_⟩
    · exact h (e.symm ▸ k)
    exact h l

lemma no_diff (x : X) (u : X → Y) (h : ℕ)
    (avoid : u ∉ near P (disagree P Q 0) h x) : P.S u x = Q.S u x := by
  by_contra he
  apply avoid
  apply root_near
  simpa [disagree] using he

lemma cone_eq (j d h : ℕ) (x : X) (u : X → Y) (e : agree P Q (h+d) x)
    (out : u ∉ near P (disagree P Q 0) h x)
    (less : (cone P.C (safe j P.C (P.A j) P.S u) x).card < h) :
    cone P.C (safe j P.C (P.A j) P.S u) x =
    cone Q.C (safe j Q.C (Q.A j) Q.S u) x := by
  induction h generalizing x with
  | zero => omega
  | succ h ih =>
    rw [Nat.succ_add,agree] at e
    rw [near] at out
    have away (y : X) (hy : y ∈ P.C x) : u ∉ near P (disagree P Q 0) h y :=
      fun m => out (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,m⟩))
    have eq : safe j P.C (P.A j) P.S u x ↔ safe j Q.C (Q.A j) Q.S u x := by
      unfold safe
      have a : (P.C x).sup (P.S u) = (P.C x).sup (Q.S u) := by
        exact Finset.sup_congr rfl fun y hy => no_diff P Q y u h (away y hy)
      rw [←e.1,e.2.1.2 j,a]
    rw [cone_rec P.C,cone_rec Q.C,←e.1,←propext eq]
    split
    next k =>
      congr 1
      apply Finset.biUnion_congr rfl
      intro y hy
      have sm := cone_increase P.C _ P.height P.dag x y k hy
      exact ih y (e.2.2 y hy) (away y hy) (by omega)
    rfl

lemma score_eq (d h : ℕ) (x : X) (u : X → Y) (e : agree P Q (h+d) x)
    (left : u ∉ near P (disagree P Q 0) h x)
    (right : u ∉ near Q (disagree Q P 0) h x) :
    refineScore P.C P.A P.S h u x = refineScore Q.C Q.A Q.S h u x := by
  have same := no_diff P Q x u h left
  simp only [refineScore,←same]
  let j := P.S u x+1
  by_cases a : (cone P.C (safe j P.C (P.A j) P.S u) x).card < h
  · rw [cone_eq P Q j d h x u e left a]
  by_cases b : (cone Q.C (safe j Q.C (Q.A j) Q.S u) x).card < h
  · rw [cone_eq Q P j d h x u (agree_symm P Q _ _ e) right b]
  rw [min_eq_left (le_of_not_gt a),min_eq_left (le_of_not_gt b)]

end RankForcing

theorem condorcet_rank_local_radius (n h : ℕ) (r ε : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (eps : 0 < ε) :
    ∃ d : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (P Q : RankForcing.System X Y n r) (x : X), RankForcing.agree P Q d x →
      ((Finset.univ.filter fun u : X → Y =>
        RankForcing.refineScore P.C P.A P.S h u x ≠
        RankForcing.refineScore Q.C Q.A Q.S h u x).card : ℝ)
          ≤ ε*Fintype.card (X → Y) := by
  let η := ε/(2*5^h)
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨d,hd⟩ := uniform_radius n r hr hr' n 0 (by omega) η pos
  refine ⟨h+d,?_⟩
  intro X Y _ _ _ _ P Q x e
  have sub : (univ.filter fun u : X → Y =>
        refineScore P.C P.A P.S h u x ≠ refineScore Q.C Q.A Q.S h u x) ⊆
      near P (disagree P Q 0) h x ∪ near Q (disagree Q P 0) h x := by
    intro u hu
    by_contra p
    rw [mem_union,not_or] at p
    exact (mem_filter.mp hu).2 (score_eq P Q d h x u e p.1 p.2)
  let b := η * Fintype.card (X → Y)
  have bp : 0 ≤ b := by unfold b; positivity
  have l := near_size P Q (disagree P Q 0) b bp d h x e (hd P Q)
  have m := near_size Q P (disagree Q P 0) b bp d h x (agree_symm P Q _ _ e) (hd Q P)
  have z := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at z
  have t : (5:ℝ)^h*b = ε/2 * Fintype.card (X → Y) := by unfold b η; field_simp
  exact z.trans ((add_le_add l m).trans (by linarith only [t]))
