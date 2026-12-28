import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourMarkerSwapParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourFourErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerTagOfPaths
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerPath0
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerPath1Part0
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerPath1Part1
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerPath2
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerPath3
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourFlagCrossing

/-!
# ef1_four_three_marker_tag

Topic: fair_division   Node: 56957de98582

Provenance: helper lemma. Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Four-slot parity approach and local tests from the AFTD campaign on ef1_arbitrary_valuations_four_agents, state/campaigns/ef1_arbitrary_valuations_four_agents/four-erasure-test.md.

In a board with four private items in different slots and the first marker already placed, allow the last three markers to move. Use three strict rankings of the subsets. Suppose that on every placement admitting a seating, the spare and each of its shortenings are low and the occupied bundles and their shortenings high. Each observer may delete one of the three movable items per comparison. The lower label is the majority favorite or the unused slot if the three favorites differ. If the four successive labels starting with the bases alone are all different, one or two bases are low. Among them is a slot that loses to every other low slot by a strict majority, and some placement permits it as spare.
-/

theorem ef1_four_three_marker_paths (x y z : Fin 4) : EfRank.PathCase x y z := by
  fin_cases x
  · exact ef1_four_three_marker_path_0 y z
  · by_cases hy : y = 0 ∨ y = 1
    · exact ef1_four_three_marker_path_1_part_0 y z hy
    exact ef1_four_three_marker_path_1_part_1 y z (by omega)
  · exact ef1_four_three_marker_path_2 y z
  · exact ef1_four_three_marker_path_3 y z

namespace EfMarker
open EfBox EfTests EfCycle EfCoverSum EfCover EfEight Finset
open EfPaint (part)
open EfVacant (Bag TripleProfile)
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def hole4 (G : Pos 1) := mark G (univ.image front)
def hole3 (G : Pos 1) (I : Col → Item 1) := mark G {I 1,I 2,I 3}
def firstSlot (G : Pos 1) := physical G (front 0)
def lows (low : Bag 8 → Prop) (p : B 1) (s : Col) := low (part p s)
def Loses (v : TripleProfile 8) (p : B 1) (s t : Col) :=
  ∃ i j, i ≠ j ∧ v i (part p s) < v i (part p t) ∧ v j (part p s) < v j (part p t)
def Solo (A : Col → Prop) (x : Col) := ∀ i, A i ↔ i = x
def Pair (A : Col → Prop) (x y : Col) := ∀ i, A i ↔ i = x ∨ i = y
def Trio (A : Col → Prop) (x y z : Col) := ∀ i, A i ↔ i = x ∨ i = y ∨ i = z
def VoteMap (v : TripleProfile 8) (L : B 1 → Col) :=
  ∀ p, (∀ s, (part p s).Nonempty) →
    ∃ w : Fin 3 → Col, (∀ i, EfFlag.best (fun s => v i (part p s)) (w i)) ∧
      L p = votes (w 0) (w 1) (w 2)

/-- The three pending markers have four distinct lower labels.
There are one or two low bases, with an attainable majority loser among them. -/
def ThreeTest :=
  ∀ (r : Ranks) (b : Bag 8 → Bool), (∀ i, Function.Injective (r i)) →
  ∀ (L : B 1 → Col), VoteMap (asReal r) L →
  ∀ (G : Pos 1), (∀ s, physical G (back s) = s) →
  SmallSeparated (asReal r) (fun X => b X = true) (hole3 G front) →
  rainbow L G front →
    Few (fun X => b X = true) (hole3 G front) ∧
      ∃ t, Tag (asReal r) (fun X => b X = true) (hole3 G front) t ∧
        Spare (asReal r) (hole3 G front) t

/-- The five exclusions with four pending markers. Here p is the board
before the first insertion, q the board after it and a its destination. -/
structure Exclusions (v : TripleProfile 8) (low : Bag 8 → Prop)
    (p q : B 1) (a : Col) : Prop where
  allHigh : (∀ s, ¬ lows low p s) → lows low q a →
    ∀ s, Spare v p s → s = a
  one : ∀ t, t ≠ a → Solo (lows low p) t → lows low q a → Loses v q a t → False
  three : ∀ t b, t ≠ a → b ≠ a → b ≠ t → Trio (lows low p) a t b →
    ¬ lows low q a → Loses v q t b → ∀ s, Spare v p s → s = t
  stay0 : ∀ t, t ≠ a → Pair (lows low p) a t → lows low q a →
    Loses v p a t → Loses v q t a → False
  stay1 : ∀ t, t ≠ a → Pair (lows low p) t a → lows low q a →
    Loses v p t a → Loses v q a t → False

/-- Every lower label is unchanged and the first insertion still gives
a high bundle at its destination. -/
def StablePath (L : B 1 → Col) (low : Bag 8 → Prop) (G H : Pos 1) (J : Col → Item 1) :=
  L (mark H ∅) = L (mark G ∅) ∧
  L (mark H {J 3}) = L (mark G {front 3}) ∧
  L (mark H {J 2,J 3}) = L (mark G {front 2,front 3}) ∧
  L (hole3 H J) = L (hole3 G front) ∧
  ¬ lows low (hole3 H J) (firstSlot G)

def Exchanges (L : B 1 → Col) (low : Bag 8 → Prop) (G : Pos 1) :=
  (¬ Function.Injective (physical G ∘ front) →
    again (physical G ∘ front) ≠ 0 ∧
    StablePath L low G G (front ∘ Equiv.swap 0 (again (physical G ∘ front)))) ∧
  (Function.Injective (physical G ∘ front) →
    ∀ (i : Fin 3) (H : Pos 1), hole4 H = hole4 G →
    physical H ∘ (front ∘ adj i) = physical G ∘ front →
    StablePath L low G H (front ∘ adj i))

def FourCases (v : TripleProfile 8) (low : Bag 8 → Prop) (L : B 1 → Col) (G : Pos 1) :=
  Exclusions v low (hole4 G) (hole3 G front) (firstSlot G) ∧
    (∀ t, t ≠ firstSlot G → Pair (lows low (hole4 G)) (firstSlot G) t →
      ¬ lows low (hole3 G front) (firstSlot G) →
      Loses v (hole4 G) (firstSlot G) t → Exchanges L low G)

/-- No slot names, item destinations or identities of majority voters are fixed. -/
def FourTest :=
  ∀ (r : Ranks) (b : Bag 8 → Bool), (∀ i, Function.Injective (r i)) →
  ∀ (L : B 1 → Col), VoteMap (asReal r) L →
  ∀ (G : Pos 1), (∀ s, physical G (back s) = s) →
  SmallSeparated (asReal r) (fun X => b X = true) (hole4 G) →
  rainbow L G front →
    FourCases (asReal r) (fun X => b X = true) L G

variable {v : TripleProfile 8} {low : Bag 8 → Prop} {p q : B 1}
  {L U : B 1 → Col} {s t a b : Col} {G H : Pos 1}

lemma no_reversal (h : Loses v p s t) (h' : Loses v p t s) : False := by
  obtain ⟨i,j,ij,hi,hj⟩ := h
  obtain ⟨k,l,kl,hk,hl⟩ := h'
  have meet : ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      i = k ∨ i = l ∨ j = k ∨ j = l := by decide +kernel
  rcases meet i j k l ij kl with e|e|e|e
  · subst k; exact hi.not_ge hk.le
  · subst l; exact hi.not_ge hl.le
  · subst k; exact hj.not_ge hk.le
  subst l
  exact hj.not_ge hl.le

lemma majority (inj : ∀ i, Function.Injective (v i)) (full : ∀ i, (part p i).Nonempty)
    (ne : s ≠ t) : Loses v p s t ∨ Loses v p t s := by
  have cmp (i : Fin 3) := lt_or_gt_of_ne ((inj i).ne ((EfPaint.part_inj p full).ne ne))
  rcases cmp 0 with a|a
  · rcases cmp 1 with b|b
    · exact Or.inl ⟨0,1,by decide,a,b⟩
    rcases cmp 2 with c|c
    · exact Or.inl ⟨0,2,by decide,a,c⟩
    exact Or.inr ⟨1,2,by decide,b,c⟩
  rcases cmp 1 with b|b
  · rcases cmp 2 with c|c
    · exact Or.inl ⟨1,2,by decide,b,c⟩
    exact Or.inr ⟨0,2,by decide,a,c⟩
  exact Or.inr ⟨0,1,by decide,a,b⟩

lemma label_tag (correct : Correct v low L U) (holes : SmallHoles p)
    (few : Few low p) (tag : Tag v low p t) : U p = t := by
  have only (s : Col) (h : Rule v low p s) : s = t := by
    have ts := (h.resolve_right (fun bad => bad.1 few)).2
    by_contra ne
    exact no_reversal (v := v) (p := p) (s := s) (t := t) (ts.2 _ (Ne.symm ne) tag.1) (tag.2 _ ne ts.1)
  exact only _ (correct.2 p holes ⟨t,Or.inl ⟨few,tag⟩,only⟩)

lemma label_spare (correct : Correct v low L U) (holes : SmallHoles p)
    (many : ¬ Few low p) (avail : Spare v p t) (uniq : ∀ s, Spare v p s → s = t) :
    U p = t := by
  have only (s : Col) (h : Rule v low p s) : s = t :=
    uniq s (h.resolve_left (fun bad => many bad.1)).2
  exact only _ (correct.2 p holes ⟨t,Or.inr ⟨many,avail⟩,only⟩)

lemma label_solo (correct : Correct v low L U) (holes : SmallHoles p)
    (single : Solo (lows low p) t) : U p = t := by
  have ht := (single t).mpr rfl
  refine label_tag correct holes ⟨⟨t,ht⟩,?_⟩ ⟨ht,?_⟩
  · intro i j k hi hj _
    exact Or.inl (((single i).mp hi).trans ((single j).mp hj).symm)
  intro s ne hs
  exact (ne ((single s).mp hs)).elim

lemma two_few (pair : Pair (lows low p) a t) : Few low p := by
  refine ⟨⟨a,(pair a).mpr (.inl rfl)⟩,?_⟩
  intro i j k hi hj hk
  rcases (pair i).mp hi with rfl|rfl <;>
    rcases (pair j).mp hj with rfl|rfl <;>
    rcases (pair k).mp hk with rfl|rfl <;> simp

lemma reverse_at_pair (correct : Correct v low L U) (holes : SmallHoles p)
    (inj : ∀ i, Function.Injective (v i)) (full : ∀ i, (part p i).Nonempty)
    (ne : a ≠ t) (pair : Pair (lows low p) a t) (different : U p ≠ t) :
    Loses v p a t := by
  rcases majority inj full ne with h|h
  · exact h
  apply False.elim
  apply different
  refine label_tag correct holes (two_few pair) ⟨(pair t).mpr (.inr rfl),?_⟩
  intro i ni hi
  have e := ((pair i).mp hi).resolve_right ni
  rw [e]
  exact h

lemma few_pair (h : Few low p) (ha : lows low p a) (ht : lows low p t)
    (ne : a ≠ t) : Pair (lows low p) a t := by
  intro i
  constructor
  · intro hi
    rcases h.2 i a t hi ha ht with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    exact (ne e).elim
  rintro (rfl|rfl)
  · exact ha
  exact ht

/-- Only two low bases can contribute, and the first insertion must raise
the base that was ranked lower by majority. -/
lemma identify (correct : Correct v low L U) (holes : SmallHoles p)
    (inj : ∀ i, Function.Injective (v i)) (full : ∀ i, (part p i).Nonempty)
    (except : ∀ s, s ≠ a → part q s = part p s)
    (few : Few low q) (tag : Tag v low q t) (avail : Spare v p t)
    (different : U p ≠ t) (no : Exclusions v low p q a) :
    t ≠ a ∧ Pair (lows low p) a t ∧ ¬ lows low q a ∧ Loses v p a t := by
  classical
  have same (s : Col) (h : s ≠ a) : lows low q s ↔ lows low p s := by
    rw [lows,lows,except _ h]
  have cover (b : Col) (ba : b ≠ a) (bt : b ≠ t) (hb : lows low p b) (ha : lows low p a) :
      Trio (lows low p) a t b := by
    have qb := (same _ ba).mpr hb
    have pair := few_pair few tag.1 qb bt.symm
    intro s
    by_cases h : s = a
    · subst s
      exact iff_of_true ha (Or.inl rfl)
    rw [← same s h,pair s,or_iff_right h]
  have ha : lows low p a := by
    by_contra na
    by_cases ta : t = a
    · subst t
      by_cases ex : ∃ b, lows low p b
      · obtain ⟨b,hb⟩ := ex
        have ba : b ≠ a := by intro e; exact na (e ▸ hb)
        have qb := (same _ ba).mpr hb
        have single : Solo (lows low p) b := by
          intro s
          constructor
          · intro hs
            have sa : s ≠ a := by intro e; exact na (e ▸ hs)
            have pair := few_pair few tag.1 qb ba.symm
            exact ((pair s).mp ((same _ sa).mpr hs)).resolve_left sa
          rintro rfl
          exact hb
        exact no.one b ba single tag.1 (tag.2 b ba qb)
      have none : ∀ s, ¬ lows low p s := fun s hs => ex ⟨s,hs⟩
      exact different (label_spare correct holes (fun h => ex h.1)
        avail (no.allHigh none tag.1))
    have sub (s : Col) (hs : lows low p s) : lows low q s :=
      (same s (by intro e;exact na (e ▸ hs))).mpr hs
    have pt := (same t ta).mp tag.1
    have small : Few low p :=
      ⟨⟨t,pt⟩,fun i j k hi hj hk => few.2 i j k (sub i hi) (sub j hj) (sub k hk)⟩
    apply different
    refine label_tag correct holes small ⟨pt,?_⟩
    intro s ne hs
    have sa : s ≠ a := by intro e;exact na (e ▸ hs)
    have loses : Loses v q t s := tag.2 s ne (sub s hs)
    unfold Loses at loses
    rw [except t ta,except s sa] at loses
    exact loses
  have ta : t ≠ a := by
    intro e
    subst t
    by_cases ex : ∃ b, b ≠ a ∧ lows low p b
    · obtain ⟨b,ba,hb⟩ := ex
      have qb := (same b ba).mpr hb
      have pq := few_pair few qb tag.1 ba
      have pair : Pair (lows low p) b a := by
        intro s
        by_cases h : s = a
        · subst s
          exact iff_of_true ha (Or.inr rfl)
        rw [← same s h,pq s]
      exact no.stay1 b ba pair tag.1
        (reverse_at_pair correct holes inj full ba pair different) (tag.2 b ba qb)
    have single : Solo (lows low p) a := by
      intro s
      constructor
      · intro hs
        by_contra h
        exact ex ⟨s,h,hs⟩
      rintro rfl
      exact ha
    exact different (label_solo correct holes single)
  have ht := (same t ta).mp tag.1
  have high : ¬ lows low q a := by
    intro qa
    have pq := few_pair few qa tag.1 ta.symm
    have pair : Pair (lows low p) a t := by
      intro s
      by_cases h : s = a
      · subst s
        exact iff_of_true ha (Or.inl rfl)
      rw [← same s h,pq s]
    exact no.stay0 t ta pair qa
      (reverse_at_pair correct holes inj full ta.symm pair different) (tag.2 a ta.symm qa)
  have pair : Pair (lows low p) a t := by
    intro b
    constructor
    · intro hb
      by_contra fail
      obtain ⟨ba,bt⟩ := not_or.mp fail
      have many : ¬ Few low p := by
        intro small
        exact fail ((few_pair small ha ht ta.symm b).mp hb)
      have qb := (same b ba).mpr hb
      have three := cover b ba bt hb ha
      exact different (label_spare correct holes many avail
        (no.three t b ta ba bt three high (tag.2 b bt qb)))
    rintro (rfl|rfl)
    · exact ha
    exact ht
  exact ⟨ta,pair,high,reverse_at_pair correct holes inj full ta.symm pair different⟩

lemma four_holes (G : Pos 1) : SmallHoles (hole4 G) := by
  intro x hx
  by_cases h : x ∈ univ.image front
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,hi⟩
  simp only [hole4,mark,if_neg h] at hx
  cases hx

lemma three_holes (G : Pos 1) (σ : Equiv.Perm Col) :
    SmallHoles (hole3 G (front ∘ σ)) := by
  intro x hx
  by_cases h : x ∈ ({front (σ 1),front (σ 2),front (σ 3)} : Finset (Item 1))
  · simp only [mem_insert,mem_singleton] at h
    rcases h with e|e|e
    · exact ⟨σ 1,e.symm⟩
    · exact ⟨σ 2,e.symm⟩
    exact ⟨σ 3,e.symm⟩
  simp only [hole3,Function.comp_apply,mark,if_neg h] at hx
  cases hx

lemma erase_first (G : Pos 1) (σ : Equiv.Perm Col) :
    hole4 G = mark G {front (σ 0),front (σ 1),front (σ 2),front (σ 3)} := by
  have h : univ.image (front ∘ σ) = univ.image front := by
    rw [← image_image,image_univ_equiv]
  unfold hole4
  rw [← h,show (univ : Finset Col) = {0,1,2,3} by decide +kernel]
  simp only [image_insert,image_singleton,Function.comp_apply]

lemma same_part (G : Pos 1) (σ : Equiv.Perm Col) (s : Col)
    (ne : s ≠ physical G (front (σ 0))) :
    part (hole3 G (front ∘ σ)) s = part (hole4 G) s := by
  ext x
  rw [hole3,erase_first G σ,EfPaint.mem,EfPaint.mem]
  simp only [Function.comp_apply,mem_insert]
  constructor
  · rintro ⟨h,val⟩
    refine ⟨fun bad => ?_,val⟩
    rcases bad with eq|other
    · exact ne (val.symm.trans (congrArg (physical G) eq))
    exact h other
  rintro ⟨h,val⟩
  exact ⟨fun other => h (Or.inr other),val⟩

lemma inhabited (core : ∀ s, physical G (back s) = s) (s : Col) :
    (part (hole4 G) s).Nonempty := by
  refine ⟨back s,(EfPaint.mem G _ _ _).mpr ⟨?_,core s⟩⟩
  intro h
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  exact (show ∀ i j, front i ≠ back j by decide +kernel) i s eq

lemma prior (G : Pos 1) (x : Item 1) : hole4 G x = none ∨ hole4 G x = hole3 G front x := by
  have h : hole4 G = mark G {front 0,front 1,front 2,front 3} :=
    erase_first G (Equiv.refl Col)
  by_cases hx : x = front 0 <;> simp [h,hole3,mark,hx]

lemma prior_free (G : Pos 1) (x : Item 1) (h : hole3 G front x = none) : hole4 G x = none :=
  (prior G x).elim id (fun e => e.trans h)

lemma prior_seat {Q : Pos 1} {r : Fin 3 → Col}
    (h : Seated v (hole3 G front) Q r t) : Seated v (hole4 G) Q r t := by
  refine ⟨?_,h.inj,h.vacant,?_⟩
  · intro x
    rcases h.fits x with e|e
    · exact Or.inl (prior_free G _ e)
    exact (prior G x).imp_right (fun e' => e'.trans e)
  intro i j
  rcases h.ok i j with ok|⟨x,hx,free,ok⟩
  · exact Or.inl ok
  exact Or.inr ⟨x,hx,prior_free G _ free,ok⟩

lemma prior_spare (h : Spare v (hole3 G front) t) : Spare v (hole4 G) t := by
  obtain ⟨Q,r,h⟩ := h
  exact ⟨Q,r,prior_seat h⟩

lemma child_separated (h : SmallSeparated v low (hole4 G)) :
    SmallSeparated v low (hole3 G front) := by
  have shorter {X Y : Bag 8} (h : SmallShort (hole3 G front) X Y) :
      SmallShort (hole4 G) X Y := by
    rcases h with e|⟨x,hx,free,eq⟩
    · exact Or.inl e
    exact Or.inr ⟨x,hx,prior_free G _ free,eq⟩
  intro Q r t hs
  obtain ⟨free,busy⟩ := h _ _ _ (prior_seat hs)
  exact ⟨fun y hy => free _ (shorter hy),fun i y hy => busy i _ (shorter hy)⟩

lemma keep_flag (correct : Correct v low L U) (rain : rainbow L G front)
    (lab : label U G front = t) (ne : t ≠ firstSlot G)
    (pair : Pair (lows low (hole4 G)) (firstSlot G) t)
    (σ : Equiv.Perm Col) (old : hole4 H = hole4 G)
    (same : physical H (front (σ 0)) = firstSlot G)
    (stable : StablePath L low G H (front ∘ σ)) :
    preserved L U G front H (front ∘ σ) := by
  obtain ⟨h0,h1,h2,h3,high⟩ := stable
  have single : Solo (lows low (hole3 H (front ∘ σ))) t := by
    intro s
    by_cases h : s = firstSlot G
    · subst s
      exact iff_of_false high ne.symm
    have absent : s ≠ physical H (front (σ 0)) := by rwa [same]
    rw [lows,same_part H σ s absent,old]
    exact (pair s).trans (or_iff_right h)
  refine ⟨?_,(label_solo correct (three_holes H σ) single).trans lab.symm⟩
  unfold hole3 at h3
  simp only [rainbow,lowerStep,R,h0,h1,h2,h3]
  exact rain

lemma next_hit (D : Col → Col) : D (again D) = D 0 := by
  unfold again
  split_ifs <;> first | assumption | rfl

theorem ranked (three : ThreeTest) (four : FourTest) : Ranked := by
  intro r b inj L U correct G core sep rain diff
  let v := asReal r

  have hv (i : Fin 3) : Function.Injective (v i) := by
    intro A B h
    exact inj i (Fin.ext (Nat.cast_injective (R := ℝ) h))
  obtain ⟨few,t,tag,spare⟩ :=
    three r b inj L correct.1 G core (child_separated sep) rain
  obtain ⟨constraints,swap⟩ := four r b inj L correct.1 G core sep rain
  have lab : label U G front = t :=
    label_tag correct (three_holes G (Equiv.refl Col)) few tag
  have different : U (hole4 G) ≠ t := fun h => diff (lab.trans h.symm)
  have fixed (s : Col) (ne : s ≠ firstSlot G) : part (hole3 G front) s = part (hole4 G) s :=
    same_part G (Equiv.refl Col) s ne
  obtain ⟨ne,pair,high,loses⟩ := identify correct (four_holes G) hv (inhabited core)
    fixed few tag (prior_spare spare) different constraints
  obtain ⟨repeatCase,distinctCase⟩ := swap t ne pair high loses
  constructor
  · intro bad
    obtain ⟨nonzero,h⟩ := repeatCase bad
    refine ⟨nonzero,keep_flag correct rain lab ne pair _ rfl ?_ h⟩
    rw [Equiv.swap_apply_left]
    exact next_hit (physical G ∘ front)
  intro good i H old dest
  exact keep_flag correct rain lab ne pair (adj i) old (congrFun dest 0)
    (distinctCase good i H old dest)
end EfMarker

namespace EfThreeLocal
open EfBox EfTests EfCycle EfCover EfEight EfMarker Finset
open EfPaint (part)
open EfVacant (Bag TripleProfile)
open EfRank (board fullRow spot drops others people slots two owner TopSlot LosesTo
  LowerVote Defeated FourVotes Leaves SeatColors StrictSlots TagCheck)
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def mark3 (i : Fin 3) : Item 1 := front i.succ
def pending3 : Finset (Item 1) := {front 1,front 2,front 3}
def bit (x : ℕ) (i : Fin 3) : Bool := ((x % 16) >>> i.val) % 2 == 1
def movers (x : ℕ) := (univ.filter (fun i : Fin 3 => bit x i)).image mark3
def slotOf (x : ℕ) : Col := ⟨(x / 16) % 4, Nat.mod_lt _ (by decide)⟩
def person (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

/-- The first insertion is already part of its private base. The three
remaining markers are the first three bits of each bundle code. -/
def pack (G : Pos 1) (σ : Equiv.Perm Col) (x : ℕ) : Bag 8 :=
  part (hole3 G front) (σ (slotOf x)) ∪ movers x

def scores3 (v : TripleProfile 8) (G : Pos 1) (σ : Equiv.Perm Col) (i x : ℕ) :=
  v (person i) (pack G σ x)
def high3 (b : Bag 8 → Bool) (G : Pos 1) (σ : Equiv.Perm Col) (x : ℕ) :=
  !(b (pack G σ x))

variable {v : TripleProfile 8} {b : Bag 8 → Bool} {G Q : Pos 1}
  {σ : Equiv.Perm Col} {B : ℕ} {L : EfTests.B 1 → Col}

lemma person_val (i : Fin 3) : person i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma spot_lt (B : ℕ) (s : Col) : spot B s.val < 64 := by
  unfold spot
  omega

lemma slot_spot (B : ℕ) (s : Col) : slotOf (spot B s.val) = s := by
  apply Fin.ext
  simp only [slotOf,spot]
  omega

lemma free : ∀ i, mark3 i ∈ pending3 := by decide +kernel
lemma private_item : ∀ s, back s ∉ pending3 := by decide +kernel
lemma marker_inj : Function.Injective mark3 := by
  exact fun i j => (show ∀ i j, mark3 i = mark3 j → i = j by decide +kernel) i j

lemma mem3 (x : Item 1) : x ∈ pending3 ↔ ∃ i, mark3 i = x := by
  exact (show ∀ y, y ∈ pending3 ↔ ∃ i, mark3 i = y by decide +kernel) x

lemma moved (x : ℕ) (i : Fin 3) : mark3 i ∈ movers x ↔ bit x i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := mem_image.mp h
    have eq := marker_inj hji
    subst j
    exact (mem_filter.mp hj).2
  intro h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma move_sub (x : ℕ) : movers x ⊆ pending3 := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact free i

lemma back_mem (core : ∀ s, physical G (back s) = s) (σ : Equiv.Perm Col) (x : ℕ) (s : Col) :
    back s ∈ pack G σ x ↔ s = σ (slotOf x) := by
  have fixed : back s ∉ movers x := fun h => private_item s (move_sub x h)
  rw [pack,mem_union,or_iff_left fixed,hole3,EfPaint.mem,core]
  exact and_iff_right (private_item s)

lemma strict (core : ∀ s, physical G (back s) = s) (inj : ∀ i, Function.Injective (v i))
    (σ : Equiv.Perm Col) : StrictSlots (scores3 v G σ) := by
  intro i _ x hx y hy ne
  apply (inj (person i)).ne
  intro eq
  have h := (back_mem core σ x (σ (slotOf x))).mpr rfl
  rw [eq] at h
  have e := σ.injective ((back_mem core σ y _).mp h)
  have he := congrArg Fin.val e
  simp only [slotOf] at he
  omega

lemma initial (G : Pos 1) (σ : Equiv.Perm Col) (s : Col) :
    pack G σ (16*s.val) = part (hole3 G front) (σ s) := by
  have h : ∀ t : Col, slotOf (16*t.val) = t ∧ movers (16*t.val) = ∅ := by decide +kernel
  rw [pack,(h s).1,(h s).2,union_empty]

lemma drop_data : ∀ x : Fin 64, x.val % 16 < 8 → ∀ z ∈ drops x.val,
    slotOf z = slotOf x.val ∧
      ∃ i, mark3 i ∈ movers x.val ∧ movers z = (movers x.val).erase (mark3 i) := by
  decide +kernel

lemma shortened (G : Pos 1) (σ : Equiv.Perm Col) {x z : ℕ} (hx : x < 64)
    (hm : x % 16 < 8) (hz : z ∈ x :: drops x) :
    SmallShort (hole3 G front) (pack G σ z) (pack G σ x) := by
  rcases List.mem_cons.mp hz with rfl|hd
  · exact Or.inl rfl
  obtain ⟨same,i,mem,erase⟩ := drop_data ⟨x,hx⟩ hm z hd
  have blank : hole3 G front (mark3 i) = none := if_pos (free i)
  have outside : mark3 i ∉ part (hole3 G front) (σ (slotOf x)) :=
    fun h => ((EfPaint.mem _ _ _ _).mp h).1 (free i)
  refine Or.inr ⟨mark3 i,mem_union_right _ mem,blank,?_⟩
  change slotOf z = slotOf x at same
  change movers z = (movers x).erase (mark3 i) at erase
  rw [pack,pack,same,erase]
  ext y
  simp only [mem_union,mem_erase]
  by_cases h : y = mark3 i
  · simp [h,outside]
  simp [h]

lemma row_bits (h : fullRow B = true) :
    (∀ s : Col, spot B s.val % 16 < 8) ∧
    ∀ i : Fin 3, ∃ s : Col, ∀ t : Col, bit (spot B t.val) i = true ↔ t = s := by
  let a := spot B 0 % 16
  let b := spot B 1 % 16
  let c := spot B 2 % 16
  let d := spot B 3 % 16
  have h' : B < 65536 ∧ (a ||| b ||| c ||| d) = 7 ∧ a+b+c+d = 7 := by
    simpa only [fullRow,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,and_assoc,a,b,c,d]
      using h
  have eq : ∀ t : Col, ![a,b,c,d] t = spot B t.val % 16 := by
    intro t; fin_cases t <;> rfl
  constructor
  · intro s
    rw [← eq]
    have le := h'.2.2
    fin_cases s
    · change a < 8; omega
    · change b < 8; omega
    · change c < 8; omega
    change d < 8
    omega
  have table : ∀ a b c d : Fin 8,
      (a.val ||| b.val ||| c.val ||| d.val) = 7 → a.val+b.val+c.val+d.val = 7 →
      ∀ i : Fin 3, ∃ s : Col, ∀ t : Col,
        ((![a.val,b.val,c.val,d.val] t >>> i.val) % 2 == 1) = true ↔ t = s := by
    decide +kernel
  have le := h'.2.2
  intro i
  obtain ⟨s,hs⟩ := table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h'.2.1 le i
  refine ⟨s,fun t => ?_⟩
  rw [bit,← eq]
  exact hs t

def Snapshot (G : Pos 1) (σ : Equiv.Perm Col) (B : ℕ) (q : EfTests.B 1) :=
  ∀ s : Col, pack G σ (spot B s.val) = part q (σ s)

lemma snapshot {T : Finset (Item 1)} (sub : T ⊆ pending3)
    (agree : ∀ x, x ∉ pending3 → Q x = G x)
    (bits : ∀ s : Col, ∀ i : Fin 3,
      bit (spot B s.val) i = true ↔ mark3 i ∉ T ∧ physical Q (mark3 i) = σ s) :
    Snapshot G σ B (mark Q T) := by
  intro s
  ext x
  rw [pack,slot_spot,mem_union,hole3,EfPaint.mem,EfPaint.mem]
  change (x ∉ pending3 ∧ physical G x = σ s) ∨ x ∈ movers (spot B s.val) ↔ _
  by_cases hx : x ∈ pending3
  · obtain ⟨i,rfl⟩ := (mem3 x).mp hx
    simp only [hx,not_true_eq_false,false_and,false_or,moved,bits]
  have ht : x ∉ T := fun h => hx (sub h)
  have hm : x ∉ movers (spot B s.val) := fun h => hx (move_sub _ h)
  simp only [hx,ht,hm,not_false_eq_true,true_and,or_false,physical,agree x hx]

lemma realize_row (G : Pos 1) (σ : Equiv.Perm Col) (h : fullRow B = true) :
    ∃ Q : Pos 1, (∀ x, hole3 G front x = none ∨ hole3 G front x = some (Q x)) ∧
      Snapshot G σ B (mark Q ∅) := by
  choose D hD using (row_bits h).2
  let Q : Pos 1 := fun x => if x ∈ pending3 then
    move (σ (D (Function.invFun mark3 x))) (offset x) else G x
  have off (x : Item 1) (hx : x ∉ pending3) : Q x = G x := if_neg hx
  refine ⟨Q,?_,snapshot (empty_subset _) off ?_⟩
  · intro x
    by_cases hx : x ∈ pending3
    · exact Or.inl (if_pos hx)
    exact Or.inr ((if_neg hx).trans (congrArg some (off x hx).symm))
  intro s i
  have eq : physical Q (mark3 i) = σ (D i) := by
    change move (Q (mark3 i)) (offset (mark3 i)) = _
    simp only [Q,if_pos (free i),Function.leftInverse_invFun marker_inj i,right_invol]
  simp only [hD,eq,notMem_empty,not_false_eq_true,true_and,σ.injective.eq_iff]
  exact eq_comm

lemma slot_mem {t : ℕ} : t ∈ slots ↔ t < 4 := by
  simp [slots]
  omega

lemma other_mem {t s : ℕ} : t ∈ others s ↔ t < 4 ∧ t ≠ s := by
  simp [others,slot_mem]

lemma people_mem {i : ℕ} : i ∈ people ↔ i < 3 := by
  simp [people]
  omega

def seatNo (s : Col) (j : Fin 6) (i : Fin 3) : Col :=
  ⟨owner s.val j.val i.val % 4,Nat.mod_lt _ (by decide)⟩

lemma owner_table : ∀ (s : Col) (j : Fin 6),
    (∀ i, (seatNo s j i).val = owner s.val j.val i.val) ∧
    (∀ i k, seatNo s j i = seatNo s j k → i = k) ∧
    (∀ i, seatNo s j i ≠ s) ∧ (∀ t, t ≠ s → ∃ i, seatNo s j i = t) := by
  decide +kernel

/-- The negated strict comparison gate yields the allowed comparison
because all marker drops erase a single pending item from one side. -/
lemma passes {p : EfTests.B 1} (u : Bag 8 → ℝ) (X : ℕ → Bag 8) {x y : ℕ}
    (sx : ∀ z ∈ x :: drops x, SmallShort p (X z) (X x))
    (sy : ∀ z ∈ y :: drops y, SmallShort p (X z) (X y))
    (apart : Disjoint (X x) (X y))
    (h : ¬ LosesTo (u ∘ X) x y) : accepts p u (X x) (X y) := by
  by_contra no
  apply h
  constructor
  · intro z hz
    change u (X z) < u (X y)
    apply lt_of_not_ge
    intro le
    rcases sx z hz with e|⟨a,ha,hp,e⟩
    · rw [e] at le
      exact no (.inl le)
    rw [e] at le
    apply no
    exact .inr ⟨a,mem_union_left _ ha,hp,by rwa [erase_eq_of_notMem (disjoint_left.mp apart ha)]⟩
  intro z hz
  change u (X x) < u (X z)
  apply lt_of_not_ge
  intro le
  rcases sy z (List.mem_cons.mpr (.inr hz)) with e|⟨a,ha,hp,e⟩
  · rw [e] at le
    exact no (.inl le)
  rw [e] at le
  apply no
  exact .inr ⟨a,mem_union_right _ ha,hp,by rwa [erase_eq_of_notMem (disjoint_right.mp apart ha)]⟩

lemma seat_of_leaves (s : Col) (row : fullRow B = true)
    (h : Leaves (scores3 v G σ) s.val B) :
    ∃ (Q : Pos 1) (r : Fin 3 → Col),
      Snapshot G σ B (mark Q ∅) ∧ Seated v (hole3 G front) Q r (σ s) ∧
      ∀ t : Col, t ≠ s → ∃ i, r i = σ t := by
  obtain ⟨Q,fits,snap⟩ := realize_row G σ row
  obtain ⟨j,hj,ok⟩ := h
  have bound : j < 6 := by simp at hj; omega
  let q : Fin 6 := ⟨j,bound⟩
  obtain ⟨val,inj,ne,cover⟩ := owner_table s q
  refine ⟨Q,σ ∘ seatNo s q,snap,⟨fits,σ.injective.comp (fun i k => inj i k),
    fun i => σ.injective.ne (ne i),?_⟩,?_⟩
  · intro i u
    obtain ⟨t,rfl⟩ := σ.surjective u
    let a := seatNo s q i
    change accepts _ _ (whole Q (σ a)) (whole Q (σ t))
    by_cases eq : t = a
    · rw [eq]; exact Or.inl le_rfl
    have ot : t.val ∈ others (owner s.val j i.val) := by
      apply other_mem.mpr
      exact ⟨t.isLt,fun e => eq (Fin.ext (e.trans (val i).symm))⟩
    have neg := ok i.val (people_mem.mpr i.isLt) t.val ot
    change ¬ LosesTo (scores3 v G σ i.val) (spot B (owner s.val q.val i.val)) (spot B t.val)
      at neg
    rw [← val] at neg
    have raw : scores3 v G σ i.val = v i ∘ pack G σ := by
      funext x
      rw [scores3,person_val,Function.comp_apply]
    rw [raw] at neg
    have apart : Disjoint (pack G σ (spot B a.val)) (pack G σ (spot B t.val)) := by
      rw [snap a,snap t]
      apply disjoint_left.mpr
      intro x ha ht
      exact eq (σ.injective (((EfPaint.mem _ _ _ _).mp ht).2.symm.trans
        ((EfPaint.mem _ _ _ _).mp ha).2))
    simp only [whole,← snap a,← snap t]
    exact passes (v i) (pack G σ)
      (fun z hz => shortened _ _ (spot_lt B a) ((row_bits row).1 a) hz)
      (fun z hz => shortened _ _ (spot_lt B t) ((row_bits row).1 t) hz) apart neg
  intro t nt
  obtain ⟨i,hi⟩ := cover t nt
  exact ⟨i,congrArg σ hi⟩

lemma colors (sep : SmallSeparated v (fun X => b X = true) (hole3 G front))
    (σ : Equiv.Perm Col) : SeatColors (scores3 v G σ) (high3 b G σ) := by
  intro B row s hs leaves t ht z hz
  let a : Col := ⟨s,hs⟩
  let k : Col := ⟨t,ht⟩
  obtain ⟨Q,r,snap,seat,cover⟩ := seat_of_leaves a row leaves
  obtain ⟨free,used⟩ := sep _ _ _ seat
  have hz' : SmallShort (hole3 G front) (pack G σ z) (whole Q (σ k)) := by
    rw [whole,← snap k]
    exact shortened _ _ (spot_lt B k) ((row_bits row).1 k) hz
  by_cases e : s = t
  · have eq : k = a := Fin.ext e.symm
    rw [eq] at hz'
    have low : b (pack G σ z) = true := free _ hz'
    simp [high3,e,low]
  obtain ⟨i,hi⟩ := cover k (fun eq => e (congrArg Fin.val eq.symm))
  rw [← hi] at hz'
  have high : ¬ b (pack G σ z) = true := used i _ hz'
  simp [high3,e,Bool.eq_false_iff.mpr high]

lemma vote_alt : ∀ a b c t : Col, votes a b c = t →
    (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (b = t ∧ c = t) ∨
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ t ∧ b ≠ t ∧ c ≠ t) := by
  decide +kernel

lemma votes_to_gate {u : ℕ → ℕ → ℝ} {w : Fin 3 → Col} {s : Col}
    (top : ∀ (i : Fin 3) (k : Col), TopSlot (u i.val) k.val B ↔ w i = σ k)
    (eq : votes (w 0) (w 1) (w 2) = σ s) : LowerVote u s.val B := by
  rcases vote_alt _ _ _ _ eq with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩|⟨ab,ac,bc,a,b,c⟩
  · refine Or.inl (fun no => no ⟨0,by decide,?_⟩)
    intro i hi
    have e : i = 0 ∨ i = 1 := by simpa [two] using hi
    rcases e with rfl|rfl
    · exact (top 0 s).mpr a
    exact (top 1 s).mpr b
  · refine Or.inl (fun no => no ⟨1,by decide,?_⟩)
    intro i hi
    have e : i = 0 ∨ i = 2 := by simpa [two] using hi
    rcases e with rfl|rfl
    · exact (top 0 s).mpr a
    exact (top 2 s).mpr c
  · refine Or.inl (fun no => no ⟨2,by decide,?_⟩)
    intro i hi
    have e : i = 1 ∨ i = 2 := by simpa [two] using hi
    rcases e with rfl|rfl
    · exact (top 1 s).mpr b
    exact (top 2 s).mpr c
  refine Or.inr ⟨?_,?_⟩
  · rintro t ht ⟨j,hj,pair⟩
    let k : Col := ⟨t,slot_mem.mp ht⟩
    have e (i : Fin 3) (hi : i.val ∈ two j) : w i = σ k := (top i k).mp (pair i.val hi)
    simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ab ((e 0 (by decide)).trans (e 1 (by decide)).symm)
    · exact ac ((e 0 (by decide)).trans (e 2 (by decide)).symm)
    exact bc ((e 1 (by decide)).trans (e 2 (by decide)).symm)
  intro i hi h
  simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a ((top 0 s).mp h)
  · exact b ((top 1 s).mp h)
  exact c ((top 2 s).mp h)

lemma vote_at {p : EfTests.B 1} {s : Col} (map : VoteMap v L)
    (core : ∀ s, physical G (back s) = s)
    (snap : Snapshot G σ B p) (lab : L p = σ s) :
    LowerVote (scores3 v G σ) s.val B := by
  have alive (t : Col) : (part p t).Nonempty := by
    obtain ⟨k,rfl⟩ := σ.surjective t
    rw [← snap k]
    exact ⟨back (σ k),(back_mem core σ _ _).mpr (by rw [slot_spot])⟩
  obtain ⟨w,best,win⟩ := map p alive
  have val (i : Fin 3) (k : Col) :
      scores3 v G σ i.val (spot B k.val) = v i (part p (σ k)) := by
    rw [scores3,person_val,snap k]
  refine votes_to_gate (w := w) ?_ (win.symm.trans lab)
  intro i k
  constructor
  · intro top
    by_contra ne
    obtain ⟨t,ht⟩ := σ.surjective (w i)
    have diff : t.val ≠ k.val := fun h => ne (ht.symm.trans (congrArg σ (Fin.ext h)))
    have gt := top t.val (other_mem.mpr ⟨t.isLt,diff⟩)
    rw [val i t,val i k,ht] at gt
    exact gt.not_ge (best i (σ k) (Ne.symm ne)).le
  intro eq t ht
  obtain ⟨bound,ne⟩ := other_mem.mp ht
  let a : Col := ⟨t,bound⟩
  change scores3 v G σ i.val (spot B a.val) < scores3 v G σ i.val (spot B k.val)
  rw [val i a,val i k,← eq]
  exact best i _ (fun bad => ne (congrArg Fin.val (σ.injective (bad.trans eq))))

lemma normalized (rain : rainbow L G front) :
    ∃ σ : Equiv.Perm Col,
      L (hole3 G front) = σ 0 ∧ L (mark G {front 2,front 3}) = σ 1 ∧
      L (mark G {front 3}) = σ 2 ∧ L (mark G ∅) = σ 3 := by
  let a := L (hole3 G front)
  let b := L (mark G {front 2,front 3})
  let c := L (mark G {front 3})
  let d := L (mark G ∅)
  have distinct : ∀ a b c d : Col, full d c b a ≠ 0 → ∀ i j : Col,
      ![a,b,c,d] i = ![a,b,c,d] j → i = j := by decide +kernel
  have inj : Function.Injective (![a,b,c,d] : Col → Col) := fun i j => distinct a b c d rain i j
  let σ : Equiv.Perm Col := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  exact ⟨σ,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 8500000 in
lemma path_table : ∀ x y z s : Col, ∀ i : Fin 3,
    (bit (spot 0 s.val) i = true ↔
      mark3 i ∉ pending3 ∧ ![x,y,z] i = s) ∧
    (bit (spot (1 <<< (4*x.val)) s.val) i = true ↔
      mark3 i ∉ ({front 2,front 3} : Finset (Item 1)) ∧ ![x,y,z] i = s) ∧
    (bit (spot ((1 <<< (4*x.val)) + (2 <<< (4*y.val))) s.val) i = true ↔
      mark3 i ∉ ({front 3} : Finset (Item 1)) ∧ ![x,y,z] i = s) ∧
    (bit (spot (board x.val y.val z.val) s.val) i = true ↔
      mark3 i ∉ (∅ : Finset (Item 1)) ∧ ![x,y,z] i = s) := by
  decide +kernel

lemma path_votes (map : VoteMap v L) (core : ∀ s, physical G (back s) = s)
    (rain : rainbow L G front) :
    ∃ (σ : Equiv.Perm Col) (x y z : Col), FourVotes (scores3 v G σ) x.val y.val z.val := by
  obtain ⟨σ,r0,r1,r2,r3⟩ := normalized rain
  let D := fun i => σ.symm (physical G (mark3 i))
  have norm (i : Fin 3) (s : Col) :
      ![D 0,D 1,D 2] i = s ↔ physical G (mark3 i) = σ s := by
    have e : ![D 0,D 1,D 2] i = D i := by fin_cases i <;> rfl
    rw [e]
    exact σ.symm_apply_eq
  have path := path_table (D 0) (D 1) (D 2)
  have same (x : Item 1) (_ : x ∉ pending3) : G x = G x := rfl
  refine ⟨σ,D 0,D 1,D 2,?_,?_,?_,?_⟩
  · refine vote_at (s := 0) map core (snapshot (T := pending3) (Subset.refl _) same ?_) r0
    intro s i
    rw [(path s i).1,norm]
  · refine vote_at (s := 1) map core
      (snapshot (T := {front 2,front 3}) (by decide +kernel) same ?_) r1
    intro s i
    rw [(path s i).2.1,norm]
  · refine vote_at (s := 2) map core
      (snapshot (T := {front 3}) (by decide +kernel) same ?_) r2
    intro s i
    rw [(path s i).2.2.1,norm]
  refine vote_at (s := 3) map core (snapshot (T := ∅) (empty_subset _) same ?_) r3
  intro s i
  rw [(path s i).2.2.2,norm]

lemma read_result {k : ℕ} (h : EfRank.Tag (scores3 v G σ) (high3 b G σ) k) :
    Few (fun X => b X = true) (hole3 G front) ∧
      ∃ t, EfCover.Tag v (fun X => b X = true) (hole3 G front) t ∧
        Spare v (hole3 G front) t := by
  let s : Col := ⟨k,h.slot⟩
  have lo (u : Col) :
      high3 b G σ (16*u.val) = false ↔ b (part (hole3 G front) (σ u)) = true := by
    simp [high3,initial]
  have val (i : Fin 3) (t : Col) :
      scores3 v G σ i.val (16*t.val) = v i (part (hole3 G front) (σ t)) := by
    rw [scores3,person_val,initial]
  have here := (lo s).mp h.isLow
  refine ⟨⟨⟨σ s,here⟩,?_⟩,σ s,⟨here,?_⟩,?_⟩
  · obtain ⟨j,hj,only⟩ := h.onlyTwo
    let t : Col := ⟨j,hj⟩
    have cover (a : Col) (ha : b (part (hole3 G front) a) = true) : a = σ s ∨ a = σ t := by
      obtain ⟨u,rfl⟩ := σ.surjective a
      rcases only u.val u.isLt ((lo u).mpr ha) with e|e
      · exact Or.inl (congrArg σ (Fin.ext e))
      exact Or.inr (congrArg σ (Fin.ext e))
    intro x y z hx hy hz
    rcases cover x hx with rfl|rfl <;>
      rcases cover y hy with rfl|rfl <;>
      rcases cover z hz with rfl|rfl <;> simp
  · intro t nt lt
    obtain ⟨u,rfl⟩ := σ.surjective t
    have ne : u.val ≠ k := fun e => nt (congrArg σ (Fin.ext e))
    obtain ⟨i,j,hi,hj,ij,a,c⟩ := h.loses u.val u.isLt ne ((lo u).mpr lt)
    let p : Fin 3 := ⟨i,hi⟩
    let q : Fin 3 := ⟨j,hj⟩
    refine ⟨p,q,fun e => ij (congrArg Fin.val e),?_,?_⟩
    · rw [← val p s,← val p u]
      exact a
    rw [← val q s,← val q u]
    exact c
  obtain ⟨x,y,z,hx,hy,hz,leaves⟩ := h.witness
  have full : ∀ x y z : Col, fullRow (board x.val y.val z.val) = true := by decide +kernel
  obtain ⟨Q,r,_,seat,_⟩ :=
    seat_of_leaves s (full ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩) leaves
  exact ⟨Q,r,seat⟩

/-- Normalize the four labels in insertion order. The fixed first item
belongs to its private base in the three-marker comparison. -/
theorem three_of_check (check : TagCheck ℝ) : ThreeTest := by
  intro r b inj L map G core sep rain
  have hi (i : Fin 3) : Function.Injective (asReal r i) := by
    intro A B h
    exact inj i (Fin.ext (Nat.cast_injective (R := ℝ) h))
  obtain ⟨σ,x,y,z,flag⟩ := path_votes map core rain
  obtain ⟨s,tag⟩ := check _ _ (strict core hi σ) (colors sep σ) x y z flag
  exact read_result tag
end EfThreeLocal

theorem ef1_four_three_marker_tag : EfMarker.ThreeTest := EfThreeLocal.three_of_check (EfRank.tag_of_paths ef1_four_three_marker_paths)
