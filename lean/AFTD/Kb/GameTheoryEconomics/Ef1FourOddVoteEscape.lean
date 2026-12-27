import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSparePath
import AFTD.Kb.GameTheoryEconomics.Ef1FourOddVoteObstruction
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# ef1_four_odd_vote_escape

Topic: fair_division   Node: cfd3fa36ceb1

Provenance: helper lemma. Step of ef1_four_vacancy_second_round for OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Attempt to globalize the AFTD local table ef1_four_odd_vote_obstruction. Experiments 84874, 84920, 84926, 84928, 84929 and 84936.

The local odd-vote obstruction cannot be extended by replicating the private tags. The ground set consists of four nonempty disjoint tag classes of any sizes and seven extra items. Each of the three known observers follows the corresponding odd-vote score row, up to a nondecreasing rescaling, on every bag with tags from exactly one class. Any nonempty portion of that class has the same effect. Untagged and mixed bags are arbitrary. Then there exists an available assignment in which every occupied bag shares a shortening with some possible spare. By ef1_four_vacancy_layers this accommodates every binary fourth observer.
-/

namespace EfTagWalk
open EfVacant EfSparePath Finset

abbrev Pos := Fin 4
abbrev Extras := Finset (Fin 7)

structure Layout (m : ℕ) where
  base : Pos → Bag m
  token : Fin 7 → Fin m
  inj : Function.Injective token
  apart : ∀ s a, token a ∉ base s
  slots : ∀ i j, i ≠ j → Disjoint (base i) (base j)
  full : ∀ g, (∃ s, g ∈ base s) ∨ ∃ a, token a = g

def pack {m} (L : Layout m) (s : Pos) (U : Extras) := L.base s ∪ U.image L.token

def Good (π : Pos → Pos) (u : Pos → Extras) : Prop :=
  Function.Injective π ∧ ∀ g : Fin 7, ∃! s, g ∈ u s

instance (π : Pos → Pos) (u : Pos → Extras) : Decidable (Good π u) := by
  unfold Good ExistsUnique
  infer_instance

variable {m : ℕ} {π : Pos → Pos} {u : Pos → Extras} {i j : Pos} {U V : Extras}
  (L : Layout m)

lemma layout_part (h : Good π u) : ∀ g, ∃! i, g ∈ pack L (π i) (u (π i)) := by
  intro g
  rcases L.full g with ⟨s,hs⟩ | ⟨a,rfl⟩
  · obtain ⟨i,rfl⟩ := Finite.surjective_of_injective h.1 s
    refine ⟨i,mem_union_left _ hs,?_⟩
    intro j hj
    rcases mem_union.mp hj with hb | ht
    · apply h.1
      by_contra ne
      exact disjoint_left.mp (L.slots _ _ ne) hb hs
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact (L.apart _ a hs).elim
  obtain ⟨s,ha,hu⟩ := h.2 a
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective h.1 s
  refine ⟨i,mem_union_right _ (mem_image_of_mem L.token ha),?_⟩
  intro j hj
  rcases mem_union.mp hj with hb | ht
  · exact (L.apart _ a hb).elim
  obtain ⟨b,hb,he⟩ := mem_image.mp ht
  exact h.1 (hu _ ((L.inj he) ▸ hb))

lemma pack_short (s : Pos) (h : V = U ∨ ∃ a ∈ U, V = U.erase a) :
    Short (pack L s V) (pack L s U) := by
  rcases h with rfl | ⟨a,ha,rfl⟩
  · exact .inl rfl
  refine .inr ⟨L.token a,mem_union_right _ (mem_image_of_mem L.token ha),?_⟩
  unfold pack
  rw [erase_union_distrib, erase_eq_of_notMem (L.apart s a), image_erase L.inj]

lemma «change» (R X : Bag m) (d : Disjoint R X) (e : R ∪ X = L.base 2 ∪ L.base 3) :
    ∃ H : Layout m, H.token = L.token ∧ H.base 0 = L.base 0 ∧ H.base 1 = L.base 1 ∧
      H.base 2 = R ∧ H.base 3 = X := by
  have no (a : Fin 7) : L.token a ∉ R ∪ X := by
    rw [e]
    exact fun w => (mem_union.mp w).elim (L.apart 2 a) (L.apart 3 a)
  have left (s : Pos) (a : s ≠ 2) (b : s ≠ 3) :
      Disjoint (L.base s) R ∧ Disjoint (L.base s) X := by
    rw [← Finset.disjoint_union_right, e, Finset.disjoint_union_right]
    exact ⟨L.slots _ _ a,L.slots _ _ b⟩
  obtain ⟨r0,x0⟩ := left 0 (by decide) (by decide)
  obtain ⟨r1,x1⟩ := left 1 (by decide) (by decide)
  have z := L.slots 0 1 (by decide)
  let B : Pos → Bag m := ![L.base 0,L.base 1,R,X]
  have ap : ∀ s a, L.token a ∉ B s := by
    intro s a
    fin_cases s
    · exact L.apart 0 a
    · exact L.apart 1 a
    · exact fun w => no a (mem_union_left _ w)
    · exact fun w => no a (mem_union_right _ w)
  have dj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j n
    fin_cases i <;> fin_cases j <;>
      first | exact (n rfl).elim | exact z | exact z.symm | exact d | exact d.symm
            | exact r0 | exact r0.symm | exact r1 | exact r1.symm
            | exact x0 | exact x0.symm | exact x1 | exact x1.symm
  have all : ∀ g, (∃ s, g ∈ B s) ∨ ∃ a, L.token a = g := by
    intro g
    rcases L.full g with ⟨s,hs⟩ | w
    · left
      have both (h : g ∈ L.base 2 ∪ L.base 3) : ∃ s, g ∈ B s := by
        rw [← e] at h
        exact (mem_union.mp h).elim (fun w => ⟨2,w⟩) (fun w => ⟨3,w⟩)
      fin_cases s
      · exact ⟨0,hs⟩
      · exact ⟨1,hs⟩
      · exact both (mem_union_left _ hs)
      · exact both (mem_union_right _ hs)
    exact .inr w
  exact ⟨⟨B,L.token,L.inj,ap,dj,all⟩,rfl,rfl,rfl,rfl,rfl⟩

lemma pack_empty (s : Pos) : pack L s ∅ = L.base s := by simp [pack]

end EfTagWalk

namespace EfTagWalk
open EfVacant EfSparePath Finset

/-- Move all but one tag from P onto C, exchange the two reserved
tags, then remove the remaining C tags one by one. -/
lemma walk {m : ℕ} {v : TripleProfile m} (P C : Bag m)
    (p : P.Nonempty) (c : C.Nonempty) (d : Disjoint P C)
    (Q T : Bag m → Prop) (start : T C) (endbad : ¬ Q P)
    (grow : ∀ R X : Bag m, R.Nonempty → R ⊆ P → Disjoint R X → R ∪ X = P ∪ C →
      (∃ y, Short y X ∧ T y) → Spare v X ∧ T X ∧ ∀ y, Short y X → Q y)
    (shrink : ∀ R X : Bag m, R.Nonempty → R ⊆ C → Disjoint R X → R ∪ X = P ∪ C →
      Covered v X → (∃ y, Short y X ∧ Q y) → Spare v X ∧ ∀ y, Short y X → Q y) :
    False := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := c
  have forth (S : Bag m) (h : S ⊆ P.erase a) :
      Spare v (S ∪ C) ∧ T (S ∪ C) ∧ ∀ y, Short y (S ∪ C) → Q y := by
    have extend (U : Bag m) (hu : U ⊆ P.erase a) :
        (∃ y, Short y (U ∪ C) ∧ T y) →
          Spare v (U ∪ C) ∧ T (U ∪ C) ∧ ∀ y, Short y (U ∪ C) → Q y := by
      have sub : U ⊆ P := hu.trans (erase_subset _ _)
      have notin : a ∉ U := fun e => (mem_erase.mp (hu e)).1 rfl
      refine grow (P \ U) (U ∪ C) ⟨a,mem_sdiff.mpr ⟨ha,notin⟩⟩ sdiff_subset ?_ ?_
      · exact disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.symm,d.mono_left sdiff_subset⟩
      rw [← Finset.union_assoc, Finset.sdiff_union_of_subset sub]
    induction S using Finset.induction_on with
    | empty =>
      apply extend ∅ h
      exact ⟨C,.inl (Finset.empty_union C).symm,start⟩
    | @insert x S hx ih =>
      obtain ⟨hx',sub⟩ := insert_subset_iff.mp h
      have nc : x ∉ C := disjoint_left.mp d (mem_erase.mp hx').2
      apply extend (insert x S) h
      rw [Finset.insert_union]
      exact ⟨S ∪ C,.inr ⟨x,mem_insert_self _ _,
        (erase_insert (show x ∉ S ∪ C by simp [hx,nc])).symm⟩,(ih sub).2.1⟩
  have back (S : Bag m) (h : S ⊆ C.erase b) :
      Spare v (P ∪ (C \ insert b S)) ∧ ∀ y, Short y (P ∪ (C \ insert b S)) → Q y := by
    have reduce (U : Bag m) (hu : U ⊆ C.erase b) (Z : Bag m)
        (old : Spare v Z) (prior : ∀ y, Short y Z → Q y)
        (e : Near (P ∪ (C \ insert b U)) Z) :
        Spare v (P ∪ (C \ insert b U)) ∧ ∀ y, Short y (P ∪ (C \ insert b U)) → Q y := by
      have sub : insert b U ⊆ C := insert_subset hb (hu.trans (erase_subset _ _))
      obtain ⟨y,r,s⟩ := e
      refine shrink (insert b U) _ ⟨b,mem_insert_self _ _⟩ sub ?_ ?_
        (near_spare ⟨y,r,s⟩ old) ⟨y,r,prior y s⟩
      · exact disjoint_union_right.mpr ⟨d.symm.mono_left sub,Finset.disjoint_sdiff⟩
      rw [Finset.union_left_comm, Finset.union_sdiff_of_subset sub]
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨old,_,prior⟩ := forth (P.erase a) (by exact fun _ e => e)
      apply reduce ∅ h _ old prior
      have na : a ∉ C.erase b := fun e => disjoint_left.mp d ha (mem_erase.mp e).2
      have nb : b ∉ P.erase a := fun e => disjoint_right.mp d hb (mem_erase.mp e).2
      rw [Finset.sdiff_insert, Finset.sdiff_empty]
      refine ⟨P.erase a ∪ C.erase b, .inr ⟨a,mem_union_left _ ha,?_⟩,
        .inr ⟨b,mem_union_right _ hb,?_⟩⟩
      · rw [erase_union_distrib,erase_eq_of_notMem na]
      rw [erase_union_distrib,erase_eq_of_notMem nb]
    | @insert x S hx ih =>
      obtain ⟨hx',sub⟩ := insert_subset_iff.mp h
      obtain ⟨old,prior⟩ := ih sub
      apply reduce (insert x S) h _ old prior
      obtain ⟨ne,inc⟩ := mem_erase.mp hx'
      have np : x ∉ P := disjoint_right.mp d inc
      have xm : x ∈ C \ insert b S := mem_sdiff.mpr ⟨inc,by simp [ne,hx]⟩
      refine ⟨_,.inl rfl,.inr ⟨x,mem_union_right P xm,?_⟩⟩
      rw [Finset.insert_comm b x, Finset.sdiff_insert C (insert b S) x,erase_union_distrib,erase_eq_of_notMem np]
  have last := back (C.erase b) (by exact fun _ e => e)
  rw [insert_erase hb,Finset.sdiff_self,Finset.union_empty] at last
  exact endbad (last.2 P (.inl rfl))

end EfTagWalk

namespace EfTagWalk
open EfVacant EfSparePath Finset

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {m : ℕ} {L H : Layout m} {v : TripleProfile m}
abbrev Rank := Fin 3 → ℕ → ℝ
variable {f : Rank}

/-- The masks refer to the three distinguished items and four markers,
respectively. Only the presence of at least one marker matters. -/
def rank (i : Fin 3) (s : Pos) (U : Extras) : ℕ :=
  EfVoteCounter.score (EfVoteCounter.entry EfVoteCounter.tables i.val)
    (16*s.val + (if 0 ∈ U then 1 else 0) + (if 1 ∈ U then 2 else 0) +
      (if 2 ∈ U then 4 else 0) + (if ∃ a ∈ U, 3 ≤ a.val then 8 else 0))

/-- Every nonempty portion of one class has the indicated table value
with any selection of extras. No hypothesis concerns a mixed bag. -/
def Pure (L : Layout m) (v : TripleProfile m) (f : Rank) :=
  ∀ (i : Fin 3) s (R : Bag m), R.Nonempty → R ⊆ L.base s → ∀ U : Extras,
    v i (R ∪ U.image L.token) = f i (rank i s U)

structure Deal where
  p : Pos → Pos
  u : Pos → Extras

abbrev Vec := Fin 3 → ℕ
abbrev Sign := Fin 3 → Bool
def deal (L : Layout m) (D : Deal) (s : Pos) := pack L (D.p s) (D.u (D.p s))
def Achieved (v : TripleProfile m) (L : Layout m) (D : Deal) :=
  Available v (deal L D 3) (fun i => deal L D i.castSucc)

/-- Mode 0 is the original partition. In modes 1 and 2 the last base
is the moving bag X and base 2 is a portion of class 2 or 3 respectively. -/
def hole (k : ℕ) (s : Pos) := k != 0 && s == 3
def label (k : ℕ) (s : Pos) : Pos := if k = 2 ∧ s = 2 then 3 else s
def Reads (v : TripleProfile m) (L : Layout m) (f : Rank) (k : ℕ) :=
  ∀ i s, hole k s = false → ∀ U, v i (pack L s U) = f i (rank i (label k s) U)

def Shr (V U : Extras) := V = U ∨ ∃ a ∈ U, V = U.erase a
instance (V U : Extras) : Decidable (Shr V U) := by unfold Shr; infer_instance

def repair (U : Extras) (P : Extras → Prop) : Prop :=
  P U ∨ ∃ a ∈ U, P (U.erase a)
instance (U : Extras) (P : Extras → Prop) [DecidablePred P] : Decidable (repair U P) := by
  unfold repair
  infer_instance

lemma repaired {U : Extras} {P : Extras → Prop} (h : repair U P) :
    ∃ V, Shr V U ∧ P V := by
  rcases h with a|⟨a,ha,z⟩
  · exact ⟨_,.inl rfl,a⟩
  exact ⟨_,.inr ⟨a,ha,rfl⟩,z⟩

/-- The owner can use the comparison with the unknown bag directly
or by shortening it. In the latter case the known side stays unchanged. -/
def check (k : ℕ) (t : Vec) (b : Sign) (i : Fin 3) (s r : Pos) (U V : Extras) : Prop :=
  let x := rank i (label k s)
  let y := rank i (label k r)
  if hole k s then
    if b i then y V ≤ t i else repair V fun W => y W ≤ t i
  else if hole k r then
    if b i then t i ≤ x U else repair U fun W => t i ≤ x W
  else repair V (fun W => y W ≤ x U) ∨ repair U (fun W => y V ≤ x W)

instance (k : ℕ) (t : Vec) (b : Sign) (i : Fin 3) (s r : Pos) (U V : Extras) :
    Decidable (check k t b i s r U V) := by
  unfold check
  dsimp only
  infer_instance

def Valid (k : ℕ) (D : Deal) (t : Vec) (b : Sign) :=
  Good D.p D.u ∧ (k = 0 ∨ D.u 3 = ∅) ∧
  ∀ (i : Fin 3) (j : Pos), i.castSucc ≠ j →
    check k t b i (D.p i.castSucc) (D.p j) (D.u (D.p i.castSucc)) (D.u (D.p j))

instance (k : ℕ) (D : Deal) (t : Vec) (b : Sign) : Decidable (Valid k D t b) := by
  unfold Valid
  infer_instance

def Bound (v : TripleProfile m) (L : Layout m) (f : Rank) (D : Deal) (t : Vec) (b : Sign) :=
  ∀ i : Fin 3, ∃ Z, (if b i then Short Z (L.base 3) else Z = L.base 3) ∧
    if D.p i.castSucc = 3 then f i (t i) ≤ v i Z else v i Z ≤ f i (t i)

variable {k : ℕ} {D : Deal} {t : Vec} {b : Sign}
lemma realize (mon : ∀ i, Monotone (f i)) (h : Reads v L f k) (ok : Valid k D t b)
    (pred : k ≠ 0 → Bound v L f D t b) : Achieved v L D := by
  have part : ∀ g, ∃! i, g ∈ deal L D i := layout_part L ok.1
  have test (i : Fin 3) (j : Pos) : Test (v i) (deal L D i.castSucc) (deal L D j) := by
    by_cases e : i.castSucc = j
    · exact .inl (by rw [e])
    have sep : Disjoint (deal L D i.castSucc) (deal L D j) :=
      disjoint_left.mpr fun g hg hg' => e ((part g).unique hg hg')
    apply (test_iff sep).mpr
    have z := ok.2.2 i j e
    have neq : D.p i.castSucc ≠ D.p j := fun w => e (ok.1.1 w)
    unfold check at z
    dsimp only at z
    unfold deal
    by_cases a : hole k (D.p i.castSucc) = true
    · have ⟨nk,w⟩ : k ≠ 0 ∧ D.p i.castSucc = 3 := by simpa [hole] using a
      have c : hole k (D.p j) = false := by
        have ne : D.p j ≠ 3 := fun y => neq (w.trans y.symm)
        simp [hole,ne]
      obtain ⟨Z,l,r⟩ := pred nk i
      rw [if_pos w] at r
      rw [if_pos a] at z
      rw [w,ok.2.1.resolve_left nk,pack_empty]
      split at z
      · rename_i bt
        rw [if_pos bt] at l
        exact .inr ⟨Z,l,by rw [h _ _ c]; exact (mon i z).trans r⟩
      · rename_i bt
        rw [if_neg bt] at l
        subst Z
        obtain ⟨Y,sh,sm⟩ := repaired z
        exact .inl ⟨_,pack_short L _ sh,by rw [h _ _ c]; exact (mon i sm).trans r⟩
    rw [if_neg a] at z
    have ca := Bool.eq_false_iff.mpr a
    by_cases c : hole k (D.p j) = true
    · have ⟨nk,w⟩ : k ≠ 0 ∧ D.p j = 3 := by simpa [hole] using c
      have ne : D.p i.castSucc ≠ 3 := fun y => neq (y.trans w.symm)
      obtain ⟨Z,l,r⟩ := pred nk i
      rw [if_neg ne] at r
      rw [if_pos c] at z
      rw [w,ok.2.1.resolve_left nk,pack_empty]
      split at z
      · rename_i bt
        rw [if_pos bt] at l
        exact .inl ⟨Z,l,by rw [h _ _ ca]; exact r.trans (mon i z)⟩
      · rename_i bt
        rw [if_neg bt] at l
        subst Z
        obtain ⟨Y,sh,sm⟩ := repaired z
        exact .inr ⟨_,pack_short L _ sh,by rw [h _ _ ca]; exact r.trans (mon i sm)⟩
    rw [if_neg c] at z
    have cc := Bool.eq_false_iff.mpr c
    rcases z with zz|zz
    · obtain ⟨Y,sh,sm⟩ := repaired zz
      exact .inl ⟨_,pack_short L _ sh,by rw [h _ _ ca,h _ _ cc]; exact mon i sm⟩
    obtain ⟨Y,sh,sm⟩ := repaired zz
    exact .inr ⟨_,pack_short L _ sh,by rw [h _ _ ca,h _ _ cc]; exact mon i sm⟩
  exact ⟨⟨_,part,Fin.castSucc,Fin.castSucc_injective _,3,by decide,rfl,fun _ => rfl⟩,
    fun i => test i 3,fun i j => test i j.castSucc⟩

end EfTagWalk

namespace EfTagWalk
open EfVacant EfSparePath Finset
variable {m : ℕ} {v : TripleProfile m} {f : Rank} {L H : Layout m} {D : Deal}

def Pinned (v : TripleProfile m) (L : Layout m) :=
  Spare v (pack L 0 {0}) ∧ Spare v (pack L 0 {0,2,3,4,5}) ∧ Spare v (pack L 1 {1,6})

def Fixed (D : Deal) :=
  (repair (D.u 0) (fun V => Shr V {0}) ∨ repair (D.u 0) (fun V => Shr V {0,2,3,4,5})) ∧
    repair (D.u 1) (fun V => Shr V {1,6})
instance (D : Deal) : Decidable (Fixed D) := by unfold Fixed; infer_instance

lemma covered {s : Pos} {U V : Extras}
    (b : Spare v (pack L s V)) (c : repair U (fun W => Shr W V)) :
    Covered v (pack L s U) := by
  obtain ⟨W,a,e⟩ := repaired c
  exact near_spare ⟨_,pack_short L _ a,pack_short L _ e⟩ b

lemma complete (pin : Pinned v L) (a : Achieved v L D) (good : Good D.p D.u) (fixed : Fixed D)
    (rest : ∀ s : Pos, s ≠ 0 → s ≠ 1 → s ≠ D.p 3 → Covered v (pack L s (D.u s))) :
    second v := by
  refine ⟨_,_,a,?_⟩
  intro i
  change Covered v (pack L (D.p i.castSucc) (D.u (D.p i.castSucc)))
  by_cases h : D.p i.castSucc = 0
  · rw [h]
    exact fixed.1.elim (covered pin.1) (covered pin.2.1)
  by_cases g : D.p i.castSucc = 1
  · rw [g]
    exact covered pin.2.2 fixed.2
  apply rest _ h g
  intro same
  exact (by decide : ∀ j : Fin 3, j.castSucc ≠ 3) i (good.1 same)

lemma spareX (a : Achieved v L D) (last : D.p 3 = 3) (none : D.u 3 = ∅) :
    Spare v (L.base 3) := by
  have h : Spare v (deal L D 3) := ⟨_,a⟩
  rwa [deal,last,none,pack_empty] at h

lemma coversR (a : Achieved v L D) (last : D.p 3 = 2) (one : Shr ∅ (D.u 2)) :
    Covered v (L.base 2) := by
  have h : Spare v (deal L D 3) := ⟨_,a⟩
  rw [deal,last] at h
  have sh := pack_short L 2 one
  rw [pack_empty] at sh
  exact near_spare ⟨_,.inl rfl,sh⟩ h

lemma primary (no : ¬ second v) (pin : Pinned v L) (a : Achieved v L D)
    (good : Good D.p D.u) (fixed : Fixed D) (last : D.p 3 = 3) (none : D.u 2 = ∅) :
    ¬ Covered v (L.base 2) := by
  intro cov
  apply no
  apply complete pin a good fixed
  intro s h g ne
  rw [last] at ne
  have w : s = 2 := by fin_cases s <;> first | rfl | contradiction
  rwa [w,none,pack_empty]

lemma reverse (no : ¬ second v) (pin : Pinned v L) (cov : Covered v (L.base 3))
    (a : Achieved v L D) (good : Good D.p D.u) (fixed : Fixed D)
    (last : D.p 3 = 2) (none : D.u 3 = ∅) : False := by
  apply no
  apply complete pin a good fixed
  intro s h g ne
  rw [last] at ne
  have w : s = 3 := by fin_cases s <;> first | rfl | contradiction
  rwa [w,none,pack_empty]

lemma prepare (pureV : Pure L v f) (pos : ∀ i, (L.base i).Nonempty)
    (pin : Pinned v L) (k : ℕ) (hk : k = 1 ∨ k = 2)
    {R X : Bag m} (pr : R.Nonempty) (sub : R ⊆ L.base (label k 2))
    (d : Disjoint R X) (e : R ∪ X = L.base 2 ∪ L.base 3) :
    ∃ H : Layout m, Reads v H f k ∧ Pinned v H ∧ H.base 3 = X := by
  obtain ⟨H,t,h0,h1,h2,h3⟩ := EfTagWalk.change L R X d e
  refine ⟨H,?_,?_,h3⟩
  · intro i s ok U
    unfold pack
    rw [t]
    fin_cases s
    · change v i (H.base 0 ∪ U.image L.token) = f i (rank i (label k 0) U)
      rw [h0,show label k 0 = 0 by simp [label]]
      exact pureV i 0 _ (pos 0) (fun _ w => w) U
    · change v i (H.base 1 ∪ U.image L.token) = f i (rank i (label k 1) U)
      rw [h1,show label k 1 = 1 by simp [label]]
      exact pureV i 1 _ (pos 1) (fun _ w => w) U
    · change v i (H.base 2 ∪ U.image L.token) = f i (rank i (label k 2) U)
      rw [h2]
      exact pureV i _ _ pr sub U
    rcases hk with rfl|rfl <;> contradiction
  · simpa only [Pinned,pack,t,h0,h1] using pin

end EfTagWalk

namespace EfTagWalk
open EfVacant EfSparePath Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def front : Vec := ![35,39,35]
def bridge : Vec := ![35,39,39]
def rear : Vec := ![28,30,12]

/-- Three spare witnesses and the rows used by the induction.
Each row gives the observer permutation, then the four sets of extras. -/
def w0 : Deal := ⟨![1,3,2,0],![{0},{1,2,6},{3},{4,5}]⟩
def w1 : Deal := ⟨![2,1,3,0],![{0,2,3,4,5},{1},{6},∅]⟩
def w2 : Deal := ⟨![2,0,3,1],![{0,2,3},{1,6},{4},{5}]⟩
def a0 : Deal := ⟨![3,1,0,2],![{2,3,4,5},{0,1},{6},∅]⟩
def a1 : Deal := ⟨![0,3,1,2],![{3,4,5},{0,1,2},{6},∅]⟩
def a2 : Deal := ⟨![0,1,3,2],![{3,4,5,6},{1,2},{0},∅]⟩
def b0 : Deal := ⟨![3,1,0,2],![{0,2},{1,3,4,5,6},∅,∅]⟩
def b1 : Deal := ⟨![0,3,1,2],![{2,3,4,5},{0,1},{6},∅]⟩
def b2 : Deal := ⟨![0,1,3,2],![{2,3,4,5,6},{0,1},∅,∅]⟩
def seat : Deal := ⟨![2,1,0,3],![{2,3,4,5,6},{0,1},∅,∅]⟩
def free : Deal := ⟨![1,2,0,3],![{0,1,3},∅,{2,4,5,6},∅]⟩
def x0 : Deal := ⟨![3,1,0,2],![{0,2},{1,6},{3,4,5},∅]⟩
def x1 : Deal := ⟨![0,3,1,2],![{3},{0,1,6},{2,4,5},∅]⟩
def x2 : Deal := ⟨![0,1,3,2],![{3},{2,6},{0,1,4,5},∅]⟩
def y0 : Deal := ⟨![3,1,0,2],![{0,2},{1,6},{3,4,5},∅]⟩
def y1 : Deal := ⟨![0,3,1,2],![{0,2},{1,6},{3,4,5},∅]⟩
def y2 : Deal := ⟨![0,1,3,2],![{0,3},{1},{2,4,5,6},∅]⟩

def up : Fin 3 → Deal := ![a0,a1,a2]
def across : Fin 3 → Deal := ![b0,b1,b2]
def down : Fin 3 → Deal := ![x0,x1,x2]
def belowRow : Fin 3 → Deal := ![y0,y1,y2]

lemma w0_ok : Valid 0 w0 front (fun _ => false) := by decide +kernel
lemma w1_ok : Valid 0 w1 front (fun _ => false) := by decide +kernel
lemma w2_ok : Valid 0 w2 front (fun _ => false) := by decide +kernel
lemma seat_ok : Valid 1 seat front (fun _ => true) ∧ Fixed seat := by decide +kernel
lemma free_ok : Valid 2 free rear (fun _ => false) := by decide +kernel

def Row (k : ℕ) (D : Deal) (i : Fin 3) (t : Vec) (b : Sign) :=
  Valid k D t b ∧ D.p i.castSucc = 3 ∧ D.p 3 = 2 ∧
    (if k = 1 then Shr ∅ (D.u 2) else Fixed D)

instance (k : ℕ) (D : Deal) (i : Fin 3) (t : Vec) (b : Sign) :
    Decidable (Row k D i t b) := by unfold Row; infer_instance

lemma up_ok : ∀ i, Row 1 (up i) i front (fun j => j != i) := by decide +kernel
lemma across_ok : ∀ i, Row 1 (across i) i
    (fun j => if j = i then bridge j else front j) (fun j => j == i) := by decide +kernel
lemma down_ok : ∀ i, Row 2 (down i) i
    (fun j => if j = i ∨ i = 0 then rear j else bridge j)
    (fun j => j != i && i != 0) := by decide +kernel
lemma below_ok : ∀ i, Row 2 (belowRow i) i
    (fun j => if j = i then bridge j else rear j) (fun j => j == i) := by decide +kernel

end EfTagWalk

namespace EfTagWalk
open EfVacant EfSparePath Finset
variable {m : ℕ} {v : TripleProfile m} {f : Rank} {L : Layout m}
  {k : ℕ} {D : Deal} {t : Vec} {b : Sign} {i : Fin 3}

def Weak (v : TripleProfile m) (f : Rank) (t : Vec) (X : Bag m) :=
  ∀ i, v i X ≤ f i (t i)
def Strict (v : TripleProfile m) (f : Rank) (t : Vec) (X : Bag m) :=
  ∀ i, v i X < f i (t i)

lemma pins (pureV : Pure L v f) (pos : ∀ i, (L.base i).Nonempty)
    (mon : ∀ i, Monotone (f i)) : Pinned v L := by
  have r : Reads v L f 0 := by
    intro i s _ U
    rw [show label 0 s = s by simp [label]]
    exact pureV i s _ (pos s) (fun _ w => w) U
  have save (D : Deal) (z : Valid 0 D front (fun _ => false)) : Spare v (deal L D 3) :=
    ⟨_,realize mon r z (fun e => (e rfl).elim)⟩
  exact ⟨save _ w0_ok,save _ w1_ok,save _ w2_ok⟩

lemma force (mon : ∀ j, Monotone (f j)) (h : Reads v L f k) (row : Row k D i t b)
    (blocked : Achieved v L D → False)
    (rest : ∀ j, j ≠ i → ∃ Z, (if b j then Short Z (L.base 3) else Z = L.base 3) ∧
      v j Z ≤ f j (t j))
    (Z : Bag m) (item : if b i then Short Z (L.base 3) else Z = L.base 3) :
    v i Z < f i (t i) := by
  by_contra! ge
  apply blocked
  apply realize mon h row.1
  intro _ j
  by_cases n : j = i
  · subst j
    exact ⟨Z,item,by rw [if_pos row.2.1]; exact ge⟩
  have ne : D.p j.castSucc ≠ 3 := fun w =>
    n (Fin.castSucc_injective _ (row.1.1.1 (w.trans row.2.1.symm)))
  obtain ⟨Y,sh,r⟩ := rest j n
  exact ⟨Y,sh,by rw [if_neg ne]; exact r⟩

lemma outward (no : ¬ second v) (mon : ∀ i, Monotone (f i))
    (h : Reads v L f 1) (pin : Pinned v L)
    (old : ∃ y, Short y (L.base 3) ∧ Weak v f front y) :
    Spare v (L.base 3) ∧ Weak v f front (L.base 3) ∧
      ∀ y, Short y (L.base 3) → Strict v f bridge y := by
  obtain ⟨Y,sh,small⟩ := old
  have a : Achieved v L seat := by
    apply realize mon h seat_ok.1
    intro _ i
    have w : seat.p i.castSucc ≠ 3 := (by decide : ∀ i : Fin 3, seat.p i.castSucc ≠ 3) i
    exact ⟨Y,sh,by rw [if_neg w]; exact small i⟩
  have nc := primary no pin a seat_ok.1.1 seat_ok.2 rfl rfl
  have block {D : Deal} {i t b} (row : Row 1 D i t b) (ach : Achieved v L D) : False :=
    nc (coversR ach row.2.2.1 row.2.2.2)
  have now : Weak v f front (L.base 3) := by
    intro i
    apply le_of_lt
    refine force mon h (up_ok i) (block (up_ok i)) ?_ _ (by simp)
    intro j n
    exact ⟨Y,by simpa [n] using sh,small j⟩
  refine ⟨spareX a rfl rfl,now,?_⟩
  intro Z hz i
  have test := force mon h (across_ok i) (block (across_ok i))
    (fun j n => ⟨L.base 3,by simp [n],by simpa [n] using now j⟩) Z (by simpa using hz)
  simpa using test

lemma inward (no : ¬ second v) (mon : ∀ i, Monotone (f i))
    (h : Reads v L f 2) (pin : Pinned v L) (cov : Covered v (L.base 3))
    (old : ∃ y, Short y (L.base 3) ∧ Strict v f bridge y) :
    Spare v (L.base 3) ∧ ∀ y, Short y (L.base 3) → Strict v f bridge y := by
  obtain ⟨Y,sh,small⟩ := old
  have block {D : Deal} {i t b} (row : Row 2 D i t b) (ach : Achieved v L D) : False :=
    reverse no pin cov ach row.1.1 row.2.2.2 row.2.2.1 (row.1.2.1.resolve_left (by decide))
  have pair (i : Fin 3) (e : i ≠ 0) : v i (L.base 3) < f i (rear i) := by
    have test := force mon h (down_ok i) (block (down_ok i))
      (fun j n => ⟨Y,by simpa [n,e] using sh,by simpa [n,e] using (small j).le⟩) (L.base 3) (by simp)
    simpa using test
  have now : Weak v f rear (L.base 3) := by
    intro i
    by_cases e : i = 0
    · subst i
      have test := force mon h (down_ok 0) (block (down_ok 0))
        (fun j n => ⟨L.base 3,by simp,by simpa using (pair j n).le⟩) (L.base 3) (by simp)
      simpa using test.le
    exact (pair i e).le
  have a : Achieved v L free := by
    apply realize mon h free_ok
    intro _ i
    have w : free.p i.castSucc ≠ 3 := (by decide : ∀ i : Fin 3, free.p i.castSucc ≠ 3) i
    exact ⟨L.base 3,rfl,by rw [if_neg w]; exact now i⟩
  refine ⟨spareX a rfl rfl,?_⟩
  intro Z hz i
  have test := force mon h (below_ok i) (block (below_ok i))
    (fun j n => ⟨L.base 3,by simp [n],by simpa [n] using now j⟩) Z (by simpa using hz)
  simpa using test

end EfTagWalk

open EfTagWalk EfVacant in
theorem ef1_four_odd_vote_escape {m : ℕ} (L : Layout m) (v : TripleProfile m) (f : Rank)
    (pos : ∀ i, (L.base i).Nonempty) (mon : ∀ i, Monotone (f i)) (pureV : Pure L v f) :
    second v := by
  by_contra no
  have pin := pins pureV pos mon
  apply walk (v := v) _ _ (pos 2) (pos 3) (L.slots 2 3 (by decide))
    (Strict v f bridge) (Weak v f front)
  · intro i
    have z : rank i 3 ∅ ≤ front i := (by decide : ∀ i, rank i 3 ∅ ≤ front i) i
    have w := pureV i 3 _ (pos 3) (fun _ e => e) ∅
    rw [Finset.image_empty,Finset.union_empty] at w
    exact w.le.trans (mon i z)
  · intro q
    have w := pureV 0 2 _ (pos 2) (fun _ e => e) ∅
    rw [Finset.image_empty,Finset.union_empty] at w
    exact (q 0).not_ge ((mon 0 (by decide : bridge 0 ≤ rank 0 2 ∅)).trans w.ge)
  · intro R X pr sub d e
    obtain ⟨H,r,b,w⟩ := prepare pureV pos pin 1 (.inl rfl) pr sub d e
    rw [← w]
    exact outward no mon r b
  intro R X pr sub d e
  obtain ⟨H,r,b,w⟩ := prepare pureV pos pin 2 (.inr rfl) pr sub d e
  rw [← w]
  exact inward no mon r b
