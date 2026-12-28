import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourSparePath
import AFTD.Kb.GameTheoryEconomics.Ef1FourForcedFace
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# ef1_four_forced_face_escape

Topic: fair_division   Node: fad4f45cecc6

Provenance: helper lemma. Step of ef1_four_vacancy_second_round for OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Extending the local obstruction ef1_four_forced_face. Experiments 84829, 84836, 84840 and 84858.

The forced-face obstruction cannot be made global by enlarging the four private classes and choosing scores on arbitrary mixed and untagged bags. In addition to the three movers, let the four tag classes be nonempty and of arbitrary sizes. On any bag with tags from exactly one class let each known observer read the corresponding score row up to nondecreasing rescaling, with all nonempty portions of that class treated alike. Then the second vacancy round succeeds and hence every binary fourth observer can be accommodated. Layout order is A,C,P,B, corresponding to classes 1,3,0,2 of the table.
-/

namespace EfFaceWalk
open EfVacant EfSparePath Finset

abbrev Pos := Fin 4
abbrev Extras := Finset (Fin 3)

structure Layout (m : ℕ) where
  base : Pos → Bag m
  token : Fin 3 → Fin m
  inj : Function.Injective token
  apart : ∀ s a, token a ∉ base s
  slots : ∀ i j, i ≠ j → Disjoint (base i) (base j)
  full : ∀ g, (∃ s, g ∈ base s) ∨ ∃ a, token a = g

def pack {m} (L : Layout m) (s : Pos) (U : Extras) := L.base s ∪ U.image L.token

def Good (π : Pos → Pos) (u : Pos → Extras) : Prop :=
  Function.Injective π ∧ ∀ g : Fin 3, ∃! s, g ∈ u s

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
  have no (a : Fin 3) : L.token a ∉ R ∪ X := by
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

end EfFaceWalk

namespace EfFaceWalk
open EfVacant EfSparePath Finset

/-- Move all but a specified tag across the split, retaining the
strict comparison in both directions along the path. -/
lemma peel {m : ℕ} {v : TripleProfile m} {t : Fin 3 → ℝ}
    (no : ¬ second v) (P B : Bag m) (a : Fin m) (ha : a ∈ P) (d : Disjoint P B)
    (r : ∀ R X : Bag m, R.Nonempty → R ⊆ P → Disjoint R X → R ∪ X = P ∪ B →
      Ready v t R X) :
    Ready v t {a} (P.erase a ∪ B) ∧ (Low v P B ↔ Low v {a} (P.erase a ∪ B)) := by
  have along (S : Bag m) (h : S ⊆ P.erase a) :
      Ready v t (P \ S) (S ∪ B) ∧ (Low v P B ↔ Low v (P \ S) (S ∪ B)) := by
    have ok (U : Bag m) (hu : U ⊆ P.erase a) : Ready v t (P \ U) (U ∪ B) := by
      have sub : U ⊆ P := hu.trans (erase_subset _ _)
      have notin : a ∉ U := fun e => (mem_erase.mp (hu e)).1 rfl
      refine r (P \ U) (U ∪ B) ⟨a,mem_sdiff.mpr ⟨ha,notin⟩⟩ sdiff_subset ?_ ?_
      · exact disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.symm,d.mono_left sdiff_subset⟩
      rw [← Finset.union_assoc, Finset.sdiff_union_of_subset sub]
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨ok ∅ h,?_⟩
      rw [Finset.sdiff_empty, Finset.empty_union]
    | @insert x S hx ih =>
      obtain ⟨old,eq⟩ := ih (insert_subset_iff.mp h).2
      have newReady := ok (insert x S) h
      have xp := (mem_erase.mp (insert_subset_iff.mp h).1).2
      refine ⟨newReady,eq.trans (EfSparePath.step no old newReady ?_ ?_)⟩
      · rw [Finset.sdiff_insert]
        exact ⟨_,.inr ⟨x,mem_sdiff.mpr ⟨xp,hx⟩,rfl⟩,.inl rfl⟩
      · have nb : x ∉ B := disjoint_left.mp d xp
        rw [Finset.insert_union]
        exact ⟨S ∪ B,.inl rfl,.inr ⟨x,mem_insert_self _ _,
          (erase_insert (show x ∉ S ∪ B by simp [hx,nb])).symm⟩⟩
  have one : P \ P.erase a = {a} := by
    ext x
    by_cases e : x = a
    · subst x
      simp [ha]
    simp [e]
  have last := along (P.erase a) (by exact fun _ e => e)
  rwa [one] at last

/-- A split and its reverse are linked through the two single-tag
remainders, whose common shortening is empty. -/
lemma cross {m : ℕ} {v : TripleProfile m} {t : Fin 3 → ℝ}
    (P B : Bag m) (p : P.Nonempty) (b : B.Nonempty) (d : Disjoint P B)
    (r : ∀ R X : Bag m, R.Nonempty → (R ⊆ P ∨ R ⊆ B) → Disjoint R X →
      R ∪ X = P ∪ B → Ready v t R X) : second v := by
  by_contra no
  have l := r P B p (.inl (fun _ e => e)) d rfl
  have u := r B P b (.inr (fun _ e => e)) d.symm (Finset.union_comm B P)
  obtain ⟨a,ha⟩ := p
  obtain ⟨z,hz⟩ := b
  obtain ⟨left,el⟩ := peel no P B a ha d
    (fun R X hn sub sep eq => r R X hn (.inl sub) sep eq)
  obtain ⟨right,er⟩ := peel no B P z hz d.symm
    (fun R X hn sub sep eq => r R X hn (.inr sub) sep (eq.trans (Finset.union_comm B P)))
  apply EfSparePath.finish no l u
  refine el.trans ((EfSparePath.step no left right ?_ ?_).trans er.symm)
  · exact ⟨∅,.inr ⟨a,mem_singleton_self _,by simp⟩,.inr ⟨z,mem_singleton_self _,by simp⟩⟩
  have na : a ∉ B.erase z := fun e => disjoint_left.mp d ha (mem_erase.mp e).2
  have nz : z ∉ P.erase a := fun e => disjoint_right.mp d hz (mem_erase.mp e).2
  refine ⟨P.erase a ∪ B.erase z,.inr ⟨z,mem_union_right _ hz,?_⟩,
    .inr ⟨a,mem_union_right _ ha,?_⟩⟩
  · rw [erase_union_distrib,erase_eq_of_notMem nz]
  rw [erase_union_distrib,erase_eq_of_notMem na,Finset.union_comm]

end EfFaceWalk

namespace EfFaceWalk
open EfVacant EfSparePath Finset
set_option maxHeartbeats 1600000
variable {m : ℕ} {L : Layout m} {v : TripleProfile m}
abbrev Rank := Fin 3 → ℕ → ℝ
variable {f : Rank}

/-- Layout order is A,C,P,B. The two stationary classes come first.
The table uses P,A,B,C instead. -/
def slot (s : Pos) : ℕ := ![1,3,0,2] s

def rank (i : Fin 3) (s : Pos) (U : Extras) : ℕ :=
  EfFace.score (EfFace.entry EfFace.tables i.val)
    (8*slot s + (if 0 ∈ U then 1 else 0) + (if 1 ∈ U then 2 else 0) +
      (if 2 ∈ U then 4 else 0))

def Pure (L : Layout m) (v : TripleProfile m) (f : Rank) :=
  ∀ (i : Fin 3) s (R : Bag m), R.Nonempty → R ⊆ L.base s → ∀ U : Extras,
    v i (R ∪ U.image L.token) = f i (rank i s U)

structure Deal where
  p : Pos → Pos
  u : Pos → Extras

def deal (L : Layout m) (D : Deal) (s : Pos) := pack L (D.p s) (D.u (D.p s))
def Reads (v : TripleProfile m) (L : Layout m) (f : Rank) (s : Pos) :=
  ∀ i U, v i (pack L s U) = f i (rank i s U)

def repair (U : Extras) (P : Extras → Prop) : Prop :=
  P U ∨ ∃ a ∈ U, P (U.erase a)
instance (U : Extras) (P : Extras → Prop) [DecidablePred P] : Decidable (repair U P) := by
  unfold repair
  infer_instance

lemma repaired {U : Extras} {P : Extras → Prop} (h : repair U P) :
    ∃ V, (V = U ∨ ∃ a ∈ U, V = U.erase a) ∧ P V := by
  rcases h with a|⟨a,ha,z⟩
  · exact ⟨_,.inl rfl,a⟩
  exact ⟨_,.inr ⟨a,ha,rfl⟩,z⟩

def Pass (D : Deal) (i : Fin 3) (j : Pos) :=
  let s := D.p i.castSucc
  let r := D.p j
  repair (D.u r) (fun W => rank i r W ≤ rank i s (D.u s)) ∨
    repair (D.u s) (fun W => rank i r (D.u r) ≤ rank i s W)

instance (D : Deal) (i : Fin 3) (j : Pos) : Decidable (Pass D i j) := by
  unfold Pass
  dsimp only
  infer_instance

variable {D : Deal} {i : Fin 3} {j : Pos}

lemma check (mon : ∀ i, Monotone (f i)) (good : Good D.p D.u)
    (a : Reads v L f (D.p i.castSucc)) (b : Reads v L f (D.p j)) (h : Pass D i j) :
    Test (v i) (deal L D i.castSucc) (deal L D j) := by
  by_cases e : i.castSucc = j
  · exact .inl (by rw [e])
  have sep : Disjoint (deal L D i.castSucc) (deal L D j) :=
    disjoint_left.mpr fun g hg hg' => e ((layout_part L good g).unique hg hg')
  apply (test_iff sep).mpr
  unfold deal
  rcases h with r|r
  · obtain ⟨Y,sh,sm⟩ := repaired r
    exact .inl ⟨_,pack_short L _ sh,by rw [a,b]; exact mon i sm⟩
  obtain ⟨Y,sh,sm⟩ := repaired r
  exact .inr ⟨_,pack_short L _ sh,by rw [a,b]; exact mon i sm⟩

def Valid (D : Deal) := Good D.p D.u ∧ ∀ i j, Pass D i j
instance (D : Deal) : Decidable (Valid D) := by unfold Valid; infer_instance

lemma spare (mon : ∀ i, Monotone (f i)) (h : ∀ s, Reads v L f s) (d : Valid D) :
    Spare v (deal L D 3) := by
  have ok (i j) := check mon d.1 (h _) (h _) (d.2 i j)
  exact ⟨fun i => deal L D i.castSucc,
    ⟨deal L D,layout_part L d.1,Fin.castSucc,Fin.castSucc_injective _,3,by decide,rfl,fun _ => rfl⟩,
    fun i => ok i 3,fun i j => ok i j.castSucc⟩

def cutoff : Fin 3 → ℕ := ![19,22,23]
def lo : Fin 3 → ℕ := ![10,10,11]
def hi : Fin 3 → ℕ := ![13,14,15]

/-- The two ordinary assignments whose spares meet the stationary bags. -/
def ay : Deal := ⟨![2,3,1,0],![{1},{2},∅,{0}]⟩
def bareC : Deal := ⟨![2,0,3,1],![{0},∅,{1},{2}]⟩

lemma ay_ok : Valid ay := by decide +kernel
lemma bare_ok : Valid bareC := by decide +kernel

def Stable (v : TripleProfile m) (L : Layout m) (f : Rank) :=
  ∀ s, s = 0 ∨ s = 1 → Reads v L f s

def Data (i : Fin 3) (D : Deal) :=
  Good D.p D.u ∧ D.p i.castSucc = 2 ∧ D.u 2 = ∅ ∧ D.p 3 = 3 ∧ D.u 3 = ∅ ∧
    (∀ j : Fin 3, j ≠ i → D.p j.castSucc = 0 ∨ D.p j.castSucc = 1) ∧
    ∀ j k : Fin 3, j ≠ i → k ≠ i → Pass D j k.castSucc

instance (i : Fin 3) (D : Deal) : Decidable (Data i D) := by unfold Data; infer_instance

lemma frame (mon : ∀ i, Monotone (f i)) (h : Stable v L f) (d : Data i D) :
    Frame v i (L.base 2) (L.base 3) (fun j => deal L D j.castSucc) := by
  obtain ⟨g,r,b,x,y,known,passes⟩ := d
  refine ⟨?_,⟨deal L D,layout_part L g,fun _ => rfl,?_⟩,?_⟩
  · change deal L D i.castSucc = L.base 2
    rw [deal,r,b,pack_empty]
  · rw [deal,x,y,pack_empty]
  intro j k n l
  exact check mon g (h _ (known j n)) (h _ (known k l)) (passes j k n l)

/-- Both stationary bags keep the same extras in the primary split. -/
def main (i : Fin 3) : Deal :=
  ⟨![![2,1,0,3],![1,2,0,3],![1,0,2,3]] i, ![{0,1},{2},∅,∅]⟩
def alt : Fin 3 → Deal :=
  ![⟨![2,0,1,3],![{0},{1,2},∅,∅]⟩,⟨![1,2,0,3],![{2},{0,1},∅,∅]⟩,
    ⟨![0,1,2,3],![{2},{0,1},∅,∅]⟩]

lemma main_ok : ∀ i, Data i (main i) ∧ ∀ j : Fin 3, j ≠ i →
    let D := main i
    let s := D.p j.castSucc
    cutoff j ≤ rank j s (D.u s) ∧ repair (D.u s) (fun W => rank i s W ≤ lo i) := by
  decide +kernel

lemma alt_ok : ∀ i, Data i (alt i) ∧ ∀ j : Fin 3, j ≠ i →
    let D := alt i
    let s := D.p j.castSucc
    rank i s (D.u s) ≤ cutoff i ∧ repair (D.u s) (fun W => hi j ≤ rank j s W) := by
  decide +kernel

lemma range_ok : ∀ i, hi i ≤ cutoff i ∧ ∀ s, s = 2 ∨ s = 3 →
    lo i ≤ rank i s ∅ ∧ rank i s ∅ ≤ hi i := by decide +kernel

end EfFaceWalk

namespace EfFaceWalk
open EfVacant EfSparePath Finset
variable {m : ℕ} {L H : Layout m} {v : TripleProfile m} {f : Rank}

/-- The two witnessed spares are each obtained from a stationary bag
by removing one of the three movers. -/
lemma stationary (a : Spare v (pack H 0 {1})) (c : Spare v (pack H 1 ∅))
    (i : Fin 3) (s : Pos) (hs : s = 0 ∨ s = 1) :
    Covered v (pack H s ((main i).u s)) := by
  rcases hs with rfl|rfl
  · exact near_spare ⟨_,pack_short H 0 (U := {0,1}) (V := {1}) (by decide),.inl rfl⟩ a
  exact near_spare ⟨_,pack_short H 1 (U := {2}) (V := ∅) (by decide),.inl rfl⟩ c

lemma prepare (mon : ∀ i, Monotone (f i)) (h : Stable v H f)
    (a : Spare v (pack H 0 {1})) (c : Spare v (pack H 1 ∅))
    (bounds : ∀ i, f i (lo i) ≤ v i (H.base 2) ∧ v i (H.base 2) ≤ f i (hi i)) :
    Ready v (fun i => f i (cutoff i)) (H.base 2) (H.base 3) := by
  refine ⟨fun i => (bounds i).2.trans (mon i (range_ok i).1),?_,?_⟩
  · intro i
    obtain ⟨d,tests⟩ := main_ok i
    refine ⟨_,frame mon h d,?_⟩
    intro j n
    have g := d.2.2.2.2.2.1 j n
    have read := h _ g
    obtain ⟨big,can⟩ := tests j n
    obtain ⟨W,sh,small⟩ := repaired can
    unfold deal
    refine ⟨stationary a c i _ g,?_,_,pack_short H _ sh,?_⟩
    · rw [read]
      exact mon j big
    rw [read]
    exact (mon i small).trans (bounds i).1
  intro i
  obtain ⟨d,tests⟩ := alt_ok i
  refine ⟨_,frame mon h d,?_⟩
  intro j n
  have read := h _ (d.2.2.2.2.2.1 j n)
  obtain ⟨small,can⟩ := tests j n
  obtain ⟨W,sh,big⟩ := repaired can
  unfold deal
  refine ⟨?_,_,pack_short H _ sh,?_⟩
  · rw [read]
    exact mon i small
  rw [read]
  exact (bounds j).2.trans (mon j big)

lemma limits (pureV : Pure L v f) (mon : ∀ i, Monotone (f i)) {R : Bag m}
    (p : R.Nonempty) (sub : R ⊆ L.base 2 ∨ R ⊆ L.base 3) :
    ∀ i, f i (lo i) ≤ v i R ∧ v i R ≤ f i (hi i) := by
  have w : ∃ s, (s = 2 ∨ s = 3) ∧ R ⊆ L.base s :=
    sub.elim (fun e => ⟨2,.inl rfl,e⟩) (fun e => ⟨3,.inr rfl,e⟩)
  obtain ⟨s,e,b⟩ := w
  intro i
  have z := pureV i s _ p b ∅
  rw [Finset.image_empty,Finset.union_empty] at z
  rw [z]
  exact ⟨mon i ((range_ok i).2 s e).1,mon i ((range_ok i).2 s e).2⟩

end EfFaceWalk

open EfFaceWalk EfVacant in
theorem ef1_four_forced_face_escape {m : ℕ} (L : Layout m) (v : TripleProfile m) (f : Rank)
    (pos : ∀ i, (L.base i).Nonempty) (mon : ∀ i, Monotone (f i)) (pureV : Pure L v f) :
    second v := by
  have all (s) : Reads v L f s := fun i U => pureV i s _ (pos s) (fun _ w => w) U
  have a : EfSparePath.Spare v (pack L 0 {1}) := spare mon all ay_ok
  have c : EfSparePath.Spare v (pack L 1 ∅) := spare mon all bare_ok
  apply EfFaceWalk.cross (t := fun i => f i (cutoff i)) _ _ (pos 2) (pos 3) (L.slots 2 3 (by decide))
  intro R X p sub d e
  obtain ⟨H,t,h0,h1,h2,h3⟩ := EfFaceWalk.change L R X d e
  rw [← h2,← h3]
  apply EfFaceWalk.prepare mon
  · intro s g i U
    have eq : H.base s = L.base s := g.elim (fun w => w.symm ▸ h0) (fun w => w.symm ▸ h1)
    simpa only [pack,eq,t] using all s i U
  · simpa only [pack,h0,t] using a
  · simpa only [pack,h1,t] using c
  rw [h2]
  exact limits pureV mon p sub
