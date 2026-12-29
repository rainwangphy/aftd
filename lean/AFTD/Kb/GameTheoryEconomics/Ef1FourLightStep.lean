import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightMarkerTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerTag
import AFTD.Kb.GameTheoryEconomics.Ef1FourDemandSeparation
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerTagOfPaths
import AFTD.Kb.GameTheoryEconomics.Ef1FourLightShortCases
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourActiveSpareAlternation
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Bit

/-!
# ef1_four_light_step

Topic: fair_division   Node: c68e7679470c

Provenance: helper lemma. IN-3261, OP-4560, Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Three independent observers on four slots. Transfer the light marker test to four physical slots.

With three independent strict bundle orders use majority favorite, or missing favorite in case of a split, on boards with fewer than three pending items. At three pending first choose any label blocking every rainbow starting there if possible. Otherwise prefer a majority, or on a split a slot that becomes the unanimous favorite after any singleton insertion to it, with an equivariant fallback. If the four colors along a flag are distinct and the initial bundles nonempty, a light seating exists. The spare gets at most one of the three items, and the spare and any other slot together get at most two. Only these three items need be considered for deletions, with one deletion in total per comparison.
-/

namespace EfLightBoard
open EfBox EfCycle EfCover EfTests EfParent Finset
open EfPaint (part paint paints translatePart)
open EfVacant (Bag TripleProfile)
open EfRank (board fullRow spot drops others people slots two owner TopSlot LosesTo
  LowerVote Defeated Leaves StrictSlots)
open EfThreeLocal (slotOf person person_val bit slot_mem other_mem people_mem row_bits
  slot_spot spot_lt owner_table seatNo votes_to_gate)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {n : ℕ}

def supported (v : TripleProfile (n+7)) (p : B n) (s : Col) :=
  (∃ i j : Fin 3, i ≠ j ∧ paint (v i) p = s ∧ paint (v j) p = s) ∨
    (Function.Injective (fun i => paint (v i) p) ∧ ∀ x ∈ holes p,
      ∀ i t, t ≠ s → v i (part p t) < v i (insert x (part p s)))

noncomputable def base (v : TripleProfile (n+7)) (s : B n) : Col :=
  if (holes s).card = 3 then EfDemand.select (fun p t => Live p ∧ supported v p t) s
  else lowerColor v s

lemma good (v : TripleProfile (n+7)) : Paints (base v) := by
  have shifted (g : Col) (p : B n) (s : Col) (h : Live p ∧ supported v p s) :
      Live (shift g p) ∧ supported v (shift g p) (move g s) := by
    have inj : Function.Injective (move g) := (perm g).injective
    constructor
    · obtain ⟨i,ni⟩ := h.1
      refine ⟨i,?_⟩
      cases e : p i with
      | none => exact (ni e).elim
      | some a => simp [shift,e]
    simp only [supported, Function.Injective, paints _ g p h.1, inj.eq_iff,
      EfDemand.holes_move,translatePart]
    rcases h.2 with a|⟨a,e⟩
    · exact Or.inl a
    right
    refine ⟨a,?_⟩
    intro x hx i t nt
    obtain ⟨b,hb⟩ := (perm g).surjective t
    change move g b = t at hb
    subst t
    rw [translatePart]
    exact e x hx i b (fun q => nt (congrArg (move g) q))
  intro g p hp
  unfold base
  rw [EfDemand.holes_move]
  split
  · refine EfDemand.select_paints (W := fun p s => Live p ∧ supported v p s) ?_ g p hp
    intro a t s
    refine ⟨fun h => ?_,shifted a t s⟩
    simpa only [EfAlt.shift_twice,invol] using shifted a _ _ h
  exact lower_paints _ g p hp

def Stops (v : TripleProfile (n+7)) (p : B n) (s : Col) :=
  ∀ (F : Pos n) a b c, mark F {c,b,a} = p →
    full (lowerColor v (mark F ∅)) (lowerColor v (mark F {a}))
      (lowerColor v (mark F {b,a})) s = 0

lemma stops_shift (v : TripleProfile (n+7)) (g : Col) (p : B n) (s : Col) :
    Stops v (shift g p) (move g s) ↔ Stops v p s := by
  have go (t : B n) (j : Col) (h : Stops v t j) : Stops v (shift g t) (move g j) := by
    intro F a b c eq
    have e := h (move g ∘ F) a b c (by rw [mark_shift,eq,EfAlt.shift_twice])
    have sm (T : Finset (Item n)) (k : T.card ≤ 6) :
        lowerColor v (mark (move g ∘ F) T) = move g (lowerColor v (mark F T)) := by
      rw [mark_shift]
      exact lower_paints v _ _ (liveMark F k)
    rw [sm _ (by simp),sm _ (by simp),sm _ (card_le_two.trans (by decide))] at e
    rw [← full_map (move g) (perm g).injective]
    simp only [invol] at e ⊢
    exact e
  refine ⟨fun h => ?_,go _ _⟩
  simpa only [EfAlt.shift_twice,invol] using go _ _ h

open Classical in
noncomputable def activeColor (v : TripleProfile (n+7)) (p : B n) : Col :=
  if (holes p).card = 3 ∧ ∃ s, Stops v p s then EfDemand.select (Stops v) p else base v p

lemma activePaints (v : TripleProfile (n+7)) : Paints (activeColor v) := by
  classical
  intro g p live
  have eq : (∃ s, Stops v (shift g p) s) ↔ ∃ s, Stops v p s := by
    constructor
    · rintro ⟨s,h⟩
      obtain ⟨t,e⟩ := (perm g).surjective s
      change move g t = s at e
      exact ⟨t,(stops_shift v g _ _).mp (e.symm ▸ h)⟩
    rintro ⟨s,h⟩
    exact ⟨_,(stops_shift v g _ _).mpr h⟩
  unfold activeColor
  simp only [EfDemand.holes_move,eq]
  split
  · exact EfDemand.select_paints (stops_shift v) g p live
  exact good v g p live

lemma small (v : TripleProfile (n+7)) (F : Pos n) (T : Finset (Item n)) (h : T.card < 3) :
    activeColor v (mark F T) = lowerColor v (mark F T) ∧
      base v (mark F T) = lowerColor v (mark F T) := by
  simp [activeColor,base,holes_mark,h.ne]

def Light (v : TripleProfile (n+7)) (p : B n) (t : Col) :=
  ∃ G r, Seated v p G r t ∧ (whole G t \ part p t).card ≤ 1 ∧
    ∀ s, (whole G t \ part p t).card + (whole G s \ part p s).card ≤ 2

structure Frame (n : ℕ) where
  F : Pos n
  I : Fin 3 → Item n
  inj : Function.Injective I
  cores : ∀ s, (part (mark F (univ.image I)) s).Nonempty

variable (f : Frame n)
def all3 := univ.image f.I
def root := mark f.F (all3 f)
def mask (x : ℕ) := univ.filter (fun i : Fin 3 => bit x i)
def arrived (x : ℕ) := (mask x).image f.I
def load (σ : Equiv.Perm Col) (x : ℕ) :=
  part (root f) (σ (slotOf x)) ∪ arrived f x
def rank (v : TripleProfile (n+7)) (σ : Equiv.Perm Col) (i x : ℕ) :=
  v (person i) (load f σ x)

lemma in3 (i : Fin 3) : f.I i ∈ all3 f := mem_image_of_mem _ (mem_univ _)
lemma inArrived (x : ℕ) (i : Fin 3) : f.I i ∈ arrived f x ↔ bit x i = true := by
  simp [arrived,mask,mem_image,f.inj.eq_iff]
lemma sub (x : ℕ) : arrived f x ⊆ all3 f := image_mono f.I (subset_univ _)
lemma separate (x : ℕ) (s : Col) :
    Disjoint (arrived f x) (part (root f) s) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact ((EfPaint.mem _ _ _ _).mp hb).1 (sub f _ ha)

variable {v : TripleProfile (n+7)} {σ : Equiv.Perm Col} {B : ℕ}
lemma strict (hi : ∀ i, Function.Injective (v i)) (σ : Equiv.Perm Col) :
    StrictSlots (rank f v σ) := by
  intro i _ x hx y hy ne h
  have e := hi _ h
  obtain ⟨a,ha⟩ := f.cores (σ (slotOf x))
  have hx' : a ∈ load f σ x := mem_union_left _ ha
  rw [show load f σ x = load f σ y from e] at hx'
  obtain ⟨out,own⟩ := (EfPaint.mem _ _ _ _).mp ha
  rcases mem_union.mp hx' with h'|h'
  · have eq := σ.injective (own.symm.trans ((EfPaint.mem _ _ _ _).mp h').2)
    have := congrArg Fin.val eq
    simp only [slotOf] at this
    omega
  exact out (sub f y h')

def snap (σ : Equiv.Perm Col) (B : ℕ) (p : EfTests.B n) :=
  ∀ s : Col, load f σ (spot B s.val) = part p (σ s)

lemma snapshot {T : Finset (Item n)} {Q : Pos n} (st : T ⊆ all3 f)
    (agree : ∀ x, x ∉ all3 f → Q x = f.F x)
    (bits : ∀ s : Col, ∀ i : Fin 3,
      bit (spot B s.val) i = true ↔ f.I i ∉ T ∧ physical Q (f.I i) = σ s) :
    snap f σ B (mark Q T) := by
  intro s
  ext x
  rw [load,slot_spot,mem_union,root,EfPaint.mem,EfPaint.mem]
  by_cases hx : x ∈ all3 f
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp only [hx,not_true_eq_false,false_and,false_or,inArrived,bits]
  have ht : x ∉ T := fun h => hx (st h)
  have hm : x ∉ arrived f (spot B s.val) := fun h => hx (sub f _ h)
  simp only [hx,ht,hm,not_false_eq_true,true_and,or_false,physical,agree x hx]

lemma realize (σ : Equiv.Perm Col) (h : fullRow B = true) :
    ∃ Q : Pos n, (∀ x, root f x = none ∨ root f x = some (Q x)) ∧
      snap f σ B (mark Q ∅) := by
  choose D hD using (row_bits h).2
  let Q : Pos n := fun x => if x ∈ all3 f then
    move (σ (D (Function.invFun f.I x))) (EfEight.offset x) else f.F x
  have offI (x : Item n) (hx : x ∉ all3 f) : Q x = f.F x := if_neg hx
  refine ⟨Q,?_,snapshot f (empty_subset _) offI ?_⟩
  · intro x
    by_cases hx : x ∈ all3 f
    · exact Or.inl (if_pos hx)
    exact Or.inr ((if_neg hx).trans (congrArg some (offI x hx).symm))
  intro s i
  have eq : physical Q (f.I i) = σ (D i) := by
    change move (Q (f.I i)) (EfEight.offset (f.I i)) = _
    simp only [Q,if_pos (in3 f i),Function.leftInverse_invFun f.inj i,EfEight.right_invol]
  simp only [hD,eq,notMem_empty,not_false_eq_true,true_and,σ.injective.eq_iff]
  exact eq_comm

def short (p : EfTests.B n) (Y Z : Bag (n+7)) :=
  Y = Z ∨ ∃ x ∈ Z, p x = none ∧ Y = Z.erase x

lemma table : ∀ x : Fin 64, x.val % 16 < 8 →
    (mask x.val).card = (drops x.val).length ∧
    ∀ z ∈ drops x.val, slotOf z = slotOf x.val ∧
      ∃ i, i ∈ mask x.val ∧ mask z = (mask x.val).erase i := by
  decide +kernel

lemma shortened (σ : Equiv.Perm Col) {x z : ℕ} (hx : x < 64)
    (hm : x % 16 < 8) (hz : z ∈ x :: drops x) :
    short (root f) (load f σ z) (load f σ x) := by
  rcases List.mem_cons.mp hz with rfl|hd
  · exact Or.inl rfl
  obtain ⟨same,i,mem,erase⟩ := (table ⟨x,hx⟩ hm).2 z hd
  have hix : f.I i ∈ arrived f x := mem_image_of_mem _ mem
  have outside := disjoint_left.mp (separate f _ (σ (slotOf x))) hix
  refine Or.inr ⟨f.I i,mem_union_right _ hix,if_pos (in3 f i),?_⟩
  change slotOf z = slotOf x at same
  change mask z = (mask x).erase i at erase
  have eq : arrived f z = (arrived f x).erase (f.I i) := by
    ext a
    simp only [arrived,erase,mem_image,mem_erase]
    constructor
    · rintro ⟨b,⟨ne,hb⟩,rfl⟩
      exact ⟨f.inj.ne ne, b,hb,rfl⟩
    rintro ⟨ne,b,hb,rfl⟩
    exact ⟨b,⟨fun e => ne (congrArg f.I e),hb⟩,rfl⟩
  rw [load,load,same,eq]
  ext y
  by_cases h : y = f.I i
  · simp [h,outside]
  simp [h]

lemma passes {p : EfTests.B n} (u : Bag (n+7) → ℝ) (X : ℕ → Bag (n+7)) {x y : ℕ}
    (sx : ∀ z ∈ x :: drops x, short p (X z) (X x))
    (sy : ∀ z ∈ y :: drops y, short p (X z) (X y))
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

lemma takeLight (h : EfLight.Light (rank f v σ)) : ∃ t, Light v (root f) t := by
  obtain ⟨B,k,row,hk,c,d,leaves⟩ := h
  let s : Col := ⟨k,hk⟩
  change Leaves _ s.val _ at leaves
  obtain ⟨Q,fits,eq⟩ := realize f σ row
  have size (t : Col) : (whole Q (σ t) \ part (root f) (σ t)).card =
      (drops (spot B t.val)).length := by
    let x := spot B t.val
    have e : whole Q (σ t) \ part (root f) (σ t) = arrived f x := by
      rw [whole,← eq t,load,slot_spot]
      ext a
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h,disjoint_left.mp (separate f x _) h⟩⟩
    rw [e,arrived,card_image_of_injective _ f.inj]
    exact (table ⟨x,spot_lt B t⟩ ((row_bits row).1 t)).1
  obtain ⟨j,hj,ok⟩ := leaves
  have bound : j < 6 := by simp at hj; omega
  let q : Fin 6 := ⟨j,bound⟩
  obtain ⟨val,inj,ne,_⟩ := owner_table s q
  refine ⟨σ s,Q,σ ∘ seatNo s q,⟨fits,σ.injective.comp (fun i k => inj i k),
    fun i => σ.injective.ne (ne i),?_⟩,?_,?_⟩
  · intro i u
    obtain ⟨t,rfl⟩ := σ.surjective u
    let a := seatNo s q i
    change accepts _ _ (whole Q (σ a)) (whole Q (σ t))
    by_cases et : t = a
    · rw [et]; exact Or.inl le_rfl
    have ot : t.val ∈ others (owner s.val j i.val) := by
      apply other_mem.mpr
      exact ⟨t.isLt,fun e => et (Fin.ext (e.trans (val i).symm))⟩
    have neg := ok i.val (people_mem.mpr i.isLt) t.val ot
    change ¬ LosesTo (rank f v σ i.val) (spot B (owner s.val q.val i.val)) (spot B t.val)
      at neg
    rw [← val] at neg
    have raw : rank f v σ i.val = v i ∘ load f σ := by
      funext x
      rw [rank,person_val,Function.comp_apply]
    rw [raw] at neg
    have apart : Disjoint (load f σ (spot B a.val)) (load f σ (spot B t.val)) := by
      rw [eq a,eq t]
      apply disjoint_left.mpr
      intro x ha ht
      exact et (σ.injective (((EfPaint.mem _ _ _ _).mp ht).2.symm.trans
        ((EfPaint.mem _ _ _ _).mp ha).2))
    simp only [whole,← eq a,← eq t]
    exact passes (v i) (load f σ)
      (fun z hz => shortened f _ (spot_lt B a) ((row_bits row).1 a) hz)
      (fun z hz => shortened f _ (spot_lt B t) ((row_bits row).1 t) hz) apart neg
  · rw [size]
    exact c
  intro u
  obtain ⟨t,rfl⟩ := σ.surjective u
  rw [size,size]
  exact d _ (slot_mem.mpr t.isLt)

lemma tops {p : EfTests.B n} (hi : ∀ i, Function.Injective (v i))
    (ss : snap f σ B p) (i : Fin 3) (k : Col) :
    TopSlot (rank f v σ i.val) k.val B ↔ paint (v i) p = σ k := by
  have filled (a : Col) : (part p a).Nonempty := by
    obtain ⟨t,rfl⟩ := σ.surjective a
    rw [← ss t,load,slot_spot]
    exact (f.cores (σ t)).mono (subset_union_left)
  have best : EfPaint.high (v i) p (paint (v i) p) :=
    EfPaint.wins _ (hi i) _ filled (Equiv.refl _)
  have val (t : Col) :
      rank f v σ i.val (spot B t.val) = v i (part p (σ t)) := by
    rw [rank,person_val,ss t]
  constructor
  · intro top
    by_contra ne
    obtain ⟨t,ht⟩ := σ.surjective (paint (v i) p)
    have diff : t.val ≠ k.val := fun h => ne (ht.symm.trans (congrArg σ (Fin.ext h)))
    have gt := top t.val (other_mem.mpr ⟨t.isLt,diff⟩)
    rw [val t,val k,ht] at gt
    exact gt.not_ge (best (σ k) (Ne.symm ne)).le
  intro eq t ht
  obtain ⟨bound,ne⟩ := other_mem.mp ht
  let a : Col := ⟨t,bound⟩
  change rank f v σ i.val (spot B a.val) < rank f v σ i.val (spot B k.val)
  rw [val a,val k,← eq]
  exact best _ (fun bad => ne (congrArg Fin.val (σ.injective (bad.trans eq))))

lemma emptySnap (σ : Equiv.Perm Col) : snap f σ 0 (root f) := by
  intro t
  have m : ∀ s : Col, mask (spot 0 s.val) = ∅ := by decide +kernel
  rw [load,slot_spot,arrived,m,image_empty,union_empty]

lemma addOne (σ : Equiv.Perm Col) (s t : Col) (i : Fin 3) :
    load f σ (spot (1 <<< (4*s.val+i.val)) t.val) =
      if t = s then insert (f.I i) (part (root f) (σ s)) else part (root f) (σ t) := by
  have m : ∀ r p : Col, ∀ j : Fin 3, mask (spot (1 <<< (4*r.val+j.val)) p.val) =
      if p = r then {j} else ∅ := by decide +kernel
  rw [load,slot_spot,arrived,m]
  by_cases e : t = s
  · subst t; simp
  simp [e]

lemma together {s : Col} : EfLight.Together (rank f v σ) s.val ↔
    ∀ x ∈ holes (root f), ∀ i t, t ≠ σ s →
      v i (part (root f) t) < v i (insert x (part (root f) (σ s))) := by
  have vals (k i : Fin 3) (t : Col) :
      rank f v σ i.val (spot (1 <<< (4*s.val+k.val)) t.val) =
        v i (if t = s then insert (f.I k) (part (root f) (σ s)) else part (root f) (σ t)) := by
    rw [rank,person_val,addOne]
  have m : holes (root f) = all3 f := holes_mark _ _
  rw [m]
  constructor
  · intro h x hx i t nt
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨a,rfl⟩ := σ.surjective t
    have ne : a ≠ s := fun e => nt (congrArg σ e)
    have gt := h k.val (people_mem.mpr k.isLt) i.val (people_mem.mpr i.isLt)
      a.val (other_mem.mpr ⟨a.isLt,fun e => ne (Fin.ext e)⟩)
    rw [vals k i a,vals k i s,if_neg ne,if_pos rfl] at gt
    exact gt
  intro h k hk i hi t ht
  obtain ⟨bound,ne⟩ := other_mem.mp ht
  let a : Col := ⟨t,bound⟩
  let j : Fin 3 := ⟨k,people_mem.mp hk⟩
  let b : Fin 3 := ⟨i,people_mem.mp hi⟩
  have eq : a ≠ s := fun e => ne (congrArg Fin.val e)
  change rank f v σ b.val (spot (1 <<< (4*s.val+j.val)) a.val) <
      rank f v σ b.val (spot (1 <<< (4*s.val+j.val)) s.val)
  rw [vals j b a,vals j b s,if_neg eq,if_pos rfl]
  exact h _ (in3 f j) b _ (σ.injective.ne eq)

lemma chooseCenter (test : EfLight.Test ℝ) (hi : ∀ i, Function.Injective (v i))
    (bad : ¬ ∃ t, Light v (root f) t) : supported v (root f) (base v (root f)) := by
  have live : Live (root f) := by
    obtain ⟨a,ha⟩ := f.cores 0
    exact ⟨a,by simp [root,mark,all3,((EfPaint.mem _ _ _ _).mp ha).1]⟩
  have size : (holes (root f)).card = 3 := by
    rw [root,holes_mark,all3,card_image_of_injective _ f.inj,card_univ,Fintype.card_fin]
  rw [base,if_pos size]
  suffices ∃ s, Live (root f) ∧ supported v (root f) s from
    (EfDemand.select_mem (fun p t => Live p ∧ supported v p t) (root f) this).2
  let w := fun i => paint (v i) (root f)
  by_cases h : Function.Injective w
  · have ex : ∀ a b c : Col, a ≠ b → a ≠ c → b ≠ c →
        ∀ i j : Col, ![a,b,c,votes a b c] i = ![a,b,c,votes a b c] j → i = j := by
      decide +kernel
    let r : Col → Col := ![w 0,w 1,w 2,votes (w 0) (w 1) (w 2)]
    have ri : Function.Injective r :=
      fun i j => ex _ _ _ (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide)) i j
    let σ : Equiv.Perm Col := Equiv.ofBijective r (Finite.injective_iff_bijective.mp ri)
    have top : ∀ i ∈ people, TopSlot (rank f v σ i) i 0 := by
      intro i h
      let a : Fin 3 := ⟨i,people_mem.mp h⟩
      let k : Col := a.castSucc
      have e : w a = σ k := by
        change w a = r a.castSucc
        have aux : ∀ t : Fin 3, w t = r t.castSucc := by intro t; fin_cases t <;> rfl
        exact aux a
      exact (tops f hi (emptySnap f σ) a k).mpr e
    rcases (test _ (strict f hi σ)).1 top with l|⟨s,hs,e⟩
    · exact (bad (takeLight f l)).elim
    let k : Col := ⟨s,slot_mem.mp hs⟩
    exact ⟨σ k,live,Or.inr ⟨h,(together f (s := k)).mp e⟩⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  exact ⟨w j,live,Or.inl ⟨i,j,ne,e,rfl⟩⟩

lemma useCenter (hi : ∀ i, Function.Injective (v i))
    (h : supported v (root f) (σ 0)) : EfLight.Center (rank f v σ) 0 := by
  have tb := tops f hi (emptySnap f σ)
  rcases h with ⟨i,j,ne,a,b⟩|⟨inj,boost⟩
  · left
    intro d
    have pair : ∀ i j : Fin 3, i ≠ j →
        ∃ k ∈ people, ∀ l ∈ two k, l = i.val ∨ l = j.val := by decide +kernel
    obtain ⟨k,hk,r⟩ := pair i j ne
    apply d
    refine ⟨k,hk,?_⟩
    intro l hl
    rcases r l hl with rfl|rfl
    · exact (tb i 0).mpr a
    exact (tb j 0).mpr b
  right
  refine ⟨?_,(together f (s := 0)).mpr boost⟩
  rintro t ht ⟨j,hj,h⟩
  let k : Col := ⟨t,slot_mem.mp ht⟩
  have e (i : Fin 3) (hi : i.val ∈ two j) : paint (v i) (root f) = σ k :=
    (tb i k).mp (h i.val hi)
  have pair : ∀ j ∈ people, ∃ a b : Fin 3, a ≠ b ∧ a.val ∈ two j ∧ b.val ∈ two j :=
    by decide +kernel
  obtain ⟨a,b,ne,x,y⟩ := pair j hj
  exact ne (inj ((e a x).trans (e b y).symm))

lemma bare (hi : ∀ i, Function.Injective (v i)) {T : Finset (Item n)} (ht : T.card < 3)
    {s : Col} (ss : snap f σ B (mark f.F T)) (e : base v (mark f.F T) = σ s) :
    LowerVote (rank f v σ) s.val B := by
  rw [base,holes_mark,if_neg ht.ne] at e
  exact votes_to_gate (tops f hi ss) e

lemma normal (a b c d : Col) (e : full d c b a ≠ 0) :
    ∃ σ : Equiv.Perm Col, a = σ 0 ∧ b = σ 1 ∧ c = σ 2 ∧ d = σ 3 := by
  have tab : ∀ a b c d : Col, full d c b a ≠ 0 → ∀ i j : Col,
      ![a,b,c,d] i = ![a,b,c,d] j → i = j := by decide +kernel
  have inj : Function.Injective (![a,b,c,d] : Col → Col) := fun i j => tab a b c d e i j
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 8000000 in
lemma bits3 : ∀ x y z s : Col, ∀ i : Fin 3,
    (bit (spot (1 <<< (4*x.val)) s.val) i = true ↔
      i ≠ 2 ∧ i ≠ 1 ∧ ![x,y,z] i = s) ∧
    (bit (spot ((1 <<< (4*x.val)) + (2 <<< (4*y.val))) s.val) i = true ↔
      i ≠ 2 ∧ ![x,y,z] i = s) ∧
    (bit (spot (board x.val y.val z.val) s.val) i = true ↔
      ![x,y,z] i = s) := by decide +kernel

set_option maxHeartbeats 15000000 in
lemma oneTwo : ∀ x y z : Col, ∀ u : Fin 3,
    (∃ X ∈ EfLight.masks (board x.val y.val z.val) 0, ∀ (s : Col) (i : Fin 3),
      bit (spot X s.val) i = true ↔ i = u ∧ ![x,y,z] i = s) ∧
    (∃ X ∈ EfLight.masks (board x.val y.val z.val) 1, ∀ (s : Col) (i : Fin 3),
      bit (spot X s.val) i = true ↔ i ≠ u ∧ ![x,y,z] i = s) := by decide +kernel

lemma alternative (hi : ∀ i, Function.Injective (v i))
    (h : ¬ Stops v (root f) (σ 2)) : EfLight.Other (rank f v σ) := by
  unfold Stops at h
  push Not at h
  obtain ⟨G,a,b,c,eq,ne⟩ := h
  have sets : ({c,b,a} : Finset (Item n)) = all3 f := by
    simpa only [root,holes_mark] using congrArg holes eq
  have diff : c ≠ a ∧ c ≠ b := by
    have card : ({c,b,a} : Finset (Item n)).card = 3 := by
      rw [sets,all3,card_image_of_injective _ f.inj,card_univ,Fintype.card_fin]
    constructor <;> intro e <;> subst c <;> simp at card <;> exact (by have hle : ({b,a} : Finset (Item n)).card ≤ 2 := card_le_two; omega)
  have same (i : Item n) (out : i ∉ all3 f) : G i = f.F i := by
    rw [sets] at eq
    simpa only [root,mark,if_neg out,Option.some.injEq] using congrFun eq i
  let D := fun i => σ.symm (physical G (f.I i))
  have norm (i : Fin 3) (s : Col) :
      ![D 0,D 1,D 2] i = s ↔ physical G (f.I i) = σ s := by
    have e : ![D 0,D 1,D 2] i = D i := by fin_cases i <;> rfl
    rw [e]
    exact σ.symm_apply_eq
  have find (x : Item n) (hx : x ∈ ({c,b,a} : Finset (Item n))) : ∃ i, f.I i = x := by
    rw [sets] at hx
    obtain ⟨i,_,r⟩ := mem_image.mp hx
    exact ⟨i,r⟩
  obtain ⟨i,ei⟩ := find c (by simp)
  obtain ⟨j,ej⟩ := find a (by simp)
  obtain ⟨X,hX,wX⟩ := (oneTwo (D 0) (D 1) (D 2) i).1
  obtain ⟨Y,hY,wY⟩ := (oneTwo (D 0) (D 1) (D 2) j).2
  let Z := board (D 0).val (D 1).val (D 2).val
  have hx : snap f σ X (mark G {b,a}) := by
    refine snapshot f (by rw [← sets]; exact subset_insert _ _) same ?_
    intro s k
    rw [wX,norm,← f.inj.eq_iff,ei]
    have r := in3 f k
    rw [← sets,mem_insert] at r
    have t : c ∉ ({b,a} : Finset (Item n)) := by simp [diff.1,diff.2]
    grind
  have hy : snap f σ Y (mark G {a}) := by
    refine snapshot f (by rw [← sets]; simp) same ?_
    intro s k
    rw [wY,norm,mem_singleton,← ej,f.inj.eq_iff]
  have hz : snap f σ Z (mark G ∅) := by
    refine snapshot f (empty_subset _) same ?_
    intro s k
    unfold Z
    rw [(bits3 (D 0) (D 1) (D 2) s k).2.2,norm]
    simp
  obtain ⟨l,el⟩ := σ.surjective (lowerColor v (mark G {b,a}))
  obtain ⟨m,em⟩ := σ.surjective (lowerColor v (mark G {a}))
  obtain ⟨o,eo⟩ := σ.surjective (lowerColor v (mark G ∅))
  rw [← el,← em,← eo,full_map σ σ.injective] at ne
  have tab : ∀ l m o : Col, full o m l 2 ≠ 0 →
      (l.val,m.val) ∈ EfLight.pairs ∧ 4-l.val-m.val = o.val := by decide +kernel
  obtain ⟨pair,tot⟩ := tab l m o ne
  have hz' : Z ∈ EfLight.fulls :=
    List.mem_flatMap.mpr ⟨_,slot_mem.mpr (D 0).isLt,List.mem_flatMap.mpr
      ⟨_,slot_mem.mpr (D 1).isLt,List.mem_map.mpr ⟨_,slot_mem.mpr (D 2).isLt,rfl⟩⟩⟩
  refine ⟨Z,hz',_,pair,⟨X,hX,votes_to_gate (tops f hi hx) el.symm⟩,
    ⟨Y,hY,votes_to_gate (tops f hi hy) em.symm⟩,?_⟩
  change LowerVote _ (4-l.val-m.val) Z
  rw [tot]
  exact votes_to_gate (tops f hi hz) eo.symm

lemma enter (test : EfLight.Test ℝ) (hi : ∀ i, Function.Injective (v i))
    (avail : ∀ s, ¬ Stops v (root f) s)
    (rain : full (base v (mark f.F ∅)) (base v (mark f.F {f.I 2}))
      (base v (mark f.F {f.I 1,f.I 2})) (base v (root f)) ≠ 0) :
    ∃ t, Light v (root f) t := by
  by_contra bad
  obtain ⟨σ,a,b,c,d⟩ := normal _ _ _ _ rain
  have e := chooseCenter f test hi bad
  rw [a] at e
  have ready := useCenter f hi e
  let D := fun i => σ.symm (physical f.F (f.I i))
  have norm (i : Fin 3) (s : Col) :
      ![D 0,D 1,D 2] i = s ↔ physical f.F (f.I i) = σ s := by
    have eq : ![D 0,D 1,D 2] i = D i := by fin_cases i <;> rfl
    rw [eq]
    exact σ.symm_apply_eq
  have A := bits3 (D 0) (D 1) (D 2)
  have same (x : Item n) (_ : x ∉ all3 f) : f.F x = f.F x := rfl
  apply bad
  apply takeLight f (σ := σ)
  refine (test _ (strict f hi σ)).2 (D 0) (D 1) (D 2) ready ⟨?_,?_,?_⟩ (alternative f hi (avail _))
  · have st : ({f.I 1,f.I 2} : Finset _) ⊆ all3 f := by
      simp [insert_subset_iff,in3]
    refine bare f hi (s := 1) (Nat.lt_succ_of_le card_le_two)
      (snapshot f st same ?_) b
    intro s i
    rw [(A s i).1,norm]
    simp [f.inj.eq_iff]
    tauto
  · refine bare f hi (s := 2) (by simp)
      (snapshot f (T := {f.I 2}) (by simp [in3]) same ?_) c
    intro s i
    rw [(A s i).2.1,norm]
    simp [f.inj.eq_iff]
  refine bare f hi (s := 3) (by simp) (snapshot f (empty_subset _) same ?_) d
  intro s i
  rw [(A s i).2.2,norm]
  simp

lemma frame_set (a b c : Item n) :
    univ.image (![c,b,a] : Fin 3 → Item n) = {c,b,a} := by
  ext x
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem step (test : EfLight.Test ℝ) (hi : ∀ i, Function.Injective (v i))
    (F : Pos n) (a b c : Item n) (hc : ({c,b,a} : Finset _).card = 3)
    (core : ∀ s, (part (mark F {c,b,a}) s).Nonempty)
    (rain : lowerStep (activeColor v) F a b c ≠ 0) : ∃ t, Light v (mark F {c,b,a}) t := by
  let I : Fin 3 → Item n := ![c,b,a]
  have hm : univ.image I = {c,b,a} := frame_set a b c
  have inj : Function.Injective I := by
    have h : (univ.image I).card = (univ : Finset (Fin 3)).card := by rw [hm,hc]; rfl
    have u := card_image_iff.mp h
    exact fun i _ e => u (mem_univ i) (mem_univ _) e
  let f : Frame n := ⟨F,I,inj,by rwa [hm]⟩
  have eq : root f = mark F {c,b,a} := congrArg (mark F) hm
  rw [← eq]
  have away : ¬ ∃ s, Stops v (mark F {c,b,a}) s := by
    intro o
    have u := EfDemand.select_mem (Stops v) _ o
    apply rain
    unfold lowerStep R
    rw [(small v F ∅ (by simp)).1,(small v F {a} (by simp)).1,
      (small v F {b,a} (Nat.lt_succ_of_le card_le_two)).1]
    have e : activeColor v (mark F {c,b,a}) = EfDemand.select (Stops v) (mark F {c,b,a}) := by
      rw [activeColor,if_pos ⟨by rw [holes_mark,hc],o⟩]
    rw [e]
    exact u F a b c rfl
  apply enter f test hi (fun s hs => away ⟨s,eq ▸ hs⟩)
  rw [eq]
  unfold lowerStep R at rain
  have e : activeColor v (mark F {c,b,a}) = base v (mark F {c,b,a}) := by
    simp [activeColor,away]
  rw [(small v F ∅ (by simp)).1,(small v F {a} (by simp)).1,
    (small v F {b,a} (Nat.lt_succ_of_le card_le_two)).1,e] at rain
  change full (base v (mark F ∅)) (base v (mark F {a})) (base v (mark F {b,a})) (base v (mark F {c,b,a})) ≠ 0
  rw [(small v F ∅ (by simp)).2,(small v F {a} (by simp)).2,
    (small v F {b,a} (Nat.lt_succ_of_le card_le_two)).2]
  exact rain

end EfLightBoard

open EfTests EfParent EfLightBoard in
open EfVacant (TripleProfile) in
theorem ef1_four_light_step {n : ℕ} (v : TripleProfile (n+7))
    (hi : ∀ i, Function.Injective (v i)) (F : Pos n) (a b c : Item n)
    (hc : ({c,b,a} : Finset _).card = 3)
    (core : ∀ s, (EfPaint.part (mark F {c,b,a}) s).Nonempty)
    (rain : lowerStep (activeColor v) F a b c ≠ 0) :
    ∃ t, Light v (mark F {c,b,a}) t :=
  EfLightBoard.step ef1_four_light_marker_test hi F a b c hc core rain
