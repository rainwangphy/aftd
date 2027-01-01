import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleSaturatedQueryLocality
import AFTD.Kb.Tcs.AmpleWeightedTraceLocality
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.AmpleRelativeIntegerProjectionWeights
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_compression_prescribed_empty

Topic: learning   Node: 405ab169719f

Provenance: original. Related work: OP-4774, IN-3821. Reduction for the compression alternative in arXiv:2612.41877 Question 5.2 and for ample_saturated_queries. Proposition 3.2 starts at any prescribed word for roots through pairs. Here one may prescribe the empty output in the full universal compression question at fixed VC dimension. The construction modifies the counting amplification of OP-4584 in not_ample_class_representation_four_and_up and uses the dual interpolation of ample_relative_integer_projection_weights.

Fix d at least four and a proposition extra. Consider every finite ample class of Boolean words of VC dimension exactly d on any finite type in Type 0 with decidable equality. Require a single decoder to cover each realized trace by a subset of the query of size at most d, on every query if extra holds, and otherwise on just those queries with as many distinct realized traces as subsets of size at most d. Outputs may be arbitrary Boolean words. Suppose every such class has a decoder meeting the requirement. Then for every such class and every specified word c in it there exists a decoder meeting the same requirement that outputs c on the empty message.
-/

set_option maxHeartbeats 800000
namespace AmpleCenter
open Finset AmpleBlock
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {C P : Finset (W X)} {c : W X}
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

def Thin (P : Finset (W X)) : Prop :=
  is_ample_class P ∧ ∀ S ∈ lab P, S.card ≤ 1

def Active (P : Finset (W X)) (c : W X) (i : X) : Prop :=
  ∃ v ∈ P, v i ≠ c i

def One (S : Finset (J × X)) : Prop :=
  ∀ i j, (part S i).Nonempty → (part S j).Nonempty → i = j

def fan (J : Type) [Fintype J] [DecidableEq J] (C P : Finset (W X)) (c : W X) :
    Finset (W (J × X)) :=
  pool J C {c} ∪ univ.filter (fun v => (∀ i, row v i ∈ P) ∧ ∃ i, row v i = c)

lemma mem_fan {v : W (J × X)} :
    v ∈ fan J C P c ↔ v ∈ pool J C {c} ∨ ((∀ i, row v i ∈ P) ∧ ∃ i, row v i = c) := by
  simp only [fan,mem_union,mem_filter,mem_univ,true_and]

lemma fan_rows (sub : P ⊆ C) {v : W (J × X)} (hv : v ∈ fan J C P c) (i : J) :
    row v i ∈ C := by
  rcases mem_fan.mp hv with h|h
  · exact (mem_pool.mp h).1 i
  exact sub (h.1 i)

lemma fan_parts (hc : c ∈ P) (sub : P ⊆ C) {S : Finset (J × X)}
    (hs : S ∈ lab (fan J C P c)) :
    (∀ i, part S i ∈ lab C) ∧
    (¬ One S → (∀ i, part S i ∈ lab P) ∧ ∃ i, part S i = ∅) := by
  have mem (i : J) (f : ↥(part S i) → Bool) :
      ∃ v ∈ fan J C P c, (∀ x : part S i, row v i x.val = f x) ∧
        ∀ j, i ≠ j → (part S j).Nonempty → row v j ≠ c := by
    let g : ∀ j : J, ↥(part S j) → Bool :=
      Function.update (β := fun j : J => ↥(part S j) → Bool)
        (fun _ x => !(c x.val)) i f
    obtain ⟨v,hv,e⟩ := mem_lab.mp hs (fun y => g y.val.1 ⟨y.val.2,mem_part.mpr y.property⟩)
    have t (j : J) (x : part S j) : row v j x.val = g j x :=
      e ⟨(j,x.val),mem_part.mp x.property⟩
    refine ⟨v,hv,fun x => ?_,?_⟩
    · simpa only [g,Function.update_self] using t i x
    · rintro j ne ⟨x,hx⟩ eq
      have b := t j ⟨x,hx⟩
      simp only [g,Function.update_of_ne ne.symm,eq] at b
      exact (Bool.not_eq_self _).mp b.symm
  constructor
  · intro i
    apply mem_lab.mpr
    intro f
    obtain ⟨v,hv,h,_⟩ := mem i f
    exact ⟨row v i,fan_rows sub hv i,h⟩
  intro many
  have two : ∀ i, ∃ j, i ≠ j ∧ (part S j).Nonempty := by
    intro i
    by_contra! bad
    apply many
    intro j k hj hk
    have aj : i = j := by by_contra h; exact hj.ne_empty (bad j h)
    have ak : i = k := by by_contra h; exact hk.ne_empty (bad k h)
    exact aj.symm.trans ak
  constructor
  · intro i
    apply mem_lab.mpr
    intro f
    obtain ⟨v,hv,h,away⟩ := mem i f
    refine ⟨row v i,?_,h⟩
    rcases mem_fan.mp hv with old|new
    · obtain ⟨j,ne,hj⟩ := two i
      have hi : row v i ∈ ({c} : Finset (W X)) := by
        by_contra hn
        exact ne ((mem_pool.mp old).2 i j hn (fun e => away j ne hj (mem_singleton.mp e)))
      rwa [mem_singleton.mp hi]
    exact new.1 i
  · obtain ⟨v,hv,e⟩ := mem_lab.mp hs (fun y => !(c y.val.2))
    have zero (i : J) (h : row v i = c) : part S i = ∅ := by
      by_contra ne
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
      have b : row v i x = !(c x) := e ⟨(i,x),mem_part.mp hx⟩
      rw [h] at b
      exact (Bool.not_eq_self _).mp b.symm
    rcases mem_fan.mp hv with old|new
    · by_contra! no
      apply many
      intro i j _ _
      exact (mem_pool.mp old).2 i j (fun h => (no i).ne_empty (zero i (mem_singleton.mp h)))
        (fun h => (no j).ne_empty (zero j (mem_singleton.mp h)))
    obtain ⟨i,h⟩ := new.2
    exact ⟨i,zero i h⟩

lemma empty_lab (hc : c ∈ C) : ∅ ∈ lab C := by
  apply mem_lab.mpr
  intro f
  exact ⟨c,hc,fun i => (notMem_empty _ i.property).elim⟩

lemma coding (ha : is_ample_class C) (hc : c ∈ P) (hp : is_ample_class P)
    (sub : P ⊆ C) : ∃ g : Finset X → W X, (∀ S ∈ lab C, g S ∈ C) ∧
      (∀ S ∈ lab P, g S ∈ P) ∧ g ∅ = c ∧ Set.InjOn g ↑(lab C) := by
  let e : ↥(lab P) ≃ P := Finset.equivOfCardEq (lab_card hp)
  let a := e ⟨∅,empty_lab hc⟩
  let f := e.trans (Equiv.swap a (⟨c,hc⟩ : ↥P))
  let b : ↥(lab C \ lab P) ≃ ↥(C \ P) := Finset.equivOfCardEq (by
    rw [card_sdiff_of_subset (lab_mono sub),card_sdiff_of_subset sub,lab_card ha,lab_card hp])
  let g := fun S => if h : S ∈ lab P then (f ⟨S,h⟩).val
    else if k : S ∈ lab C \ lab P then (b ⟨S,k⟩).val else c
  have gf (S) (h : S ∈ lab P) : g S = (f ⟨S,h⟩).val := dif_pos h
  have gb (S) (h : S ∈ lab C \ lab P) : g S = (b ⟨S,h⟩).val := by
    simp only [g,dif_neg (mem_sdiff.mp h).2,dif_pos h]
  have ok (S) (h : S ∈ lab P) : g S ∈ P := (gf S h).symm ▸ (f ⟨S,h⟩).property
  have other (S) (h : S ∈ lab C \ lab P) : g S ∈ C \ P :=
    (gb S h).symm ▸ (b ⟨S,h⟩).property
  refine ⟨g,?_,ok,?_,?_⟩
  · intro S hs
    by_cases h : S ∈ lab P
    · exact sub (ok S h)
    exact (mem_sdiff.mp (other S (mem_sdiff.mpr ⟨hs,h⟩))).1
  · rw [gf ∅ (empty_lab hc)]
    change (Equiv.swap a (⟨c,hc⟩ : ↥P) a).val = c
    rw [Equiv.swap_apply_left]
  intro S hs T ht he
  by_cases hx : S ∈ lab P
  · by_cases hy : T ∈ lab P
    · rw [gf S hx,gf T hy] at he
      exact congrArg Subtype.val (f.injective (Subtype.ext he))
    exact ((mem_sdiff.mp (other T (mem_sdiff.mpr ⟨ht,hy⟩))).2 (he ▸ ok S hx)).elim
  have hs' := mem_sdiff.mpr (show S ∈ lab C ∧ S ∉ lab P from ⟨hs,hx⟩)
  by_cases hy : T ∈ lab P
  · exact ((mem_sdiff.mp (other S hs')).2 (he.symm ▸ ok T hy)).elim
  rw [gb S hs',gb T (mem_sdiff.mpr ⟨ht,hy⟩)] at he
  exact congrArg Subtype.val (b.injective (Subtype.ext he))

lemma fan_ample (J : Type) [Fintype J] [DecidableEq J] (ha : is_ample_class C) (hc : c ∈ P)
    (hp : is_ample_class P) (sub : P ⊆ C) : is_ample_class (fan J C P c) := by
  obtain ⟨g,gC,gP,g0,inj⟩ := coding ha hc hp sub
  apply ample_of_le
  · refine ⟨fun y => c y.2,mem_fan.mpr (Or.inl (mem_pool.mpr ⟨fun _ => sub hc,?_⟩))⟩
    exact fun i j hi _ => (hi (mem_singleton.mpr rfl)).elim
  let code : Finset (J × X) → W (J × X) := fun S y => g (part S y.1) y.2
  apply card_le_card_of_injOn code
  · intro S hs
    obtain ⟨all,more⟩ := fan_parts (J := J) (S := S) hc sub hs
    apply mem_fan.mpr
    by_cases h : One S
    · left
      apply mem_pool.mpr
      refine ⟨fun i => gC _ (all i),fun i j hi hj => h i j ?_ ?_⟩
      · exact nonempty_iff_ne_empty.mpr (fun he => hi (mem_singleton.mpr
          (show g (part S i) = c by rw [he,g0])))
      · exact nonempty_iff_ne_empty.mpr (fun he => hj (mem_singleton.mpr
          (show g (part S j) = c by rw [he,g0])))
    right
    obtain ⟨each,i,hi⟩ := more h
    refine ⟨fun j => gP _ (each j),i,?_⟩
    change g (part S i) = c
    rw [hi,g0]
  intro S hs T ht he
  have eq (i : J) : part S i = part T i := by
    apply inj ((fan_parts (J := J) (S := S) hc sub hs).1 i)
      ((fan_parts (J := J) (S := T) hc sub ht).1 i)
    funext x
    exact congrFun he (i,x)
  ext ⟨i,x⟩
  rw [← mem_part,← mem_part,eq i]

lemma one_card {S : Finset (J × X)} (h : One S)
    (bound : ∀ i, (part S i).card ≤ d) : S.card ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl|⟨⟨i,x⟩,hx⟩
  · simp
  have main : ∀ j y, (j,y) ∈ S → j = i := fun j y hy =>
    h j i ⟨y,mem_part.mpr hy⟩ ⟨x,mem_part.mpr hx⟩
  apply le_trans _ (bound i)
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨j,y⟩ hy
    exact mem_part.mpr (by simpa only [main j y hy] using! hy)
  rintro ⟨j,y⟩ hy ⟨k,z⟩ hz eq
  exact Prod.ext ((main j y hy).trans (main k z hz).symm) eq

lemma single_thin (c : W X) : Thin {c} := by
  have only (S : Finset X) (h : S ∈ lab {c}) : S = ∅ := by
    obtain ⟨v,hv,e⟩ := mem_lab.mp h (fun i => !(c i.val))
    obtain rfl := mem_singleton.mp hv
    by_contra ne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
    have b : v x = !(v x) := e ⟨x,hx⟩
    cases he : v x <;> simp [he] at b
  refine ⟨ample_of_le (singleton_nonempty _) ?_,fun S h => by simp [only S h]⟩
  rw [card_singleton]
  exact card_le_one.mpr (fun S hs T ht => (only S hs).trans (only T ht).symm)

lemma pool_thin (J : Type) [Fintype J] [DecidableEq J] (hc : c ∈ P)
    (hp : Thin P) : Thin (pool J P {c}) := by
  refine ⟨pool_ample J hp.1 (single_thin c).1 (singleton_subset_iff.mpr hc),?_⟩
  intro S hs
  obtain ⟨each,atMost⟩ := pool_parts hs
  apply one_card _ (fun i => hp.2 _ (each i))
  have absent (i : J) (hi : (part S i).Nonempty) : part S i ∉ lab {c} := by
    intro h
    obtain ⟨v,hv,e⟩ := mem_lab.mp h (fun x => !(c x.val))
    rw [mem_singleton.mp hv] at e
    obtain ⟨x,hx⟩ := hi
    have b : c x = !(c x) := e ⟨x,hx⟩
    cases he : c x <;> simp [he] at b
  exact fun i j hi hj => atMost i j (absent i hi) (absent j hj)

lemma fan_rank (hc : c ∈ P) (hp : Thin P) (sub : P ⊆ C)
    (bound : ∀ S, concept_class_shatters C S → S.card ≤ d)
    (S : Finset (Fin (d+1) × X)) (hs : concept_class_shatters (fan (Fin (d+1)) C P c) S) :
    S.card ≤ d := by
  obtain ⟨all,more⟩ := fan_parts (S := S) hc sub (mem_lab.mpr hs)
  by_cases h : One S
  · exact one_card h (fun i => bound _ (mem_lab.mp (all i)))
  obtain ⟨each,i,hi⟩ := more h
  have eq : (univ.erase i).card = d := by simp
  apply le_trans _ (le_of_eq eq)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨j,x⟩ hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    change j = i at e
    have hx' : x ∈ part S j := mem_part.mpr hx
    rw [e,hi] at hx'
    exact notMem_empty x hx'
  rintro ⟨j,x⟩ hx ⟨k,y⟩ hy eq
  change j = k at eq
  subst k
  exact Prod.ext rfl (card_le_one.mp (hp.2 _ (each j)) x (mem_part.mpr hx) y (mem_part.mpr hy))

end
end AmpleCenter

namespace AmpleCenter
open AmpleBlock Finset AmpleInterp
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]
variable {C P : Finset (W X)} {u v : W X}

lemma neighbor (ha : is_ample_class C) (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) :
    ∃ i, u i ≠ v i ∧ Function.update u i (v i) ∈ C := by
  obtain ⟨B,hB⟩ := dual_exists ha
  have e (w : W X) (hw : w ∈ C) :
      ∑ S : Finset X, mon S w * B S (flag univ u) = flag univ u w :=
    dual_expand hB (K := ev w) (fun f h => h w hw) _ _
  by_contra! bad
  have eq : (∑ S : Finset X, mon S u * B S (flag univ u)) =
      ∑ S : Finset X, mon S v * B S (flag univ u) := by
    refine sum_congr rfl (fun S _ => ?_)
    by_cases hz : B S (flag univ u) = 0
    · rw [hz,mul_zero,mul_zero]
    have h (i) (hi : i ∈ S) : u i = v i := by
      by_contra hn
      apply bad i hn
      exact dual_cube hB u hz _ (fun j hj => Function.update_of_ne
        (show j ≠ i from fun e => hj (e.symm ▸ hi)) _ _)
    exact congrArg (· * B S (flag univ u)) (flag_const S (fun _ => false) h)
  rw [e u hu,e v hv,full,full,if_pos rfl,if_neg ne.symm] at eq
  exact one_ne_zero eq

lemma extend_path (hp : Thin P) {i : X} (h : ∀ w ∈ P, w i ≠ u i)
    (e : ∃ w ∈ P, ∀ j, j ≠ i → w j = u j) : Thin (insert u P) := by
  have sub : lab (insert u P) ⊆ insert {i} (lab P) := by
    intro S hs
    have hs' := mem_lab.mp hs
    by_cases hi : i ∈ S
    · have only (j) (hj : j ∈ S) : j = i := by
        by_contra ne
        obtain ⟨w,hw,he⟩ := hs' (fun x => if x.val = i then u i else !(u x.val))
        rcases mem_insert.mp hw with rfl|hw
        · have b : w j = !(w j) := (he ⟨j,hj⟩).trans (if_neg ne)
          cases hj' : w j <;> simp [hj'] at b
        exact h w hw ((he ⟨i,hi⟩).trans (if_pos rfl))
      have eq : S = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨only j,fun a => a.symm ▸ hi⟩
      exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    apply mem_lab.mpr
    intro f
    obtain ⟨w,hw,he⟩ := hs' f
    rcases mem_insert.mp hw with rfl|hw
    · obtain ⟨z,hz,ez⟩ := e
      exact ⟨z,hz,fun j => (ez j.val (fun a => hi (a ▸ j.property))).trans (he j)⟩
    exact ⟨w,hw,he⟩
  refine ⟨ample_of_le (insert_nonempty _ _) ?_,?_⟩
  · have hu : u ∉ P := fun hu => h _ hu rfl
    rw [card_insert_of_notMem hu,← lab_card hp.1]
    exact (card_le_card sub).trans (card_insert_le _ _)
  intro S hs
  rcases mem_insert.mp (sub hs) with rfl|h'
  · simp
  exact hp.2 S h'

def dist (u v : W X) := (univ.filter (fun i => u i ≠ v i)).card

lemma path (ha : is_ample_class C) (hu : u ∈ C) (hv : v ∈ C) :
    ∃ P ⊆ C, Thin P ∧ u ∈ P ∧ v ∈ P ∧ ∀ w ∈ P, ∀ i, u i = v i → w i = u i := by
  suffices aux : ∀ n, ∀ w ∈ C, dist w v ≤ n →
      ∃ P ⊆ C, Thin P ∧ w ∈ P ∧ v ∈ P ∧ ∀ z ∈ P, ∀ i, w i = v i → z i = w i from
    aux _ u hu le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw hn
    by_cases eq : w = v
    · subst w
      exact ⟨{v},singleton_subset_iff.mpr hv,single_thin v,mem_singleton_self _,
        mem_singleton_self _,fun z hz i _ => congrFun (mem_singleton.mp hz) i⟩
    obtain ⟨i,ne,hi⟩ := neighbor ha hw hv eq
    let r := Function.update w i (v i)
    have ri : r i = v i := Function.update_self _ _ _
    have rs : ∀ j, j ≠ i → r j = w j := fun j hj => Function.update_of_ne hj _ _
    have lt : dist r v < n := by
      apply lt_of_lt_of_le _ hn
      apply card_lt_card
      constructor
      · intro j hj
        have h := (mem_filter.mp hj).2
        have e : j ≠ i := by rintro rfl; contradiction
        exact mem_filter.mpr ⟨mem_univ _,fun hh => h ((rs j e).trans hh)⟩
      · intro sub
        exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,ne⟩))).2 ri
    obtain ⟨Q,hQ,thin,hr,hv',he⟩ := ih _ lt r hi le_rfl
    have sep (z) (hz : z ∈ Q) : z i ≠ w i := fun h =>
      ne (h.symm.trans ((he z hz i ri).trans ri))
    refine ⟨insert w Q,insert_subset_iff.mpr ⟨hw,hQ⟩,extend_path thin sep ⟨r,hr,rs⟩,
      mem_insert_self _ _,mem_insert_of_mem hv',?_⟩
    intro z hz j e
    rcases mem_insert.mp hz with rfl|h
    · rfl
    have b := rs j (by rintro rfl; contradiction)
    exact (he z h j (b.trans e)).trans b

end
end AmpleCenter

namespace AmpleCenter
open AmpleBlock Finset SatTrace
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {C P : Finset (W X)} {c : W X}
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

def MaxOn (C : Finset (W X)) (d : ℕ) (Y : Finset X) : Prop :=
  ∀ S ⊆ Y, S.card ≤ d → concept_class_shatters C S

def Sol (extra : Prop) (C : Finset (W X)) (d : ℕ) (f : Finset X → W X) : Prop :=
  ∀ Y, extra ∨ MaxOn C d Y → works C d f Y

def Instance (C : Finset (W X)) (d : ℕ) : Prop :=
  is_ample_class C ∧ (∃ S, concept_class_shatters C S ∧ S.card = d) ∧
    ∀ S, concept_class_shatters C S → S.card ≤ d

lemma max_iff (h : Instance C d) (Y : Finset X) : MaxOn C d Y ↔ sat C d Y := by
  constructor
  · intro e
    have eq : (lab C).filter (· ⊆ Y) = msg d Y := by
      ext S
      simp only [mem_filter,mem_lab,msg,mem_powerset]
      exact ⟨fun t => ⟨t.2,h.2.2 S t.1⟩,fun t => ⟨e S t.1 t.2,t.1⟩⟩
    exact (SatTrace.card h.1 Y).trans (congrArg Finset.card eq)
  intro hs S s b
  have m : S ∈ (lab C).filter (· ⊆ Y) := by
    rw [lab_eq h.1 h.2.2 hs]
    exact mem_filter.mpr ⟨mem_powerset.mpr s,b⟩
  exact mem_lab.mp (mem_filter.mp m).1

variable {extra : Prop}

lemma emits (h : Instance C d) {f : Finset X → W X} (g : Sol extra C d f)
    {Y : Finset X} (m : MaxOn C d Y) :
    ∃ v ∈ C, ∀ i ∈ Y, v i = f ∅ i := by
  let e := fun S => SatTrace.read Y (f S)
  have sub : proj C Y ⊆ (msg d Y).image e := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨S,hs,hc,he⟩ := g Y (Or.inr m) v hv
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩,
      funext fun i => he i.val i.property⟩
  have eq : proj C Y = (msg d Y).image e := eq_of_subset_of_card_le sub
    (card_image_le.trans (le_of_eq (Eq.symm ((max_iff h Y).mp m))))
  have he : e ∅ ∈ proj C Y := by
    rw [eq]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩)
  obtain ⟨v,hv,ev⟩ := mem_image.mp he
  exact ⟨v,hv,fun i hi => congrFun ev ⟨i,hi⟩⟩

def paste (c : W X) (j : J) (v : W X) : W (J × X) := fun z =>
  if z.1 = j then v z.2 else c z.2

lemma paste_mem (hc : c ∈ C) (j : J) {v : W X} (hv : v ∈ C) :
    paste c j v ∈ pool J C {c} :=
  put_mem (D := {c}) (singleton_subset_iff.mpr hc) (fun _ => ⟨c,mem_singleton_self _⟩) j hv

lemma restrict_shat (hc : c ∈ C) (i : J) (P : Finset (W X)) {S : Finset X}
    (hs : concept_class_shatters C S) :
    concept_class_shatters (fan J C P c) (S.image (Prod.mk i)) := by
  intro f
  obtain ⟨v,hv,e⟩ := hs (fun x => f ⟨(i,x.val),mem_image_of_mem _ x.property⟩)
  refine ⟨paste c i v,mem_fan.mpr (Or.inl (paste_mem hc i hv)),?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simpa only [paste,if_true] using e ⟨x,hx⟩

lemma part_lift (i : J) {S : Finset (J × X)} {Y : Finset X} (sub : S ⊆ Y.image (Prod.mk i)) :
    part S i ⊆ Y ∧ (part S i).image (Prod.mk i) = S := by
  constructor
  · intro x hx
    obtain ⟨z,hz,e⟩ := mem_image.mp (sub (mem_part.mp hx))
    exact (Prod.mk.inj e).2 ▸ hz
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_part.mp hx
  intro hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp (sub hy)
  exact mem_image_of_mem _ (mem_part.mpr hy)

omit [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] in
lemma mk_inj (i : J) : Function.Injective (Prod.mk i : X → J × X) :=
  fun _ _ h => (Prod.mk.inj h).2

lemma instance_fan (h : Instance C d) (hc : c ∈ P) (sub : P ⊆ C) (hp : Thin P) :
    Instance (fan (Fin (d+1)) C P c) d := by
  refine ⟨fan_ample _ h.1 hc hp.1 sub,?_,fan_rank hc hp sub h.2.2⟩
  obtain ⟨S,hs,e⟩ := h.2.1
  exact ⟨_,restrict_shat (sub hc) (0 : Fin (d+1)) P hs,(card_image_of_injective _ (mk_inj _)).trans e⟩

lemma restrict_sol (hc : c ∈ C) {f : Finset (J × X) → W (J × X)}
    (sol : Sol extra (fan J C P c) d f) (i : J) :
    Sol extra C d (fun S => row (f (S.image (Prod.mk i))) i) := by
  intro Y m v hv
  have hy : extra ∨ MaxOn (fan J C P c) d (Y.image (Prod.mk i)) := by
    apply m.imp id
    intro hm S hs hS
    obtain ⟨sub,e⟩ := part_lift i hs
    have b := card_image_of_injective (part S i) (mk_inj i)
    rw [e] at b
    rw [← e]
    exact restrict_shat hc i P (hm _ sub (b.symm.le.trans hS))
  obtain ⟨S,sub,b,h⟩ := sol _ hy _ (mem_fan.mpr (Or.inl (paste_mem hc i hv)))
  obtain ⟨sy,e⟩ := part_lift i sub
  have t := card_image_of_injective (part S i) (mk_inj i)
  rw [e] at t
  refine ⟨part S i,sy,t.symm.le.trans b,?_⟩
  intro x hx
  simp only [e,row]
  simpa only [paste,row,if_true] using h (i,x) (mem_image_of_mem (Prod.mk i) hx)

lemma good_copy (hd : 4 ≤ d) (h : Instance C d) (hc : c ∈ P) (sub : P ⊆ C) (hp : Thin P)
    {f : Finset (Fin (d+1) × X) → W (Fin (d+1) × X)}
    (sol : Sol extra (fan (Fin (d+1)) C P c) d f) :
    ∃ j, ∀ x, Active P c x → f ∅ (j,x) = c x := by
  by_contra! fail
  choose b act bad using fail
  let k := fun j => (j,b j)
  let Y := univ.image k
  have full : MaxOn (fan (Fin (d+1)) C P c) d Y := by
    intro S hs hS p
    have ex (j : Fin (d+1)) : ∃ w ∈ P, (k j ∉ S → w = c) ∧
        ∀ hj : k j ∈ S, w (b j) = p ⟨k j,hj⟩ := by
      by_cases hj : k j ∈ S
      · by_cases he : c (b j) = p ⟨k j,hj⟩
        · exact ⟨c,hc,fun _ => rfl,fun _ => he⟩
        obtain ⟨v,hv,ne⟩ := act j
        refine ⟨v,hv,fun hn => (hn hj).elim,fun _ => ?_⟩
        exact (show ∀ a b t : Bool, a ≠ b → b ≠ t → a = t by decide) _ _ _ ne he
      exact ⟨c,hc,fun _ => rfl,fun g => (hj g).elim⟩
    choose w wp wc we using ex
    have unused : ∃ j, k j ∉ S := by
      by_contra! no
      have inc : Y ⊆ S := image_subset_iff.mpr (fun j _ => no j)
      have bnd := (card_le_card inc).trans hS
      have inj : Function.Injective k := fun _ _ h => (Prod.mk.inj h).1
      simp [Y,card_image_of_injective _ inj] at bnd
    obtain ⟨j,hj⟩ := unused
    refine ⟨fun z => w z.1 z.2,mem_fan.mpr (Or.inr ⟨wp,j,wc j hj⟩),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hs hz)
    exact we a hz
  obtain ⟨v,hv,e⟩ := emits (instance_fan h hc sub hp) sol full
  have away (i : Fin (d+1)) : row v i ≠ c := by
    intro eq
    exact bad i ((e (k i) (mem_image_of_mem _ (mem_univ _))).symm.trans (congrFun eq (b i)))
  rcases mem_fan.mp hv with old|new
  · let i : Fin (d+1) := ⟨0,by omega⟩
    let j : Fin (d+1) := ⟨1,by omega⟩
    have eq := (mem_pool.mp old).2 i j (fun w => away i (mem_singleton.mp w))
      (fun w => away j (mem_singleton.mp w))
    exact Nat.zero_ne_one (congrArg Fin.val eq)
  obtain ⟨j,hj⟩ := new.2
  exact away j hj

def Universal (extra : Prop) (d : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (W X)), Instance C d → ∃ f, Sol extra C d f

lemma force (hd : 4 ≤ d) (all : Universal extra d) (n : ℕ) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (W X)), Instance C d →
      ∀ c ∈ C, ∀ A : Fin n → Finset (W X), (∀ i, c ∈ A i ∧ A i ⊆ C ∧ Thin (A i)) →
      ∃ f, Sol extra C d f ∧ ∀ i x, Active (A i) c x → f ∅ x = c x := by
  induction n with
  | zero =>
    intro X _ _ C h c _ A _
    obtain ⟨f,hf⟩ := all C h
    exact ⟨f,hf,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro X _ _ C h c hc A ha
    let P := A 0
    let F := fan (Fin (d+1)) C P c
    let u : W (Fin (d+1) × X) := fun z => c z.2
    let B := fun i : Fin n => pool (Fin (d+1)) (A i.succ) {c}
    have ht : Instance F d := instance_fan h (ha 0).1 (ha 0).2.1 (ha 0).2.2
    have h0 : u ∈ F := mem_fan.mpr (Or.inl (mem_pool.mpr
      ⟨fun _ => hc,fun i _ hi _ => (hi (mem_singleton.mpr rfl)).elim⟩))
    have hb (i : Fin n) : u ∈ B i ∧ B i ⊆ F ∧ Thin (B i) := by
      obtain ⟨hi,si,pi⟩ := ha i.succ
      refine ⟨mem_pool.mpr ⟨fun _ => hi,fun j _ hj _ =>
        (hj (mem_singleton.mpr rfl)).elim⟩,?_,pool_thin _ hi pi⟩
      intro v hv
      obtain ⟨hv',b⟩ := mem_pool.mp hv
      exact mem_fan.mpr (Or.inl (mem_pool.mpr ⟨fun j => si (hv' j),b⟩))
    obtain ⟨f,hf,fix⟩ := ih F ht u h0 B hb
    obtain ⟨j,hj⟩ := good_copy hd h (ha 0).1 (ha 0).2.1 (ha 0).2.2 hf
    refine ⟨_,restrict_sol hc hf j,?_⟩
    intro i x hx
    simp only [image_empty,row]
    cases i using Fin.cases with
    | zero => exact hj x hx
    | succ k =>
      obtain ⟨v,hv,e⟩ := hx
      apply fix k (j,x)
      exact ⟨paste c j v,paste_mem (ha k.succ).1 j hv,by simpa [paste,u] using e⟩

lemma root (hd : 4 ≤ d) (all : Universal extra d) (h : Instance C d) (hc : c ∈ C) :
    ∃ f, f ∅ = c ∧ Sol extra C d f := by
  let e := Fintype.equivFin ↥C
  have each (i : Fin (Fintype.card ↥C)) :
      ∃ Q, c ∈ Q ∧ Q ⊆ C ∧ Thin Q ∧ (e.symm i).val ∈ Q := by
    obtain ⟨Q,hQ,thin,cu,cv,_⟩ := path h.1 hc (e.symm i).property
    exact ⟨Q,cu,hQ,thin,cv⟩
  choose A ac sub thin mem using each
  obtain ⟨f,hf,eq⟩ := force hd all _ C h c hc A (fun i => ⟨ac i,sub i,thin i⟩)
  refine ⟨fun S => if S = ∅ then c else f S,by simp,?_⟩
  intro Y m v hv
  obtain ⟨S,s,b,hs⟩ := hf Y m v hv
  refine ⟨S,s,b,?_⟩
  intro x hx
  by_cases he : S = ∅
  · subst S
    simp only [if_true]
    by_contra ne
    let i := e ⟨v,hv⟩
    have vi : v ∈ A i := by simpa only [i,Equiv.symm_apply_apply] using mem i
    exact ne ((eq i x ⟨v,vi,Ne.symm ne⟩).symm.trans (hs x hx))
  simp only [if_neg he]
  exact hs x hx

end
end AmpleCenter

theorem ample_compression_prescribed_empty (d : ℕ) (hd : 4 ≤ d) (extra : Prop)
    (all : ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)),
      is_ample_class C →
      (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
      (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
      ∃ f : Finset X → X → Bool, ∀ Y : Finset X,
        (extra ∨ (C.image (fun v => fun i : Y => v i.val)).card =
          (Y.powerset.filter (fun S => S.card ≤ d)).card) →
        ∀ v ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)),
      is_ample_class C →
      (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
      (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
      ∀ c ∈ C, ∃ f : Finset X → X → Bool, f ∅ = c ∧ ∀ Y : Finset X,
        (extra ∨ (C.image (fun v => fun i : Y => v i.val)).card =
          (Y.powerset.filter (fun S => S.card ≤ d)).card) →
        ∀ v ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i := by
  classical
  have h0 : AmpleCenter.Universal extra d := by
    intro X _ _ C h
    obtain ⟨f,hf⟩ := all C h.1 h.2.1 h.2.2
    refine ⟨f,fun Y m => hf Y ?_⟩
    exact m.imp id (AmpleCenter.max_iff h Y).mp
  intro X _ _ C ha he hb c hc
  have h : AmpleCenter.Instance C d := ⟨ha,he,hb⟩
  obtain ⟨f,e,hf⟩ := AmpleCenter.root hd h0 h hc
  exact ⟨f,e,fun Y m => hf Y (m.imp id (AmpleCenter.max_iff h Y).mpr)⟩
