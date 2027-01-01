import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleWeightedTraceLocality
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.AmpleRelativeIntegerProjectionWeights
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_saturated_query_locality

Topic: learning   Node: 6d89e6030ecb

Provenance: helper lemma. OP-4774, IN-3821. Helper for the bottleneck ample_saturated_queries of the compression question in arXiv:2612.41877 Question 5.2. Specialize ample_weighted_trace_locality to a point mass at the decoder output and use the projection bound from not_ample_class_representation_four_and_up.

Let C be a finite ample class of Boolean words on a finite type X with decidable equality. Let d be a natural number at least its VC dimension. Consider any fixed decoder f taking coordinate subsets to arbitrary words. A query is saturated when its realized traces are as numerous as its subsets of size at most d. If f covers every realized trace on every saturated query of size at most d+1 using a subset of the query of size at most d, then it does so on every saturated query.
-/

set_option maxHeartbeats 700000
namespace SatTrace
open Finset AmpleInterp AmpleBlock
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {C : Finset (Word X)} {d : ℕ} {Y : Finset X}

def proj (C : Finset (Word X)) (Y : Finset X) := C.image fun v => fun i : Y => v i.val
def msg (d : ℕ) (Y : Finset X) := Y.powerset.filter (fun S => S.card ≤ d)
def sat (C : Finset (Word X)) (d : ℕ) (Y : Finset X) := (proj C Y).card = (msg d Y).card

lemma card (ha : is_ample_class C) (Y : Finset X) :
    (proj C Y).card = ((lab C).filter (· ⊆ Y)).card := by
  apply le_antisymm (pajor_proj C Y)
  obtain ⟨B,hB⟩ := dual_exists ha
  let M := (lab C).filter (· ⊆ Y)
  let lift : (Y → Bool) → Word X := fun p i => if h : i ∈ Y then p ⟨i,h⟩ else false
  let lin : (M → ℚ) →ₗ[ℚ] (proj C Y → ℚ) :=
    { toFun := fun a q => ∑ S : M, a S * mon S.val (lift q.val)
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
  have inj : Function.Injective lin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha'
    funext R
    let g := ∑ S : M, a S • mon S.val
    have h0 : B R.val g = 0 := by
      apply (hB R.val).1
      intro w hw
      let z : proj C Y := ⟨fun i => w i.val,mem_image_of_mem _ hw⟩
      have he : g w = lin a z := by
        simp only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        change _ = ∑ S : M, a S * mon S.val (lift z.val)
        refine sum_congr rfl (fun S _ => congrArg (a S * ·) ?_)
        apply flag_const
        intro i hi
        simp only [lift,dif_pos ((mem_filter.mp S.property).2 hi),z]
      rw [he,ha']
      rfl
    have ev : B R.val g = a R := by
      unfold g
      rw [map_sum,sum_eq_single R]
      · rw [map_smul, (hB R.val).2.2 R.val (mem_labels.mpr
          (mem_lab.mp (mem_filter.mp R.property).1)), if_pos rfl,smul_eq_mul,mul_one]
      · intro S _ ne
        have ne' : R.val ≠ S.val := fun e => ne (Subtype.ext e.symm)
        rw [map_smul,(hB R.val).2.2 S.val (mem_labels.mpr
          (mem_lab.mp (mem_filter.mp S.property).1)),if_neg ne',smul_zero]
      · simp
    exact ev.symm.trans h0
  simpa only [Module.finrank_pi,Fintype.card_coe] using!
    (LinearMap.finrank_le_finrank_of_injective inj)

lemma lab_eq (ha : is_ample_class C)
    (bd : ∀ S, concept_class_shatters C S → S.card ≤ d) (h : sat C d Y) :
    (lab C).filter (· ⊆ Y) = msg d Y := by
  have hs : (lab C).filter (· ⊆ Y) ⊆ msg d Y := by
    intro S hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp hs).2,
      bd S (mem_lab.mp (mem_filter.mp hs).1)⟩
  exact eq_of_subset_of_card_le hs (le_of_eq ((card ha Y).symm.trans h).symm)

lemma hereditary (ha : is_ample_class C)
    (bd : ∀ S, concept_class_shatters C S → S.card ≤ d) (h : sat C d Y)
    {Z : Finset X} (hz : Z ⊆ Y) : sat C d Z := by
  unfold sat
  rw [card ha]
  congr 1
  ext S
  simp only [mem_filter,msg,mem_powerset]
  constructor
  · exact fun e => ⟨e.2,bd S (mem_lab.mp e.1)⟩
  · rintro ⟨hs,hc⟩
    have m : S ∈ (lab C).filter (· ⊆ Y) := by
      rw [lab_eq ha bd h]
      exact mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hz),hc⟩
    exact ⟨(mem_filter.mp m).1,hs⟩

def point (d : ℕ) (f : Finset X → Word X) (S : Finset X) (w : Word X) : ℚ :=
  if S.card ≤ d ∧ w = f S then 1 else 0
def read (Y : Finset X) (v : Word X) : Y → Bool := fun i => v i.val

lemma messages (f : Finset X → Word X) (d : ℕ) (Y : Finset X) (p : Word X) :
    (∑ S ∈ Y.powerset, ∑ w : Word X,
      if ∀ i ∈ Y, w i = p i then point d f S w else 0) =
    ∑ S ∈ msg d Y, if read Y (f S) = read Y p then (1 : ℚ) else 0 := by
  rw [msg,sum_filter]
  refine sum_congr rfl (fun S _ => ?_)
  rw [sum_eq_single (f S)]
  · have hf : read Y (f S) = read Y p ↔ ∀ i ∈ Y, f S i = p i :=
      ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e i.val i.property⟩
    simp only [hf,point]
    by_cases a : S.card ≤ d <;> by_cases b : ∀ i ∈ Y, f S i = p i <;> simp [a,b]
  · intro w _ ne
    simp [point,ne]
  · simp

def works (C : Finset (Word X)) (d : ℕ) (f : Finset X → Word X) (Y : Finset X) : Prop :=
  ∀ v ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i

lemma bij (h : sat C d Y) {f : Finset X → Word X} (g : works C d f Y) (p : Word X) :
    (∑ S ∈ msg d Y, if read Y (f S) = read Y p then (1 : ℚ) else 0) =
      if ∃ v ∈ C, ∀ i ∈ Y, v i = p i then 1 else 0 := by
  let e := fun S => read Y (f S)
  have sub : proj C Y ⊆ (msg d Y).image e := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨S,hs,hc,he⟩ := g v hv
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩,
      funext fun i => he i.val i.property⟩
  have eq : proj C Y = (msg d Y).image e := eq_of_subset_of_card_le sub
    (card_image_le.trans (le_of_eq (Eq.symm h)))
  have inj := card_image_iff.mp ((congrArg Finset.card eq).symm.trans h)
  have mem : read Y p ∈ proj C Y ↔ ∃ v ∈ C, ∀ i ∈ Y, v i = p i := by
    constructor
    · intro hp
      obtain ⟨v,hv,he⟩ := mem_image.mp hp
      exact ⟨v,hv,fun i hi => congrFun he ⟨i,hi⟩⟩
    · rintro ⟨v,hv,he⟩
      exact mem_image.mpr ⟨v,hv,funext fun i => he _ i.property⟩
  simp only [← mem,eq]
  have re := sum_image (f := fun t => if t = read Y p then (1:ℚ) else 0) inj
  simpa [e] using! re.symm

end
end SatTrace

theorem ample_saturated_query_locality {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ) (ha : is_ample_class C)
    (bd : ∀ S : Finset X, concept_class_shatters C S → S.card ≤ d)
    (f : Finset X → X → Bool)
    (small : ∀ Z : Finset X, Z.card ≤ d+1 →
      (C.image (fun v => fun i : Z => v i.val)).card =
        (Z.powerset.filter (fun S => S.card ≤ d)).card →
      ∀ v ∈ C, ∃ S : Finset X, S ⊆ Z ∧ S.card ≤ d ∧ ∀ i ∈ Z, f S i = v i) :
    ∀ Y : Finset X, (C.image (fun v => fun i : Y => v i.val)).card =
        (Y.powerset.filter (fun S => S.card ≤ d)).card →
      ∀ v ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i := by
  classical
  intro Y hY v hv
  have hp := ample_weighted_trace_locality C d ha bd Y (SatTrace.point d f)
    (fun S w => by unfold SatTrace.point; split <;> norm_num)
    (fun S hs w => if_neg (fun e => (not_le.mpr hs) e.1))
    (fun Z hz hz' p => by
      have h := SatTrace.hereditary ha bd (Y := Y) hY hz
      rw [SatTrace.messages]
      exact SatTrace.bij h (f := f) (small Z hz' h) p) v
  rw [SatTrace.messages,if_pos (show ∃ w ∈ C, ∀ i ∈ Y, w i = v i from ⟨v,hv,fun _ _ => rfl⟩)] at hp
  by_contra hn
  have z : ∀ S ∈ SatTrace.msg d Y, SatTrace.read Y (f S) ≠ SatTrace.read Y v :=
    fun S hs e => hn ⟨S,Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1,
      (Finset.mem_filter.mp hs).2, fun i hi => congrFun e ⟨i,hi⟩⟩
  rw [Finset.sum_eq_zero (fun S hs => if_neg (z S hs))] at hp
  exact zero_ne_one hp


set_option maxHeartbeats 800000
