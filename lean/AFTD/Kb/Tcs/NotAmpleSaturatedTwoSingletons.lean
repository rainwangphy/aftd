import AFTD.Prelude
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# not_ample_saturated_two_singletons

Topic: learning   Node: f87f8d7c7e62

Provenance: original. Related work: OP-4774, IN-3779. Unlabeled compression in arXiv:2612.41877 Question 5.2. Projection extension after the OP-4584 obstruction. The source question has no prescribed projection. After the fixed-projection obstruction, test completing arbitrary simultaneous solutions on the saturated queries. The new obstruction uses two predictions on singletons read on shattered pairs. It does not obstruct a decoder that chooses them afresh.

The following universal assertion is false. For any finite type X in Type 0 with decidable equality and any ample class C of Boolean words on X, let d≥4 be its VC dimension, meaning C shatters a set of size d and none larger. Suppose a map g from coordinate subsets to arbitrary Boolean words covers every saturated query Y, meaning that whenever the number of traces on Y equals the number of subsets of Y of size at most d, for every v in C there is a subset S of Y of size at most d such that g(S) agrees with v on Y. For any distinct x and y there exists a decoder f retaining for each j in {x,y} the prediction of g on the singleton message {j} at each i distinct from j with {i,j} shattered. It must satisfy the following coverage condition. For every member v of C and every finite coordinate query Y, some subset S of Y of size at most d has f(S) agreeing with v throughout Y. The decoder f receives only S and may output any Boolean word.
-/

namespace AmpleGap
open Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
def C : ℕ := 0xf7f7ff77fff5fff3
def L : ℕ := 0x177f7fff7fff7fff
def G : ℕ := 0x6944038e6eb3dfea014852d31dd6a0dbda729ade022c601665e431d3ce24a6c8f341725192f662d7faf110fe
def A : ℕ := 0x8020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020448008c80200800cc8020080200802008000c802008020080200802008020080200802008000c802008020080200802008020080200802008000c8020080200802008020080200802008020080008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020450008d00401000cd0040100401004010000d004010040100401004010040100401004010000d004010040100401004010040100401004010000d0040100401004010040100401004010040100008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020448008c80200800cc8020080200802008000c802008020080200802008020080200802008000c802008020080200802008020080200802008000c8020080200802008020080200802008020080008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020460008e00802000ce0080200802008020000e008020080200802008020080200802008020000e008020080200802008020080200802008020000e0080200802008020080200802008020080200008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020448008c80200800cc8020080200802008000c802008020080200802008020080200802008000c802008020080200802008020080200802008000c8020080200802008020080200802008020080008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020450008d00401000cd0040100401004010000d004010040100401004010040100401004010000d004010040100401004010040100401004010000d0040100401004010040100401004010040100008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020448008c80200800cc8020080200802008000c802008020080200802008020080200802008000c802008020080200802008020080200802008000c8020080200802008020080200802008020080008020444008c40100400cc4010040100401004000c401004010040100401004010040100401004000c401004010040100401004010040100401004000c4010040100401004010040100401004010040008020440008c00000000cc0000000000000000000c000000000000000000000000000000000000000c000000000000000000000000000000000000000c0000000000000000000000000000000000000
def out (s : ℕ) := (G >>> (6*s)) &&& 63
def idx (S : Finset I) := Classical.choose (supp_surj S)
def base (S : Finset I) : I → Bool := word (out (idx S))

lemma strong (s : ℕ) (hs : s < 1024) : idx (supp s) = s := by
  obtain ⟨hm,he⟩ := Classical.choose_spec (supp_surj (supp s))
  apply low_inj hm hs
  funext i
  have e : word (idx (supp s)) i = true ↔ word s i = true := by
    rw [← mem_supp, ← mem_supp]
    exact Iff.of_eq (congrArg (fun S => i ∈ S) he)
  exact Bool.eq_iff_iff.mpr e

lemma mask_incl {s t : ℕ} (hs : s < 1024) :
    supp s ⊆ supp t ↔ s &&& t = s := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 10
    · have q : s.testBit i = true → t.testBit i = true := fun u =>
        (mem_supp (i := ⟨i,hi⟩) (s := t)).mp (h ((mem_supp (i := ⟨i,hi⟩) (s := s)).mpr u))
      revert q
      cases s.testBit i <;> cases t.testBit i <;> decide
    have hu : 1024 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i)
    rw [Nat.testBit_lt_two_pow (hs.trans_le hu)]
    rfl
  · intro e i hi
    have z := congrArg (fun n : ℕ => n.testBit i.val) e
    change (s &&& t).testBit i.val = s.testBit i.val at z
    rw [Nat.testBit_and] at z
    exact mem_supp.mpr (Bool.and_eq_true_iff.mp (z.trans (mem_supp.mp hi))).2

lemma exact_lab : lab (family C) = targets L :=
  cert_lab (a := A) (by decide +kernel) (by decide +kernel)

lemma small : ∀ S ∈ targets L, S.card ≤ 4 := by
  intro S h
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hl⟩ := mem_filter.mp hs
  have h : checkAll (fun z => !(L.testBit z) || decide ((supp z).card ≤ 4)) = true := by
    decide +kernel
  have g := byCheck h (mem_range.mp hs)
  simpa [hl] using g



def ms : List ℕ := (List.range 64).filter fun s => L.testBit s
def chart (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | s :: ts => (if s &&& y == s then cyl y (out s) 10 else 0) ||| chart y ts

lemma mem_ms {s : ℕ} : s ∈ ms ↔ s ∈ keys L := by
  simp only [ms,List.mem_filter,List.mem_range,keys,mem_filter,mem_range]
  refine ⟨fun ⟨h,m⟩ => ⟨by omega,m⟩,fun ⟨h,m⟩ => ⟨?_,m⟩⟩
  have check : checkAll (fun t => !(L.testBit t) || decide (t < 64)) = true := by
    decide +kernel
  simpa [m] using byCheck check h

lemma chart_ok : (List.range 64).all (fun y =>
    (15 &&& y == 15) || C &&& chart y ms == C) = true := by decide +kernel

lemma chart_use {n y : ℕ} (hn : n < 1024) (ds : List ℕ) (hd : ds ⊆ ms)
    (h : (chart y ds).testBit n = true) :
    ∃ S ∈ targets L, S ⊆ supp y ∧ matchAt (supp y) (base S) (word n) := by
  induction ds with
  | nil => simp [chart] at h
  | cons s ts ih =>
    rw [chart,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with ok | ok
    · split at ok
      · rename_i sy
        have sm : s ∈ keys L := mem_ms.mp (hd (by simp))
        have lt := mem_range.mp (mem_filter.mp sm).1
        refine ⟨supp s,mem_image_of_mem _ sm,(mask_incl lt).mpr (beq_iff_eq.mp sy),?_⟩
        unfold base
        rw [strong s lt]
        exact fun i hi => ((cyl_spec _ _ hn).mp ok i hi).symm
      · simp at ok
    · exact ih (fun z hz => hd (List.mem_cons_of_mem _ hz)) ok

lemma anchor_cover (v : W I) (hv : v ∈ family C) (Y : Finset I) (hy : Y ⊆ supp 63) (nc : ¬supp 15 ⊆ Y) :
    ∃ S ∈ targets L, S ⊆ Y ∧ matchAt Y (base S) v := by
  obtain ⟨n,hm,rfl⟩ := mem_image.mp hv
  obtain ⟨nlt,nm⟩ := mem_filter.mp hm
  obtain ⟨y,lt,rfl⟩ := supp_surj Y
  have sy := (mask_incl lt).mp hy
  have le : y ≤ 63 := sy ▸ (show y &&& 63 ≤ 63 from Nat.and_le_right)
  have ok := List.all_eq_true.mp chart_ok y (List.mem_range.mpr (by omega))
  have nq : 15 &&& y ≠ 15 := fun e => nc ((mask_incl (s := 15) (by decide)).mpr e)
  have eq : C &&& chart y ms = C := by simpa [nq] using ok
  apply chart_use (mem_range.mp nlt) ms (fun _ h => h)
  have ex : (C &&& chart y ms).testBit n = true := by rw [eq,nm]
  rw [Nat.testBit_and,nm,Bool.true_and] at ex
  exact ex


lemma support (S : Finset I) (h : S ∈ lab (family C)) :
    S ⊆ supp 63 ∧ ¬ supp 15 ⊆ S := by
  rw [exact_lab] at h
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  have ok : ms.all (fun t => t &&& 63 == t && !(15 &&& t == 15)) = true := by
    decide +kernel
  have m := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s (mem_ms.mpr hs))
  refine ⟨(mask_incl (mem_range.mp (mem_filter.mp hs).1)).mpr (beq_iff_eq.mp m.1),?_⟩
  intro sub
  have k := (mask_incl (s := 15) (by decide)).mp sub
  simpa [k] using m.2

lemma local_cover (Y : Finset I)
    (h : ((family C).image (fun v => fun i : Y => v i.val)).card =
      (Y.powerset.filter (fun S => S.card ≤ 4)).card)
    (v : I → Bool) (hv : v ∈ family C) :
    ∃ S : Finset I, S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, base S i = v i := by
  have eq : ((lab (family C)).filter (· ⊆ Y)) = Y.powerset.filter (fun S => S.card ≤ 4) := by
    refine eq_of_subset_of_card_le ?_ (h.symm.le.trans (pajor_proj (family C) Y))
    intro S hs
    obtain ⟨sl,sy⟩ := mem_filter.mp hs
    rw [exact_lab] at sl
    exact mem_filter.mpr ⟨mem_powerset.mpr sy,small S sl⟩
  have allS : ∀ S : Finset I, S ⊆ Y → S.card ≤ 4 → S ∈ lab (family C) := by
    intro S sy sz
    have hs : S ∈ Y.powerset.filter (fun S => S.card ≤ 4) :=
      mem_filter.mpr ⟨mem_powerset.mpr sy,sz⟩
    rw [← eq] at hs
    exact (mem_filter.mp hs).1
  have sub : Y ⊆ supp 63 := by
    intro i hi
    exact (support {i} (allS _ (singleton_subset_iff.mpr hi) (by simp))).1 (mem_singleton_self _)
  have nsub : ¬ supp 15 ⊆ Y := by
    intro t
    exact (support _ (allS _ t (by decide +kernel))).2 (Subset.refl _)
  obtain ⟨S,sm,sy,e⟩ := anchor_cover _ hv _ sub nsub
  exact ⟨S,sy,small S sm,e⟩

lemma pair (j : I) (hj : j ∈ ({0,1} : Finset I)) (i : I) (hi : i ∈ supp 63) :
    concept_class_shatters (family C) {j,i} := by
  have h1 : supp 23 ∈ lab (family C) := by
    rw [exact_lab]
    exact mem_image_of_mem _ (show 23 ∈ keys L from
      mem_filter.mpr ⟨mem_range.mpr (by decide),by decide +kernel⟩)
  have h2 : supp 43 ∈ lab (family C) := by
    rw [exact_lab]
    exact mem_image_of_mem _ (show 43 ∈ keys L from
      mem_filter.mpr ⟨mem_range.mpr (by decide),by decide +kernel⟩)
  have h : ∀ x y : I, (x = 0 ∨ x = 1) → word 63 y = true →
      (word 23 x = true ∧ word 23 y = true) ∨
      (word 43 x = true ∧ word 43 y = true) := by decide +kernel
  apply mem_lab.mp
  rcases h j i (by simpa using hj) (mem_supp.mp hi) with a|a
  · exact lab_down h1 (insert_subset (mem_supp.mpr a.1)
      (singleton_subset_iff.mpr (mem_supp.mpr a.2)))
  · exact lab_down h2 (insert_subset (mem_supp.mpr a.1)
      (singleton_subset_iff.mpr (mem_supp.mpr a.2)))

lemma pad (v : I → Bool) (hv : v ∈ family C) (i : I) (hi : i ∉ supp 63) : v i = false := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  have ok : checkAll (fun n => !(C.testBit n) || (n &&& 63 == n)) = true := by
    decide +kernel
  obtain ⟨hn,hc⟩ := mem_filter.mp hn
  have e : n &&& 63 = n := by simpa [hc] using byCheck ok (mem_range.mp hn)
  have t := congrArg (fun x : ℕ => x.testBit i.val) e
  have k : Nat.testBit 63 i.val = false := Bool.eq_false_iff.mpr (fun a => hi (mem_supp.mpr a))
  change (n &&& 63).testBit i.val = n.testBit i.val at t
  simpa [Nat.testBit_and,k,word] using t.symm

def U := ((supp 63).powerset.filter (fun S => S.card ≤ 4))
def available := (U.erase {(0 : I)}).erase {(1 : I)}

lemma few : available.card = 55 := by decide +kernel

lemma impossible {f : Finset I → I → Bool}
    (hf : ∀ v ∈ family C, ∀ Y : Finset I, ∃ S : Finset I,
      S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, f S i = v i)
    (pin : ∀ j ∈ ({0,1} : Finset I), ∀ i : I, i ≠ j →
      concept_class_shatters (family C) {j,i} → f {j} i = base {j} i) : False := by
  let read := fun S : Finset I => fun i : I => if i ∈ supp 63 then f S i else false
  have sub : family C ⊆ available.image read := by
    intro v hv
    obtain ⟨S,sy,sd,e⟩ := hf _ hv (supp 63)
    have n1 : S ≠ {(0 : I)} := by
      rintro rfl
      apply absent (C := C) (s := 62) (p := 3) (by decide +kernel) hv
      intro i hi
      have hi' : i ∈ supp 63 := (show supp 62 ⊆ supp 63 from by decide +kernel) hi
      have ni : i ≠ 0 := by rintro rfl; exact (show (0 : I) ∉ supp 62 from by decide +kernel) hi
      rw [← e i hi',pin 0 (by simp) i ni (pair 0 (by simp) i hi')]
      rw [show ({(0 : I)} : Finset I) = supp 1 from by decide +kernel]
      unfold base
      rw [strong 1 (by decide)]
      rfl
    have n2 : S ≠ {(1 : I)} := by
      rintro rfl
      apply absent (C := C) (s := 61) (p := 17) (by decide +kernel) hv
      intro i hi
      have hi' : i ∈ supp 63 := (show supp 61 ⊆ supp 63 from by decide +kernel) hi
      have ni : i ≠ 1 := by rintro rfl; exact (show (1 : I) ∉ supp 61 from by decide +kernel) hi
      rw [← e i hi',pin 1 (by simp) i ni (pair 1 (by simp) i hi')]
      rw [show ({(1 : I)} : Finset I) = supp 2 from by decide +kernel]
      unfold base
      rw [strong 2 (by decide)]
      rfl
    have m : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr sy,sd⟩
    refine mem_image.mpr ⟨S,mem_erase.mpr ⟨n2,mem_erase.mpr ⟨n1,m⟩⟩,?_⟩
    funext i
    by_cases hi : i ∈ supp 63
    · simp only [read,if_pos hi,e i hi]
    simp only [read,if_neg hi,pad _ hv i hi]
  have ineq := (card_le_card sub).trans card_image_le
  rw [few,family_card,show (keys C).card = 56 from by decide +kernel] at ineq
  omega
end
end AmpleGap

theorem not_ample_saturated_two_singletons : ¬ (
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) (d : ℕ),
    4 ≤ d → is_ample_class C →
    (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
    (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
    ∀ g : Finset X → X → Bool,
    (∀ Y : Finset X, (C.image (fun v => fun i : Y => v i.val)).card =
      (Y.powerset.filter (fun S => S.card ≤ d)).card →
      ∀ v ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, g S i = v i) →
    ∀ x y : X, x ≠ y → ∃ f : Finset X → X → Bool,
      (∀ j ∈ ({x, y} : Finset X), ∀ i : X, i ≠ j → concept_class_shatters C {j, i} →
        f {j} i = g {j} i) ∧
      ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
        S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i) := by
  classical
  intro claim
  have ha : is_ample_class (AmpleTen.family AmpleGap.C) :=
    AmpleTen.ample_cert (by decide +kernel) AmpleGap.exact_lab (by decide +kernel)
  have hi : ∃ S : Finset AmpleTen.I,
      concept_class_shatters (AmpleTen.family AmpleGap.C) S ∧ S.card = 4 := by
    refine ⟨AmpleTen.supp 23,AmpleBlock.mem_lab.mp ?_,by decide +kernel⟩
    rw [AmpleGap.exact_lab]
    exact Finset.mem_image_of_mem _ (show 23 ∈ AmpleTen.keys AmpleGap.L from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),by decide +kernel⟩)
  have small : ∀ S, concept_class_shatters (AmpleTen.family AmpleGap.C) S →
      S.card ≤ 4 := by
    intro S hs
    apply AmpleGap.small
    rw [← AmpleGap.exact_lab]
    exact AmpleBlock.mem_lab.mpr hs
  obtain ⟨f,e,hf⟩ := claim _ 4 (by decide) ha hi small AmpleGap.base
    AmpleGap.local_cover 0 1 (by decide)
  exact AmpleGap.impossible (f := f) hf e
