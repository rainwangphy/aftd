import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleTightCube
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.AmplePairLift

/-!
# not_ample_preserve_pair_table

Topic: learning   Node: cd24abd1e379

Provenance: original. Related work: OP-4774, IN-3779. Unlabeled compression in arXiv:2612.41877 Question 5.2. Projection extension after the OP-4584 obstruction. The source question has no prescribed projection. Two opposing requirements on one old word in the cone over a dimension-three example. The finite masks use AmpleTen. The sub field of AmplePair.Table already includes containment of each message in B. The same Lean proposition is retained after clarifying the English.

The following universal assertion is false. For any finite type X in Type 0 with decidable equality and any ample class C of Boolean words on X, let d≥4 be its VC dimension, meaning C shatters a set of size d and none larger. For every finite subset B of X, every finite family M of finite subsets of X and every mapping g from finite subsets of X to Boolean words, assume AmplePair.Table C B M g and assume also that every S in M has cardinality at most d. Then there is a decoder f agreeing with g(S) at all positions in B on each message S in M, with the following coverage property. For every member v of C and every finite coordinate query Y, some subset S of Y of size at most d has f(S) agreeing with v throughout Y. The decoder f receives only S and may output any Boolean word.
-/

namespace AmpleAnchor
open Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
def C : ℕ := 0xfbaba0aaf333f1fbfbffb2fbfffffbff
def L : ℕ := 0x115177f177f7f7f177f7fff7fffffff
def M : ℕ := 0x177f7fff000000007fffffff
def G : ℕ := 0x40011e2c4010e0c8b97674f0156c5b8d46a57a1669d29b32f5f00000000000000000000000000000000000000000000000000000000002c4091c3c60d040c0010c1c205346cc193c7ce1d244c8112c5ca15
def A : ℕ := 0xe0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380e0380c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802006018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018060180601806018040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200802008020080200800282a0a0680a85218000088521800018000180000a84a190001880000000108000000000000000000284a1240014800000001080000000000000000010800000000000000000108000000000000000000282a0a0000a80000000088000000000000000000a8000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000
def D109 : List ℕ := [18, 19, 22, 23, 26, 27, 30, 31, 50, 51, 54, 55, 56, 59, 62, 63, 80, 81, 84, 85, 88, 89, 94, 95, 112, 115, 119, 120, 123, 126, 127]
def D118 : List ℕ := [9, 11, 13, 15, 25, 27, 29, 31, 35, 41, 45, 47, 57, 59, 61, 63, 67, 72, 77, 79, 89, 93, 95, 97, 99, 109, 111, 121, 123, 125, 127]

def out (s : ℕ) := (G >>> (7*s)) &&& 127
def idx (S : Finset I) := Classical.choose (supp_surj S)
def base (S : Finset I) : I → Bool := word (out (idx S))

lemma strong (s : ℕ) (hs : s < 1024) : idx (AmpleTen.supp s) = s := by
  obtain ⟨hm,he⟩ := Classical.choose_spec (supp_surj (AmpleTen.supp s))
  apply low_inj hm hs
  funext i
  have e : word (idx (AmpleTen.supp s)) i = true ↔ word s i = true := by
    rw [← mem_supp, ← mem_supp]
    exact Iff.of_eq (congrArg (fun S => i ∈ S) he)
  exact Bool.eq_iff_iff.mpr e

lemma mask_incl {s t : ℕ} (hs : s < 1024) :
    AmpleTen.supp s ⊆ AmpleTen.supp t ↔ s &&& t = s := by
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

lemma hits {u z : ℕ} (ds : List ℕ) (ok : cyl u z 10 ||| spread C u ds = ones)
    (w : I → Bool) (diff : ∃ i ∈ AmpleTen.supp u, w i ≠ word z i) :
    ∃ v ∈ family C, ∀ i ∈ AmpleTen.supp u, v i = w i := by
  let S := univ.filter fun i => w i = true
  obtain ⟨n,hn,he⟩ := supp_surj S
  have e : word n = w := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← mem_supp,he]
    simp [S]
  have t := ones_spec hn
  rw [← ok,Nat.testBit_or,Bool.or_eq_true_iff] at t
  rcases t with t | t
  · obtain ⟨i,hi,hne⟩ := diff
    exact (hne (e ▸ (cyl_spec u z hn).mp t i hi)).elim
  · obtain ⟨v,hv,hm⟩ := spread_use hn t
    exact ⟨v,hv,fun i hi => (hm i hi).symm.trans (congrFun e i)⟩

lemma exact_lab : lab (family C) = targets L :=
  cert_lab (a := A) (by decide +kernel) (by decide +kernel)

lemma small : ∀ S ∈ targets L, S.card ≤ 4 := by
  intro S h
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hl⟩ := mem_filter.mp hs
  have h : checkAll (fun z => !(L.testBit z) || decide ((AmpleTen.supp z).card ≤ 4)) = true := by
    decide +kernel
  have g := byCheck h (mem_range.mp hs)
  simpa [hl] using g

lemma pair_full (i j : I) (hi : i ∈ AmpleTen.supp 95) (hj : j ∈ AmpleTen.supp 95)
    (p q : Bool) (he : i = j → p = q) : ∃ w ∈ family C, w i = p ∧ w j = q := by
  have key : ∀ i j : I, word 95 i = true → word 95 j = true →
      L.testBit (2 ^ i.val ||| 2 ^ j.val) = true ∧ 2 ^ i.val ||| 2 ^ j.val < 1024 := by
    decide +kernel
  obtain ⟨bl,lt⟩ := key i j (mem_supp.mp hi) (mem_supp.mp hj)
  have labij : AmpleTen.supp (2 ^ i.val ||| 2 ^ j.val) ∈ lab (family C) := by
    rw [exact_lab]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,bl⟩,rfl⟩
  have mi : i ∈ AmpleTen.supp (2 ^ i.val ||| 2 ^ j.val) := by
    simp [word,Nat.testBit_or,Nat.testBit_two_pow]
  have mj : j ∈ AmpleTen.supp (2 ^ i.val ||| 2 ^ j.val) := by
    simp [word,Nat.testBit_or,Nat.testBit_two_pow]
  obtain ⟨v,hv,e⟩ := mem_lab.mp labij (fun t => if t.val = i then p else q)
  refine ⟨v,hv,by simpa using e ⟨i,mi⟩,?_⟩
  by_cases ji : j = i
  · subst j
    simpa [he rfl] using e ⟨i,mi⟩
  simpa [ji] using e ⟨j,mj⟩


def ms : List ℕ := (List.range 96).filter fun s => M.testBit s
def chart (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | s :: ts => (if s &&& y == s then cyl y (out s) 10 else 0) ||| chart y ts

lemma mem_ms {s : ℕ} : s ∈ ms ↔ s ∈ keys M := by
  simp only [ms,List.mem_filter,List.mem_range,keys,mem_filter,mem_range]
  refine ⟨fun ⟨h,m⟩ => ⟨by omega,m⟩,fun ⟨h,m⟩ => ⟨?_,m⟩⟩
  have check : checkAll (fun t => !(M.testBit t) || decide (t < 96)) = true := by
    decide +kernel
  simpa [m] using byCheck check h

lemma chart_ok : (List.range 96).all (fun y =>
    !(y &&& 95 == y) || C &&& chart y ms == C) = true := by decide +kernel

lemma chart_use {n y : ℕ} (hn : n < 1024) (ds : List ℕ) (hd : ds ⊆ ms)
    (h : (chart y ds).testBit n = true) :
    ∃ S ∈ targets M, S ⊆ AmpleTen.supp y ∧ matchAt (AmpleTen.supp y) (base S) (word n) := by
  induction ds with
  | nil => simp [chart] at h
  | cons s ts ih =>
    rw [chart,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with ok | ok
    · split at ok
      · rename_i sy
        have sm : s ∈ keys M := mem_ms.mp (hd (by simp))
        have lt := mem_range.mp (mem_filter.mp sm).1
        refine ⟨AmpleTen.supp s,mem_image_of_mem _ sm,(mask_incl lt).mpr (beq_iff_eq.mp sy),?_⟩
        unfold base
        rw [strong s lt]
        exact fun i hi => ((cyl_spec _ _ hn).mp ok i hi).symm
      · simp at ok
    · exact ih (fun z hz => hd (List.mem_cons_of_mem _ hz)) ok

lemma anchor_cover (v : W I) (hv : v ∈ family C) (Y : Finset I) (hy : Y ⊆ AmpleTen.supp 95) :
    ∃ S ∈ targets M, S ⊆ Y ∧ matchAt Y (base S) v := by
  obtain ⟨n,hm,rfl⟩ := mem_image.mp hv
  obtain ⟨nlt,nm⟩ := mem_filter.mp hm
  obtain ⟨y,lt,rfl⟩ := supp_surj Y
  have sy := (mask_incl lt).mp hy
  have le : y ≤ 95 := sy ▸ (show y &&& 95 ≤ 95 from Nat.and_le_right)
  have ok := List.all_eq_true.mp chart_ok y (List.mem_range.mpr (by omega))
  have eq : C &&& chart y ms = C := by simpa [sy] using ok
  apply chart_use (mem_range.mp nlt) ms (fun _ h => h)
  have ex : (C &&& chart y ms).testBit n = true := by rw [eq,nm]
  rw [Nat.testBit_and,nm,Bool.true_and] at ex
  exact ex

lemma separated : ms.all (fun s => ms.all (fun t => s == t ||
    !(((out s ^^^ out t) &&& (s ||| t)) == 0))) = true := by decide +kernel

lemma anchor_table : AmplePair.Table (family C) (AmpleTen.supp 95) (targets M) base := by
  constructor
  · intro S hs
    obtain ⟨s,hks,rfl⟩ := mem_image.mp hs
    have ok : ms.all (fun t => t &&& 95 == t) = true := by decide +kernel
    exact (mask_incl (mem_range.mp (mem_filter.mp hks).1)).mpr
      (beq_iff_eq.mp (List.all_eq_true.mp ok _ (mem_ms.mpr hks)))
  · intro S hs i hi j hj p q ij _ _
    exact pair_full i j hi hj p q ij
  · intro S hs T ht ne
    obtain ⟨s,hks,rfl⟩ := mem_image.mp hs
    obtain ⟨t,hkt,rfl⟩ := mem_image.mp ht
    have sl := mem_range.mp (mem_filter.mp hks).1
    have tl := mem_range.mp (mem_filter.mp hkt).1
    have neq : s ≠ t := fun e => ne (congrArg AmpleTen.supp e)
    have ok := List.all_eq_true.mp (List.all_eq_true.mp separated s (mem_ms.mpr hks))
      t (mem_ms.mpr hkt)
    have nz : (out s ^^^ out t) &&& (s ||| t) ≠ 0 := by simpa [neq] using ok
    by_contra! cl
    apply nz
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.zero_testBit]
    by_cases hk : k < 10
    · let i : I := ⟨k,hk⟩
      by_cases z : s.testBit k = true ∨ t.testBit k = true
      · have hi : i ∈ AmpleTen.supp s ∪ AmpleTen.supp t :=
          mem_union.mpr (z.imp (fun h => mem_supp.mpr h) (fun h => mem_supp.mpr h))
        have he := cl i hi
        unfold base at he
        rw [strong s sl,strong t tl] at he
        change (out s).testBit k = (out t).testBit k at he
        rw [he]
        simp
      · simp at z
        simp [z]
    have hu : 1024 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ k)
    rw [Nat.testBit_lt_two_pow (sl.trans_le hu),Nat.testBit_lt_two_pow (tl.trans_le hu)]
    simp
  · exact anchor_cover

lemma messages : ∀ S ∈ targets M, S.card ≤ 4 := by
  intro S hs
  obtain ⟨s,hks,rfl⟩ := mem_image.mp hs
  have ok : ms.all (fun t => decide ((AmpleTen.supp t).card ≤ 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (mem_ms.mpr hks))

lemma impossible {f : Finset I → I → Bool} (hf : AmpleTight.Good (family C) 4 f)
    (pin : ∀ i ∈ AmpleTen.supp 95, f (AmpleTen.supp 68) i = base (AmpleTen.supp 68) i) : False := by
  have e : ∀ i ∈ AmpleTen.supp 95, f (AmpleTen.supp 68) i = word 82 i := by
    intro i hi
    rw [pin i hi]
    unfold base
    rw [strong 68 (by decide)]
    rfl
  have dd : (AmpleTen.supp 68).card ≤ 4 := by decide +kernel
  cases b : f (AmpleTen.supp 68) 5
  · obtain ⟨j,hj,ne,diff⟩ := ample_tight_cube (family C) 4 f hf (AmpleTen.supp 118)
      (by decide +kernel) (word 82) (hits D118 (by decide +kernel))
      (AmpleTen.supp 68) (by decide +kernel) dd
    have c : ∀ j : I, word 118 j = true → j = 5 ∨ word 95 j = true := by decide +kernel
    rcases c j (mem_supp.mp hj) with rfl | h
    · exact diff b
    exact diff (e j (mem_supp.mpr h))
  · obtain ⟨j,hj,ne,diff⟩ := ample_tight_cube (family C) 4 f hf (AmpleTen.supp 109)
      (by decide +kernel) (word 100) (hits D109 (by decide +kernel))
      (AmpleTen.supp 68) (by decide +kernel) dd
    have c : ∀ j : I, word 109 j = true → word 68 j ≠ true →
        j = 5 ∨ (word 95 j = true ∧ word 82 j = word 100 j) := by decide +kernel
    rcases c j (mem_supp.mp hj) (fun t => ne (mem_supp.mpr t)) with rfl | ⟨h,g⟩
    · exact diff b
    exact diff ((e j (mem_supp.mpr h)).trans g)
end
end AmpleAnchor

theorem not_ample_preserve_pair_table : ¬ (
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) (d : ℕ),
    4 ≤ d → is_ample_class C →
    (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
    (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
    ∀ (B : Finset X) (M : Finset (Finset X)) (g : Finset X → X → Bool),
    AmplePair.Table C B M g → (∀ S ∈ M, S.card ≤ d) →
    ∃ f : Finset X → X → Bool,
      (∀ S ∈ M, ∀ i ∈ B, f S i = g S i) ∧
      ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
        S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i) := by
  classical
  intro claim
  have ha : is_ample_class (AmpleTen.family AmpleAnchor.C) :=
    AmpleTen.ample_cert (by decide +kernel) AmpleAnchor.exact_lab (by decide +kernel)
  have hi : ∃ S : Finset AmpleTen.I,
      concept_class_shatters (AmpleTen.family AmpleAnchor.C) S ∧ S.card = 4 := by
    refine ⟨AmpleTen.supp 15,AmpleBlock.mem_lab.mp ?_,by decide +kernel⟩
    rw [AmpleAnchor.exact_lab]
    exact Finset.mem_image_of_mem _ (show 15 ∈ AmpleTen.keys AmpleAnchor.L from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),by decide +kernel⟩)
  have small : ∀ S, concept_class_shatters (AmpleTen.family AmpleAnchor.C) S →
      S.card ≤ 4 := by
    intro S hs
    apply AmpleAnchor.small
    rw [← AmpleAnchor.exact_lab]
    exact AmpleBlock.mem_lab.mpr hs
  obtain ⟨f,e,hf⟩ := claim _ 4 (by decide) ha hi small _ _ _ AmpleAnchor.anchor_table
    AmpleAnchor.messages
  apply AmpleAnchor.impossible (f := f) hf
  exact e _ (Finset.mem_image_of_mem _ (show 68 ∈ AmpleTen.keys AmpleAnchor.M from
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),by decide +kernel⟩))
