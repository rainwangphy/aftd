import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleTightCube
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# not_ample_projected_root_lift

Topic: learning   Node: 278888cd3b7c

Provenance: original. Related work: OP-4774, IN-3779. Unlabeled compression in arXiv:2612.41877 Question 5.2. Projection extension after the OP-4584 obstruction. The source question has no prescribed projection. Cyclic branch construction in lift.md. All legal projected roots are individually liftable. No decoder can preserve them on deleting one coordinate.

The following universal assertion is false. For any finite type X in Type 0 with decidable equality and any ample class C of Boolean words on X, let d≥4 be its VC dimension, meaning C shatters a set of size d and none larger. Take any coordinate x and any map g from finite subsets of X to Boolean words. Suppose that for each shattered S omitting x, every word agreeing with g(S) outside S belongs to C. For any two distinct shattered S,T both omitting x, their outputs must differ at some position in their union. Then there exists a decoder f that agrees with g on every such S at every coordinate other than x and has the following property. For every member v of C and every finite coordinate query Y, some subset S of Y of size at most d has f(S) agreeing with v throughout Y. The decoder f receives only S and may output any Boolean word.
-/

namespace AmpleFan
open AmpleBlock AmpleTen Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def C : ℕ := 0x5555545500000000000000000000000000ff00ef000000000f0f0f0b333333317fffffff
def L : ℕ := 0x15555555000000000000000000000000007f00ff00000000070f0f0f133333337fffffff
def G : ℕ := 0x112001100011400116000180011a0011c0011e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024490248930509525897000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016051048530000000000140591685b0000000000000000000000000000000000000000000000d011000000c035000000e039000000f03d000000000000000000000000000000000000000000003018310300514807025180280b2500d0380f
def M : ℕ := 0x5555000000000000000000000000000000ff0000000000000f0f000033330000ffff
def D : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 36, 37, 40, 41, 44, 45, 64, 65, 66, 67, 72, 73, 74, 75, 128, 129, 130, 131, 132, 133, 134, 135, 256, 258, 260, 262, 264, 266, 268, 270]
def A : ℕ := 0x7c2208444088221806008822110440882218060088221104408822180600882211044088221806007c441104410888220881104411044300c0300c0110441104422088220881104411044300c0300c007c2208488088222208808822280a008822280a00882222088088222208808822280a008822280a007c8822088220882208821180405804058040580220882208822088220884058040580405804058007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c4411044109404054011044110444054040540110441104440540405401104411044405404054007c2208520088224052008822405200882240520088224052008822405200882240520088224052007d0840600406004060040600406004060040600406004060040600406004060040600406004060007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c441104410888220881104411044300c0300c0110441104422088220881104411044300c0300c007c2208488088222208808822280a008822280a00882222088088222208808822280a008822280a007c8822088220882208821200802008020080200220882208822088220888020080200802008020007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c441104410a008020011044110448020080200110441104480200802001104411044802008020007c2208600088228020008822802000882280200088228020008822802000882280200088228020007e0080200802008020080200802008020080200802008020080200802008020080200802008020007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c441104410888220881104411044300c0300c0110441104422088220881104411044300c0300c007c2208488088222208808822280a008822280a00882222088088222208808822280a008822280a007c8822088220882208821180405804058040580220882208822088220884058040580405804058007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c4411044109404054011044110444054040540110441104440540405401104411044405404054007c2208520088224052008822405200882240520088224052008822405200882240520088224052007d0840400404004040040400404004040040400404004040040400404004040040400404004040007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c441104410888220881104411044300c0300c0110441104422088220881104411044300c0300c007c2208488088222208808822280a008822280a00882222088088222208808822280a008822280a007c8822088220882208821000000000000000000220882208822088220880000000000000000000007c2208444088221806008822110440882218060088221104408822180600882211044088221806007c4411044108000000011044110440000000000110441104400000000001104411044000000000007c2208400088220000008822000000882200000088220000008822000000882200000088220000007c00000000000000000000000000000000000000000000000000000000000000000000000000000
def D31 : List ℕ := [15, 45, 61, 72, 73, 75, 89, 91, 129, 131, 133, 135, 145, 147, 149, 151, 256, 258, 260, 262, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286]
def D61 : List ℕ := [15, 29, 32, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 75, 91, 131, 135, 147, 151, 258, 262, 266, 270, 274, 278, 282, 286]
def D91 : List ℕ := [15, 27, 45, 61, 64, 65, 67, 72, 73, 74, 75, 80, 81, 82, 83, 88, 89, 90, 91, 133, 135, 149, 151, 260, 262, 268, 270, 276, 278, 284, 286]
def D151 : List ℕ := [15, 23, 45, 61, 73, 75, 89, 91, 128, 129, 130, 131, 133, 134, 135, 144, 145, 146, 147, 148, 149, 150, 151, 256, 266, 268, 270, 280, 282, 284, 286]
def D286 : List ℕ := [15, 30, 45, 61, 73, 75, 89, 91, 129, 131, 133, 135, 145, 147, 149, 151, 256, 258, 260, 262, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286]
def out (s : ℕ) := (G >>> (10*s)) &&& 1023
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

lemma hits {u z : ℕ} (ds : List ℕ) (ok : cyl u z 10 ||| spread C u ds = ones)
    (w : I → Bool) (diff : ∃ i ∈ supp u, w i ≠ word z i) :
    ∃ v ∈ family C, ∀ i ∈ supp u, v i = w i := by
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
  have h : checkAll (fun z => !(L.testBit z) || decide ((supp z).card ≤ 4)) = true := by
    decide +kernel
  have g := byCheck h (mem_range.mp hs)
  simpa [hl] using g


def old (s : ℕ) : Bool := L.testBit s && !s.testBit 4
lemma init : checkAll (fun s => !old s || (D.contains s &&
    ((cyl (1023 ^^^ s) (out s) 10 &&& C) == cyl (1023 ^^^ s) (out s) 10))) = true := by
  decide +kernel

lemma ok {s : ℕ} (lt : s < 1024) (hl : L.testBit s = true) (hn : (4 : I) ∉ supp s) :
    s ∈ D ∧ cyl (1023 ^^^ s) (out s) 10 &&& C = cyl (1023 ^^^ s) (out s) 10 := by
  have z : s.testBit 4 = false := Bool.eq_false_iff.mpr (fun h =>
    hn (mem_supp.mpr h))
  have q := byCheck init lt
  simpa [old,hl,z] using q

lemma legal_old (S : Finset I) (hn : (4 : I) ∉ S) (hl : concept_class_shatters (family C) S)
    (w : I → Bool) (hw : ∀ i, i ∉ S → w i = base S i) : w ∈ family C := by
  have lm := mem_lab.mpr hl
  rw [exact_lab] at lm
  obtain ⟨s,hm,rfl⟩ := mem_image.mp lm
  obtain ⟨hr,hb⟩ := mem_filter.mp hm
  have lt := mem_range.mp hr
  obtain ⟨_,good⟩ := ok lt hb hn
  unfold base at hw
  rw [strong _ lt] at hw
  let T := univ.filter fun i => w i = true
  obtain ⟨n,hlt,he⟩ := supp_surj T
  have e : word n = w := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [← mem_supp,he]
    simp [T]
  have aux : ∀ i : I, word (1023 ^^^ s) i = true → word s i ≠ true := by
    intro i h t
    have bits : ∀ j : I, word 1023 j = true := by decide +kernel
    have bi := bits i
    unfold word at h t bi
    simp [Nat.testBit_xor,bi,t] at h
  have m : (cyl (1023 ^^^ s) (out s) 10).testBit n = true := by
    apply (cyl_spec _ _ hlt).mpr
    rw [e]
    exact fun i h => hw i (fun k => aux i (mem_supp.mp h) (mem_supp.mp k))
  have eq : (cyl (1023 ^^^ s) (out s) 10 &&& C).testBit n = true := by rw [good,m]
  rw [Nat.testBit_and,m,Bool.true_and] at eq
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hlt,eq⟩,e⟩

lemma separated : D.all (fun s => D.all (fun t => s == t ||
    !(((out s ^^^ out t) &&& (s ||| t)) == 0))) = true := by decide +kernel

lemma sep_old (S T : Finset I) (sn : (4 : I) ∉ S) (tn : (4 : I) ∉ T)
    (sc : concept_class_shatters (family C) S) (tc : concept_class_shatters (family C) T)
    (ne : S ≠ T) : ∃ i ∈ S ∪ T, base S i ≠ base T i := by
  have hs := mem_lab.mpr sc
  have ht := mem_lab.mpr tc
  rw [exact_lab] at hs ht
  obtain ⟨s,hks,rfl⟩ := mem_image.mp hs
  obtain ⟨t,hkt,rfl⟩ := mem_image.mp ht
  have sl := mem_range.mp (mem_filter.mp hks).1
  have tl := mem_range.mp (mem_filter.mp hkt).1
  have neq : s ≠ t := fun e => ne (congrArg supp e)
  have z := List.all_eq_true.mp (List.all_eq_true.mp separated s
    (ok sl (mem_filter.mp hks).2 sn).1) t (ok tl (mem_filter.mp hkt).2 tn).1
  have nz : (out s ^^^ out t) &&& (s ||| t) ≠ 0 := by simpa [neq] using z
  by_contra! cl
  apply nz
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.zero_testBit]
  by_cases hk : k < 10
  · let i : I := ⟨k,hk⟩
    by_cases q : s.testBit k = true ∨ t.testBit k = true
    · have hi : i ∈ supp s ∪ supp t :=
        mem_union.mpr (q.imp (fun h => mem_supp.mpr h) (fun h => mem_supp.mpr h))
      have he := cl i hi
      unfold base at he
      rw [strong s sl,strong t tl] at he
      change (out s).testBit k = (out t).testBit k at he
      rw [he]
      simp
    · simp at q
      simp [q]
  have hu : 1024 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ k)
  rw [Nat.testBit_lt_two_pow (sl.trans_le hu),Nat.testBit_lt_two_pow (tl.trans_le hu)]
  simp


variable {f : Finset I → I → Bool}
def Pinned (f : Finset I → I → Bool) : Prop :=
  ∀ T : Finset I, (4 : I) ∉ T → concept_class_shatters (family C) T →
    ∀ j : I, j ≠ 4 → f T j = base T j

lemma force_member (hf : AmpleTight.Good (family C) 4 f) (pin : Pinned f)
    {S : Finset I} (sb : S ⊆ supp 31) (sv : matchAt (supp 31) (f S) (word 16))
    (i : I) (t y z : ℕ) (ds : List ℕ)
    (ht : t < 1024) (tl : L.testBit t = true) (tn : word t 4 = false)
    (ty : supp t ⊆ supp y) (td : (supp t).card ≤ 4)
    (dy : (supp y).card = 4+1) (co : cyl y z 10 ||| spread C y ds = ones)
    (px : word z 4 = false)
    (pred : ∀ j : I, word y j = true → word t j ≠ true → j ≠ 4 →
      word (out t) j = word z j)
    (ib : i ∈ supp 31) (ie : i ≠ 4) (inval : word (out t) i ≠ word 16 i)
    (inc : supp t ⊆ (supp 31).erase i)
    (agr : ∀ j : I, word 31 j = true → j ≠ i → j ≠ 4 →
      word (out t) j = word 16 j) :
    i ∈ S := by
  have tc : concept_class_shatters (family C) (supp t) := by
    apply mem_lab.mp
    rw [exact_lab]
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,tl⟩,rfl⟩
  have pp : ∀ j : I, j ≠ 4 → f (supp t) j = word (out t) j := by
    intro j ne
    have h := pin (supp t) (by simp [tn]) tc j ne
    unfold base at h
    rw [strong _ ht] at h
    exact h
  have ft : f (supp t) 4 = true := by
    by_contra h
    obtain ⟨j,hj,nj,diff⟩ := ample_tight_cube (family C) 4 f hf (supp y) dy (word z)
      (hits ds co) (supp t) ty td
    by_cases e : j = 4
    · subst j
      -- The forbidden row has x = 0.
      exact diff (by rw [px]; exact Bool.eq_false_iff.mpr h)
    exact diff ((pp j e).trans (pred j (mem_supp.mp hj) (fun u => nj (mem_supp.mpr u)) e))
  by_contra isn
  let Q := (supp 31).erase i
  have sub : S ⊆ Q := fun j hj =>
    mem_erase.mpr ⟨fun e => isn (e ▸ hj),sb hj⟩
  have bij := AmpleTight.full_query (C := family C) (f := f) (Y := supp 31)
    (p := word 31) hf (by decide +kernel) (by
      intro T ty ne
      let w : I → Bool := fun j => decide (j ∈ T)
      have eq : AmpleTight.Tr (supp 31) w = T := by
        ext j
        simp only [AmpleTight.Tr,w,mem_filter,decide_eq_true_eq]
        exact and_iff_right_of_imp (fun h => ty h)
      have diff : ∃ j ∈ supp 31, w j ≠ word 31 j := by
        by_contra! h
        exact ne (eq.symm.trans (AmpleTight.tr_eq.mpr h))
      obtain ⟨v,hv,he⟩ := hits (u := 31) (z := 31) D31 (by decide +kernel) w diff
      exact ⟨v,hv,(AmpleTight.tr_eq.mpr he).trans eq⟩)
    (Q := Q) (erase_subset _ _) ⟨i,ib,notMem_erase _ _⟩
  have eqv : (⟨S,mem_powerset.mpr sub⟩ : ↥Q.powerset) =
      ⟨supp t,mem_powerset.mpr inc⟩ := by
    apply bij.1
    funext j
    obtain ⟨ji,jb⟩ := mem_erase.mp j.property
    change f S j.val = f (supp t) j.val
    rw [sv _ jb]
    by_cases e : j.val = 4
    · rw [e,ft]
      rfl
    exact ((pp _ e).trans (agr _ (mem_supp.mp jb) ji e)).symm
  have eq : S = supp t := congrArg Subtype.val eqv
  exact inval ((pp _ ie).symm.trans (eq ▸ sv i ib))

lemma impossible (hf : AmpleTight.Good (family C) 4 f) (pin : Pinned f) : False := by
  have member : word 16 ∈ family C :=
    mem_image_of_mem _ (show 16 ∈ keys C from
      mem_filter.mpr ⟨mem_range.mpr (by decide),by decide +kernel⟩)
  obtain ⟨S,sb,sd,sv⟩ := hf _ member (supp 31)
  have m0 : (0 : I) ∈ S :=
    force_member hf pin sb sv 0 12 61 33 D61
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : (1 : I) ∈ S :=
    force_member hf pin sb sv 1 9 91 66 D91
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m2 : (2 : I) ∈ S :=
    force_member hf pin sb sv 2 3 151 132 D151
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m3 : (3 : I) ∈ S :=
    force_member hf pin sb sv 3 6 286 264 D286
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bs : supp 15 ⊆ S := by
    have e : ∀ j : I, word 15 j = true → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
    intro j hj
    rcases e j (mem_supp.mp hj) with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨j,hj,nj,diff⟩ := ample_tight_cube (family C) 4 f hf (supp 31) (by decide +kernel)
    (word 31) (hits D31 (by decide +kernel)) S sb sd
  have e : ∀ j : I, word 31 j = true → word 15 j ≠ true → word 16 j = word 31 j :=
    by decide +kernel
  exact diff ((sv j hj).trans (e j (mem_supp.mp hj) (fun t => nj (bs (mem_supp.mpr t)))))
end
end AmpleFan

theorem not_ample_projected_root_lift : ¬ (
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) (d : ℕ),
    4 ≤ d → is_ample_class C →
    (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
    (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
    ∀ (x : X) (g : Finset X → X → Bool),
    (∀ S : Finset X, x ∉ S → concept_class_shatters C S →
      ∀ w : X → Bool, (∀ i, i ∉ S → w i = g S i) → w ∈ C) →
    (∀ S T : Finset X, x ∉ S → x ∉ T → concept_class_shatters C S →
      concept_class_shatters C T → S ≠ T → ∃ i ∈ S ∪ T, g S i ≠ g T i) →
    ∃ f : Finset X → X → Bool,
      (∀ S : Finset X, x ∉ S → concept_class_shatters C S →
        ∀ i, i ≠ x → f S i = g S i) ∧
      ∀ v ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
        S ⊆ Y ∧ S.card ≤ d ∧ ∀ i ∈ Y, f S i = v i) := by
  classical
  intro claim
  have ha : is_ample_class (AmpleTen.family AmpleFan.C) :=
    AmpleTen.ample_cert (by decide +kernel) AmpleFan.exact_lab (by decide +kernel)
  have hi : ∃ S : Finset AmpleTen.I,
      concept_class_shatters (AmpleTen.family AmpleFan.C) S ∧ S.card = 4 := by
    refine ⟨AmpleTen.supp 15,AmpleBlock.mem_lab.mp ?_,by decide +kernel⟩
    rw [AmpleFan.exact_lab]
    exact Finset.mem_image_of_mem _ (show 15 ∈ AmpleTen.keys AmpleFan.L from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),by decide +kernel⟩)
  have small : ∀ S, concept_class_shatters (AmpleTen.family AmpleFan.C) S →
      S.card ≤ 4 := by
    intro S hs
    apply AmpleFan.small
    rw [← AmpleFan.exact_lab]
    exact AmpleBlock.mem_lab.mpr hs
  obtain ⟨f,e,hf⟩ := claim _ 4 (by decide) ha hi small 4 AmpleFan.base
    AmpleFan.legal_old AmpleFan.sep_old
  exact AmpleFan.impossible (f := f) hf e
