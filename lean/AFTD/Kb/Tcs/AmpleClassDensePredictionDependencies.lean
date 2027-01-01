import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleSuffixProjectionCertificate
import AFTD.Kb.Tcs.AmpleSuffixBlockCompression
import AFTD.Kb.Tcs.AmpleSuffixCopyConflict
import AFTD.Kb.Tcs.AmpleSaturatedQueryLocality
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.AmpleRelativeIntegerProjectionWeights

/-!
# ample_class_dense_prediction_dependencies

Topic: learning   Node: 2fd2ef2753d2

Provenance: original. Related work: OP-4774, IN-3821. AFTD construction for the compression alternative of arXiv:2612.41877 Question 5.2. The fixed last coordinate strategy is motivated by the recursive construction for maximum classes in arXiv:1812.02099 Section 5. The switch uses the implication paths from OP-4584 on two branches meeting on a spanning tree. Experiments 99997, 100019, 100054, 100055.

For every prime p at least 23 there is a finite type X of size 529 times p with decidable equality and an ample Boolean class on X of VC dimension exactly four admitting a proper unlabeled decoder of size four on every query. Consider any decoder from subsets of X to arbitrary Boolean words, required to cover every realized trace by a subset of the query of size at most four only on queries with as many realized traces as such subsets. For each position u there is a set of p other positions v such that for every v in the set some three-element message omitting u and v changes its prediction at v when u is added. The message may depend on v.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

set_option maxHeartbeats 600000
namespace SuffixIncidence
open Finset AmpleBlock SuffixUnion TightFace SatTrace
open scoped Classical
noncomputable section

abbrev BlockSpace (p : ℕ) := ZMod 23 × ZMod 23 × ZMod p
variable {K : Type} [Fintype K] [DecidableEq K] {p : ℕ} [Fact p.Prime]

def num (q : ℕ) (i : K) : ZMod q := ((Fintype.equivFin K i).val : ℕ)
lemma injNum {q : ℕ} (k : Fintype.card K ≤ q) : Function.Injective (num q : K → ZMod q) := by
  intro i j h
  apply (Fintype.equivFin K).injective
  apply Fin.ext
  have e := congrArg ZMod.val h
  simpa only [num,ZMod.val_natCast_of_lt ((Fintype.equivFin K i).isLt.trans_le k),
    ZMod.val_natCast_of_lt ((Fintype.equivFin K j).isLt.trans_le k)] using e

def code (j : ZMod p) (i : K) : SuffixIncidence.BlockSpace p := (num 23 i,(num 23 i)^2,j * num p i)
def block (k : K) (h : Fintype.card K ≤ 23) (v : SuffixIncidence.BlockSpace p × ZMod p) : K ↪ SuffixIncidence.BlockSpace p where
  toFun a := v.1 - code v.2 k + code v.2 a
  inj' := by
    intro a b e
    exact injNum h (congrArg Prod.fst (add_left_cancel e))

lemma center (k : K) (h : Fintype.card K ≤ 23) (x : SuffixIncidence.BlockSpace p) (j : ZMod p) :
    block k h (x,j) k = x := sub_add_cancel x (code j k)

lemma pair {a b c d : ZMod 23} (ne : a ≠ b)
    (e : a - b = c - d) (f : a^2 - b^2 = c^2 - d^2) : a = c ∧ b = d := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have g : a+b = c+d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [← sq_sub_sq,e,← sq_sub_sq]
    exact f
  have ac : a = c := by
    apply mul_left_cancel₀ (show (2 : ZMod 23) ≠ 0 by decide)
    linear_combination e + g
  exact ⟨ac,add_left_cancel (ac ▸ g : c+b = c+d)⟩

lemma linear (k : K) (h : Fintype.card K ≤ 23) (hp : Fintype.card K ≤ p) :
    Linear (block (p := p) k h) := by
  rintro ⟨x,j⟩ ⟨y,l⟩ ne a b c d ac bd
  by_contra ab
  apply ne
  have diff : code j a - code j b = code l c - code l d := by
    have eq := congrArg₂ (· - ·) ac bd
    change x - code j k + code j a - (x - code j k + code j b) =
      y - code l k + code l c - (y - code l k + code l d) at eq
    simpa only [add_sub_add_left_eq_sub] using eq
  have acbd := pair (fun e => ab (injNum h e))
    (congrArg Prod.fst diff) (congrArg (fun t => t.2.1) diff)
  have eq1 := injNum h acbd.1
  have eq2 := injNum h acbd.2
  subst c d
  have same : j = l := by
    have eq : j * num p a - j * num p b = l * num p a - l * num p b :=
      congrArg (fun t => t.2.2) diff
    rw [← mul_sub,← mul_sub] at eq
    exact mul_right_cancel₀ (sub_ne_zero.mpr (fun e => ab (injNum hp e))) eq
  subst l
  change x - code j k + code j a = y - code j k + code j a at ac
  rw [sub_left_inj.mp (add_right_cancel ac)]

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [Nonempty J]
    {e : J → K ↪ X} {C : Finset (W K)} {c : W K} {d : ℕ}

def trace (b : K ↪ X) (c : W K) (f : Finset X → W X) (S : Finset K) (i : K) :=
  xor (f (S.map b) (b i)) (c i)

lemma restrict (he : Linear e) (ha : is_ample_class C) (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    (bd : ∀ T, concept_class_shatters C T → T.card ≤ d) (j : J) {f : Finset X → W X}
    (h : TightFace.Code (blocks e C c) d f) : TightFace.Code C d (trace (e j) c f) := by
  intro Y hy w hw
  have h' : sat (blocks e C c) d (Y.map (e j)) := by
    unfold sat
    rw [SatTrace.card (ample he ha hc hf)]
    congr 1
    ext S
    simp only [mem_filter,msg,mem_powerset,mem_lab]
    constructor
    · exact fun v => ⟨v.2,bound he hc hf bd S v.1⟩
    rintro ⟨s,k⟩
    refine ⟨?_,s⟩
    obtain ⟨U,uy,rfl⟩ := subset_map_iff.mp s
    have m : U ∈ (lab C).filter (· ⊆ Y) := by
      rw [lab_eq ha bd hy]
      exact mem_filter.mpr ⟨mem_powerset.mpr uy, by simpa using k⟩
    exact shat_map e c j (mem_lab.mp (mem_filter.mp m).1)
  obtain ⟨v,hv,m⟩ := realize e c j w hw
  obtain ⟨S,s,k,g⟩ := h _ h' v hv
  obtain ⟨U,uy,rfl⟩ := subset_map_iff.mp s
  refine ⟨U,uy,by simpa using k,?_⟩
  intro i hi
  rw [trace,g _ (mem_map_of_mem _ hi),m]

end
end SuffixIncidence

set_option maxHeartbeats 1400000
namespace SuffixEnd
open Finset TightFace AmpleBlock SuffixMatrix SuffixIncidence SuffixUnion
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]
lemma size : Fintype.card K ≤ 23 := by simp [K,AmpleTen.I]
def E (p : ℕ) [Fact p.Prime] := block (p := p) x size
def family (p : ℕ) [Fact p.Prime] := blocks (E p) exampleC SuffixMatrix.center
lemma lines (hp : 23 ≤ p) : Linear (E p) := linear x size (size.trans hp)
lemma basePoint (u : SuffixIncidence.BlockSpace p) (j : ZMod p) : E p (u,j) x = u :=
  SuffixIncidence.center x size u j
lemma change_one (no : ∀ f, TightFace.Code exampleC 4 f → Copy f → False)
    (hp : 23 ≤ p) {f : Finset (SuffixIncidence.BlockSpace p) → W (SuffixIncidence.BlockSpace p)}
    (ok : TightFace.Code (family p) 4 f) (u : SuffixIncidence.BlockSpace p) (j : ZMod p) :
    ∃ a : K, a ≠ x ∧ ∃ S : Finset (SuffixIncidence.BlockSpace p), S.card = 3 ∧ u ∉ S ∧
      E p (u,j) a ∉ S ∧ f (insert u S) (E p (u,j) a) ≠ f S (E p (u,j) a) := by
  by_contra bad
  apply no _ (SuffixIncidence.restrict (lines hp) valid_example.1 central neighbor
    valid_example.2 (u,j) ok)
  intro S hs out i ix mi
  have p1 : u ∉ S.map (E p (u,j)) := by
    intro h
    exact out ((mem_map' _).mp (show E p (u,j) x ∈ S.map (E p (u,j)) by rw [basePoint]; exact h))
  have eq : f (insert u (S.map (E p (u,j)))) (E p (u,j) i) =
      f (S.map (E p (u,j))) (E p (u,j) i) := by
    by_contra ne
    exact bad ⟨i,ix,_,by rw [card_map,hs],p1,fun h => mi ((mem_map' _).mp h),ne⟩
  simp only [SuffixIncidence.trace,map_insert,basePoint,eq]

lemma many (no : ∀ f, TightFace.Code exampleC 4 f → Copy f → False) (hp : 23 ≤ p)
    {f : Finset (SuffixIncidence.BlockSpace p) → W (SuffixIncidence.BlockSpace p)} (ok : TightFace.Code (family p) 4 f) (u : SuffixIncidence.BlockSpace p) :
    ∃ B : Finset (SuffixIncidence.BlockSpace p), B.card = p ∧ u ∉ B ∧
      ∀ v ∈ B, ∃ S : Finset (SuffixIncidence.BlockSpace p), S.card = 3 ∧ u ∉ S ∧ v ∉ S ∧
        f (insert u S) v ≠ f S v := by
  choose a ne h using change_one no hp ok u
  let g := fun j => E p (u,j) (a j)
  have out (j) : g j ≠ u := fun e =>
    ne j ((E p (u,j)).injective (e.trans (basePoint u j).symm))
  have inj : Function.Injective g := by
    intro j k e
    by_contra n
    have pair : (u,j) ≠ (u,k) := fun t => n (congrArg Prod.snd t)
    exact ne j (lines hp _ _ pair _ _ _ _ e ((basePoint u j).trans (basePoint u k).symm))
  refine ⟨univ.image g,by rw [card_image_of_injective _ inj,card_univ,ZMod.card],?_,?_⟩
  · intro t
    obtain ⟨j,_,e⟩ := mem_image.mp t
    exact out j e
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact h j

end
end SuffixEnd

theorem ample_class_dense_prediction_dependencies (p : ℕ) [Fact p.Prime] (hp : 23 ≤ p) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (C : Finset (X → Bool)),
      Fintype.card X = 529 * p ∧ is_ample_class C ∧
      (∃ S, concept_class_shatters C S ∧ S.card = 4) ∧
      (∀ S, concept_class_shatters C S → S.card ≤ 4) ∧
      (∃ g : Finset X → X → Bool, (∀ S, g S ∈ C) ∧
        ∀ w ∈ C, ∀ Y : Finset X, ∃ S : Finset X,
          S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, g S i = w i) ∧
      ∀ f : Finset X → X → Bool,
        (∀ Y : Finset X, (C.image (fun w => fun i : Y => w i.val)).card =
          (Y.powerset.filter (fun S => S.card ≤ 4)).card →
          ∀ w ∈ C, ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, f S i = w i) →
        ∀ u : X, ∃ B : Finset X, B.card = p ∧ u ∉ B ∧
          ∀ v ∈ B, ∃ S : Finset X, S.card = 3 ∧ u ∉ S ∧ v ∉ S ∧
            f (insert u S) v ≠ f S v := by
  classical
  refine ⟨SuffixIncidence.BlockSpace p,inferInstance,inferInstance,SuffixEnd.family p,?_,
    SuffixUnion.ample (SuffixEnd.lines hp) SuffixMatrix.valid_example.1
      SuffixMatrix.central SuffixMatrix.neighbor,
    SuffixUnion.attain (SuffixEnd.E p) SuffixMatrix.center SuffixMatrix.high,
    SuffixUnion.bound (SuffixEnd.lines hp) SuffixMatrix.central
      SuffixMatrix.neighbor SuffixMatrix.valid_example.2,
    ample_suffix_block_compression (SuffixEnd.lines hp),?_⟩
  · simp [SuffixIncidence.BlockSpace,ZMod.card,← Nat.mul_assoc]
  intro f hf u
  exact SuffixEnd.many (fun f h c => ample_suffix_copy_conflict f h c) hp (f := f) hf u
