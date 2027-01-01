import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleRelativeIntegerProjectionWeights
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_compression_of_isolated_traces

Topic: learning   Node: a148bb21e85f

Provenance: original. Related work: OP-4774, IN-3821. A sufficient test for arXiv:2612.41877 Question 5.2 with arbitrary output words and unshattered messages. Theorem 4.1 there assumes a system of roots supported on full cubes. Uses the interpolation functionals in ample_relative_integer_projection_weights for OP-4584. Experiments 99899 and 99904 distinguish the hypotheses from cube support and from full symmetric-difference separation.

Let C be an ample class of Boolean words on a finite type X with decidable equality. Let M be a family of coordinate subsets of size at most a natural number d. A decoder f sends subsets to arbitrary words. An R-cube through v means every word agreeing with v outside R belongs to C. Suppose first that whenever T is contained in a query Y and adding any position of Y outside T to T gives an unshattered set, for each T-cube through v some A in M between T and Y decodes to a word matching v on Y outside T. Suppose also that for messages A,D in M, any common subset T and i in D outside A, if both outputs agree with the background of the same (T union {i})-cube on their union outside that cube’s directions then their predictions at i differ. Then for every v in C and query Y there is a message in M contained in Y of size at most d whose output agrees with v on Y.
-/

set_option maxHeartbeats 800000
namespace EdgeLift
open Finset AmpleInterp
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {C : Finset (Word X)} {T Y S : Finset X} {B : Finset X → Lin X}
variable {p : Word X} {i : X} {M : Finset (Finset X)} {f : Finset X → Word X}

def Cube (C : Finset (Word X)) (S : Finset X) (v : Word X) :=
  ∀ w : Word X, (∀ j, j ∉ S → w j = v j) → w ∈ C

def Isolated (C : Finset (Word X)) (M : Finset (Finset X)) (f : Finset X → Word X) :=
  ∀ T Y : Finset X, T ⊆ Y → (∀ i ∈ Y, i ∉ T → ¬concept_class_shatters C (insert i T)) →
    ∀ v, Cube C T v → ∃ A ∈ M, T ⊆ A ∧ A ⊆ Y ∧ ∀ j ∈ Y, j ∉ T → f A j = v j

def Apart (C : Finset (Word X)) (M : Finset (Finset X)) (f : Finset X → Word X) :=
  ∀ A ∈ M, ∀ D ∈ M, ∀ T : Finset X, T ⊆ A → T ⊆ D →
    ∀ i ∈ D, i ∉ A → ∀ v, Cube C (insert i T) v →
      (∀ j ∈ A ∪ D, j ∉ insert i T → f A j = v j ∧ f D j = v j) → f A i ≠ f D i

def State (B : Finset X → Lin X) (Y T : Finset X) (p : Word X) :=
  ∃ S, T ⊆ S ∧ B S (flag Y p) ≠ 0

def cut (L : Lin X) (i : X) (b : Bool) : Lin X where
  toFun g := L (fun w => if w i = b then g w else 0)
  map_add' g h := by
    have e : (fun w : Word X => if w i = b then (g+h) w else (0:ℚ)) =
        (fun w => if w i = b then g w else 0) + (fun w => if w i = b then h w else 0) := by
      funext w
      by_cases h : w i = b <;> simp [h]
    rw [e,map_add]
  map_smul' a g := by
    have e : (fun w : Word X => if w i = b then (a • g) w else (0:ℚ)) =
        a • (fun w => if w i = b then g w else (0:ℚ)) := by
      funext w
      by_cases h : w i = b <;> simp [h]
    rw [e,map_smul]
    rfl

lemma on_cut (h : Dual C B) (S : Finset X) (i : X) (b : Bool) :
    onClass C (cut (B S) i b) := by
  intro g hg
  apply (h S).1
  intro w hw
  simp [hg w hw]

lemma cut_mon (L : Lin X) (i : X) (R : Finset X) :
    cut L i false (mon R) = L (mon (insert i R)) := by
  apply congrArg L
  funext w
  simp only [mon,flag,forall_mem_insert]
  split_ifs <;> tauto

lemma cut_zero (h : Dual C B) {R : Finset X} (ne : ¬ S ⊆ insert i R) (b : Bool) :
    cut (B S) i b (mon R) = 0 := by
  have e := dual_zero h ne (fun _ => false)
  cases b with
  | false => rw [cut_mon]; exact e
  | true =>
    have eq : cut (B S) i true (mon R) = B S (mon R - mon (insert i R)) := by
      apply congrArg (B S)
      funext w
      cases hw : w i <;> simp [hw,mon,flag]
    rw [eq,map_sub]
    unfold mon
    rw [dual_zero h (S := S) (T := R)
      (fun e => ne (e.trans (subset_insert i _))) (fun _ => false),e,sub_zero]

lemma project (h : Dual C B) (hi : i ∈ Y) (hit : i ∉ T) (ts : T ⊆ S)
    (hs : B S (flag Y p) ≠ 0) : State B (Y.erase i) T p := by
  let L := cut (B S) i (p i)
  have eq : L (flag (Y.erase i) p) = B S (flag Y p) := by
    apply congrArg (B S)
    funext w
    have iff : (∀ j ∈ Y, w j = p j) ↔ w i = p i ∧ ∀ j ∈ Y.erase i, w j = p j := by
      constructor
      · exact fun e => ⟨e i hi,fun j hj => e j (mem_erase.mp hj).2⟩
      rintro ⟨a,b⟩ j hj
      by_cases h : j = i
      · subst j; exact a
      exact b _ (mem_erase.mpr ⟨h,hj⟩)
    simp only [flag,iff]
    split_ifs <;> tauto
  by_contra bad
  apply hs
  rw [← eq,← dual_expand h (K := L) (on_cut h S i (p i))]
  refine sum_eq_zero (fun R _ => ?_)
  by_cases e : S ⊆ insert i R
  · have tr : T ⊆ R := by
      intro j hj
      rcases mem_insert.mp (e (ts hj)) with rfl|hr
      · contradiction
      exact hr
    have z : B R (flag (Y.erase i) p) = 0 := by
      by_contra ne
      exact bad ⟨R,tr,ne⟩
    exact mul_eq_zero_of_right _ z
  exact mul_eq_zero_of_left (cut_zero h e _) _

lemma higher (h : Dual C B) (st : State B Y T p) (hi : i ∈ Y)
    (hs : concept_class_shatters C (insert i T)) (out : i ∉ T) :
    ∃ S, T ⊆ S ∧ S ≠ T ∧ B S (flag Y p) ≠ 0 := by
  by_contra bad
  have z (R : Finset X) (tr : T ⊆ R) (ne : R ≠ T) : B R (flag Y p) = 0 := by
    by_contra hn
    exact bad ⟨R,tr,ne,hn⟩
  obtain ⟨S,ts,nz⟩ := st
  have eq : S = T := by by_contra ne; exact nz (z S ts ne)
  subst S
  let L := cut (B (insert i T)) i false
  have val : L (flag Y p) = 0 := by
    have hz := z (insert i T) (subset_insert _ _) (by
      intro e
      exact out (e ▸ mem_insert_self i T))
    have eq : L (flag Y p) = B (insert i T) (if p i = false then flag Y p else 0) := by
      apply congrArg (B (insert i T))
      funext w
      by_cases hw : ∀ j ∈ Y, w j = p j
      · by_cases bit : p i = false <;> simp [hw i hi,bit]
      split_ifs <;> simp [flag,hw]
    rw [eq]
    split
    · exact hz
    simp
  have one : L (mon T) = 1 := by
    rw [show L = cut (B (insert i T)) i false from rfl,cut_mon,
      (h _).2.2 _ (mem_labels.mpr hs),if_pos rfl]
  have pair := dual_expand h (K := L) (on_cut h _ _ _) Y p
  rw [sum_eq_single T,one,one_mul,val] at pair
  · exact nz pair
  · intro R _ ne
    by_cases s : T ⊆ R
    · exact mul_eq_zero_of_right _ (z R s ne)
    have no : ¬ insert i T ⊆ insert i R := by
      intro e
      apply s
      intro j hj
      rcases mem_insert.mp (e (mem_insert_of_mem hj)) with rfl|hr
      · contradiction
      exact hr
    exact mul_eq_zero_of_left (cut_zero h no _) _
  simp

lemma support (h : Dual C B) (hs : B S (flag Y p) ≠ 0) (ts : T ⊆ S) :
    ∃ v, Cube C T v ∧ ∀ j ∈ Y, v j = p j := by
  by_contra bad
  apply hs
  rw [← sum_flags (B S)]
  refine sum_eq_zero (fun w _ => ?_)
  split
  · rename_i he
    by_contra nz
    exact bad ⟨w,fun u hu => dual_cube h w nz u (fun j hj => hu j (fun e => hj (ts e))),he⟩
  rfl

lemma fill (h : Dual C B) (iso : Isolated C M f) (apart : Apart C M f)
    (sub : T ⊆ Y) (st : State B Y T p) :
    ∃ A ∈ M, T ⊆ A ∧ A ⊆ Y ∧ ∀ j ∈ Y, j ∉ T → f A j = p j := by
  suffices aux : ∀ n : ℕ, ∀ Y T : Finset X, T ⊆ Y → (Y \ T).card ≤ n →
      State B Y T p → ∃ A ∈ M, T ⊆ A ∧ A ⊆ Y ∧ ∀ j ∈ Y, j ∉ T → f A j = p j from
    aux _ Y T sub le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q R rq size state
    by_cases active : ∃ i ∈ Q, i ∉ R ∧ concept_class_shatters C (insert i R)
    · obtain ⟨a,qa,ra,act⟩ := active
      obtain ⟨U,ru,ne,hu⟩ := higher h state qa act ra
      have uq : U ⊆ Q := by by_contra e; exact hu (dual_zero h e p)
      obtain ⟨i,iu,ir⟩ : ∃ i ∈ U, i ∉ R := by
        by_contra! bad
        exact ne (Subset.antisymm bad ru)
      have iq := uq iu
      have lt := (card_erase_lt_of_mem (mem_sdiff.mpr ⟨iq,ir⟩ : i ∈ Q \ R)).trans_le size
      have ltA : Q.erase i \ R = (Q \ R).erase i := by
        ext j; simp only [mem_erase,mem_sdiff]; tauto
      have ltD : Q \ insert i R = (Q \ R).erase i := by
        ext j; simp only [mem_erase,mem_sdiff,mem_insert]; tauto
      have rqi : R ⊆ Q.erase i := subset_erase.mpr ⟨rq,ir⟩
      have riu := insert_subset_iff.mpr ⟨iu,ru⟩
      obtain ⟨A,ma,ar,aq,fa⟩ := ih _ lt _ _ rqi (le_of_eq (congrArg Finset.card ltA))
        (project h iq ir ru hu)
      obtain ⟨D,md,dr,dq,fd⟩ := ih _ lt Q (insert i R) (insert_subset_iff.mpr ⟨iq,rq⟩)
        (le_of_eq (congrArg Finset.card ltD)) ⟨U,riu,hu⟩
      have aq' := aq.trans (erase_subset _ _)
      have rD := (insert_subset_iff.mp dr).2
      by_cases e : f A i = p i
      · refine ⟨A,ma,ar,aq',?_⟩
        intro j hj out
        by_cases b : j = i
        · exact b.symm ▸ e
        exact fa j (mem_erase.mpr ⟨b,hj⟩) out
      obtain ⟨v,hv,ev⟩ := support h hu riu
      have di : f A i ≠ f D i := by
        apply apart A ma D md R ar rD i (mem_of_subset dr (mem_insert_self _ _))
          (subset_erase.mp aq).2 v hv
        intro j hj out
        have hq := union_subset aq' dq hj
        have ji : j ≠ i := fun g => out (mem_insert.mpr (Or.inl g))
        have jr : j ∉ R := fun g => out (mem_insert_of_mem g)
        exact ⟨(fa j (mem_erase.mpr ⟨ji,hq⟩) jr).trans (ev j hq).symm,
          (fd j hq out).trans (ev j hq).symm⟩
      refine ⟨D,md,rD,dq,?_⟩
      intro j hj out
      by_cases b : j = i
      · subst j
        exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ di e
      exact fd j hj (by simp only [mem_insert]; tauto)
    push Not at active
    obtain ⟨S,rs,hs⟩ := state
    obtain ⟨w,hw,ew⟩ := support h hs rs
    obtain ⟨A,ma,ar,aq,e⟩ := iso R Q rq active w hw
    exact ⟨A,ma,ar,aq,fun j hj out => (e j hj out).trans (ew j hj)⟩

lemma start (h : Dual C B) (hv : p ∈ C) (Y : Finset X) : State B Y ∅ p := by
  by_contra no
  have e := dual_expand h (K := ev p) (fun g hg => hg p hv) Y p
  have z : ∀ S, B S (flag Y p) = 0 := by
    intro S
    by_contra ne
    exact no ⟨S,empty_subset _,ne⟩
  simp [z,ev,flag] at e

end
end EdgeLift

theorem ample_compression_of_isolated_traces {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (ha : is_ample_class C)
    (d : ℕ) (M : Finset (Finset X)) (f : Finset X → X → Bool)
    (size : ∀ S ∈ M, S.card ≤ d)
    (isolated : ∀ T Y : Finset X, T ⊆ Y →
      (∀ i ∈ Y, i ∉ T → ¬concept_class_shatters C (insert i T)) →
      ∀ v : X → Bool, (∀ w : X → Bool, (∀ j, j ∉ T → w j = v j) → w ∈ C) →
        ∃ A ∈ M, T ⊆ A ∧ A ⊆ Y ∧ ∀ j ∈ Y, j ∉ T → f A j = v j)
    (apart : ∀ A ∈ M, ∀ D ∈ M, ∀ T : Finset X, T ⊆ A → T ⊆ D →
      ∀ i ∈ D, i ∉ A → ∀ v : X → Bool,
        (∀ w : X → Bool, (∀ j, j ∉ insert i T → w j = v j) → w ∈ C) →
        (∀ j ∈ A ∪ D, j ∉ insert i T → f A j = v j ∧ f D j = v j) → f A i ≠ f D i) :
    ∀ v ∈ C, ∀ Y : Finset X, ∃ S ∈ M, S ⊆ Y ∧ S.card ≤ d ∧ ∀ j ∈ Y, f S j = v j := by
  classical
  obtain ⟨B,h⟩ := AmpleInterp.dual_exists ha
  intro v hv Y
  obtain ⟨S,ms,_,sy,sv⟩ := EdgeLift.fill h (M := M) (f := f) isolated apart
    (Finset.empty_subset Y) (EdgeLift.start h hv Y)
  exact ⟨S,ms,sy,size S ms,fun j hj => sv j hj (Finset.notMem_empty j)⟩
