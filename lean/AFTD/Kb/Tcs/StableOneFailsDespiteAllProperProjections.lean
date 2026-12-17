import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableOneIffRootOfWeightTwo
import AFTD.Kb.Tcs.StableCompressionTwoSmallDomainMaximum
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.Tcs.F

/-!
# stable_one_fails_despite_all_proper_projections

Topic: learning   Node: 30847e99eec3

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Test the weight-two characterization on the zero word together with the edges of a four-cycle, and on the zero word together with the three edges and the two endpoint singletons of a four-vertex path. Every coordinate deletion has a root. Use explicit teaching assignments on the full domain.

On four axes there are classes of sizes five and six with projected no-clash teaching budget one and a stable learner of size one on every proper coordinate projection, but no stable learner of size one on the entire class. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace ThinExamples
open ThinStar
abbrev Axis := Fin 4
abbrev Word := Axis → Bool
variable {n : ℕ}

abbrev DJoint (r : Fin n → Word) (x y : Axis) := ∃ i,r i x=true ∧ r i y=true
abbrev DCross (r : Fin n → Word) (x y z : Axis) :=
  ∃ i,r i x=false ∧ r i y=true ∧ r i z=false
abbrev DBranch (r : Fin n → Word) (x y : Axis) :=
  DJoint r x y ∧ ∃ i,r i x=false ∧ r i y=true
abbrev DRoot (r : Fin n → Word) (x : Axis) :=
  (∀ y z,DJoint r y z → DCross r x y z → DCross r x z y → False) ∧
  (∀ y z,DBranch r x y → DBranch r x z → y=z)
abbrev DThin (r : Fin n → Word) :=
  ∀ i a b c, r i a=true → r i b=true → r i c=true → a=b ∨ a=c ∨ b=c

lemma root (r : Fin n → Word) (x : Axis) : Root (Set.range r) x ↔ DRoot r x := by
  simp only [Root,Branch,Joint,Cross,DRoot,DBranch,DJoint,DCross,Set.exists_range_iff]
def clear (r : Fin n → Word) (q : Axis) (i : Fin n) (x : Axis) :=
  if x=q then false else r i x
abbrev Check (r : Fin n → Word) (t : Fin n → Axis) :=
  DThin r ∧ (∀ x,¬DRoot r x) ∧
    (∀ q,∃ x,DRoot (clear r q) x) ∧
    ∀ i j,i≠j → r i (t i)≠r j (t i) ∨ r i (t j)≠r j (t j)

def exampleAt (n : ℕ) :=
  ∃ H : Set Word, H.ncard=n ∧ has_trace_no_clash_teaching H 1 ∧
    (∀ U : Finset Axis, U≠univ → has_stable_sample_compression (U.restrict '' H) 1) ∧
    ¬has_stable_sample_compression H 1

lemma certify (r : Fin n → Word) (t : Fin n → Axis) (z : ∃ i,r i=(fun _ => false))
    (h : Check r t) : exampleAt n := by
  classical
  obtain ⟨thin,bad,good,sep⟩ := h
  have inj : Function.Injective r := by
    intro i j e
    by_contra d
    exact (sep i j d).elim (fun l => l (congrFun e _)) (fun l => l (congrFun e _))
  have l : Thin (Set.range r) := by
    rintro _ ⟨i,rfl⟩
    exact thin i
  have minor (U : Finset Axis) (e : U≠univ) :
      has_stable_sample_compression (U.restrict '' Set.range r) 1 := by
    obtain ⟨q,m⟩ : ∃ q,q∉U := by
      by_contra! k
      exact e (eq_univ_of_forall k)
    obtain ⟨x,p⟩ := good q
    have a : Thin (Set.range (clear r q)) := by
      rintro _ ⟨i,rfl⟩ u v w s j k
      have b (y : Axis) (c : clear r q i y=true) : r i y=true := by
        by_cases d : y=q
        · simp [clear,d] at c
        simpa [clear,d] using c
      exact thin i _ _ _ (b _ s) (b _ j) (b _ k)
    have stable := suff a ((root _ _).mpr p) univ (fun _ _ _ _ => mem_univ _)
    refine SevenRows.pullback stable (fun y : U => y.val) _ ?_
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    refine ⟨_,⟨i,rfl⟩,?_⟩
    funext y
    have d : y.val≠q := fun h => m (h ▸ y.property)
    change clear r q i y.val=r i y.val
    simp [clear,d]
  refine ⟨Set.range r,?_,?_,minor,?_⟩
  · rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  · intro U
    by_cases e : U=univ
    · subst U
      let F := (univ : Finset Axis)
      let emb : Axis → F := fun x => ⟨x,mem_univ _⟩
      obtain ⟨i₀,_⟩ := z
      letI : Nonempty (Fin n) := ⟨i₀⟩
      let idx := fun g : F → Bool => Function.invFun r (fun i => g (emb i))
      have recover (i : Fin n) : idx ((univ : Finset Axis).restrict (r i)) = i :=
        Function.leftInverse_invFun inj i
      refine ⟨fun g => {emb (t (idx g))},by simp,?_⟩
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩ ne
      simp only [recover]
      rcases sep i j (by rintro rfl; exact ne rfl) with d|d
      · exact ⟨emb (t i),Or.inl (mem_singleton_self _),d⟩
      exact ⟨emb (t j),Or.inr (mem_singleton_self _),d⟩
    let R := U.restrict '' Set.range r
    let W := (univ : Finset U)
    let f : (U → Bool) → (W → Bool) := W.restrict
    obtain ⟨T,q,a⟩ := trace_no_clash_teaching_of_stable_compression R _ (minor U e) W
    have m (g : U → Bool) (hg : g∈R) : f g ∈ W.restrict '' R := ⟨g,hg,rfl⟩
    refine ⟨fun g => (T (f g)).image Subtype.val,fun g h => card_image_le.trans (q _ (m _ h)),?_⟩
    intro g hg h hh ne
    have j : f g ≠ f h := fun he => ne (funext fun i => congrFun he ⟨i,mem_univ _⟩)
    obtain ⟨i,u,v⟩ := a _ (m _ hg) _ (m _ hh) j
    exact ⟨i.val,u.imp (mem_image_of_mem _) (mem_image_of_mem _),v⟩
  intro st
  obtain ⟨x,p⟩ := necessary l z st
  exact bad x ((root _ _).mp p)

def square (i : Fin 5) (x : Axis) := (![0,3,5,10,12] i : ℕ).testBit x.val
def chain (i : Fin 6) (x : Axis) := (![0,1,3,6,8,12] i : ℕ).testBit x.val
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
lemma sq : Check square ![0,3,1,1,3] := by
  unfold Check DThin DRoot DBranch DCross DJoint
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
lemma ch : Check chain ![3,0,1,2,2,3] := by
  unfold Check DThin DRoot DBranch DCross DJoint
  decide +kernel
end ThinExamples

open ThinExamples in

theorem stable_one_fails_despite_all_proper_projections :
    ∀ n ∈ ({5,6} : Finset ℕ), ∃ H : Set (Fin 4 → Bool),
      H.ncard=n ∧ has_trace_no_clash_teaching H 1 ∧
      (∀ U : Finset (Fin 4), U≠univ → has_stable_sample_compression (U.restrict '' H) 1) ∧
      ¬has_stable_sample_compression H 1 := by
  intro n h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact certify _ _ ⟨0,by funext x;fin_cases x <;> rfl⟩ sq
  exact certify _ _ ⟨0,by funext x;fin_cases x <;> rfl⟩ ch
