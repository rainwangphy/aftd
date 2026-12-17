import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression

/-!
# trace_no_clash_teaching_five_attains_twenty_five

Topic: learning   Node: e4c28ecbf543

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Check a table of 25 words and marked pairs by kernel reduction. Every smaller projection has at most four coordinates and admits a size-two stable learner. Related extremal question in arXiv:2205.02792 Open Problem 2.

There is a class of 25 distinct binary words on five coordinates admitting projected no-clash teaching with budget two. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments.
-/

open Finset
namespace TeachTwentyFive
def rows : Fin 25 → Fin 5 → Bool := ![
  ![false, false, false, false, false],
  ![true, false, false, false, false],
  ![false, true, false, false, false],
  ![false, false, true, false, false],
  ![false, true, true, false, false],
  ![true, true, true, false, false],
  ![true, false, false, true, false],
  ![false, true, false, true, false],
  ![true, true, false, true, false],
  ![false, false, true, true, false],
  ![true, false, true, true, false],
  ![false, true, true, true, false],
  ![true, true, true, true, false],
  ![false, false, false, false, true],
  ![false, true, false, false, true],
  ![true, true, false, false, true],
  ![false, false, true, false, true],
  ![false, true, true, false, true],
  ![true, true, true, false, true],
  ![false, false, false, true, true],
  ![true, false, false, true, true],
  ![false, true, false, true, true],
  ![true, true, false, true, true],
  ![false, false, true, true, true],
  ![true, false, true, true, true]]
def first : Fin 25 → Fin 5 := ![2, 0, 1, 1, 2, 0, 1, 3, 0, 0, 1, 2, 0, 2, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3]
def second : Fin 25 → Fin 5 := ![4, 1, 4, 3, 4, 4, 3, 4, 2, 1, 2, 3, 3, 3, 3, 3, 4, 2, 2, 2, 4, 1, 4, 4, 4]

def tests (i : Fin 25) : Finset (Fin 5) := {first i,second i}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma cert : ∀ i j : Fin 25, i ≠ j →
    rows i (first i) ≠ rows j (first i) ∨ rows i (second i) ≠ rows j (second i) ∨
    rows i (first j) ≠ rows j (first j) ∨ rows i (second j) ≠ rows j (second j) := by
  decide +kernel

lemma sep (i j : Fin 25) (h : i≠j) :
    ∃ x, (x∈tests i ∨ x∈tests j) ∧ rows i x ≠ rows j x := by
  rcases cert i j h with q|q|q|q
  · exact ⟨first i,by simp [tests],q⟩
  · exact ⟨second i,by simp [tests],q⟩
  · exact ⟨first j,by simp [tests],q⟩
  · exact ⟨second j,by simp [tests],q⟩

lemma inj : Function.Injective rows := by
  intro i j eq
  by_contra ne
  obtain ⟨x,_,u⟩ := sep i j ne
  exact u (congrFun eq x)
end TeachTwentyFive

open TeachTwentyFive

theorem trace_no_clash_teaching_five_attains_twenty_five :
    ∃ H : Set (Fin 5 → Bool), H.ncard = 25 ∧ has_trace_no_clash_teaching H 2 := by
  classical
  refine ⟨Set.range rows,?_,?_⟩
  · rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  intro U
  by_cases e : U = univ
  · subst U
    let F := (univ : Finset (Fin 5))
    let emb : Fin 5 → F := fun x => ⟨x,mem_univ _⟩
    let recov := Function.invFun rows
    let idx := fun g : F → Bool => recov (fun i => g (emb i))
    have recover (i : Fin 25) : idx (F.restrict (rows i)) = i :=
      Function.leftInverse_invFun inj i
    refine ⟨fun g => (tests (idx g)).image emb,?_,?_⟩
    · intro g _
      exact card_image_le.trans (by
        unfold tests
        exact (card_insert_le _ _).trans (by simp))
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩ ne
    obtain ⟨x,m,b⟩ := sep i j (by rintro rfl; exact ne rfl)
    refine ⟨emb x,?_,b⟩
    change emb x ∈ (tests (idx (F.restrict (rows i)))).image emb ∨ emb x ∈ (tests (idx (F.restrict (rows j)))).image emb
    rw [recover,recover]
    exact m.imp (mem_image_of_mem _) (mem_image_of_mem _)
  have n : Fintype.card U ≤ 2*2 := by
    rw [Fintype.card_coe]
    have h := card_lt_card (ssubset_univ_iff.mpr e)
    simp at h; omega
  let R := U.restrict '' Set.range rows
  have st := stable_compression_of_domain_card_le_two_mul R 2 n
  let W := (univ : Finset U)
  let f : (U → Bool) → (W → Bool) := W.restrict
  obtain ⟨T,q,a⟩ := trace_no_clash_teaching_of_stable_compression R _ st W
  have m (g : U → Bool) (hg : g∈R) : f g ∈ W.restrict '' R := ⟨g,hg,rfl⟩
  refine ⟨fun g => (T (f g)).image Subtype.val,fun g h => card_image_le.trans (q _ (m _ h)),?_⟩
  intro g hg h hh ne
  have r : f g ≠ f h := fun he => ne (funext fun i => congrFun he ⟨i,mem_univ _⟩)
  obtain ⟨i,u,v⟩ := a _ (m _ hg) _ (m _ hh) r
  exact ⟨i.val,u.imp (mem_image_of_mem _) (mem_image_of_mem _),v⟩
