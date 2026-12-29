import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_omission_repair

Topic: fair_division   Node: 42be9c7206e8

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. Experiments 89620, 89626, 89627 and 89630. Reuse the EF1 shortening characterization and the marriage argument in ef1_common_cut_secretive.

Fix n indexed slots partitioning the items and n arbitrary real valuations. An observer supports a slot if taking it is EF1 against every slot, with one deletion total per comparison. The partition has an EF1 matching if and only if a supporter can be nominated for each slot under this rule. Whenever two slots have the same nominee, one can remove one of the two slots from both the allocation and the comparisons, omit some supporter of either member of the pair, and fill the remaining slots by an EF1 matching of the remaining observers. The omitted supporter may differ from the common nominee.
-/

namespace EfOmit
open Finset EfRestore EfVacant
variable {n m : ℕ} {A : Parts n m} {v : Values n m}
  {i q x y : Fin n}

def Accept (v : Values n m) (A : Parts n m) (i x : Fin n) :=
  ∀ y, Test (v i) (A x) (A y)

/-- Delete slot q, including it in no comparisons, and omit observer i. -/
def Drop (v : Values n m) (A : Parts n m) (i q : Fin n) :=
  ∃ f : Fin n → Fin n, Function.Injective f ∧ f q = i ∧
    ∀ x, x ≠ q → ∀ y, y ≠ q → Test (v (f x)) (A x) (A y)

/-- A comparison can cease to pass when q is restored, but then q itself
is acceptable to this observer. Strict failure is transitive. -/
lemma restore (p : Full A)
    (h : ∀ y, y ≠ q → Test (v i) (A x) (A y)) :
    Accept v A i x ∨ Accept v A i q := by
  by_cases e : Test (v i) (A x) (A q)
  · exact .inl fun y => if he : y = q then he.symm ▸ e else h y he
  right
  have xq : x ≠ q := by
    rintro rfl
    exact e (.inl le_rfl)
  have no := mt (test_iff (u := v i) (EfRestore.apart p xq)).mpr e
  have loss : v i (A x) < v i (A q) := lt_of_not_ge fun k => e (.inl k)
  intro y
  by_cases eq : q = y
  · subst y
    exact .inl le_rfl
  by_cases ex : x = y
  · subst y
    exact .inl loss.le
  apply (test_iff (EfRestore.apart p eq)).mpr
  rcases (test_iff (EfRestore.apart p ex)).mp (h y (Ne.symm eq)) with ⟨Z,d,b⟩|⟨Z,d,b⟩
  · exact .inl ⟨Z,d,b.trans loss.le⟩
  have l : v i Z < v i (A q) := lt_of_not_ge fun k => no (.inr ⟨Z,d,k⟩)
  exact .inr ⟨A q,.inl rfl,b.trans l.le⟩

def Repair (v : Values n m) (A : Parts n m) (x y : Fin n) :=
  ∃ i q, (q = x ∨ q = y) ∧ (Accept v A i x ∨ Accept v A i y) ∧ Drop v A i q

/-- Each slot is nominated by an observer who can take it. Only pairs
with the same nominee require an omission test. -/
def Nominations (v : Values n m) (A : Parts n m) :=
  ∃ c : Fin n → Fin n, (∀ x, Accept v A (c x) x) ∧
    ∀ x y, x ≠ y → c x = c y → Repair v A x y

/-- For a group of slots containing a repeated nomination the reduced
matching injects the whole group into the original set of supporters. -/
lemma matching (p : Full A) (h : Nominations v A) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ x, Accept v A (f x) x := by
  classical
  obtain ⟨c,hc,repair⟩ := h
  let N (x : Fin n) := univ.filter (fun i => Accept v A i x)
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion N).card := by
    have mem {x i} (hx : x ∈ S) (ok : Accept v A i x) : i ∈ S.biUnion N :=
      mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
    by_cases inj : Set.InjOn c (↑S : Set (Fin n))
    · rw [← card_image_iff.mpr inj]
      exact card_le_card (image_subset_iff.mpr fun z hz => mem hz (hc z))
    unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨x,hx,y,hy,same,ne⟩ := inj
    obtain ⟨i,q,hq,hi,f,hf,atq,good⟩ := repair x y ne same
    have qS : q ∈ S := hq.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
    rw [← card_image_of_injective S hf]
    apply card_le_card
    apply image_subset_iff.mpr
    intro z hz
    by_cases ez : z = q
    · rw [ez,atq]
      exact hi.elim (mem hx) (mem hy)
    exact (restore p (v := v) (good z ez)).elim (mem hz) (mem qS)
  obtain ⟨f,hf,ef⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,hf,fun x => (mem_filter.mp (ef x)).2⟩

/-- An omitted observer may have a single slot for which omission fails.
The exceptional slot can depend on the observer. -/
lemma one_exception (cover : ∀ x, ∃ i, Accept v A i x)
    (one : ∀ i x y, x ≠ y → Drop v A i x ∨ Drop v A i y) :
    Nominations v A := by
  choose c hc using cover
  refine ⟨c,hc,fun x y ne _ => ?_⟩
  rcases one (c x) x y ne with d|d
  · exact ⟨c x,x,.inl rfl,.inl (hc x),d⟩
  exact ⟨c x,y,.inr rfl,.inl (hc x),d⟩

end EfOmit

open EfOmit EfRestore in
theorem ef1_omission_repair {n m : ℕ} (v : Values n m) (A : Parts n m) (p : Full A) :
    (∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ x, EfOmit.Accept v A (f x) x) ↔
      EfOmit.Nominations v A := by
  constructor
  · rintro ⟨f,hf,ok⟩
    exact ⟨f,ok,fun _ _ ne eq => (ne (hf eq)).elim⟩
  exact EfOmit.matching p
