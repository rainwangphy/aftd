import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotEfxTerminalTwoWinnerReserve
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy

/-!
# efx_joint_vacancy_price_gap

Topic: fair_division   Node: 135730c5e6b0

Provenance: original. Related work: OP-7, IN-3824. Experiments 99159, 99160, 99165, 99166 and 99261. The last instance also permits a deletion on the second side. Compare arXiv:2612.45371 Definition 5 and Lemma D.5, which works under the four-agent counterexample assumption. This is a gap in the unconditional comparison of the two values for more agents. The old five seats use the certificate in not_efx_terminal_two_winner_reserve.

For every real ε > 0 there exist strictly positive real item values u for eight agents on seventeen goods, for which each agent's additive valuation is injective on all bundles. The specific complete assignment EfxVacancyGap.solution is EFX. EfxVacancyGap.P = {12,9} and EfxVacancyGap.Q = {13,14,16} are jointly vacant for row 7 in the sense of efx_joint_vacancy, and row 7 values both P and the set Q with good 16 removed strictly above 3. Yet every S satisfying efx_vacancy u 7 S has value at most 2+ε to row 7. A vacancy is the slot of agent 7 when all other seven agents are seated and pass EFX. Joint vacancy leaves row 7 and one more row unseated in a partition and requires all six seated helpers to pass EFX.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
namespace EfxVacancyGap
open Finset TwoReserve
abbrev Bag := Finset (Fin 17)
abbrev Plan := (Fin 17) → (Fin 8)
def home (i : (Fin 6)) : (Fin 8) := ⟨i.val, by omega⟩
def liftG (t : (Fin 17)) (g : (Fin 14)) : (Fin 17) :=
  if g = 9 ∧ t = 9 then 14 else ⟨g.val, by omega⟩
def tag (z : (Fin 17)) : Prop := z = 12 ∨ z = 13
def twin (t : (Fin 17)) : Prop := t = 9 ∨ t = 14
instance (z : (Fin 17)) : Decidable (tag z) := by unfold tag; infer_instance
instance (t : (Fin 17)) : Decidable (twin t) := by unfold twin; infer_instance
def w (i : (Fin 8)) (g : (Fin 17)) : ℕ :=
  if h : i.val < 5 then
    let j : (Fin 6) := ⟨i.val,by omega⟩
    if g = 12 then 4 * val j (old j) - 1 else
    if g = 13 then 4 * val j (old j) - 4 * row j 9 - 1 else
    if g = 15 ∨ g = 16 then 1 else 4 * row j (if hg : g.val < 14 then ⟨g.val,hg⟩ else 9)
  else if g = 15 then 200 else if g = 12 then 40 else if g = 13 then 55 else if g = 9 then 20 else 1
def V (i : (Fin 8)) (A : Bag) : ℕ := ∑ x ∈ A, w i x
def cost (g : (Fin 17)) : ℕ := if tag g then 2 else if twin g then 1 else 0
def price (A : Bag) := ∑ g ∈ A, cost g
def P : Bag := {12,9}
def Q : Bag := {13,14,16}
def pair : Plan := ![1,0,0,0,2,2,2,3,3,7,5,4,7,6,6,5,6]
def solution : Plan := ![1,2,2,1,4,1,0,3,4,1,0,0,6,7,0,5,1]
def legal (σ : Plan) : Prop :=
  ∀ i : (Fin 8), i ≠ 7 → ∀ j : (Fin 8), ∀ g ∈ bundle_of σ j,
    V i ((bundle_of σ j).erase g) ≤ V i (bundle_of σ i)

lemma mem {σ : Plan} {x : (Fin 17)} {i : (Fin 8)} : x ∈ bundle_of σ i ↔ σ x = i := by
  simp [bundle_of]

lemma weak {i : (Fin 8)} {A B : Bag} (s : A ⊆ B) : V i A ≤ V i B :=
  sum_le_sum_of_subset s

lemma lower {σ : Plan} (a : legal σ) (i : (Fin 8)) (ne : i ≠ 7)
    {x y : (Fin 17)} (e : σ x = σ y) (d : x ≠ y) : w i x ≤ V i (bundle_of σ i) := by
  have s : ({x} : Bag) ⊆ (bundle_of σ (σ y)).erase y :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨d,mem.mpr e⟩)
  simpa [V] using (weak s).trans (a i ne (σ y) y (mem.mpr rfl))

lemma keyAlone {σ : Plan} (a : legal σ) {x : (Fin 17)} (d : x ≠ 15) : σ x ≠ σ 15 := by
  intro e
  have find : ∃ i : (Fin 8), (i = 5 ∨ i = 6) ∧ σ 15 ≠ i := by
    by_cases h : σ 15 = 5
    · exact ⟨6,.inr rfl,by rw [h]; decide⟩
    exact ⟨5,.inl rfl,h⟩
  obtain ⟨i,h,hi⟩ := find
  have small : V i (univ.erase 15) < w i 15 := by rcases h with rfl|rfl <;> decide +kernel
  have s : bundle_of σ i ⊆ univ.erase 15 := fun g hg => mem_erase.mpr
    ⟨fun p => hi (p ▸ mem.mp hg),mem_univ _⟩
  exact small.not_ge ((lower a i (by rcases h with rfl|rfl <;> decide)
    e.symm d.symm).trans (weak s))

lemma aux {σ : Plan} (a : legal σ) {z t : (Fin 17)} (hz : tag z) (ht : twin t)
    (p : σ z = 7) (q : σ t = 7) {i : (Fin 8)} (h : i = 5 ∨ i = 6)
    (n : σ 15 ≠ i) : σ 12 = i ∨ σ 13 = i := by
  by_contra! miss
  have s : bundle_of σ i ⊆ univ \ ({12,13,15} : Bag) := by
    intro g hg
    have m := mem.mp hg
    simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  have small : V i (univ \ ({12,13,15} : Bag)) < w i z := by
    rcases h with rfl|rfl <;> rcases hz with rfl|rfl <;> decide +kernel
  have ne : z ≠ t := by rcases hz with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
  exact small.not_ge ((lower a i (by rcases h with rfl|rfl <;> decide)
    (p.trans q.symm) ne).trans (weak s))

lemma splitKeys {σ : Plan} (a : legal σ) {z t : (Fin 17)} (hz : tag z) (ht : twin t)
    (p : σ z = 7) (q : σ t = 7) :
    ∃ i : (Fin 8), (i = 5 ∨ i = 6) ∧ (σ 15 = 5 ∨ σ 15 = 6) ∧ σ 15 ≠ i ∧
      ((σ 12 = 7 ∧ σ 13 = i) ∨ (σ 13 = 7 ∧ σ 12 = i)) := by
  have h₅ := aux a hz ht p q (i := 5) (.inl rfl)
  have h₆ := aux a hz ht p q (i := 6) (.inr rfl)
  unfold tag at hz
  by_cases e : σ 15 = 5
  · refine ⟨6,.inr rfl,.inl e,by omega,?_⟩
    have j := h₆ (by omega)
    grind
  have j := h₅ e
  have k : σ 15 = 6 := by
    by_contra l
    have r := h₆ l
    grind
  exact ⟨5,.inl rfl,.inr k,e,by grind⟩

def pull (t : (Fin 17)) (σ : Plan) : T := fun i =>
  if i = 5 then old 5 else univ.filter fun g => g.val < 12 ∧ σ (liftG t g) = home i

lemma back {t : (Fin 17)} {σ : Plan} {i : (Fin 6)} (n : i ≠ 5) {g : (Fin 14)} :
    g ∈ pull t σ i ↔ g.val < 12 ∧ σ (liftG t g) = home i := by
  simp [pull,n]

lemma homeLt {i : (Fin 6)} (h : i ≠ 5) : (home i).val < 5 := by change i.val < 5; omega

lemma homeNe {i : (Fin 6)} (h : i ≠ 5) : home i ≠ 7 := by have := homeLt h; omega

lemma short {g : (Fin 14)} (h : g ∈ old 5) : 12 ≤ g.val := by
  have b : ∀ x ∈ old 5, 12 ≤ x.val := by decide
  exact b g h

lemma dis (t : (Fin 17)) (σ : Plan) : is_partial_allocation (pull t σ) := by
  intro i j ne
  apply disjoint_left.mpr
  intro g hi hj
  by_cases p : i = 5
  · subst i
    have d := short (show g ∈ old 5 by simpa [pull] using hi)
    have e := ((back (Ne.symm ne)).mp hj).1
    omega
  have d := (back p).mp hi
  by_cases q : j = 5
  · subst j
    exact (short (show g ∈ old 5 by simpa [pull] using hj)).not_gt d.1
  have e := (back q).mp hj
  exact ne (Fin.ext (congrArg (@Fin.val 8) (d.2.symm.trans e.2)))

lemma inj (t : (Fin 17)) : Function.Injective (liftG t) := by
  exact (show ∀ t g h, liftG t g = liftG t h → g = h by decide +kernel) t

lemma project {i : (Fin 6)} (n : i ≠ 5) {t : (Fin 17)} (ht : twin t)
    {A : Finset (Fin 14)} (s : ∀ g ∈ A, g.val < 12) :
    V (home i) (A.image (liftG t)) = 4 * val i A := by
  have c : ∀ j : (Fin 6), j ≠ 5 → ∀ y : (Fin 17), twin y → ∀ g : (Fin 14), g.val < 12 →
      w (home j) (liftG y g) = 4 * row j g := by decide +kernel
  unfold V TwoReserve.val
  rw [sum_image (inj t).injOn,mul_sum]
  exact sum_congr rfl fun g hg => c i n t ht g (s g hg)

lemma exactBag {i : (Fin 6)} (n : i ≠ 5) {σ : Plan} {t : (Fin 17)} (ht : twin t) (q : σ t = 7)
    (k : σ 15 = 5 ∨ σ 15 = 6)
    (tags : ∀ z, tag z → 5 ≤ (σ z).val) :
    (pull t σ i).image (liftG t) = (bundle_of σ (home i)).erase 16 := by
  ext x
  rw [mem_image,mem_erase,mem]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨(show ∀ y g, liftG y g ≠ 16 by decide +kernel) t g, ((back n).mp hg).2⟩
  rintro ⟨x16,h⟩
  have lt : (σ x).val < 5 := h.symm ▸ homeLt n
  have ty : x ≠ t := by intro e; subst x; omega
  have nt : ¬tag x := fun a => lt.not_ge (tags x a)
  have nk : x ≠ 15 := by intro e; subst x; omega
  have range_lift : ∀ a b : (Fin 17), twin a → b ≠ a → ¬tag b → b ≠ 15 → b ≠ 16 →
      ∃ g : (Fin 14), g.val < 12 ∧ liftG a g = b := by decide +kernel
  obtain ⟨g,l,rfl⟩ := range_lift t x ht ty nt nk x16
  exact ⟨g,(back n).mpr ⟨l,h⟩,rfl⟩

lemma strong {σ : Plan} (a : legal σ) {z t : (Fin 17)} (hz : tag z) (ht : twin t)
    (p : σ z = 7) (q : σ t = 7) {i : (Fin 8)} (hi : i = 5 ∨ i = 6)
    (d : σ 15 ≠ i) (c : (σ 12 = 7 ∧ σ 13 = i) ∨ (σ 13 = 7 ∧ σ 12 = i)) :
    ∃ y : (Fin 17), twin y ∧ σ 12 = σ y := by
  rcases hz with rfl|rfl
  · exact ⟨t,ht,p.trans q.symm⟩
  have h : σ 12 = i := by omega
  refine ⟨9,by decide,?_⟩
  rw [h]
  by_contra n
  have low : V i (univ \ ({9,13,15} : Bag)) < w i 13 := by
    rcases hi with rfl|rfl <;> decide +kernel
  have incl : bundle_of σ i ⊆ univ \ ({9,13,15} : Bag) := by
    intro g hg
    have m := mem.mp hg
    simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  have nt : (13 : (Fin 17)) ≠ t := by rcases ht with rfl|rfl <;> decide
  exact low.not_ge ((lower a _ (by omega : i ≠ 7) (p.trans q.symm) nt).trans (weak incl))

lemma uniqueOld {σ : Plan} (a : legal σ) {t y : (Fin 17)} (ht : twin t) (q : σ t = 7)
    (k : σ 15 = 5 ∨ σ 15 = 6)
    (tags : ∀ x, tag x → 5 ≤ (σ x).val) (hy : twin y) (d : σ 12 = σ y) :
    pull t σ = old ∧ ∀ i : (Fin 6), i ≠ 5 → V (home i) (bundle_of σ (home i)) ≤ 4 * val i (old i) + 1 := by
  have ne : (12 : (Fin 17)) ≠ y := by rcases hy with rfl|rfl <;> decide
  have realSeat (i : (Fin 6)) (n : i ≠ 5) :
      V (home i) (bundle_of σ (home i)) ≤ 4 * val i (pull t σ i) + 1 := by
    have b : w (home i) 16 = 1 :=
      (show ∀ j : (Fin 6), j ≠ 5 → w (home j) 16 = 1 by decide +kernel) i n
    have e : V (home i) ((bundle_of σ (home i)).erase 16) = 4 * val i (pull t σ i) := by
      rw [← exactBag n ht q k tags]
      exact project n ht (fun _ h => ((back n).mp h).1)
    rw [← e]
    unfold V
    by_cases c : (16 : (Fin 17)) ∈ bundle_of σ (home i)
    · exact le_of_eq (by rw [← b, sum_erase_add _ _ c])
    rw [erase_eq_of_notMem c]
    omega
  have floor (i : (Fin 6)) : val i (old i) ≤ val i (pull t σ i) := by
    by_cases n : i = 5
    · simp [pull,n]
    have low := (lower a _ (homeNe n) d ne).trans (realSeat i n)
    have ar : ∀ j : (Fin 6), j ≠ 5 → w (home j) 12 = 4 * val j (old j) - 1 := by decide +kernel
    rw [ar i n] at low
    omega
  have e : pull t σ = old := by
    apply TwoReserve.unique
    refine ⟨dis _ _,floor,?_⟩
    intro i j g hg
    by_cases h : j = 5
    · subst j
      rw [show pull t σ 5 = old 5 by simp [pull]] at hg ⊢
      exact ((leval i _ _).mp ((diag i).2 5 (mem_univ _) g hg)).trans (floor _)
    have bound (x) (hx : x ∈ (pull t σ j).erase g) : x.val < 12 :=
      ((back h).mp (mem_of_mem_erase hx)).1
    by_cases n : i = 5
    · subst i
      have c : val 5 (univ.filter (fun x : (Fin 14) => x.val < 12)) ≤ val 5 (old 5) := by decide +kernel
      refine le_trans ?_ (c.trans (floor 5))
      exact sum_le_sum_of_subset (fun x hx => mem_filter.mpr ⟨mem_univ _,bound x hx⟩)
    have s : ((pull t σ j).erase g).image (liftG t) ⊆
        (bundle_of σ (home j)).erase (liftG t g) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨(inj t).ne (mem_erase.mp hx).1,
        mem.mpr ((back h).mp (mem_of_mem_erase hx)).2⟩
    have r := (weak s).trans (a _ (homeNe n) (home j) (liftG t g) (mem.mpr ((back h).mp hg).2))
    have b := r.trans (realSeat i n)
    rw [project n ht bound] at b
    omega
  exact ⟨e,fun i n => by simpa only [e] using realSeat i n⟩

lemma noPair {σ : Plan} (a : legal σ) {z t : (Fin 17)} (hz : tag z) (ht : twin t)
    (p : σ z = 7) (q : σ t = 7) : False := by
  obtain ⟨i,hi,k,d,c⟩ := splitKeys a hz ht p q
  have tags (x) (u : tag x) : 5 ≤ (σ x).val := by
    rcases u with rfl|rfl <;> omega
  obtain ⟨y,hy,g⟩ := strong a hz ht p q hi d c
  obtain ⟨e,s⟩ := uniqueOld a ht q k tags hy g
  have forbid (j : (Fin 8)) (x y r : (Fin 17)) (u : x = 12 ∧ twin y ∨ x = 13 ∧ y = 10)
      (xj : σ x = j) (yj : σ y = j) (rj : σ r = j) (xr : x ≠ r) (yr : y ≠ r) : False := by
    have large : ∀ x y : (Fin 17), (x = 12 ∧ twin y ∨ x = 13 ∧ y = 10) →
        4 * val 0 (old 0) + 1 < V 0 {x,y} := by decide +kernel
    have incl : ({x,y} : Bag) ⊆ (bundle_of σ j).erase r := by
      refine insert_subset_iff.mpr ⟨mem_erase.mpr ⟨xr,mem.mpr xj⟩,?_⟩
      exact singleton_subset_iff.mpr (mem_erase.mpr ⟨yr,mem.mpr yj⟩)
    exact (large x y u).not_ge (((weak incl).trans
      (a 0 (by decide) j r (mem.mpr rj))).trans (s 0 (by decide)))
  have ret (g : (Fin 14)) (g0 : g = 9 ∨ g = 10) : σ (liftG t g) = i ∨ σ (liftG t g) = 7 := by
    have spare : ∀ g : (Fin 14), (g = 9 ∨ g = 10) → ∀ l : (Fin 6), g ∉ old l := by decide +kernel
    have lo : g.val < 12 := by omega
    have t0 : ∀ y : (Fin 17), twin y → ∀ g : (Fin 14), (g = 9 ∨ g = 10) →
        liftG y g ≠ 15 ∧ liftG y g ≠ y ∧ ¬tag (liftG y g) := by decide +kernel
    obtain ⟨na,nb,nc⟩ := t0 t ht g g0
    have nd : z ≠ liftG t g := fun j => nc (j ▸ hz)
    have low : 5 ≤ (σ (liftG t g)).val := by
      by_contra! l
      let j : (Fin 6) := ⟨(σ (liftG t g)).val, by omega⟩
      have h : j ≠ 5 := by intro e; have eqj := congrArg Fin.val e; simp [j] at eqj; omega
      have r : g ∈ pull t σ j := (back h).mpr ⟨lo,Fin.ext rfl⟩
      exact spare _ g0 j (e ▸ r)
    have h15 := keyAlone a na
    omega
  have ht' : twin (liftG t 9) := by rcases ht with rfl|rfl <;> decide
  have diff : liftG t 9 ≠ liftG t 10 := (inj _).ne (by decide)
  have l : liftG t 10 = 10 := by rcases ht with rfl|rfl <;> decide
  have b : σ 10 = σ 13 := by
    have h := ret 10 (.inr rfl)
    rw [l] at h
    by_contra n
    have m : σ 10 = σ 12 := by omega
    exact forbid _ 12 y 10 (.inl ⟨rfl,hy⟩) rfl g.symm m (by decide)
      (by rcases hy with rfl|rfl <;> decide)
  have used : ∃ u, twin u ∧ σ u = σ 13 := by
    rcases c with r|r
    · have h := ret 9 (.inl rfl)
      refine ⟨liftG t 9,ht',?_⟩
      by_contra n
      have m : σ (liftG t 9) = 7 := by omega
      have j : (12 : (Fin 17)) ≠ liftG t 9 := (show ∀ x, twin x → (12 : (Fin 17)) ≠ x by decide) _ ht'
      have o : t ≠ liftG t 9 := by rcases ht with rfl|rfl <;> decide
      exact forbid 7 12 t _ (.inl ⟨rfl,ht⟩) r.1 q m j o
    exact ⟨t,ht,q.trans r.1.symm⟩
  obtain ⟨u,hu,r⟩ := used
  exact forbid _ 13 10 u (.inr ⟨rfl,rfl⟩) rfl b r
    (by rcases hu with rfl|rfl <;> decide) (by rcases hu with rfl|rfl <;> decide)

lemma cheap {σ : Plan} (a : legal σ) : price (bundle_of σ 7) ≤ 2 := by
  have noBoth : ¬(σ 12 = 7 ∧ σ 13 = 7) := by
    rintro ⟨s,r⟩
    have auxNo (i : (Fin 8)) (hi : i = 5 ∨ i = 6) : σ 15 = i := by
      by_contra ne
      have n : i ≠ 7 := by omega
      have sm : V i (univ \ ({12,13,15} : Bag)) < w i 12 := by
        rcases hi with rfl|rfl <;> decide +kernel
      have b : bundle_of σ i ⊆ univ \ ({12,13,15} : Bag) := by
        intro g hg
        have m := mem.mp hg
        simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
        grind
      exact sm.not_ge ((lower a i n (s.trans r.symm) (by decide)).trans (weak b))
    have f := auxNo 5 (.inl rfl)
    have l := auxNo 6 (.inr rfl)
    omega
  have up (A : Bag) (B : Bag) (s : A ⊆ B) (l : price B ≤ 2) : price A ≤ 2 :=
    (sum_le_sum_of_subset s).trans l
  by_cases h : σ 12 = 7 ∨ σ 13 = 7
  · obtain ⟨z,hz,c⟩ : ∃ z : (Fin 17), tag z ∧ σ z = 7 := h.elim
      (fun p => ⟨12,by decide,p⟩) (fun p => ⟨13,by decide,p⟩)
    have p : σ 9 ≠ 7 := noPair a hz (t := 9) (by decide) c
    have q : σ 14 ≠ 7 := noPair a hz (t := 14) (by decide) c
    rcases h with u|u
    · apply up _ (univ \ {9,14,13}) _ (by decide +kernel)
      intro g hg
      have m := mem.mp hg
      simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
      grind
    apply up _ (univ \ {9,14,12}) _ (by decide +kernel)
    intro g hg
    have m := mem.mp hg
    simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  apply up _ (univ \ {12,13}) _ (by decide +kernel)
  intro g hg
  have m := mem.mp hg
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
  grind

noncomputable def data (δ : ℝ) (i : (Fin 8)) (g : (Fin 17)) : ℝ :=
  if i = 7 then cost g + δ else w i g

lemma asNat {δ : ℝ} {i : (Fin 8)} (h : i ≠ 7) (S : Bag) :
    additive_valuation (data δ i) S = V i S := by simp [additive_valuation,data,h,V]

lemma priceNat (δ : ℝ) (S : Bag) :
    additive_valuation (data δ 7) S = (price S : ℝ) + S.card * δ := by
  simp [additive_valuation,data,price,sum_add_distrib]

end EfxVacancyGap

open EfxVacancyGap Finset in

theorem efx_joint_vacancy_price_gap (ε : ℝ) (ep : 0 < ε) :
    ∃ u : Fin 8 → Fin 17 → ℝ, (∀ i g, 0 < u i g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧
      is_efx_goods u solution ∧ efx_joint_vacancy u 7 P Q ∧
      3 < additive_valuation (u 7) P ∧ 3 < additive_valuation (u 7) (Q.erase 16) ∧
      ∀ S, efx_vacancy u 7 S → additive_valuation (u 7) S ≤ 2 + ε := by
  let δ := min ε 1 / 34
  have dp : 0 < δ := by unfold δ; positivity
  have ds : 34 * δ ≤ ε := by unfold δ; linarith [min_le_left ε (1 : ℝ)]
  have dm : 34 * δ ≤ 1 := by unfold δ; linarith [min_le_right ε (1 : ℝ)]
  have pos : ∀ i g, 0 < data δ i g := by
    have test : ∀ i g, 0 < w i g := by decide +kernel
    intro i g
    unfold data
    split
    · positivity
    exact_mod_cast test i g
  obtain ⟨u,d,l,k,_⟩ := efx_integer_independent_perturbation _ pos δ dp
  have lowerCost (x : (Fin 17)) : (cost x : ℝ) < u 7 x := by
    have n := (abs_lt.mp (d 7 x).2).1
    simp [data] at n
    linarith
  have upperCost (A : Bag) : additive_valuation (u 7) A ≤ (price A : ℝ) + 34 * δ := by
    have s : (A.card : ℝ) ≤ 17 := by
      exact_mod_cast (show A.card ≤ 17 from (card_le_univ A).trans (by decide))
    unfold additive_valuation
    calc ∑ x ∈ A, u 7 x
      _ ≤ ∑ x ∈ A, ((cost x : ℝ) + 2 * δ) := by
        apply sum_le_sum
        intro x _
        have n := (abs_lt.mp (d 7 x).2).2
        simp [data] at n
        linarith
      _ = (price A : ℝ) + A.card * (2 * δ) := by simp [price,sum_add_distrib]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right s dp.le]
  have high (A : Bag) (c : price A = 3) : 3 < additive_valuation (u 7) A := by
    have ne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at c
      simp [price] at c
    have eq : ∑ x ∈ A, (cost x : ℝ) = 3 := by
      unfold price at c
      exact_mod_cast c
    rw [← eq]
    exact sum_lt_sum_of_nonempty ne (fun x _ => lowerCost x)
  have pass {σ : Plan} {i : (Fin 8)} (ne : i ≠ 7)
      (s : ∀ j, ∀ x ∈ bundle_of σ j, V i ((bundle_of σ j).erase x) < V i (bundle_of σ i)) :
      efx_seated u σ i := by
    intro j _ x hx
    apply le_of_lt
    apply k
    rw [asNat ne,asNat ne]
    exact_mod_cast s j x hx
  refine ⟨u,fun i g => (d i g).1,fun i => EfxTwin.distinct (l i),?_,?_,
    high P (by decide +kernel),high (Q.erase 16) (by decide +kernel),?_⟩
  · have chk : ∀ i : (Fin 8), i ≠ 7 → ∀ j, ∀ x ∈ bundle_of solution j,
        V i ((bundle_of solution j).erase x) < V i (bundle_of solution i) := by decide +kernel
    intro i
    by_cases ne : i = 7
    · subst i
      intro j _ x hx
      have b : ∀ j, ∀ x ∈ bundle_of solution j, price ((bundle_of solution j).erase x) ≤ 1 :=
        by decide +kernel
      have e : bundle_of solution 7 = {13} := by decide +kernel
      have a : (2:ℝ) < u 7 13 := by
        simpa [cost,tag,twin] using lowerCost 13
      rw [e,show additive_valuation (u 7) {13} = u 7 13 by simp [additive_valuation]]
      have c : (price ((bundle_of solution j).erase x) : ℝ) ≤ 1 := by exact_mod_cast b j x hx
      exact (upperCost _).trans (by linarith)
    exact pass ne (chk i ne)
  · have chk : ∀ i : (Fin 8), i ≠ 7 → i ≠ 6 → ∀ j, ∀ x ∈ bundle_of pair j,
        V i ((bundle_of pair j).erase x) < V i (bundle_of pair i) := by decide +kernel
    exact ⟨pair,6,by decide,by decide +kernel,by decide +kernel,fun i h g => pass h (chk i h g)⟩
  · rintro S ⟨σ,rfl,t⟩
    have ok : legal σ := by
      intro i ne j x hx
      by_cases n : i = j
      · subst j
        exact weak (erase_subset _ _)
      by_contra! fail
      apply (t i ne j n x hx).not_gt
      apply k
      rw [asNat ne,asNat ne]
      exact_mod_cast fail
    have c : (price (bundle_of σ 7) : ℝ) ≤ 2 := by exact_mod_cast cheap ok
    exact (upperCost _).trans (by linarith)
