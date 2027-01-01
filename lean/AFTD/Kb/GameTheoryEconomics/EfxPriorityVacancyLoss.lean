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

/-!
# efx_priority_vacancy_loss

Topic: fair_division   Node: 66f64d19d7bd

Provenance: original. Related work: OP-7, IN-3824. Experiment 99192, correcting the prices in 99186. Compare vacancies in arXiv:2612.45371 §3 and the partial allocation in efx_priority_two_spares_forced. Here the comparison is between full partitions, before and after requiring the last row to pass. It rules out extending the best-vacancy conclusion for two helpers to arbitrary additive markets.

For every real ε > 0 there are strictly positive real item values u for seven agents on fifteen goods such that each additive valuation is injective on the set of bundles. EfxVacancyLoss.finish is a complete EFX assignment. The specific bundle EfxVacancyLoss.A = {12,13} satisfies efx_vacancy u 6 A and has value strictly greater than 4 to agent 6. Every vacancy S for agent 6 with S different from A has value at most 3+ε to agent 6. Moreover, in every complete EFX assignment σ, the value to agent 6 of bundle_of σ 6 is at most 3+ε. A vacancy for agent 6 is an entire bundle left to that agent in a full partition with all six other agents seated and satisfying EFX.
-/

set_option maxHeartbeats 950000
set_option maxRecDepth 2500
namespace EfxVacancyLoss
open Finset TwoReserve
abbrev Bag := Finset (Fin 15)
abbrev Plan := (Fin 15) → (Fin 7)
def home (i : (Fin 6)) : (Fin 7) := ⟨i.val,by omega⟩
def castG (g : (Fin 14)) : (Fin 15) := ⟨g.val,by omega⟩
def w (i : (Fin 7)) (x : (Fin 15)) : ℕ :=
  if h : i.val < 5 then
    let j : (Fin 6) := ⟨i.val,by omega⟩
    if x = 12 ∨ x = 13 then 2 * val j (old j) - 1 else
    if hx : x.val < 14 then 2 * row j ⟨x.val,hx⟩ else 1
  else if x = 14 then 100 else 1
def V (i : (Fin 7)) (B : Bag) := ∑ x ∈ B, w i x
def cost (g : (Fin 15)) : ℕ := if g = 14 then 3 else if g = 12 ∨ g = 13 then 2 else if g = 9 then 1 else 0
def price (A : Bag) := ∑ g ∈ A, cost g
def A : Bag := {12,13}
def start : Plan := ![1,0,0,0,2,2,2,3,3,5,5,4,6,6,5]
def finish : Plan := ![1,2,5,5,4,2,5,3,4,3,3,0,1,0,6]
def legal (σ : Plan) : Prop :=
  ∀ i : (Fin 7), i ≠ 6 → ∀ j, ∀ g ∈ bundle_of σ j,
    V i ((bundle_of σ j).erase g) ≤ V i (bundle_of σ i)
lemma mem {σ : Plan} {x : (Fin 15)} {i : (Fin 7)} : x ∈ bundle_of σ i ↔ σ x = i := by
  simp [bundle_of]
lemma weak {i : (Fin 7)} {B C : Bag} (s : B ⊆ C) : V i B ≤ V i C :=
  sum_le_sum_of_subset s
lemma alone {σ : Plan} (a : legal σ) (h : σ 14 ≠ 5) :
    bundle_of σ (σ 14) = {14} := by
  have l : bundle_of σ 5 ⊆ univ.erase 14 := fun x hx => mem_erase.mpr
    ⟨fun e => h (e ▸ mem.mp hx),mem_univ _⟩
  have low : V 5 (univ.erase 14) < V 5 {14} := by decide +kernel
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem.mpr rfl))
  intro x hx
  rw [mem_singleton]
  by_contra d
  have b : ({14} : Bag) ⊆ (bundle_of σ (σ 14)).erase x :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm d,mem.mpr rfl⟩)
  exact low.not_ge (((weak b).trans (a 5 (by decide) _ x hx)).trans (weak l))

def pull (σ : Plan) : T := fun i =>
  if i = 5 then old 5 else univ.filter fun g => g.val < 12 ∧ σ (castG g) = home i

lemma back {σ : Plan} {i : (Fin 6)} (n : i ≠ 5) {g : (Fin 14)} :
    g ∈ pull σ i ↔ g.val < 12 ∧ σ (castG g) = home i := by
  simp [pull,n]
lemma small {i : (Fin 6)} (h : i ≠ 5) : (home i).val < 5 := by change i.val < 5; omega
lemma away {i : (Fin 6)} (h : i ≠ 5) : home i ≠ 6 := by have := small h; omega
lemma short {g : (Fin 14)} (h : g ∈ old 5) : 12 ≤ g.val :=
  (show ∀ x ∈ old 5, 12 ≤ x.val by decide) g h

lemma dis (σ : Plan) : is_partial_allocation (pull σ) := by
  intro i j ne
  apply disjoint_left.mpr
  intro g hi hj
  by_cases p : i = 5
  · subst i
    exact (short (show g ∈ old 5 by simpa [pull] using hi)).not_gt
      ((back ne.symm).mp hj).1
  have d := (back p).mp hi
  by_cases q : j = 5
  · subst j
    exact (short (show g ∈ old 5 by simpa [pull] using hj)).not_gt d.1
  have e := (back q).mp hj
  exact ne (Fin.ext (congrArg (@Fin.val 7) (d.2.symm.trans e.2)))

lemma inj : Function.Injective castG := fun _ _ e => Fin.ext (congrArg (@Fin.val 15) e)

lemma project {i : (Fin 6)} (n : i ≠ 5) {B : Finset (Fin 14)} (s : ∀ g ∈ B, g.val < 12) :
    V (home i) (B.image castG) = 2 * val i B := by
  have c : ∀ j : (Fin 6), j ≠ 5 → ∀ g : (Fin 14), g.val < 12 →
      w (home j) (castG g) = 2 * row j g := by decide +kernel
  unfold V TwoReserve.val
  rw [sum_image inj.injOn,mul_sum]
  exact sum_congr rfl fun g hg => c i n g (s g hg)

lemma locked {σ : Plan} (a : legal σ) (p : σ 12 = 6) (q : σ 13 = 6) :
    σ 14 = 5 ∧ σ 9 = 5 ∧ σ 10 = 5 ∧ bundle_of σ 6 = A := by
  have r (i : (Fin 6)) (n : i ≠ 5) : V (home i) {12} ≤ V (home i) (bundle_of σ (home i)) := by
    have b : ({12} : Bag) ⊆ (bundle_of σ 6).erase 13 :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide,mem.mpr p⟩)
    exact (weak b).trans (a _ (away n) 6 13 (mem.mpr q))
  have key : σ 14 = 5 := by
    by_contra h
    have e := alone a h
    by_cases d : σ 14 = 6
    · rw [d] at e
      exact (show (12 : (Fin 15)) ∉ ({14} : Bag) by decide) (e ▸ mem.mpr p)
    let i : (Fin 6) := ⟨(σ 14).val,by omega⟩
    have n : i ≠ 5 := by intro e; have eqi := congrArg Fin.val e; simp [i] at eqi; omega
    have eq : home i = σ 14 := Fin.ext rfl
    have bad : ∀ j : (Fin 6), j ≠ 5 → V (home j) {14} < V (home j) {12} := by decide +kernel
    have eq' : bundle_of σ (home i) = {14} := by rw [eq,e]
    apply (bad i n).not_ge
    simpa only [eq'] using r i n
  have realSeat (i : (Fin 6)) (n : i ≠ 5) :
      V (home i) (bundle_of σ (home i)) = 2 * val i (pull σ i) := by
    have e : (pull σ i).image castG = bundle_of σ (home i) := by
      ext x
      rw [mem_image,mem]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact ((back n).mp hg).2
      intro h
      have l := small n
      have m : x.val < 12 := by
        have nx : x ≠ 12 := by intro e; subst x; omega
        have ny : x ≠ 13 := by intro e; subst x; omega
        have nz : x ≠ 14 := by intro e; subst x; omega
        omega
      let g : (Fin 14) := ⟨x.val,by omega⟩
      exact ⟨g,(back n).mpr ⟨m,by rwa [show castG g = x from Fin.ext rfl]⟩,Fin.ext rfl⟩
    rw [← e]
    exact project n fun _ g => ((back n).mp g).1
  have floor (i : (Fin 6)) : val i (old i) ≤ val i (pull σ i) := by
    by_cases n : i = 5
    · simp [pull,n]
    have ar : ∀ j : (Fin 6), j ≠ 5 → V (home j) {12} = 2 * val j (old j) - 1 := by
      decide +kernel
    have low := r i n
    rw [realSeat i n,ar i n] at low
    omega
  have e : pull σ = old := by
    apply TwoReserve.unique
    refine ⟨dis _,floor,?_⟩
    intro i j g hg
    by_cases h : j = 5
    · subst j
      rw [show pull σ 5 = old 5 by simp [pull]] at hg ⊢
      exact ((leval i _ _).mp ((diag i).2 5 (mem_univ _) g hg)).trans (floor _)
    have bound (x) (hx : x ∈ (pull σ j).erase g) : x.val < 12 :=
      ((back h).mp (mem_of_mem_erase hx)).1
    by_cases n : i = 5
    · subst i
      have c : val 5 (univ.filter (fun x : (Fin 14) => x.val < 12)) ≤ val 5 (old 5) := by decide +kernel
      refine le_trans ?_ (c.trans (floor 5))
      exact sum_le_sum_of_subset (fun x hx => mem_filter.mpr ⟨mem_univ _,bound x hx⟩)
    have s : ((pull σ j).erase g).image castG ⊆
        (bundle_of σ (home j)).erase (castG g) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨inj.ne (mem_erase.mp hx).1,
        mem.mpr ((back h).mp (mem_of_mem_erase hx)).2⟩
    have u := (weak s).trans (a _ (away n) (home j) (castG g) (mem.mpr ((back h).mp hg).2))
    rw [realSeat i n, project n bound] at u
    omega
  have eqA : bundle_of σ 6 = A := by
    refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨mem.mpr p,singleton_subset_iff.mpr (mem.mpr q)⟩)
    intro g hg
    by_contra n
    simp only [A,mem_insert,mem_singleton,not_or] at n
    have incl : ({12,13} : Bag) ⊆ (bundle_of σ 6).erase g :=
      insert_subset_iff.mpr ⟨mem_erase.mpr ⟨Ne.symm n.1,mem.mpr p⟩,
        singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm n.2,mem.mpr q⟩)⟩
    have v := (weak incl).trans (a 0 (by decide) 6 _ hg)
    have x := realSeat 0 (by decide)
    rw [e] at x
    have large : 2 * val 0 (old 0) < V 0 {12,13} := by decide +kernel
    exact large.not_ge (v.trans x.le)
  have ret (g : (Fin 14)) (g0 : g = 9 ∨ g = 10) : σ (castG g) = 5 := by
    have spare : ∀ x : (Fin 14), (x = 9 ∨ x = 10) → ∀ l : (Fin 6), x ∉ old l := by decide +kernel
    have lo : g.val < 12 := by omega
    have low : 5 ≤ (σ (castG g)).val := by
      by_contra! l
      let j : (Fin 6) := ⟨(σ (castG g)).val,by omega⟩
      have h : j ≠ 5 := by intro e; have eqj := congrArg Fin.val e; simp [j] at eqj; omega
      have t : g ∈ pull σ j := (back h).mpr ⟨lo,Fin.ext rfl⟩
      exact spare _ g0 j (e ▸ t)
    have u : σ (castG g) ≠ 6 := by
      intro h
      have z := mem.mpr h
      rw [eqA] at z
      simp only [A,mem_insert,mem_singleton] at z
      rcases g0 with rfl|rfl <;> revert z <;> decide
    omega
  exact ⟨key,ret 9 (.inl rfl),ret 10 (.inr rfl),eqA⟩

lemma smallRest {σ : Plan} (a : legal σ) (h : ¬(σ 12 = 6 ∧ σ 13 = 6)) :
    price (bundle_of σ 6) ≤ 3 := by
  by_cases e : σ 14 = 6
  · have d := alone a (by omega)
    rw [e] at d
    rw [d]
    decide +kernel
  have u (S : Bag) (l : price S ≤ 3) (q : bundle_of σ 6 ⊆ S) :
      price (bundle_of σ 6) ≤ 3 := (sum_le_sum_of_subset q).trans l
  by_cases z : σ 12 = 6
  · apply u (univ \ {13,14}) (by decide +kernel)
    intro g hg
    have m := mem.mp hg
    simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  apply u (univ \ {12,14}) (by decide +kernel)
  intro g hg
  have m := mem.mp hg
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
  grind

noncomputable def data (δ : ℝ) (i : (Fin 7)) (g : (Fin 15)) : ℝ :=
  if i = 6 then cost g + δ + (if g = 14 then δ else 0) else w i g
lemma asNat {δ : ℝ} {i : (Fin 7)} (h : i ≠ 6) (S : Bag) :
    additive_valuation (data δ i) S = V i S := by simp [additive_valuation,data,h,V]

end EfxVacancyLoss

open EfxVacancyLoss Finset in

theorem efx_priority_vacancy_loss (ε : ℝ) (ep : 0 < ε) :
    ∃ u : Fin 7 → Fin 15 → ℝ, (∀ i g, 0 < u i g) ∧
      (∀ i, Function.Injective (additive_valuation (u i))) ∧
      is_efx_goods u finish ∧ efx_vacancy u 6 A ∧
      4 < additive_valuation (u 6) A ∧
      (∀ S, efx_vacancy u 6 S → S ≠ A → additive_valuation (u 6) S ≤ 3 + ε) ∧
      ∀ σ, is_efx_goods u σ → additive_valuation (u 6) (bundle_of σ 6) ≤ 3 + ε := by
  let δ := min ε 1 / 48
  have dp : 0 < δ := by unfold δ; positivity
  have ds : 45 * δ ≤ ε := by unfold δ; linarith [min_le_left ε (1 : ℝ)]
  have dm : 45 * δ ≤ 1 := by unfold δ; linarith [min_le_right ε (1 : ℝ)]
  have pos : ∀ i g, 0 < data δ i g := by
    have test : ∀ i g, 0 < w i g := by decide +kernel
    intro i g
    unfold data
    split
    · split <;> positivity
    exact_mod_cast test i g
  obtain ⟨u,d,l,k,_⟩ := efx_integer_independent_perturbation _ pos δ dp
  have lowerCost (x : (Fin 15)) : (cost x : ℝ) < u 6 x := by
    have n := (abs_lt.mp (d 6 x).2).1
    simp only [data,if_true] at n
    split at n <;> linarith
  have upperCost (B : Bag) : additive_valuation (u 6) B ≤ (price B : ℝ) + 45 * δ := by
    have s : (B.card : ℝ) ≤ 15 := by
      exact_mod_cast (show B.card ≤ 15 from (card_le_univ B).trans (by decide))
    unfold additive_valuation
    calc ∑ x ∈ B, u 6 x
      _ ≤ ∑ x ∈ B, ((cost x : ℝ) + 3 * δ) := by
        apply sum_le_sum
        intro x _
        have n := (abs_lt.mp (d 6 x).2).2
        simp only [data,if_true] at n
        split at n <;> linarith
      _ = (price B : ℝ) + B.card * (3 * δ) := by simp [price,sum_add_distrib]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right s dp.le]
  have pass {σ : Plan} {i : (Fin 7)} (ne : i ≠ 6)
      (s : ∀ j, ∀ x ∈ bundle_of σ j, V i ((bundle_of σ j).erase x) < V i (bundle_of σ i)) :
      efx_seated u σ i := by
    intro j _ x hx
    apply le_of_lt
    apply k
    rw [asNat ne,asNat ne]
    exact_mod_cast s j x hx
  have backLegal {σ : Plan} (p : ∀ i, i ≠ 6 → efx_seated u σ i) : legal σ := by
    intro i ne j x hx
    by_cases n : i = j
    · subst j
      exact weak (erase_subset _ _)
    by_contra! fail
    apply (p i ne j n x hx).not_gt
    apply k
    rw [asNat ne,asNat ne]
    exact_mod_cast fail
  have ub {σ : Plan} (p : legal σ) (f : ¬(σ 12 = 6 ∧ σ 13 = 6)) :
      additive_valuation (u 6) (bundle_of σ 6) ≤ 3 + ε := by
    have c : (price (bundle_of σ 6) : ℝ) ≤ 3 := by exact_mod_cast smallRest p f
    exact (upperCost _).trans (by linarith)
  refine ⟨u,fun i g => (d i g).1,fun i => EfxTwin.distinct (l i),?_,?_,?_,?_,?_⟩
  · have chk : ∀ i : (Fin 7), i ≠ 6 → ∀ j, ∀ x ∈ bundle_of finish j,
        V i ((bundle_of finish j).erase x) < V i (bundle_of finish i) := by decide +kernel
    intro i
    by_cases ne : i = 6
    · subst i
      intro j _ x hx
      have b : ∀ j, ∀ x ∈ bundle_of finish j, price ((bundle_of finish j).erase x) ≤ 2 :=
        by decide +kernel
      have e : bundle_of finish 6 = {14} := by decide +kernel
      have a : (3:ℝ) < u 6 14 := by simpa [cost] using lowerCost 14
      rw [e,show additive_valuation (u 6) {14} = u 6 14 by simp [additive_valuation]]
      have c : (price ((bundle_of finish j).erase x) : ℝ) ≤ 2 := by exact_mod_cast b j x hx
      exact (upperCost _).trans (by linarith)
    exact pass ne (chk i ne)
  · have chk : ∀ i : (Fin 7), i ≠ 6 → ∀ j, ∀ x ∈ bundle_of start j,
        V i ((bundle_of start j).erase x) < V i (bundle_of start i) := by decide +kernel
    exact ⟨start,by decide +kernel,fun i h => pass h (chk i h)⟩
  · have a : (2:ℝ) < u 6 12 := by simpa [cost] using lowerCost 12
    have b : (2:ℝ) < u 6 13 := by simpa [cost] using lowerCost 13
    simp [A,additive_valuation]
    linarith
  · rintro S ⟨σ,rfl,p⟩ n
    have a := backLegal p
    exact ub a (fun h => n (locked a h.1 h.2).2.2.2)
  · intro σ p
    have a := backLegal (σ := σ) (fun i _ => p i)
    apply ub a
    rintro ⟨b,c⟩
    obtain ⟨t,g,h,e⟩ := locked a b c
    have gt : additive_valuation (u 6) A < additive_valuation (u 6) {14,9} := by
      apply k
      simp [A,additive_valuation,data,cost]
      linarith
    have sub : ({14,9} : Bag) ⊆ (bundle_of σ 5).erase 10 :=
      insert_subset_iff.mpr ⟨mem_erase.mpr ⟨by decide,mem.mpr t⟩,
        singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide,mem.mpr g⟩)⟩
    have v := p 6 5 (by decide) 10 (mem.mpr h)
    rw [e] at v
    exact gt.not_ge ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (d 6 i).1.le)).trans v)
