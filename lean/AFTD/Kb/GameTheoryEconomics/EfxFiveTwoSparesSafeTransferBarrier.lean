import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_five_two_spares_safe_transfer_barrier

Topic: fair_division   Node: 2b23b4f507be

Provenance: original. Related work: OP-7, IN-3640. Limit of the safe transfers in efx_partial_three_less_charity with two spare goods. Compare arXiv:2102.10654, Sections 4 and 5.

There exist real additive item values v for five agents numbered 0 through 4 on fifteen goods, and a table A of five bundles of these goods, with all of the following properties simultaneously.
Every entry of v is strictly positive. A is a partial EFX allocation (pass v A). Each agent strictly prefers her own bundle to every other agent's entire bundle. Exactly two goods are unassigned and each agent values the whole unassigned pool at most at her own bundle.
Call a bundle a safe gain for agent i (gets v A i) when i strictly prefers it to A i and every agent values every one-good deletion from it at most at her own bundle in A. For each donor i, each unassigned good g and each agent j, the donor bundle with g added contains a safe gain for j (sends v A i g j) if and only if j is the cyclic successor of i.
For every table Y of pairwise disjoint bundles, if each agent keeps her original bundle or receives a safe gain, then every agent keeps her original bundle.
For every table Y of pairwise disjoint bundles where all agents other than 3 keep their original bundles or receive safe gains, it is impossible that agent 3 strictly prefers Y 3 to A 3 and that agent 4 values every one-good deletion from Y 3 at most at Y 4.
For every table Y of pairwise disjoint bundles and every r different from 3, it is impossible that both Y 3 and Y r are safe gains for agent 3 and that every agent i other than 3 and r values Y i at least at A i.
Finally there exists a table W which is a partial EFX allocation (pass v W), has zero unassigned goods, and gives each agent a strict gain over A. The values v and tables A and W are existentially quantified. The concrete data in the proof are witnesses for these quantifiers.
-/

namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool
abbrev B := Finset (Fin 15)

def w : Fin 5 → Fin 15 → ℕ :=
 ![![8,8,1,1,1,1,1,1,16,16,240,192,192,192,241],
   ![1,1,8,8,1,1,1,1,16,16,241,240,192,192,192],
   ![1,1,1,1,8,8,1,1,16,16,192,241,240,192,192],
   ![1,1,1,1,1,1,16,1,16,16,192,192,241,240,192],
   ![17,3,37,3,77,3,1,16,16,16,220,180,175,254,240]]
def u (i : Fin 5) (g : Fin 15) : ℝ := w i g
def X : Table 5 15 := ![{0,1,10},{2,3,11},{4,5,12},{6,13},{7,14}]
def Z : Table 5 15 := ![{0,1,14},{8,10},{9,11},{6,12},{2,3,4,5,7,13}]
def K : B := {10,11,12,13,14}
def G : B := {8,9}
def low : B := {0,1,2,3,4,5,6,7}
def L : B := low ∪ G
def changed (i : Fin 5) (S : B) : Prop := S = X i ∨ gets u X i S
end EfxSafeBarrier

namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool

lemma cast_val (i : Fin 5) (S : B) : val u i S = ((∑ g ∈ S, w i g : ℕ) : ℝ) := by
  simp [EfxPriorityPool.val,additive_valuation,u]

lemma positive (i : Fin 5) (g : Fin 15) : 0 < u i g := by
  have pos : ∀ i : Fin 5, ∀ g : Fin 15, 0 < w i g := by decide
  unfold u
  exact Nat.cast_pos.mpr (pos i g)

lemma budget (i : Fin 5) : own u X i = 256 := by
  have num : ∀ i : Fin 5, (∑ g ∈ X i, w i g) = 256 := by decide
  unfold own
  rw [cast_val,num]
  norm_num

lemma strictEF (i j : Fin 5) (ne : i ≠ j) : val u i (X j) < own u X i := by
  have num : ∀ i j : Fin 5, i ≠ j → (∑ g ∈ X j, w i g) < 256 := by decide
  rw [cast_val,budget]
  exact_mod_cast num i j ne

lemma startEF : pass u X := by
  constructor
  · unfold is_partial_allocation
    decide
  intro i j g hg
  have mono : val u i ((X j).erase g) ≤ val u i (X j) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun x _ _ => (positive i x).le)
  apply mono.trans
  by_cases ne : i = j
  · subst j;exact le_rfl
  exact (strictEF i j ne).le

lemma two : (spare X).card = 2 := by decide

lemma pool (i : Fin 5) : val u i (spare X) ≤ own u X i := by
  have eq : spare X = G := by decide
  have num : ∀ i : Fin 5, (∑ g ∈ G, w i g) ≤ 256 := by decide
  rw [eq,cast_val,budget]
  exact_mod_cast num i

lemma finish : pass u Z ∧ (spare Z).card = 0 ∧ ∀ i, win u X i (Z i) := by
  refine ⟨⟨?_,?_⟩,by decide,?_⟩
  · unfold is_partial_allocation
    decide
  · have num : ∀ i j : Fin 5, ∀ g ∈ Z j, (∑ x ∈ (Z j).erase g, w i x) ≤
        (∑ x ∈ Z i, w i x) := by decide
    intro i j g hg
    rw [cast_val,cast_val]
    exact Nat.cast_le.mpr (num i j g hg)
  intro i
  have num : ∀ i : Fin 5, 256 < ∑ g ∈ Z i, w i g := by decide
  unfold win
  rw [budget,cast_val]
  exact_mod_cast num i
end EfxSafeBarrier

namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool

lemma uniqueKeys (Y : Table 5 15) (dis : is_partial_allocation Y)
    (has : ∀ i, ∃ t ∈ K, t ∈ Y i) :
    ∀ i, ∃ t ∈ K, t ∈ Y i ∧ Y i ⊆ insert t L := by
  choose f fk fy using has
  let k : Fin 5 → ↥K := fun i => ⟨f i,fk i⟩
  have inj : Function.Injective k := by
    intro i j eq
    have e : f i = f j := congrArg Subtype.val eq
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (fy i) (e.symm ▸ fy j)
  have same : Fintype.card (Fin 5) = Fintype.card ↥K := by
    rw [Fintype.card_fin,Fintype.card_coe]
    decide
  have onto := ((Fintype.bijective_iff_injective_and_card k).mpr ⟨inj,same⟩).2
  have all : ∀ x : Fin 15, x ∈ K ∨ x ∈ L := by decide
  intro i
  refine ⟨f i,fk i,fy i,?_⟩
  intro x hx
  rcases all x with key | low
  · obtain ⟨j,eq⟩ := onto ⟨x,key⟩
    have e : f j = x := congrArg Subtype.val eq
    have ij : i = j := by
      by_contra ne
      exact disjoint_left.mp (dis i j ne) hx (e ▸ fy j)
    exact mem_insert.mpr (Or.inl (by rw [ij,e]))
  exact mem_insert.mpr (Or.inr low)

lemma noThree {Y : Table 5 15} (dis : is_partial_allocation Y)
    (p : ∀ i : Fin 5, i.val < 3 → 8 ∈ Y i ∨ 9 ∈ Y i) : False := by
  have d01 := disjoint_left.mp (dis 0 1 (by decide))
  have d02 := disjoint_left.mp (dis 0 2 (by decide))
  have d12 := disjoint_left.mp (dis 1 2 (by decide))
  rcases p 0 (by decide) with a | a <;>
    rcases p 1 (by decide) with b | b <;>
    rcases p 2 (by decide) with c | c <;>
    first | exact d01 a b | exact d02 a c | exact d12 b c

end EfxSafeBarrier

-- A safe gain is minimal at the old budgets. One key and either unused good
-- already cross a budget, so no larger safe bundle contains such a pair.
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool
def cost (i : Fin 5) (S : B) := ∑ g ∈ S, w i g
lemma below {S T : B} (h : S ⊆ T) (i : Fin 5) : val u i S ≤ val u i T :=
  sum_le_sum_of_subset_of_nonneg h (fun g _ _ => (positive i g).le)
lemma gt {i : Fin 5} {S T : B} (win' : win u X i S) (h : S ⊆ T) : 256 < cost i T := by
  have hi := lt_of_lt_of_le win' (below h i)
  rw [budget,cast_val] at hi
  exact_mod_cast hi
lemma proper {S T : B} {i : Fin 5} (h : gets u X i S) (le : T ⊆ S)
    (big : ∃ j, 256 < cost j T) : S = T := by
  obtain ⟨j,lt⟩ := big
  apply Subset.antisymm _ le
  intro x hx
  by_contra no
  have hh : T ⊆ S.erase x := subset_erase.mpr ⟨le,no⟩
  have hi := (below hh j).trans (h.1 j _ hx)
  rw [budget,cast_val] at hi
  exact (not_le.mpr lt) (by exact_mod_cast hi)
lemma existsKey (i : Fin 5) (S : B) (h : own u X i ≤ val u i S) :
    ∃ t ∈ K, t ∈ S := by
  by_contra! no
  have all : ∀ x : Fin 15, x ∈ K ∨ x ∈ L := by decide
  have sub : S ⊆ L := fun x hx => (all x).resolve_left fun k => no x k hx
  have sm : ∀ j : Fin 5, cost j L < 256 := by decide
  have c := h.trans (below sub i)
  rw [budget,cast_val] at c
  exact (not_le.mpr (sm i)) (by exact_mod_cast c)

def prev : Fin 5 → Fin 15 := ![14,10,11,12,13]
def key : Fin 5 → Fin 15 := ![10,11,12,13,14]
def parts : Fin 5 → B := ![{0,1},{2,3},{4,5},{6},{7}]
lemma labelled {i : Fin 5} {S : B} (h : gets u X i S) {t : Fin 15}
    (tk : t ∈ K) (ts : t ∈ S) {a} (ag : a ∈ G) (ah : a ∈ S) :
    S = {t,a} ∧ t = prev i := by
  have hot : ∀ x ∈ K, ∀ b ∈ G, ∃ j : Fin 5, 256 < cost j {x,b} := by decide
  have who : ∀ x ∈ K, ∀ b ∈ G, ∀ j : Fin 5, 256 < cost j {x,b} → x = prev j := by decide
  have eq := proper h (show ({t,a} : B) ⊆ S from insert_subset ts (singleton_subset_iff.mpr ah)) (hot t tk a ag)
  exact ⟨eq,who t tk a ag i (gt h.2 (le_of_eq eq))⟩

lemma noLabels {S : B} {t} (sub : S ⊆ insert t L) (no : ∀ a ∈ G, a ∉ S) :
    S ⊆ insert t low := by
  intro x hx
  rcases mem_insert.mp (sub hx) with h|m
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert.mpr (Or.inr ((mem_union.mp m).resolve_right fun bad => no x bad hx))
lemma unpaid {i : Fin 5} (hi : i.val < 4) {S : B} (h : gets u X i S)
    {t} (tk : t ∈ K) (sub : S ⊆ insert t low) :
    (t = key i ∨ t = prev i) ∧ parts i ⊆ S := by
  have possible : ∀ j : Fin 5, j.val < 4 → ∀ x ∈ K, 256 < cost j (insert x low) →
      x = key j ∨ x = prev j := by decide
  have need : ∀ j : Fin 5, j.val < 4 → ∀ x ∈ K, ∀ a ∈ parts j,
      cost j ((insert x low).erase a) ≤ 256 := by decide
  refine ⟨possible i hi t tk (gt h.2 sub),?_⟩
  intro a am
  by_contra bad
  exact not_lt_of_ge (need i hi t tk a am) (gt h.2 (subset_erase.mpr ⟨sub,bad⟩))
end EfxSafeBarrier

-- For the first three agents, changing keys costs one of the two labels.
-- The fourth agent can gain safely only with key 12, including at either reserve.
namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool

def one (S : B) := ∃ t ∈ K, t ∈ S ∧ S ⊆ insert t L
def keeps (i : Fin 5) (S : B) := X i ⊆ S ∧ (∀ a ∈ G, a ∉ S)
def uses (i : Fin 5) (S : B) := prev i ∈ S ∧ (8 ∈ S ∨ 9 ∈ S)

lemma firstThree {i : Fin 5} (hi : i.val < 3) {S : B}
    (c : changed i S) (oneK : one S) : keeps i S ∨ uses i S := by
  rcases c with rfl|gain
  · have no : ∀ j : Fin 5, ∀ a ∈ G, a ∉ X j := by decide
    exact Or.inl ⟨Subset.refl _,no i⟩
  obtain ⟨t,tk,ts,sub⟩ := oneK
  by_cases paid : ∃ a ∈ G, a ∈ S
  · obtain ⟨a,ag,am⟩ := paid
    obtain ⟨_,eq⟩ := labelled gain tk ts ag am
    refine Or.inr ⟨eq ▸ ts,?_⟩
    simp [G] at ag
    rcases ag with rfl|rfl
    · exact Or.inl am
    exact Or.inr am
  push Not at paid
  obtain ⟨disj,ls⟩ := unpaid (by omega : i.val < 4) gain tk (noLabels sub paid)
  rcases disj with eq|eq
  · have seat : ∀ j : Fin 5, X j = insert (key j) (parts j) := by decide
    exact Or.inl ⟨by rw [seat]; exact insert_subset (eq ▸ ts) ls,paid⟩
  have block : ∀ j : Fin 5, j.val < 3 → ∃ a ∈ parts j, ∃ b ∈ parts j,
      b ∉ ({prev j,a} : B) ∧ 256 < cost 4 {prev j,a} := by decide
  obtain ⟨a,al,b,bl,nb,big⟩ := block i hi
  have sub' : ({prev i,a} : B) ⊆ S := insert_subset (eq ▸ ts) (singleton_subset_iff.mpr (ls al))
  have es := proper gain sub' ⟨4,big⟩
  exact (nb (es ▸ ls bl)).elim

lemma needs12 {S : B} (gain : gets u X 3 S) (oneK : one S) : 12 ∈ S := by
  obtain ⟨t,tk,ts,sub⟩ := oneK
  by_cases paid : ∃ a ∈ G, a ∈ S
  · obtain ⟨a,ag,am⟩ := paid
    have eq : t = 12 := (labelled gain tk ts ag am).2
    exact eq ▸ ts
  push Not at paid
  have sm := noLabels sub paid
  obtain ⟨eq|eq,ls⟩ := unpaid (by decide) gain tk sm
  swap
  · change t = 12 at eq
    exact eq ▸ ts
  change t = 13 at eq
  subst t
  have six : (6 : Fin 15) ∈ S := ls (by decide)
  have outside : ¬ S ⊆ X 3 := fun le => (not_lt_of_ge (below le 3)) gain.2
  obtain ⟨b,bm,bn⟩ := not_subset.mp outside
  have check : ∀ x ∈ insert (13 : Fin 15) low, x ∉ X 3 →
      6 ∉ ({13,x} : B) ∧ 256 < cost 4 {13,x} := by decide
  obtain ⟨no,big⟩ := check b (sm bm) bn
  have es := proper gain (show ({13,b} : B) ⊆ S from insert_subset ts (singleton_subset_iff.mpr bm)) ⟨4,big⟩
  exact (no (es ▸ six)).elim
end EfxSafeBarrier

-- Every key still available at row 4 gives at most 256 with the remaining small goods.
namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool
def forbidden (t : Fin 15) : B :=
  X 2 ∪ X 3 ∪ (if t = 14 then X 0 else ∅) ∪ (if t = 14 ∨ t = 10 then X 1 else ∅)

lemma fourthCap {Y : Table 5 15} (hd : is_partial_allocation Y)
    (h0 : keeps 0 (Y 0) ∨ uses 0 (Y 0)) (h1 : keeps 1 (Y 1) ∨ uses 1 (Y 1))
    (h2 : keeps 2 (Y 2)) (h3 : (13 : Fin 15) ∈ Y 3) (oneK : one (Y 4)) (c : changed 4 (Y 4)) :
    val u 4 (Y 4) ≤ 257 ∧ (6 ∈ Y 3 → val u 4 (Y 4) ≤ 256) := by
  rcases c with h|gain
  · rw [h, show val u 4 (X 4) = 256 from budget _]; norm_num
  obtain ⟨t,tk,ts,sub⟩ := oneK
  have sep (i : Fin 5) (h : (4 : Fin 5) ≠ i) {b} (b4 : b ∈ Y 4) : b ∉ Y i :=
    disjoint_left.mp (hd 4 i h) b4
  have n13 : t ≠ 13 := by
    intro ht
    exact sep 3 (by decide) ts (by rw [ht];exact h3)
  have no (a) (ag : a ∈ G) (am : a ∈ Y 4) : False :=
    n13 (labelled gain tk ts ag am).2
  have a0 (ht : t = 14) : X 0 ⊆ Y 0 := by
    rcases h0 with h|h
    · exact h.1
    exact (sep 0 (by decide) ts (by rw [ht];exact h.1)).elim
  have a1 (ht : t = 14 ∨ t = 10) : X 1 ⊆ Y 1 := by
    rcases h1 with h|h
    · exact h.1
    have ten : (10 : Fin 15) ∈ Y 1 := h.1
    rcases ht with ht|ht
    · exact (disjoint_left.mp (hd 1 0 (by decide)) ten (a0 ht (by decide))).elim
    exact (sep 1 (by decide) ts (by rw [ht];exact ten)).elim
  have limit : Y 4 ⊆ insert 6 (insert t low \ forbidden t) := by
    intro b bm
    by_cases eq : b = 6
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    refine mem_sdiff.mpr ⟨noLabels sub no bm,?_⟩
    simp only [forbidden,mem_union]
    rintro (((h|h)|h)|h)
    · exact sep 2 (by decide) bm (h2.1 h)
    · have x3 : X 3 = {6,13} := by decide
      rw [x3] at h
      have e := mem_singleton.mp ((mem_insert.mp h).resolve_left eq)
      exact sep 3 (by decide) bm (by rw [e];exact h3)
    · split at h
      · rename_i cond;exact sep 0 (by decide) bm (a0 cond h)
      exact notMem_empty _ h
    · split at h
      · rename_i cond;exact sep 1 (by decide) bm (a1 cond h)
      exact notMem_empty _ h
  have hi : ∀ t ∈ K, cost 4 (insert 6 (insert t low \ forbidden t)) ≤ 257 := by decide
  have lo : ∀ t ∈ K, cost 4 (insert t low \ forbidden t) ≤ 256 := by decide
  constructor
  · apply (below limit 4).trans
    rw [cast_val]
    exact_mod_cast hi t tk
  intro six
  have ss : Y 4 ⊆ insert t low \ forbidden t := by
    intro x xm
    exact (mem_insert.mp (limit xm)).resolve_left fun eq =>
      sep 3 (by decide) xm (by rw [eq]; exact six)
  apply (below ss 4).trans
  rw [cast_val]
  exact_mod_cast lo t tk
end EfxSafeBarrier

namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool
lemma front {Y : Table 5 15} (d : is_partial_allocation Y)
    (single : ∀ i, one (Y i)) (c : ∀ i : Fin 5, i ≠ 3 → changed i (Y i)) :
    (keeps 0 (Y 0) ∨ uses 0 (Y 0)) ∧ (keeps 1 (Y 1) ∨ uses 1 (Y 1)) ∧ keeps 2 (Y 2) := by
  have r0 := firstThree (i:=0) (by decide) (c 0 (by decide)) (single 0)
  have r1 := firstThree (i:=1) (by decide) (c 1 (by decide)) (single 1)
  have r2 := firstThree (i:=2) (by decide) (c 2 (by decide)) (single 2)
  have h2 : keeps 2 (Y 2) := by
    rcases r2 with h|h
    · exact h
    have m : (11 : Fin 15) ∈ Y 2 := h.1
    have b := r1.resolve_left (fun r => disjoint_left.mp (d 2 1 (by decide)) m (r.1 (by decide)))
    have m' : (10 : Fin 15) ∈ Y 1 := b.1
    have a := r0.resolve_left (fun r => disjoint_left.mp (d 1 0 (by decide)) m' (r.1 (by decide)))
    exfalso
    apply noThree d
    intro i hi
    fin_cases i
    · exact a.2
    · exact b.2
    · exact h.2
    · exact (by decide : ¬ (3 : Fin 5).val < 3) hi |>.elim
    · exact (by decide : ¬ (4 : Fin 5).val < 3) hi |>.elim
  exact ⟨r0,r1,h2⟩

lemma keysFor {Y : Table 5 15} (d : is_partial_allocation Y)
    (c : ∀ i : Fin 5, i ≠ 3 → changed i (Y i))
    (three : own u X 3 ≤ val u 3 (Y 3)) : ∀ i, one (Y i) := by
  apply uniqueKeys Y d
  intro i
  apply existsKey i
  by_cases eq : i = 3
  · subst i;exact three
  rcases c i eq with h|h
  · rw [h]
  exact h.2.le

lemma allKeep (Y : Table 5 15) (d : is_partial_allocation Y) (c : ∀ i, changed i (Y i)) :
    ∀ i, Y i = X i := by
  have single := keysFor d (fun i _ => c i) (by
    rcases c 3 with h|h
    · rw [h]
    exact h.2.le)
  obtain ⟨r0,r1,h2⟩ := front d single (fun i _ => c i)
  have h3 : Y 3 = X 3 := (c 3).resolve_right (fun gain =>
    disjoint_left.mp (d 3 2 (by decide)) (needs12 gain (single 3)) (h2.1 (by decide)))
  have h4 : Y 4 = X 4 := by
    have bd := (fourthCap d r0 r1 h2 (by rw [h3];decide) (single 4) (c 4)).2 (by rw [h3];decide)
    rw [← budget 4] at bd
    exact (c 4).resolve_right fun gain => (not_lt_of_ge bd) gain.2
  have h0 := r0.resolve_right (fun r => disjoint_left.mp (d 0 4 (by decide))
    (show (14 : Fin 15) ∈ Y 0 from r.1) (by rw [h4];decide))
  have h1 := r1.resolve_right (fun r => disjoint_left.mp (d 1 0 (by decide))
    (show (10 : Fin 15) ∈ Y 1 from r.1) (h0.1 (by decide)))
  have stays (j : Fin 5) : X j ⊆ Y j := by
    fin_cases j
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact le_of_eq h3.symm
    · exact le_of_eq h4.symm
  have unpaidAll (j : Fin 5) : ∀ a ∈ G, a ∉ Y j := by
    have free : ∀ i : Fin 5, ∀ a ∈ G, a ∉ X i := by decide
    fin_cases j
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.symm ▸ free 3
    · exact h4.symm ▸ free 4
  have exhaust : ∀ x : Fin 15, x ∈ G ∨ ∃ j, x ∈ X j := by decide
  intro i
  refine Subset.antisymm ?_ (stays i)
  intro x hx
  obtain g|⟨j,xj⟩ := exhaust x
  · exact (unpaidAll i x g hx).elim
  have eq : i = j := by
    by_contra ne
    exact disjoint_left.mp (d i j ne) hx (stays j xj)
  exact eq.symm ▸ xj

lemma noDouble (Y : Table 5 15) (d : is_partial_allocation Y)
    (r : Fin 5) (ne : r ≠ 3) (a : gets u X 3 (Y 3)) (b : gets u X 3 (Y r))
    (others : ∀ i, i ≠ 3 → i ≠ r → own u X i ≤ val u i (Y i)) : False := by
  have single : ∀ i, one (Y i) := by
    apply uniqueKeys Y d
    intro i
    by_cases p : i = 3
    · subst i; exact existsKey 3 _ a.2.le
    by_cases q : i = r
    · subst i; exact existsKey 3 _ b.2.le
    exact existsKey i _ (others i p q)
  exact disjoint_left.mp (d r 3 ne) (needs12 b (single r)) (needs12 a (single 3))
end EfxSafeBarrier

-- With row 3 left unseated, even an arbitrary better vacancy fails a deletion test at row 4.
namespace EfxSafeBarrier
open Finset EfxReach EfxPriorityPool
lemma noVacancy (Y : Table 5 15) (d : is_partial_allocation Y)
    (c : ∀ i, i ≠ 3 → changed i (Y i)) (gain : win u X 3 (Y 3))
    (ok : ∀ a ∈ Y 3, val u 4 ((Y 3).erase a) ≤ val u 4 (Y 4)) : False := by
  have single := keysFor d c gain.le
  obtain ⟨r0,r1,h2⟩ := front d single c
  obtain ⟨t,tk,ts,sub⟩ := single 3
  have key3 : ∀ x ∈ K, 256 < cost 3 (insert x L) → x = 12 ∨ x = 13 := by decide
  have et := (key3 t tk (gt gain sub)).resolve_left (fun eq =>
    disjoint_left.mp (d 3 2 (by decide)) ts (h2.1 (by rw [eq];decide)))
  subst t
  obtain ⟨hi,lo⟩ := fourthCap d r0 r1 h2 ts (single 4) (c 4 (by decide))
  by_cases six : (6 : Fin 15) ∈ Y 3
  · have sup : ¬ Y 3 ⊆ X 3 := fun le => (not_lt_of_ge (below le 3)) gain
    obtain ⟨a,am,an⟩ := not_subset.mp sup
    have hot : ∀ x ∈ insert (13 : Fin 15) L, x ∉ X 3 →
        6 ∉ ({13,x} : B) ∧ 256 < cost 4 {13,x} := by decide
    obtain ⟨n,big⟩ := hot a (sub am) an
    have ss : ({13,a} : B) ⊆ (Y 3).erase 6 :=
      subset_erase.mpr ⟨insert_subset ts (singleton_subset_iff.mpr am),n⟩
    have le := (below ss 4).trans ((ok 6 six).trans (lo six))
    rw [cast_val] at le
    exact (not_le.mpr big) (by exact_mod_cast le)
  have paid : ∃ a ∈ G, a ∈ Y 3 := by
    by_contra! no
    have le : Y 3 ⊆ (insert (13 : Fin 15) low).erase 6 :=
      subset_erase.mpr ⟨noLabels sub no,six⟩
    exact (not_lt_of_ge (by decide : cost 3 ((insert (13 : Fin 15) low).erase 6) ≤ 256)) (gt gain le)
  obtain ⟨a,ag,am⟩ := paid
  have hot : ∀ x ∈ G, cost 3 {13,x} ≤ 256 ∧ 257 < cost 4 {13,x} := by decide
  have sup : ¬ Y 3 ⊆ {13,a} := fun le => (not_lt_of_ge (hot a ag).1) (gt gain le)
  obtain ⟨b,bm,bn⟩ := not_subset.mp sup
  have ss : ({13,a} : B) ⊆ (Y 3).erase b :=
    subset_erase.mpr ⟨insert_subset ts (singleton_subset_iff.mpr am),bn⟩
  have le := (below ss 4).trans ((ok b bm).trans hi)
  rw [cast_val] at le
  exact (not_le.mpr (hot a ag).2) (by exact_mod_cast le)

def next : Fin 5 → Fin 5 := ![1,2,3,4,0]
lemma direct (i : Fin 5) (g : Fin 15) (hg : g ∈ spare X) (j : Fin 5) :
    sends u X i g j ↔ j = next i := by
  have spareG : spare X = G := by decide
  rw [spareG] at hg
  have seat : ∀ r : Fin 5, key r ∈ X r := by decide
  have smaller : ∀ r : Fin 5, ∀ a ∈ G, 256 < cost (next r) {key r,a} ∧
      (∀ s : Fin 5, ∀ x ∈ ({key r,a} : B), cost s (({key r,a} : B).erase x) ≤ 256) := by decide
  have cyc : ∀ r s : Fin 5, key r = prev s → s = next r := by decide
  constructor
  · rintro ⟨S,sub,gain⟩
    have gm : g ∈ S := by
      by_contra no
      have le : S ⊆ X i := fun x hx => (mem_insert.mp (sub hx)).resolve_left
        (fun eq => no (eq ▸ hx))
      have weak : val u j (X i) ≤ own u X j := by
        by_cases eq : j = i
        · subst j;exact le_rfl
        exact (strictEF _ _ eq).le
      exact (not_lt_of_ge ((below le j).trans weak)) gain.2
    obtain ⟨t,tk,ts⟩ := existsKey j S gain.2.le
    have found : ∀ r : Fin 5, ∀ a ∈ G, ∀ x ∈ K, x ∈ insert a (X r) → x = key r := by decide
    exact cyc i j ((found i g hg t tk (sub ts)).symm.trans (labelled gain tk ts hg gm).2)
  rintro rfl
  obtain ⟨big,safe⟩ := smaller i g hg
  refine ⟨{key i,g},insert_subset (mem_insert_of_mem (seat i)) (singleton_subset_iff.mpr
    (mem_insert_self _ _)),?_,?_⟩
  · intro r a ha
    rw [cast_val,budget]
    exact_mod_cast safe r a ha
  unfold win
  rw [cast_val,budget]
  exact_mod_cast big
end EfxSafeBarrier

open Finset EfxReach EfxPriorityPool EfxSafeBarrier

theorem efx_five_two_spares_safe_transfer_barrier :
    ∃ (v : Fin 5 → Fin 15 → ℝ) (A : Table 5 15),
      (∀ i g, 0 < v i g) ∧ pass v A ∧
      (∀ i j, i ≠ j → EfxPriorityPool.val v i (A j) < own v A i) ∧
      (spare A).card = 2 ∧ (∀ i, EfxPriorityPool.val v i (spare A) ≤ own v A i) ∧
      (∀ i, ∀ g ∈ spare A, ∀ j, sends v A i g j ↔ j = EfxSafeBarrier.next i) ∧
      (∀ Y : Table 5 15, is_partial_allocation Y → (∀ i, Y i = A i ∨ gets v A i (Y i)) → ∀ i, Y i = A i) ∧
      (∀ Y : Table 5 15, is_partial_allocation Y → (∀ i, i ≠ 3 → Y i = A i ∨ gets v A i (Y i)) →
        win v A 3 (Y 3) → (∀ a ∈ Y 3, EfxPriorityPool.val v 4 ((Y 3).erase a) ≤ EfxPriorityPool.val v 4 (Y 4)) → False) ∧
      (∀ Y : Table 5 15, is_partial_allocation Y → ∀ r, r ≠ 3 → gets v A 3 (Y 3) → gets v A 3 (Y r) →
        (∀ i, i ≠ 3 → i ≠ r → own v A i ≤ EfxPriorityPool.val v i (Y i)) → False) ∧
      ∃ W : Table 5 15, pass v W ∧ (spare W).card = 0 ∧ ∀ i, win v A i (W i) := by
  exact ⟨EfxSafeBarrier.u,EfxSafeBarrier.X,EfxSafeBarrier.positive,startEF,strictEF,two,pool,direct,
    allKeep,noVacancy,noDouble,EfxSafeBarrier.Z,EfxSafeBarrier.finish⟩
