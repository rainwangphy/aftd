import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# efx_first_offer_seat_changes

Topic: fair_division   Node: d91fd87287de

Provenance: original. Related work: OP-7, IN-4034. The initial market in experiments 103384 and 103389 suggested four singleton bundles with one long bundle. Simplified in 103392. Explicit attainments in 103415 correct the singleton identities in 103414. Use EfxDepth.singleton_iff in step 84. Compare arXiv:2503.01368 Section 5 on fixed assignments and arXiv:2612.18859 on EF1 repair under changed valuations. See state/campaigns/efx_additive_exists_of_five_le/walk.md.

For every natural n at least 4 consider the specific additive market EfxReassembly.u n. There are n+1 agents and 2n+3 goods, numbered from zero. The first n goods are worth n+3 to everyone. Good n is worth n+3 to all but the last agent and 1 to the last agent. Each of the n+2 goods numbered above n is worth 1 to everyone. All entries are positive. There exists a disjoint partial EFX allocation, the unassigned pool consisting of exactly one good and valued no higher than the own bundle by every agent, with a singleton at each of the first n agents and precisely the set of all goods numbered above n at the last. In every disjoint partial EFX allocation covering the complement of a nonempty pool D of size at most n−2, in which everyone covers the entire pool and each spare can individually be put with some agent with every other agent passing the deletion tests, no agent receives that set of all goods numbered above n and there are at most max(1, |D|−1) singleton bundles. Moreover for every k with 2 ≤ k ≤ n−2 there exists such a qualifying allocation with exactly k spare goods and k−1 singletons.
-/

set_option maxHeartbeats 1400000
namespace EfxReassembly
open Finset EfxTwin
abbrev Row (n : ℕ) := Fin (n+1)
abbrev Item (n : ℕ) := Fin (2*n+3)
abbrev Box (n : ℕ) := Finset (Item n)
def u (n : ℕ) (i : Row n) (g : Item n) : ℝ :=
  if g.val < n ∨ (g.val = n ∧ i.val < n) then (n:ℝ)+3 else 1
def Low (n : ℕ) : Box n := univ.filter fun g => n < g.val
def Ans (n : ℕ) (X : Row n → Box n) (U : Box n) :=
  is_partial_allocation X ∧ (∀ i j, i ≠ j → Pass (u n i) (X i) (X j)) ∧
  (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
  (∀ i, EfxTwin.V (u n i) U ≤ EfxTwin.V (u n i) (X i)) ∧
  U.Nonempty ∧ U.card ≤ n+1-3 ∧ EfxDepth.Ready (u n) X U 1

variable {n : ℕ}

lemma lowcard (n : ℕ) : (Low n).card = n+2 := by
  let z : Item n := ⟨n,by omega⟩
  have eq : Low n = Ioi z := by
    ext x
    simp only [Low,mem_filter,mem_univ,true_and,mem_Ioi]
    rfl
  rw [eq,Fin.card_Ioi]
  change 2*n+3 - 1 - n = n+2
  omega

lemma lowval (i : Row n) : EfxTwin.V (u n i) (Low n) = (n:ℝ)+2 := by
  unfold EfxTwin.V additive_valuation
  calc
    _ = ∑ _x ∈ Low n, (1:ℝ) := by
      refine sum_congr rfl ?_
      intro x hx
      have lt := (mem_filter.mp hx).2
      exact if_neg (by omega)
    _ = _ := by simp [lowcard]

lemma pos (i : Row n) (g : Item n) : 0 < u n i g := by
  unfold u
  split <;> positivity

lemma cheap (i : Row n) (S : Box n) (sub : S ⊆ Low n) :
    EfxTwin.V (u n i) S ≤ (n:ℝ)+2 := by
  rw [← lowval i]
  exact sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => (pos i y).le)

lemma costly (i : Row n) (S : Box n) {g : Item n} (gs : g ∈ S)
    (big : g.val < n ∨ (g.val = n ∧ i.val < n)) :
    (n:ℝ)+3 ≤ EfxTwin.V (u n i) S := by
  have a : EfxTwin.V (u n i) {g} = (n:ℝ)+3 := by
    rw [EfxTwin.V,additive_valuation,sum_singleton,u,if_pos big]
  rw [← a]
  exact sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr gs) (fun y _ _ => (pos i y).le)

lemma excess (i : Row n) (S : Box n) {g : Item n} (gs : g ∈ S)
    (big : g.val < n ∨ (g.val = n ∧ i.val < n)) (sz : 1 < S.card) :
    (n:ℝ)+3 < EfxTwin.V (u n i) S := by
  have a : EfxTwin.V (u n i) {g} = (n:ℝ)+3 := by
    rw [EfxTwin.V,additive_valuation,sum_singleton,u,if_pos big]
  rw [← a]
  apply EfxTwin.sm (pos i)
  exact ⟨singleton_subset_iff.mpr gs,by
    intro bad
    have le := card_le_card bad
    simp at le
    omega⟩

lemma rigid {X : Row n → Box n} {U : Box n} (ok : Ans n X U) (i j : Row n)
    (pay : EfxTwin.V (u n i) (X i) ≤ (n:ℝ)+3) {g : Item n} (gj : g ∈ X j)
    (big : g.val < n ∨ (g.val = n ∧ i.val < n)) : (X j).card ≤ 2 := by
  by_contra! lt
  obtain ⟨x,xm⟩ := card_pos.mp (show 0 < ((X j).erase g).card by
    rw [card_erase_of_mem gj]
    omega)
  obtain ⟨ne,hx⟩ := mem_erase.mp xm
  have cmp : EfxTwin.V (u n i) ((X j).erase x) ≤ EfxTwin.V (u n i) (X i) := by
    by_cases eq : i = j
    · rw [← eq]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y _ _ => (pos i y).le)
    exact ok.2.1 i j eq x hx
  exact (excess i _ (mem_erase.mpr ⟨ne.symm,gj⟩) big
    (by rw [card_erase_of_mem hx]; omega)).not_ge (cmp.trans pay)


lemma alone {X : Row n → Box n} {U : Box n} (ok : Ans n X U) (i j : Row n)
    (pay : EfxTwin.V (u n i) (X i) < (n:ℝ)+3) {g : Item n} (gj : g ∈ X j)
    (big : g.val < n ∨ (g.val = n ∧ i.val < n)) : X j = {g} := by
  by_contra diff
  obtain ⟨x,hx,notx⟩ : ∃ x ∈ X j, x ∉ ({g} : Box n) := by
    by_contra! h
    exact diff (Subset.antisymm (fun x t => h x t) (singleton_subset_iff.mpr gj))
  have ne : x ≠ g := fun e => notx (mem_singleton.mpr e)
  have cmp : EfxTwin.V (u n i) ((X j).erase x) ≤ EfxTwin.V (u n i) (X i) := by
    by_cases eq : i = j
    · rw [← eq]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y _ _ => (pos i y).le)
    exact ok.2.1 i j eq x hx
  exact pay.not_ge ((costly i _ (mem_erase.mpr ⟨ne.symm,gj⟩) big).trans cmp)


end EfxReassembly

open Finset EfxTwin EfxReassembly

lemma EfxReassembly.noempty {n : ℕ} (hn : 4 ≤ n) {X : Row n → Box n} {U : Box n} (ok : Ans n X U) :
    ∀ i, ∃ g ∈ X i, g.val ≤ n := by
  classical
  intro i
  by_contra! none
  have cfg := ok
  obtain ⟨_, _, free, full, charity, _, bound, ready⟩ := cfg
  have sub : X i ⊆ Low n := fun g hg => mem_filter.mpr ⟨mem_univ _, none g hg⟩
  have pay : EfxTwin.V (u n i) (X i) < (n : ℝ) + 3 :=
    (cheap i (X i) sub).trans_lt (by linarith)
  let mark (k : Fin n) : Item n := ⟨k.val, by omega⟩
  have small (k : Fin n) : (mark k).val < n := k.isLt
  -- The n regular keys must occupy n distinct singleton seats other than i.
  have seats (k : Fin n) : ∃ j, j ≠ i ∧ X j = {mark k} := by
    rcases full (mark k) with spare | ⟨j, hj⟩
    · exact (pay.not_ge ((costly i U spare (Or.inl (small k))).trans (charity i))).elim
    have ne : j ≠ i := by
      intro e
      subst j
      exact (none _ hj).not_ge (small k).le
    exact ⟨j, ne, alone ok i j pay hj (Or.inl (small k))⟩
  choose seat hs using seats
  have inj : Function.Injective seat := by
    intro a b e
    have eq : ({mark a} : Box n) = {mark b} :=
      (hs a).2.symm.trans ((congrArg X e).trans (hs b).2)
    have hit : mark a ∈ ({mark b} : Box n) := by
      rw [← eq]
      exact mem_singleton_self _
    have same : mark a = mark b := mem_singleton.mp hit
    exact Fin.ext (congrArg (fun t : Item n => t.val) same)
  have all : univ.image seat = univ.erase i := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun k _ => mem_erase.mpr ⟨(hs k).1, mem_univ _⟩
    rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ i)]
    simp [Row]
  have each (j : Row n) (ne : j ≠ i) : ∃ k, X j = {mark k} := by
    have h : j ∈ univ.image seat := by
      rw [all]
      exact mem_erase.mpr ⟨ne, mem_univ _⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact ⟨k, (hs k).2⟩
  have outside (g : Item n) (large : n ≤ g.val) : g ∈ U ∨ g ∈ X i := by
    rcases full g with spare | ⟨j, hj⟩
    · exact Or.inl spare
    by_cases e : j = i
    · exact Or.inr (e ▸ hj)
    obtain ⟨k, hk⟩ := each j e
    rw [hk] at hj
    have eq := mem_singleton.mp hj
    rw [eq] at large
    exact ((small k).not_ge large).elim
  -- The special good is spare, so charity forces i to be the last agent.
  let z : Item n := ⟨n, by omega⟩
  have zv : z.val = n := rfl
  have spare : z ∈ U :=
    (outside z zv.ge).resolve_right (fun h => (none _ h).not_ge zv.le)
  have last : n ≤ i.val := Nat.le_of_not_gt fun hi =>
    pay.not_ge ((costly i U spare (Or.inr ⟨zv, hi⟩)).trans (charity i))
  obtain ⟨j, accept⟩ := EfxDepth.singleton_iff.mp ready z spare
  have ji : j = i := by
    by_contra ne
    obtain ⟨k, hk⟩ := each j ne
    have key : mark k ∈ X j := by rw [hk]; exact mem_singleton_self _
    have le := accept i (Ne.symm ne) z (mem_insert_self _ _)
    rw [erase_insert (disjoint_left.mp (free j) spare)] at le
    exact pay.not_ge ((costly i (X j) key (Or.inl (small k))).trans le)
  subst j
  -- Too many low goods remain with i for any regular agent to accept this insertion.
  have lows : Low n ⊆ U ∪ X i := fun g hg =>
    mem_union.mpr (outside g (mem_filter.mp hg).2.le)
  have tally := (card_le_card lows).trans (card_union_le _ _)
  rw [lowcard] at tally
  have many : 2 ≤ (X i).card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (X i).card by omega)
  have zx : z ≠ x := fun e => (none _ (e.symm ▸ hx : z ∈ X i)).not_ge zv.le
  have present : z ∈ (insert z (X i)).erase x :=
    mem_erase.mpr ⟨zx, mem_insert_self _ _⟩
  have cnt : 1 < ((insert z (X i)).erase x).card := by
    rw [card_erase_of_mem (mem_insert_of_mem hx),
      card_insert_of_notMem (disjoint_left.mp (free i) spare)]
    omega
  let a : Row n := ⟨0, by omega⟩
  have av : a.val < n := by change 0 < n; omega
  have ai : a ≠ i := fun e => av.not_ge (e.symm ▸ last : n ≤ a.val)
  obtain ⟨k, hk⟩ := each a ai
  have price : EfxTwin.V (u n a) (X a) = (n : ℝ) + 3 := by
    unfold EfxTwin.V additive_valuation
    rw [hk, sum_singleton]
    simp [u, small k]
  have too := excess a _ present (Or.inr ⟨zv, av⟩) cnt
  exact too.not_ge ((accept a ai x (mem_insert_of_mem hx)).trans price.le)

open Finset EfxTwin EfxReassembly

lemma EfxReassembly.countX {n : ℕ} (hn : 4 ≤ n) {X : Row n → Box n} {U : Box n} (ok : Ans n X U)
    (high : ∀ i, ∃ g ∈ X i, g.val ≤ n) :
    (univ.filter fun i => (X i).card = 1).card ≤ max 1 (U.card - 1) := by
  classical
  by_cases few : (univ.filter fun i => (X i).card = 1).card ≤ 1
  · exact few.trans (le_max_left _ _)
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp (lt_of_not_ge few)
  obtain ⟨i,one,lt⟩ : ∃ i, (X i).card = 1 ∧ i.val < n := by
    by_cases al : a.val < n
    · exact ⟨a,(mem_filter.mp ha).2,al⟩
    have ne : a.val ≠ b.val := fun e => diff (Fin.ext e)
    have aa : a.val < n + 1 := a.isLt
    have bb : b.val < n + 1 := b.isLt
    exact ⟨b,(mem_filter.mp hb).2,by omega⟩
  have pay : EfxTwin.V (u n i) (X i) ≤ (n:ℝ)+3 := by
    obtain ⟨g,eq⟩ := card_eq_one.mp one
    rw [eq]
    simp only [EfxTwin.V,additive_valuation,sum_singleton]
    unfold u
    split
    · exact le_rfl
    have four : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [four]
  have cap (j) : (X j).card ≤ 2 := by
    obtain ⟨g,gj,le⟩ := high j
    rcases le.lt_or_eq with gl|ge
    · exact rigid ok i j pay gj (.inl gl)
    exact rigid ok i j pay gj (.inr ⟨ge,lt⟩)
  have bound : (univ.filter fun j => (X j).card = 1).card + (∑ j, (X j).card) ≤ (n+1)*2 := by
    rw [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    calc
      _ ≤ ∑ _j : Row n, (2 : ℕ) := by
        refine sum_le_sum fun j _ => ?_
        have c := cap j
        split <;> omega
      _ = (n+1)*2 := by simp [Row]
  have sep : Disjoint U (univ.biUnion X) := by
    refine disjoint_left.mpr fun g gu gm => ?_
    obtain ⟨j,_,gj⟩ := mem_biUnion.mp gm
    exact disjoint_left.mp (ok.2.2.1 j) gu gj
  have full : U ∪ univ.biUnion X = univ := by
    apply eq_univ_of_forall
    intro g
    rcases ok.2.2.2.1 g with gu|⟨j,gj⟩
    · exact mem_union_left _ gu
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,gj⟩)
  have total := congrArg card full
  rw [card_union_of_disjoint sep,card_biUnion (fun a _ b _ => ok.1 a b),card_univ] at total
  have all : Fintype.card (Item n) = 2*n+3 := Fintype.card_fin _
  rw [all] at total
  exact le_max_of_le_right (by omega)

open Finset EfxTwin EfxReassembly

lemma EfxReassembly.initialX {n : ℕ} (hn : 4 ≤ n) :
    ∃ (X : Row n → Box n) (U : Box n), is_partial_allocation X ∧
      (∀ i j, i ≠ j → Pass (u n i) (X i) (X j)) ∧
      (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
      (∀ i, EfxTwin.V (u n i) U ≤ EfxTwin.V (u n i) (X i)) ∧
      U.card = 1 ∧ (∀ i, i.val < n → (X i).card = 1) ∧ X (Fin.last n) = Low n := by
  let tag (i : Row n) : Item n := ⟨i.val,by have := i.isLt; omega⟩
  let g : Item n := tag (Fin.last n)
  let X (i : Row n) : Box n := if i.val < n then {tag i} else Low n
  have vg : g.val = n := rfl
  have single (i : Row n) (hi : i.val < n) : X i = {tag i} := if_pos hi
  have pile (i : Row n) (hi : ¬ i.val < n) : X i = Low n := if_neg hi
  have last : X (Fin.last n) = Low n := pile _ (by simp)
  have label (i : Row n) (x : Item n) (hx : x ∈ X i) :
      min x.val n = i.val ∧ x.val ≠ n := by
    by_cases hi : i.val < n
    · rw [single i hi] at hx
      rw [mem_singleton.mp hx]
      exact ⟨min_eq_left hi.le,hi.ne⟩
    rw [pile i hi] at hx
    have above : n < x.val := (mem_filter.mp hx).2
    have lim := i.isLt
    omega
  have pay (i : Row n) (hi : i.val < n) :
      (n:ℝ) + 3 ≤ EfxTwin.V (u n i) (X i) := by
    rw [single i hi]
    exact costly i _ (mem_singleton_self (tag i)) (.inl hi)
  have floor (i : Row n) : (n:ℝ) + 2 ≤ EfxTwin.V (u n i) (X i) := by
    by_cases hi : i.val < n
    · exact (show (n:ℝ) + 2 ≤ (n:ℝ) + 3 by linarith).trans (pay i hi)
    rw [pile i hi,lowval i]
  refine ⟨X,{g},?_,?_,?_,?_,?_,card_singleton _,?_,last⟩
  · intro i j ne
    exact disjoint_left.mpr fun x xi xj =>
      ne (Fin.ext ((label i x xi).1.symm.trans (label j x xj).1))
  · intro i j _ x hx
    by_cases hj : j.val < n
    · rw [single j hj] at hx ⊢
      rw [mem_singleton.mp hx,erase_singleton]
      have z : EfxTwin.V (u n i) ∅ = 0 := by rw [EfxTwin.V,additive_valuation,sum_empty]
      rw [z]
      exact (show (0:ℝ) ≤ n + 2 by positivity).trans (floor i)
    rw [pile j hj]
    exact (cheap i _ (erase_subset _ _)).trans (floor i)
  · intro i
    exact disjoint_singleton_left.mpr (fun t => (label i g t).2 vg)
  · intro x
    rcases lt_trichotomy x.val n with hx|hx|hx
    · let i : Row n := ⟨x.val,by omega⟩
      refine .inr ⟨i,?_⟩
      rw [single i hx]
      exact mem_singleton.mpr (Fin.ext rfl)
    · exact .inl (mem_singleton.mpr (Fin.ext (hx.trans vg.symm)))
    · refine .inr ⟨Fin.last n,?_⟩
      rw [last]
      exact mem_filter.mpr ⟨mem_univ _,hx⟩
  · intro i
    have one : EfxTwin.V (u n i) {g} = u n i g := by
      rw [EfxTwin.V,additive_valuation,sum_singleton]
    rw [one]
    by_cases hi : i.val < n
    · rw [u,if_pos (Or.inr ⟨vg,hi⟩)]
      exact pay i hi
    rw [u,if_neg (by omega)]
    have nh : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have small : (1:ℝ) ≤ (n:ℝ)+2 := by linarith only [nh]
    exact small.trans (floor i)
  · intro i hi
    rw [single i hi,card_singleton]

open Finset EfxTwin EfxReassembly

lemma EfxReassembly.realize {n k : ℕ} (hn : 4 ≤ n) (a : 2 ≤ k) (b : k ≤ n-2) :
    ∃ (X : Row n → Box n) (U : Box n), Ans n X U ∧ U.card = k ∧
      (univ.filter fun i => (X i).card = 1).card = k-1 := by
  classical
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset (Row n)))
    (n := k-1) (by rw [card_univ,Fintype.card_fin];omega)
  let H (i : Row n) : Item n := ⟨n-i.val,by omega⟩
  let l (i : Row n) : Item n := ⟨n+1+i.val,by have := i.isLt; omega⟩
  have hi (i) : (H i).val ≤ n := Nat.sub_le _ _
  have li (i) : l i ∈ Low n := mem_filter.mpr ⟨mem_univ _,by change n < n+1+i.val;omega⟩
  have hl (i j) : H i ≠ l j := by
    intro eq
    have t := hi i
    rw [eq] at t
    exact (mem_filter.mp (li j)).2.not_ge t
  have hinj : Function.Injective H := by
    intro i j eq
    have h : n-i.val=n-j.val := congrArg (fun x : Item n => x.val) eq
    apply Fin.ext
    have := i.isLt
    have q := j.isLt
    omega
  have linj : Function.Injective l := by
    intro i j eq
    have h : n+1+i.val=n+1+j.val := congrArg (fun x : Item n => x.val) eq
    exact Fin.ext (Nat.add_left_cancel h)
  let X (i) : Box n := if i ∈ S then {H i} else {H i,l i}
  let T := (univ \ S).image l
  let U := Low n \ T
  have inLow : T ⊆ Low n := image_subset_iff.mpr fun i _ => li _
  have count : U.card = k := by
    unfold U
    rw [card_sdiff_of_subset inLow,lowcard]
    unfold T
    rw [card_image_of_injective _ linj,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,sz]
    omega
  have hit (i) : H i ∈ X i := by unfold X;split <;> simp
  have charX (i) {x} (hx : x ∈ X i) : x = H i ∨ (i ∉ S ∧ x = l i) := by
    unfold X at hx
    split at hx
    · exact .inl (mem_singleton.mp hx)
    · next ns => exact (mem_insert.mp hx).imp_right (fun v => ⟨ns,mem_singleton.mp v⟩)
  have pay (i) : (n:ℝ)+3 ≤ EfxTwin.V (u n i) (X i) := by
    apply costly _ _ (hit i)
    change n-i.val < n ∨ (n-i.val = n ∧ i.val < n)
    omega
  have small (i) {P : Box n} (c : P.card ≤ 2) : Pass (u n i) (X i) P := by
    intro x hx
    have r := card_erase_add_one hx
    have pa : (P.erase x).card = 0 ∨ (P.erase x).card = 1 := by omega
    refine le_trans ?_ (pay i)
    rcases pa with empty|one
    · rw [card_eq_zero.mp empty,EfxTwin.V,additive_valuation,sum_empty]
      positivity
    obtain ⟨z,ze⟩ := card_eq_one.mp one
    rw [ze,EfxTwin.V,additive_valuation,sum_singleton]
    unfold u
    split <;> first | exact le_rfl | linarith [Nat.cast_nonneg (α:=ℝ) n]
  have nc (i) (t : i ∉ S) : (X i).card = 2 := by
    simp [X,t,hl i i]
  have sc (i) (t : i ∈ S) : (X i).card = 1 := by simp [X,t]
  have singles : (univ.filter fun i => (X i).card = 1) = S := by
    ext i
    by_cases t : i ∈ S
    · simp [sc i t,t]
    simp [nc i t,t]
  refine ⟨X,U,⟨?_,?_,?_,?_,?_,card_pos.mp (by omega),by omega,?_⟩,count,by rwa [singles]⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases charX i hx with rfl|⟨_,rfl⟩
    · rcases charX j hy with eq|⟨_,eq⟩
      · exact ne (hinj eq)
      exact hl i j eq
    rcases charX j hy with eq|⟨_,eq⟩
    · exact hl j i eq.symm
    exact ne (linj eq)
  · intro i j _
    apply small
    by_cases s : j ∈ S
    · rw [sc _ s]; omega
    exact (nc _ s).le
  · intro i
    refine disjoint_left.mpr fun x xu xi => ?_
    obtain ⟨lo,nt⟩ := mem_sdiff.mp xu
    rcases charX i xi with rfl|⟨ns,rfl⟩
    · exact (mem_filter.mp lo).2.not_ge (hi i)
    exact nt (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,ns⟩,rfl⟩)
  · intro g
    by_cases h : g.val ≤ n
    · let i : Row n := ⟨n-g.val,by omega⟩
      have eq : H i = g := Fin.ext (show n-(n-g.val)=g.val by omega)
      exact .inr ⟨i,eq ▸ hit i⟩
    by_cases gt : g ∈ T
    · obtain ⟨i,im,rfl⟩ := mem_image.mp gt
      exact .inr ⟨i,by simp [X,(mem_sdiff.mp im).2]⟩
    exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩,gt⟩)
  · intro i
    exact (cheap i U sdiff_subset).trans (le_trans (by linarith) (pay i))
  apply EfxDepth.singleton_iff.mpr
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < S.card by omega)
  intro g _
  refine ⟨i,fun j _ => small j ?_⟩
  have := card_insert_le g (X i)
  rw [sc i im] at this
  exact this

open Finset EfxTwin EfxReassembly

theorem efx_first_offer_seat_changes {n : ℕ} (hn : 4 ≤ n) :
    (∀ i g, 0 < u n i g) ∧
    (∃ (X : Row n → Box n) (U : Box n), is_partial_allocation X ∧
      (∀ i j, i ≠ j → Pass (u n i) (X i) (X j)) ∧
      (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
      (∀ i, EfxTwin.V (u n i) U ≤ EfxTwin.V (u n i) (X i)) ∧
      U.card = 1 ∧ (∀ i, i.val < n → (X i).card = 1) ∧ X (Fin.last n) = Low n) ∧
    (∀ (Y : Row n → Box n) (D : Box n), Ans n Y D →
      (∀ i, Y i ≠ Low n) ∧
      (univ.filter fun i => (Y i).card = 1).card ≤ max 1 (D.card - 1)) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ n-2 → ∃ (Y : Row n → Box n) (D : Box n), Ans n Y D ∧
      D.card = k ∧ (univ.filter fun i => (Y i).card = 1).card = k-1) := by
  refine ⟨fun i g => EfxReassembly.pos i g,initialX hn,?_,fun _ => realize hn⟩
  intro Y D ok
  have paid := noempty hn ok
  refine ⟨?_,countX hn ok paid⟩
  intro i eq
  obtain ⟨g,hg,le⟩ := paid i
  rw [eq] at hg
  exact (mem_filter.mp hg).2.not_ge le
