import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_efficient_blocked_sharp

Topic: fair_division   Node: c1e9918aa708

Provenance: original. Related work: IN-4034, OP-7. Steps 70, 72, 80 and 84, extending the marked exchange in efx_efficient_intersecting_objections. Compare arXiv:2503.01368 Section 5 on fixed extensions, arXiv:2612.45371 Section 4 on partial payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 102969, 102971 and 102977.

For every natural t with 2 ≤ t there exist a function u from Fin (2*t) and Fin (4*t+(t-1)) to the reals, an assignment X of a finite set of these goods to each of those 2t agents, and a finite set U of these goods satisfying ALL of the following. Write V for additive valuation. (1) For every agent i and good x, 0 < u i x < V (u i) (X i). (2) X is a partial allocation, so different agents have disjoint bundles. (3) Each X i has cardinality two. (4) U is disjoint from every X i. (5) Every good belongs either to U or to some X i. (6) U has cardinality t−1. (7) Each agent i values U strictly below X i. (8) For all agents i,j including equal ones and every x in X j, agent i values X j minus x strictly below X i. (9) For all i,j, i values X j strictly above X i if and only if i.val < t and j.val = t+i.val. (10) For every partial allocation Y of subsets of these goods with each i valuing Y i at least as much as X i, X i is a subset of Y i for all i. (11) EfxRound.FullEff u X univ holds, that is, Pareto efficiency for the multiset of sizes. (12) For every g in U and every agent j, some i different from j fails EfxTwin.Pass (u i) (X i) (insert g (X j)), so i envies after one deletion. (13) For every partial allocation Y paying each i at least the value of X i to i, if EfxTwin.Pass (u i) (Y i) (Y j) for every i different from j, then Y equals X.
-/

set_option maxHeartbeats 1400000
namespace EfxTightSpareCycle
open Finset EfxTwin

abbrev Agent (t : ℕ) := Fin (t+t)
abbrev Item (t : ℕ) := Fin ((t+t)+(t+t)+(t-1))

variable {t : ℕ}

def A (i : Fin t) : Agent t := Fin.castAdd t i
def B (i : Fin t) : Agent t := Fin.natAdd t i
def L (i : Agent t) : Item t := Fin.castAdd (t-1) (Fin.castAdd (t+t) i)
def R (i : Agent t) : Item t := Fin.castAdd (t-1) (Fin.natAdd (t+t) i)
def bonus (t : ℕ) (x : Fin (t-1)) : Item t := Fin.natAdd ((t+t)+(t+t)) x

def X (t : ℕ) (i : Agent t) : Finset (Item t) := {L i, R i}
def U (t : ℕ) : Finset (Item t) := univ.image (bonus t)

lemma casesAB (j : Agent t) : (∃ i : Fin t, j = A i) ∨ (∃ i : Fin t, j = B i) :=
  Fin.addCases (fun i => .inl ⟨i,rfl⟩) (fun i => .inr ⟨i,rfl⟩) j

lemma AB (i j : Fin t) : A i ≠ B j := by
  simp only [A,B,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

lemma Binj : Function.Injective (@B t) := by
  intro i j h
  simpa only [B,Fin.natAdd_inj] using h

lemma LR (i j : Agent t) : L i ≠ R j := by
  simp only [L,R,ne_eq,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

lemma Lnorm (i j : Agent t) : L i = L j ↔ i = j := by
  simp only [L,Fin.castAdd_inj]

lemma Rnorm (i j : Agent t) : R i = R j ↔ i = j := by
  simp only [R,Fin.castAdd_inj,Fin.natAdd_inj]

lemma pairs (i : Agent t) : (X t i).card = 2 := by
  simp [X,LR]

lemma separate (t : ℕ) : is_partial_allocation (X t) := by
  intro i j ne
  simp [X,Lnorm,Rnorm,LR,(LR i j).symm,ne.symm]

lemma number (t : ℕ) : (U t).card = t - 1 := by
  have bin : Function.Injective (bonus t) := fun _ _ e => by simpa only [bonus,Fin.natAdd_inj] using e
  rw [U,card_image_of_injective _ bin,card_univ,Fintype.card_fin]

lemma free (j : Agent t) : Disjoint (U t) (X t j) := by
  refine disjoint_left.mpr ?_
  intro x h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  simp only [X,L,R,bonus,mem_insert,mem_singleton,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

lemma cover (x : Item t) : x ∈ U t ∨ ∃ j, x ∈ X t j := by
  refine Fin.addCases (fun y => .inr ?_)
    (fun z => .inl (mem_image_of_mem (bonus t) (mem_univ z))) x
  refine Fin.addCases (fun i => ⟨i,mem_insert_self _ _⟩)
    (fun i => ⟨i,mem_insert_of_mem (mem_singleton_self _)⟩) y

def d (t : ℕ) : ℝ := (Fintype.card (Item t) : ℝ) + 2
def P (t : ℕ) : ℝ := (d t + 1)^2 + 10

lemma dlarge (t : ℕ) : 2 ≤ d t := by
  unfold d
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Item t))]

lemma Plarge (t : ℕ) : d t + 1 < P t := by
  unfold P
  nlinarith [dlarge t]

lemma cost (t : ℕ) : (Fintype.card (Item t) : ℝ) * (d t + 1) + 1 < P t := by
  have E : (Fintype.card (Item t) : ℝ) = d t - 2 := by unfold d; ring
  rw [E,P]
  nlinarith [dlarge t]

variable [NeZero t]

def u (t : ℕ) [NeZero t] : Agent t → Item t → ℝ := Fin.addCases
  (fun i x => if x = L (A i) then 2 * P t - d t else
              if x = R (A i) then d t else
              if x ∈ X t (B i) then P t + 1 else 1)
  (fun i x => if x = L (A (i+1)) then 2 * P t - d t else
              if x ∈ X t (B i) then P t else
              if x ∈ U t then d t + 1 else 1)

lemma uA (i : Fin t) (x : Item t) :
    u t (A i) x = if x = L (A i) then 2 * P t - d t else
      if x = R (A i) then d t else if x ∈ X t (B i) then P t + 1 else 1 := by
  simp only [u,A,Fin.addCases_left]

lemma uB (i : Fin t) (x : Item t) :
    u t (B i) x = if x = L (A (i+1)) then 2 * P t - d t else
      if x ∈ X t (B i) then P t else if x ∈ U t then d t + 1 else 1 := by
  simp only [u,B,Fin.addCases_right]

lemma own (i : Agent t) : EfxTwin.V (u t i) (X t i) = 2 * P t := by
  rw [EfxTwin.V,additive_valuation,X,sum_pair (LR _ _)]
  rcases casesAB i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [uA,uA,if_pos rfl,if_neg (LR _ _).symm,if_pos rfl]
    ring
  rw [uB,uB,if_neg (mt (Lnorm _ _).mp (AB _ _).symm),if_neg (LR _ _).symm,
    if_pos (show L (B j) ∈ X t (B j) by simp [X]),
    if_pos (show R (B j) ∈ X t (B j) by simp [X])]
  ring

lemma bounds (i : Agent t) (x : Item t) :
    0 < u t i x ∧ u t i x < EfxTwin.V (u t i) (X t i) := by
  rw [own]
  rcases casesAB i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [uA]
    split_ifs <;> constructor <;> linarith only [dlarge t,Plarge t]
  rw [uB]
  split_ifs <;> constructor <;> linarith only [dlarge t,Plarge t]

lemma strict (i j : Agent t) (x : Item t) (hx : x ∈ X t j) :
    EfxTwin.V (u t i) ((X t j).erase x) < EfxTwin.V (u t i) (X t i) := by
  obtain ⟨z,e⟩ := card_eq_one.mp (show ((X t j).erase x).card = 1 by
    rw [card_erase_of_mem hx,pairs])
  rw [e,EfxTwin.V,additive_valuation,sum_singleton]
  exact (bounds i z).2

open scoped Fin.CommRing in
lemma cycle (q : Fin t → Prop) (step : ∀ i, q i → q (i+1)) {i : Fin t} (init : q i) :
    ∀ j, q j := by
  have ih (k : ℕ) : q (i + (k : Fin t)) := by
    induction k with
    | zero => simpa using init
    | succ k h => simpa [add_assoc] using step _ h
  intro j
  simpa using ih (j-i).val

lemma spareA (i : Fin t) {x : Item t} (hx : x ∈ U t) : u t (A i) x = 1 := by
  have out (j : Agent t) : x ∉ X t j := disjoint_left.mp (free j) hx
  have a : x ≠ L (A i) := fun e => out (A i) (mem_insert.mpr (.inl e))
  have b : x ≠ R (A i) := fun e => out (A i) (mem_insert.mpr (.inr (mem_singleton.mpr e)))
  rw [uA,if_neg a,if_neg b,if_neg (out _)]

lemma spareB (i : Fin t) {x : Item t} (hx : x ∈ U t) : u t (B i) x = d t + 1 := by
  have out (j : Agent t) : x ∉ X t j := disjoint_left.mp (free j) hx
  have a : x ≠ L (A (i+1)) := fun e => out (A (i+1)) (mem_insert.mpr (.inl e))
  rw [uB,if_neg a,if_neg (out _),if_pos hx]

lemma charity (i : Agent t) : EfxTwin.V (u t i) (U t) < EfxTwin.V (u t i) (X t i) := by
  rw [own,EfxTwin.V,additive_valuation]
  have pos : 0 ≤ d t + 1 := by linarith [dlarge t]
  calc
    _ ≤ ∑ _x ∈ U t, (d t + 1) := by
      refine sum_le_sum ?_
      intro x hx
      rcases casesAB i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [spareA j hx]
        linarith [dlarge t]
      exact (spareB j hx).le
    _ ≤ ∑ _x : Item t, (d t + 1) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pos)
    _ < _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      linarith only [cost t,Plarge t,dlarge t]

lemma priceA (i : Fin t) {x : Item t} (h : x ∈ X t (B i)) : u t (A i) x = P t + 1 := by
  have out : x ∉ X t (A i) := disjoint_left.mp (separate t _ _ (AB i i).symm) h
  have a : x ≠ L (A i) := fun e => out (e.symm ▸ mem_insert_self _ _)
  have b : x ≠ R (A i) := fun e => out (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  rw [uA,if_neg a,if_neg b,if_pos h]

lemma priceB (i : Fin t) {x : Item t} (h : x ∈ X t (B i)) : u t (B i) x = P t := by
  have out : x ∉ X t (A (i+1)) := disjoint_left.mp (separate t _ _ (AB _ _).symm) h
  have a : x ≠ L (A (i+1)) := fun e => out (e.symm ▸ mem_insert_self _ _)
  rw [uB,if_neg a,if_pos h]

lemma small (i : Agent t) (S : Finset (Item t)) (x : Item t) {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (atx : u t i x ≤ w)
    (others : ∀ z ∈ S, z ≠ x → u t i z ≤ b) :
    EfxTwin.V (u t i) S ≤ (Fintype.card (Item t) : ℝ) * b + w := by
  let c (z : Item t) := b + if z = x then w else 0
  calc
    _ ≤ ∑ z ∈ S, c z := by
      refine sum_le_sum ?_
      intro z hz
      by_cases eq : z = x
      · subst z
        exact atx.trans (by simp [c,hb])
      simpa [c,eq] using others _ hz eq
    _ ≤ ∑ z, c z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro z _ _
      unfold c
      split <;> linarith)
    _ = _ := by
      unfold c
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ _)]

lemma needLarge (i : Agent t) (S : Finset (Item t)) (x : Item t)
    (paid : EfxTwin.V (u t i) (X t i) ≤ EfxTwin.V (u t i) S)
    (atx : u t i x ≤ P t + 1)
    (others : ∀ z ∈ S, z ≠ x → u t i z ≤ d t + 1) : False := by
  rw [own] at paid
  have h := paid.trans (small i S x (by linarith [dlarge t])
    (by linarith [dlarge t,Plarge t]) atx others)
  linarith only [h,cost t]

lemma needLight (i : Agent t) (S : Finset (Item t)) (x : Item t)
    (paid : EfxTwin.V (u t i) (X t i) ≤ EfxTwin.V (u t i) S)
    (atx : u t i x ≤ 2 * P t - d t)
    (others : ∀ z ∈ S, z ≠ x → u t i z ≤ 1) : False := by
  rw [own] at paid
  have h := paid.trans (small i S x zero_le_one
    (by linarith [dlarge t,Plarge t]) atx others)
  have E : (Fintype.card (Item t) : ℝ) = d t - 2 := by unfold d; ring
  linarith only [h,E]

omit [NeZero t] in
lemma oneLeft (j : Agent t) {S : Finset (Item t)} (miss : ¬ X t j ⊆ S) :
    ∃ x ∈ X t j, ∀ z ∈ S, z ≠ x → z ∉ X t j := by
  by_cases h : L j ∈ S
  · refine ⟨L j,mem_insert_self _ _,?_⟩
    intro z hz ne hm
    have e := mem_singleton.mp ((mem_insert.mp hm).resolve_left ne)
    exact miss (insert_subset h (singleton_subset_iff.mpr (e ▸ hz)))
  refine ⟨R j,mem_insert_of_mem (mem_singleton_self _),?_⟩
  intro z hz ne hm
  rcases mem_insert.mp hm with eq|eq
  · exact h (eq ▸ hz)
  exact ne (mem_singleton.mp eq)

lemma demandA (i : Fin t) {S : Finset (Item t)}
    (paid : EfxTwin.V (u t (A i)) (X t (A i)) ≤ EfxTwin.V (u t (A i)) S)
    (lost : L (A i) ∉ S) : X t (B i) ⊆ S := by
  by_contra miss
  obtain ⟨x,xm,only⟩ := oneLeft _ miss
  refine needLarge _ _ x paid (priceA i xm).le ?_
  intro z hz ne
  have neq : z ≠ L (A i) := fun e => lost (e ▸ hz)
  rw [uA,if_neg neq,if_neg (only _ hz ne)]
  split <;> linarith [dlarge t]

lemma demandB (i : Fin t) {S : Finset (Item t)}
    (paid : EfxTwin.V (u t (B i)) (X t (B i)) ≤ EfxTwin.V (u t (B i)) S)
    (lost : ¬ X t (B i) ⊆ S) : L (A (i+1)) ∈ S := by
  by_contra miss
  obtain ⟨x,xm,only⟩ := oneLeft _ lost
  refine needLarge _ _ x paid (by rw [priceB i xm]; linarith) ?_
  intro z hz ne
  have neq : z ≠ L (A (i+1)) := fun e => miss (e ▸ hz)
  rw [uB,if_neg neq,if_neg (only _ hz ne)]
  split <;> linarith [dlarge t]

lemma finishA (i : Fin t) {S : Finset (Item t)}
    (paid : EfxTwin.V (u t (A i)) (X t (A i)) ≤ EfxTwin.V (u t (A i)) S)
    (out : Disjoint S (X t (B i))) : X t (A i) ⊆ S := by
  have heavy : L (A i) ∈ S := by
    by_contra lost
    exact disjoint_left.mp out (demandA i paid lost (mem_insert_self _ _)) (mem_insert_self _ _)
  refine insert_subset heavy (singleton_subset_iff.mpr ?_)
  by_contra lost
  refine needLight _ _ (L (A i)) paid (by rw [uA,if_pos rfl]) ?_
  intro z hz ne
  have neq : z ≠ R (A i) := fun e => lost (e ▸ hz)
  rw [uA,if_neg ne,if_neg neq,if_neg (disjoint_left.mp out hz)]

lemma bonusB (i : Fin t) {S : Finset (Item t)}
    (paid : EfxTwin.V (u t (B i)) (X t (B i)) ≤ EfxTwin.V (u t (B i)) S)
    (out : Disjoint S (X t (B i))) : ∃ x ∈ U t, x ∈ S := by
  by_contra! lost
  refine needLight _ _ (L (A (i+1))) paid (by rw [uB,if_pos rfl]) ?_
  intro z hz ne
  have no : z ∉ U t := fun h => lost z h hz
  rw [uB,if_neg ne,if_neg (disjoint_left.mp out hz),if_neg no]

omit [NeZero t] in
lemma short (ht : 2 ≤ t) (Y : Agent t → Finset (Item t)) (dis : is_partial_allocation Y)
    (all : ∀ i : Fin t, ∃ x ∈ U t, x ∈ Y (B i)) : False := by
  choose s mem use using all
  have inj : Function.Injective s := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis _ _ (Binj.ne ne)) (use i) (eq.symm ▸ use j)
  have sub : univ.image s ⊆ U t := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,number] at count
  omega

lemma preserve (ht : 2 ≤ t) (Y : Agent t → Finset (Item t)) (dis : is_partial_allocation Y)
    (paid : ∀ i, EfxTwin.V (u t i) (X t i) ≤ EfxTwin.V (u t i) (Y i)) : ∀ i, X t i ⊆ Y i := by
  have out (i : Fin t) (lost : L (A i) ∉ Y (A i)) : Disjoint (Y (B i)) (X t (B i)) :=
    (dis _ _ (AB i i).symm).mono_right (demandA i (paid _) lost)
  have step (i : Fin t) (lost : L (A i) ∉ Y (A i)) : L (A (i+1)) ∉ Y (A (i+1)) := by
    have miss : ¬ X t (B i) ⊆ Y (B i) := fun sub =>
      disjoint_left.mp (out i lost) (sub (mem_insert_self _ _)) (mem_insert_self _ _)
    exact disjoint_left.mp (dis _ _ (AB _ _).symm) (demandB i (paid _) miss)
  have keepA (i : Fin t) : L (A i) ∈ Y (A i) := by
    by_contra lost
    have all := cycle (fun j => L (A j) ∉ Y (A j)) step (i:=i) lost
    exact short ht Y dis (fun j => bonusB j (paid _) (out j (all j)))
  have keepB (i : Fin t) : X t (B i) ⊆ Y (B i) := by
    by_contra lost
    exact disjoint_left.mp (dis _ _ (AB _ _)) (keepA (i+1)) (demandB i (paid _) lost)
  intro j
  rcases casesAB j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact finishA i (paid _) ((dis _ _ (AB _ _)).mono_right (keepB i))
  exact keepB i

lemma efficient (ht : 2 ≤ t) : EfxRound.FullEff (u t) (X t) univ := by
  intro Y p dis _ sz paid i
  have eq : X t i = Y i :=
    eq_of_subset_of_card_le (preserve ht Y dis paid i) (by rw [sz,pairs,pairs])
  rw [eq]

lemma high (i : Fin t) : EfxTwin.V (u t (A i)) (X t (A i)) <
    EfxTwin.V (u t (A i)) (X t (B i)) := by
  rw [own,EfxTwin.V,additive_valuation,X,sum_pair (LR _ _),
    priceA i (show L (B i) ∈ X t (B i) by simp [X]),
    priceA i (show R (B i) ∈ X t (B i) by simp [X])]
  linarith

lemma envy (i j : Agent t) :
    EfxTwin.V (u t i) (X t i) < EfxTwin.V (u t i) (X t j) ↔
      i.val < t ∧ j.val = t + i.val := by
  rcases casesAB i with ⟨i,rfl⟩|⟨i,rfl⟩
  · have E : ((A i).val < t ∧ j.val = t + (A i).val) ↔ j = B i := by
      simp [A,B,Fin.ext_iff,add_comm]
    rw [E]
    by_cases eq : j = B i
    · exact iff_of_true (eq.symm ▸ high i) eq
    refine iff_of_false ?_ eq
    by_cases self : j = A i
    · subst j
      exact lt_irrefl _
    have cheap (x : Item t) (hx : x ∈ X t j) : u t (A i) x = 1 := by
      have no := disjoint_left.mp (separate t _ _ self) hx
      have a : x ≠ L (A i) := fun e => no (mem_insert.mpr (.inl e))
      have b : x ≠ R (A i) := fun e => no (mem_insert.mpr (.inr (mem_singleton.mpr e)))
      rw [uA,if_neg a,if_neg b,if_neg (disjoint_left.mp (separate t _ _ eq) hx)]
    rw [own,EfxTwin.V,additive_valuation,X,sum_pair (LR _ _),
      cheap _ (mem_insert_self _ _),cheap _ (mem_insert_of_mem (mem_singleton_self _))]
    linarith [dlarge t,Plarge t]
  refine iff_of_false ?_ (fun h => ?_)
  · by_cases eq : j = B i
    · subst j
      exact lt_irrefl _
    have val (x : Item t) (hx : x ∈ X t j) :
        u t (B i) x = if x = L (A (i+1)) then 2*P t - d t else 1 := by
      rw [uB,if_neg (disjoint_left.mp (separate t _ _ eq) hx),
        if_neg (disjoint_left.mp (free j).symm hx)]
    rw [own,EfxTwin.V,additive_valuation,X,sum_pair (LR _ _),
      val _ (mem_insert_self _ _),val _ (mem_insert_of_mem (mem_singleton_self _)),
      if_neg (LR _ _).symm]
    split <;> linarith [dlarge t,Plarge t]
  simp only [B,Fin.val_natAdd] at h
  omega

lemma failB (i : Fin t) {g : Item t} (hg : g ∈ U t) :
    ¬ Pass (u t (A i)) (X t (A i)) (insert g (X t (B i))) := by
  intro ok
  have h := ok g (mem_insert_self _ _)
  rw [erase_insert (disjoint_left.mp (free _) hg)] at h
  exact (high i).not_ge h

lemma failA (i : Fin t) {g : Item t} (hg : g ∈ U t) :
    ¬ Pass (u t (B i)) (X t (B i)) (insert g (X t (A (i+1)))) := by
  intro ok
  let j := A (i+1)
  have h := ok (R j) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have ng : g ≠ R j := fun e => disjoint_left.mp (free j) hg (mem_insert.mpr (.inr (mem_singleton.mpr e)))
  have nl : g ≠ L j := fun e => disjoint_left.mp (free j) hg (mem_insert.mpr (.inl e))
  have eq : (insert g (X t j)).erase (R j) = {g,L j} := by
    ext z
    simp only [X,mem_erase,mem_insert,mem_singleton]
    have := LR j j
    grind
  rw [eq,own,EfxTwin.V,additive_valuation,sum_pair nl,spareB i hg,uB,if_pos rfl] at h
  linarith

open scoped Fin.CommRing in
lemma blocked (g : Item t) (hg : g ∈ U t) (j : Agent t) :
    ∃ i, i ≠ j ∧ ¬ Pass (u t i) (X t i) (insert g (X t j)) := by
  rcases casesAB j with ⟨i,rfl⟩|⟨i,rfl⟩
  · refine ⟨B (i-1),(AB _ _).symm,?_⟩
    have h := failA (i-1) hg
    rw [sub_add_cancel] at h
    exact h
  exact ⟨A i,AB _ _,failB i hg⟩

lemma fixed (ht : 2 ≤ t) (Y : Agent t → Finset (Item t)) (dis : is_partial_allocation Y)
    (paid : ∀ i, EfxTwin.V (u t i) (X t i) ≤ EfxTwin.V (u t i) (Y i))
    (fair : ∀ i j, i ≠ j → Pass (u t i) (Y i) (Y j)) : Y = X t := by
  have keep := preserve ht Y dis paid
  have extra (j : Agent t) (ne : Y j ≠ X t j) : ∃ g ∈ U t, g ∈ Y j := by
    by_contra! out
    apply ne
    refine Subset.antisymm ?_ (keep j)
    intro x hx
    rcases cover x with hu|⟨k,hk⟩
    · exact (out x hu hx).elim
    by_cases jk : j = k
    · exact jk.symm ▸ hk
    exact (disjoint_left.mp (dis j k jk) hx (keep k hk)).elim
  have force (i j : Agent t) (ne : i ≠ j)
      (bad : ∀ g ∈ U t, ¬ Pass (u t i) (X t i) (insert g (X t j)))
      (same : Y i = X t i) : Y j = X t j := by
    by_contra diff
    obtain ⟨g,hg,gj⟩ := extra j diff
    have sub := insert_subset gj (keep j)
    apply bad g hg
    intro x hx
    have h := fair i j ne x (sub hx)
    rw [same] at h
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase x sub)
      (fun y _ _ => (bounds i y).1.le)).trans h
  have bToA (i : Fin t) : Y (B i) = X t (B i) → Y (A (i+1)) = X t (A (i+1)) :=
    force _ _ (AB _ _).symm (fun _ h => failA i h)
  have aToB (i : Fin t) : Y (A i) = X t (A i) → Y (B i) = X t (B i) :=
    force _ _ (AB _ _) (fun _ h => failB i h)
  have some : ∃ i : Fin t, Y (B i) = X t (B i) := by
    by_contra! no
    exact short ht Y dis (fun i => extra _ (no i))
  obtain ⟨i,hi⟩ := some
  have all := cycle (fun j => Y (B j) = X t (B j))
    (fun j h => aToB _ (bToA j h)) (i:=i) hi
  funext j
  rcases casesAB j with ⟨j,rfl⟩|⟨j,rfl⟩
  · simpa using bToA (j-1) (all _)
  exact all j

end EfxTightSpareCycle

open Finset EfxTwin EfxTightSpareCycle

theorem efx_efficient_blocked_sharp (t : ℕ) (ht : 2 ≤ t) :
    ∃ (u : Fin (2*t) → Fin (4*t+(t-1)) → ℝ) (X : Fin (2*t) → EfxTwin.Bag (4*t+(t-1)))
      (U : EfxTwin.Bag (4*t+(t-1))),
      (∀ i x, 0 < u i x ∧ u i x < EfxTwin.V (u i) (X i)) ∧
      is_partial_allocation X ∧ (∀ i, (X i).card = 2) ∧
      (∀ i, Disjoint U (X i)) ∧ (∀ x, x ∈ U ∨ ∃ i, x ∈ X i) ∧ U.card = t - 1 ∧
      (∀ i, EfxTwin.V (u i) U < EfxTwin.V (u i) (X i)) ∧
      (∀ i j, ∀ x ∈ X j, EfxTwin.V (u i) ((X j).erase x) < EfxTwin.V (u i) (X i)) ∧
      (∀ i j, EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (X j) ↔
        i.val < t ∧ j.val = t + i.val) ∧
      (∀ Y, is_partial_allocation Y →
        (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) →
        ∀ i, X i ⊆ Y i) ∧
      EfxRound.FullEff u X univ ∧
      (∀ g ∈ U, ∀ j, ∃ i, i ≠ j ∧ ¬ EfxTwin.Pass (u i) (X i) (insert g (X j))) ∧
      ∀ Y, is_partial_allocation Y →
        (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) →
        (∀ i j, i ≠ j → EfxTwin.Pass (u i) (Y i) (Y j)) → Y = X := by
  let _ : NeZero t := ⟨by omega⟩
  rw [show 2*t = t+t by omega,show 4*t = (t+t)+(t+t) by omega]
  exact ⟨u t,X t,U t,bounds,separate t,pairs,free,cover,number t,charity,strict,
    EfxTightSpareCycle.envy,preserve ht,efficient ht,blocked,EfxTightSpareCycle.fixed ht⟩
