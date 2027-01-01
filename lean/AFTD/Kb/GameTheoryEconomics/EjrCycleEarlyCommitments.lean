import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_cycle_early_commitments

Topic: social_choice   Node: 2ff2d8e92a26

Provenance: original. Related work: Related work: IN-3719, OP-22, arXiv:2007.01795 §7.1 Question 2. The prefix-EJR impossibility in arXiv:2612.35194 adds weak Pareto optimality. Compare sequential decisions with current approvals observed in arXiv:2306.14858. Here the approval cycle is fixed, but the assignment of names to its positions is initially hidden. Experiment 97297. The sharp number of irrevocable choices possible without seeing future claims. This leaves the full-information question open.

There are n voters and n candidates, n a positive multiple of four. In EJRCycle.ballot hn, voter i approves positions i and i+1 modulo n. R maps each hidden labeling π (a permutation from candidate names to positions) to a permutation from ranks to names. EJROnline.Blind R means that if two labelings give equal observed positions at every rank below i then R chooses the same name at rank i. EJRCycle.Can hn s ρ means there is an ordering σ agreeing with ρ through the first s ranks and satisfying EJR at all prefix sizes k ≤ n, with winners those c with σ.symm c below k. For each such n, the theorem concludes the conjunction of the following two assertions. (1) For every natural k with 2k<n, every positive natural l and every set of voters G, is_ejr_cohesive_group (EJRCycle.ballot hn) k l G is false. AND (2) For every natural number s with s ≤ n/2 and for every R satisfying EJROnline.Blind R, the proposition that EJRCycle.Can hn s ((R π).trans π) holds for every permutation π is equivalent to s ≤ n/4+1. Both (1) and (2) are conclusions under exactly the assumptions 0<n and 4 divides n.
-/

namespace EJRCycle
open Finset

def atPos {n : ℕ} (hn : 0 < n) (j : ℕ) : Fin n := ⟨j % n, Nat.mod_lt _ hn⟩
def ballot {n : ℕ} (hn : 0 < n) (i : Fin n) : Finset (Fin n) :=
  {i,atPos hn (i.val+1)}
def Good {n : ℕ} (hn : 0 < n) (W : Finset (Fin n)) : Prop :=
  ∀ i : ℕ, atPos hn i ∈ W ∨ atPos hn (i+1) ∈ W ∨ atPos hn (i+2) ∈ W

variable {n k ℓ : ℕ}

lemma ballot_atPos (hn : 0 < n) (i : ℕ) :
    ballot hn (atPos hn i) = {atPos hn i, atPos hn (i+1)} := by
  have e : atPos hn ((atPos hn i).val+1) = atPos hn (i+1) := by
    apply Fin.ext
    change (i % n + 1) % n = (i + 1) % n
    rw [Nat.mod_add_mod]
  unfold ballot
  rw [e]

lemma next_ne (hn : 0 < n) (hn4 : 4 ≤ n) (i : ℕ) :
    atPos hn i ≠ atPos hn (i+1) := by
  intro e
  have h := congrArg Fin.val e
  change i % n = (i+1) % n at h
  have r : (i % n + 1) % n = (i+1) % n := by rw [Nat.mod_add_mod]
  rw [← r] at h
  have l := Nat.mod_lt i hn
  by_cases small : i % n + 1 < n
  · rw [Nat.mod_eq_of_lt small] at h
    omega
  rw [show i % n + 1 = n by omega, Nat.mod_self] at h
  omega

-- A positive common approval can occur only at two consecutive voters.
lemma cohesive_span (hn : 0 < n) (hl : 1 ≤ ℓ) {G : Finset (Fin n)}
    (h : is_ejr_cohesive_group (ballot hn) k ℓ G) :
    ∃ i : ℕ, G ⊆ {atPos hn i, atPos hn (i+1)} := by
  obtain ⟨c,hc⟩ := card_pos.mp (hl.trans h.2)
  refine ⟨c.val + (n-1),fun v hv => ?_⟩
  have cv := (mem_filter.mp hc).2 v hv
  simp only [ballot,mem_insert,mem_singleton] at cv
  simp only [mem_insert,mem_singleton]
  rcases cv with cv|cv
  · right
    rw [cv]
    apply Fin.ext
    change v.val = (v.val + (n-1) + 1) % n
    rw [show v.val + (n-1) + 1 = v.val + n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt v.isLt]
  left
  rw [cv]
  apply Fin.ext
  change v.val = ((v.val + 1) % n + (n-1)) % n
  rw [Nat.mod_add_mod,show v.val + 1 + (n-1) = v.val + n by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt v.isLt]

lemma no_claim (hn : 0 < n) (early : 2*k < n) (hl : 1 ≤ ℓ) (G : Finset (Fin n)) :
    ¬ is_ejr_cohesive_group (ballot hn) k ℓ G := by
  intro h
  obtain ⟨i,sub⟩ := cohesive_span hn hl h
  have le : G.card ≤ 2 := (card_le_card sub).trans card_le_two
  have bound := (Nat.mul_le_mul_right n hl).trans (h.1.trans (Nat.mul_le_mul_right k le))
  rw [one_mul] at bound
  exact early.not_ge bound

lemma ejr_iff (hn : 0 < n) (hn4 : 4 ≤ n) (hk : k ≤ n)
    (W : Finset (Fin n)) (hw : W.card = k) :
    is_ejr_committee (ballot hn) k W ↔ (n ≤ 2*k → Good hn W) := by
  constructor
  · intro ejr due i
    let G : Finset (Fin n) := {atPos hn i, atPos hn (i+1)}
    have cg : is_ejr_cohesive_group (ballot hn) k 1 G := by
      constructor
      · unfold G
        rw [card_pair (next_ne hn hn4 i), one_mul]
        exact due
      apply card_pos.mpr
      refine ⟨atPos hn (i+1),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro v hv
      simp only [G,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> rw [ballot_atPos] <;> simp
    obtain ⟨v,hv,count⟩ := ejr.2 1 le_rfl G cg
    obtain ⟨c,hc⟩ := card_pos.mp count
    obtain ⟨hit,win⟩ := mem_inter.mp hc
    simp only [G,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> rw [ballot_atPos] at hit <;>
      simp only [mem_insert,mem_singleton] at hit
    · rcases hit with rfl|rfl
      · exact Or.inl win
      · exact Or.inr (Or.inl win)
    rcases hit with rfl|rfl
    · exact Or.inr (Or.inl win)
    exact Or.inr (Or.inr win)
  intro good
  refine ⟨hw,?_⟩
  intro l hl G h
  have mass : n ≤ G.card * k := by
    simpa only [one_mul] using (Nat.mul_le_mul_right n hl).trans h.1
  by_cases full : k = n
  · have allW : W = univ := eq_of_subset_of_card_le (subset_univ W) (by rw [card_univ,Fintype.card_fin,hw,full])
    have nonempty : G.Nonempty := by
      apply card_pos.mp
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,zero_mul] at mass
      omega
    obtain ⟨v,hv⟩ := nonempty
    refine ⟨v,hv,h.2.trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 v hv,by simp [allW]⟩
  obtain ⟨i,sub⟩ := cohesive_span hn hl h
  have le : G.card ≤ 2 := (card_le_card sub).trans card_le_two
  have lim := Nat.mul_le_mul_right k le
  have two : 2 ≤ G.card := by
    by_contra! lt
    have cap := Nat.mul_le_mul_right k (show G.card ≤ 1 by omega)
    rw [one_mul] at cap
    omega
  have one : l = 1 := by
    by_contra ne
    have cap := (Nat.mul_le_mul_right n (show 2 ≤ l by omega)).trans (h.1.trans lim)
    omega
  have pair : G = {atPos hn i, atPos hn (i+1)} :=
    eq_of_subset_of_card_le sub (card_le_two.trans two)
  rw [one,pair]
  rcases good (mass.trans lim) i with w|w|w
  · refine ⟨atPos hn i,by simp,card_pos.mpr ⟨atPos hn i,mem_inter.mpr ⟨?_,w⟩⟩⟩
    rw [ballot_atPos]
    simp
  · refine ⟨atPos hn i,by simp,card_pos.mpr ⟨atPos hn (i+1),mem_inter.mpr ⟨?_,w⟩⟩⟩
    rw [ballot_atPos]
    simp
  refine ⟨atPos hn (i+1),by simp,card_pos.mpr ⟨atPos hn (i+2),mem_inter.mpr ⟨?_,w⟩⟩⟩
  rw [ballot_atPos]
  exact mem_insert_of_mem (mem_singleton_self _)

end EJRCycle

namespace EJROnline
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def Blind (R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) : Prop :=
  ∀ (π ρ : Equiv.Perm (Fin n)) (i : Fin n),
    (∀ j : Fin n, j.val < i.val → π (R π j) = ρ (R ρ j)) → R π i = R ρ i

-- Equality of observed orders gives equality at every earlier position.
-- The two rules therefore name the same candidate at every step.
lemma observed_bijective {R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)}
    (hR : Blind R) : Function.Bijective (fun π => (R π).trans π) := by
  apply Finite.injective_iff_bijective.mp
  intro π ρ eq
  have obs (j : Fin n) : π (R π j) = ρ (R ρ j) :=
    congrArg (fun p : Equiv.Perm (Fin n) => p j) eq
  have act (i : Fin n) : R π i = R ρ i := hR π ρ i (fun j _ => obs j)
  apply Equiv.ext
  intro x
  obtain ⟨j, rfl⟩ := (R π).surjective x
  exact (obs j).trans (congrArg ρ (act j).symm)

lemma subset_transport (S T : Finset (Fin n)) (ht : T.card = S.card) :
    ∃ p : Equiv.Perm (Fin n), S.image p = T := by
  obtain ⟨e⟩ : Nonempty (↥S ≃ ↥T) := Fintype.card_eq.mp (by
    rw [Fintype.card_coe, Fintype.card_coe, ht])
  let p : Equiv.Perm (Fin n) :=
    Equiv.extendSubtype (p := fun x => x ∈ S) (q := fun x => x ∈ T) e
  refine ⟨p, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Equiv.extendSubtype_mem (p := fun z => z ∈ S) (q := fun z => z ∈ T) e x hx
  · rw [card_image_of_injective _ p.injective]
    exact ht.le

lemma image_fiber_card (S T : Finset (Fin n)) (ht : T.card = S.card) :
    (univ.filter fun π : Equiv.Perm (Fin n) => S.image π = S).card =
      (univ.filter fun π : Equiv.Perm (Fin n) => S.image π = T).card := by
  obtain ⟨p, hp⟩ := subset_transport S T ht
  have bij : Function.Bijective (fun π : Equiv.Perm (Fin n) => π.trans p) := by
    apply Finite.injective_iff_bijective.mp
    intro π ρ eq
    apply Equiv.ext
    intro x
    exact p.injective (congrArg (fun q : Equiv.Perm (Fin n) => q x) eq)
  apply Finset.card_bijective _ bij
  intro π
  simp only [mem_filter, mem_univ, true_and]
  have hei : S.image (π.trans p) = (S.image π).image p := by
    rw [image_image]; rfl
  rw [hei, ← hp]
  exact (Finset.image_injective p.injective).eq_iff.symm

lemma subset_count (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) :
    (univ.filter fun π : Equiv.Perm (Fin n) => P (S.image π)).card =
      (((univ : Finset (Fin n)).powersetCard S.card).filter P).card *
        (univ.filter fun π : Equiv.Perm (Fin n) => S.image π = S).card := by
  let f := fun π : Equiv.Perm (Fin n) => S.image π
  let A := univ.filter fun π : Equiv.Perm (Fin n) => P (f π)
  let B := ((univ : Finset (Fin n)).powersetCard S.card).filter P
  let c := (univ.filter fun π : Equiv.Perm (Fin n) => S.image π = S).card
  have maps : Set.MapsTo f (↑A) (↑B) := by
    intro π hπ
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      card_image_of_injective S π.injective⟩, (mem_filter.mp hπ).2⟩
  have fiber (T : Finset (Fin n)) (hT : T ∈ B) :
      (A.filter fun π => f π = T).card = c := by
    obtain ⟨hm, ht⟩ := mem_filter.mp hT
    have tc := (mem_powersetCard.mp hm).2
    have eq : (A.filter fun π => f π = T) =
        (univ.filter fun π : Equiv.Perm (Fin n) => S.image π = T) := by
      ext π
      simp only [A, f, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ ht, h⟩⟩
    rw [eq]
    exact (image_fiber_card S T tc).symm
  calc
    _ = ∑ T ∈ B, (A.filter fun π => f π = T).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ = ∑ _T ∈ B, c := Finset.sum_congr rfl fiber
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem blind_count {R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)}
    (hR : Blind R) (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) :
    (univ.filter fun π : Equiv.Perm (Fin n) => P (S.image ((R π).trans π))).card *
      ((univ : Finset (Fin n)).powersetCard S.card).card =
    Fintype.card (Equiv.Perm (Fin n)) *
      (((univ : Finset (Fin n)).powersetCard S.card).filter P).card := by
  have observed :
      (univ.filter fun π : Equiv.Perm (Fin n) => P (S.image ((R π).trans π))).card =
        (univ.filter fun π : Equiv.Perm (Fin n) => P (S.image π)).card := by
    apply Finset.card_bijective _ (observed_bijective hR)
    intro π
    simp only [mem_filter, mem_univ, true_and]
  have total := subset_count (fun _ => True) S
  simp only [filter_true, card_univ] at total
  rw [observed, subset_count P S, total]
  ring

theorem blind_forall {R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)}
    (hR : Blind R) (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) :
    (∀ π : Equiv.Perm (Fin n), P (S.image ((R π).trans π))) ↔
      ∀ T : Finset (Fin n), T.card = S.card → P T := by
  constructor
  · intro h T ht
    obtain ⟨p, hp⟩ := subset_transport S T ht
    obtain ⟨π, hπ⟩ := (observed_bijective hR).surjective p
    rw [← hp, ← hπ]
    exact h π
  · intro h π
    exact h _ (card_image_of_injective S ((R π).trans π).injective)

end
end EJROnline

namespace EJRCost
open Finset

def step (a : ℕ) (b : Bool) : ℕ := if b || decide (a = 2) then 0 else a+1
def fee (a : ℕ) (b : Bool) : ℕ := if b || decide (a = 2) then 1 else 0
def run (S : Finset ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let (a,c) := run S k
    (step a (decide (k ∈ S)), c + fee a (decide (k ∈ S)))

lemma advance (S : Finset ℕ) (k : ℕ) :
    run S (k+1) = if k ∈ S ∨ (run S k).1 = 2 then (0, (run S k).2 + 1)
      else ((run S k).1+1, (run S k).2) := by
  simp only [run, step, fee, Bool.or_eq_true, decide_eq_true_eq]
  split <;> simp

lemma state_bound (S : Finset ℕ) (n : ℕ) : (run S n).1 ≤ 2 := by
  induction n with
  | zero => simp [run]
  | succ k ih =>
    rw [advance]
    split <;> simp only <;> omega

lemma state_len (S : Finset ℕ) (n : ℕ) : (run S n).1 ≤ n := by
  induction n with
  | zero => simp [run]
  | succ k ih =>
    rw [advance]
    split <;> simp only <;> omega

lemma run_eq {S T : Finset ℕ} {n : ℕ} (e : ∀ i < n, i ∈ S ↔ i ∈ T) :
    run S n = run T n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [advance S k, advance T k, ih (fun i hi => e i (by omega)), e k (by omega)]

lemma run_insert (S : Finset ℕ) (n : ℕ) : run (insert n S) n = run S n := by
  apply run_eq
  intro i hi
  simp [show i ≠ n by omega]

lemma price (S : Finset ℕ) (n : ℕ) :
    3 * (run S n).2 + (run S n).1 ≤ n + 2 * (S ∩ range n).card := by
  induction n with
  | zero => simp [run]
  | succ k ih =>
    have miss : k ∉ S ∩ range k := by simp
    rw [advance, range_add_one]
    by_cases mem : k ∈ S
    · have e : S ∩ insert k (range k) = insert k (S ∩ range k) := by
        ext i; by_cases h : i = k <;> simp [h, mem]
      rw [e, card_insert_of_notMem miss, if_pos (Or.inl mem)]
      simp only; omega
    · have e : S ∩ insert k (range k) = S ∩ range k := by
        ext i; by_cases h : i = k <;> simp [h, mem]
      rw [e]
      simp only [mem, false_or]
      split <;> simp only <;> omega

def Covers (W : Finset ℕ) (n : ℕ) : Prop :=
    ∀ i, i+2 < n → i ∈ W ∨ i+1 ∈ W ∨ i+2 ∈ W

lemma lower (S W : Finset ℕ) {n : ℕ}
    (sub : ∀ i < n, i ∈ S → i ∈ W) (good : Covers W n) :
    (run S n).2 ≤ (W ∩ range (n - (run S n).1)).card := by
  induction n with
  | zero => simp [run]
  | succ k ih =>
    have h := ih (fun i hi => sub i (by omega)) (fun i hi => good i (by omega))
    rw [advance]
    split
    · rename_i charge
      simp only [Nat.sub_zero]
      suffices hlt : W ∩ range (k - (run S k).1) ⊂ W ∩ range (k+1) by
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h (card_lt_card hlt))
      refine ⟨inter_subset_inter (Subset.refl _) (range_mono (by omega)), ?_⟩
      intro he
      have bad : ∀ i, k - (run S k).1 ≤ i → i ≤ k → i ∉ W := by
        intro i lo hi mem
        have := mem_range.mp (mem_inter.mp (he (mem_inter.mpr ⟨mem, mem_range.mpr (show i < k+1 by omega)⟩))).2
        omega
      rcases charge with hk | hk
      · exact bad k (by omega) le_rfl (sub k (by omega) hk)
      · have len := state_len S k
        rcases good (k-2) (by omega) with a | a | a
        · exact bad _ (by omega) (by omega) a
        · exact bad _ (by omega) (by omega) a
        · exact bad _ (by omega) (by omega) a
    · simpa only [Nat.add_sub_add_right] using h

lemma upper (S : Finset ℕ) (n : ℕ) :
    ∃ W ⊆ range n, S ∩ range n ⊆ W ∧ W.card = (run S n).2 ∧
      Covers W n ∧ ((run S n).1 < n → n - (run S n).1 - 1 ∈ W) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, rfl, fun i h => by omega, by simp [run]⟩
  | succ k ih =>
    obtain ⟨W,sub,seed,cnt,cov,last⟩ := ih
    have miss : k ∉ W := fun h => lt_irrefl _ (mem_range.mp (sub h))
    rw [advance, range_add_one]
    split
    · refine ⟨insert k W, insert_subset_insert k sub, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_inter.mp hi with ⟨m,r⟩
        by_cases eq : i = k
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert_of_mem (seed (mem_inter.mpr ⟨m,(mem_insert.mp r).resolve_left eq⟩))
      · rw [card_insert_of_notMem miss, cnt]
      · intro i hi
        by_cases eq : i+2 = k
        · exact Or.inr (Or.inr (mem_insert.mpr (.inl eq)))
        · exact (cov i (by omega)).imp (fun h => mem_insert_of_mem h)
            (Or.imp (fun h => mem_insert_of_mem h) (fun h => mem_insert_of_mem h))
      · simp
    · rename_i skipped
      refine ⟨W, sub.trans (subset_insert _ _), ?_, cnt, ?_, ?_⟩
      · intro i hi
        obtain ⟨m,r⟩ := mem_inter.mp hi
        refine seed (mem_inter.mpr ⟨m,(mem_insert.mp r).resolve_left ?_⟩)
        rintro rfl
        exact skipped (.inl m)
      · intro i hi
        by_cases eq : i+2 = k
        · have b := state_bound S k
          have prev := last (by omega)
          rcases (show k - (run S k).1 - 1 = i ∨ k - (run S k).1 - 1 = i+1 by omega) with e|e
          · exact Or.inl (e ▸ prev)
          · exact Or.inr (Or.inl (e ▸ prev))
        · exact cov i (by omega)
      · simp only [Nat.add_sub_add_right, Nat.add_lt_add_iff_right]
        exact last

end EJRCost

namespace EJRCycle
open Finset
variable {n s : ℕ}

def start (n s : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < s

lemma start_count (hs : s ≤ n) : (start n s).card = s := by
  rw [start, Fin.card_filter_val_lt, min_eq_right hs]

def Fits (hn : 0 < n) (S : Finset (Fin n)) : Prop :=
  ∃ W, S ⊆ W ∧ W.card ≤ n / 2 ∧ Good hn W

def Can (hn : 0 < n) (s : ℕ) (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.val < s → σ i = ρ i) ∧
    ∀ k ≤ n, is_ejr_committee (ballot hn) k
      (univ.filter fun c => (σ.symm c).val < k)

lemma can_iff (hn : 0 < n) (hn4 : 4 ≤ n) (even : 2*(n/2) = n)
    (hs : s ≤ n/2) (ρ : Equiv.Perm (Fin n)) :
    Can hn s ρ ↔ Fits hn ((start n s).image ρ) := by
  classical
  constructor
  · rintro ⟨σ,ini,all⟩
    have ok := all (n/2) (by omega)
    refine ⟨_,?_,ok.1.le,(ejr_iff hn hn4 (by omega) _ ok.1).mp ok even.ge⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have e := (mem_filter.mp hx).2
    rw [← ini x e]
    exact mem_filter.mpr ⟨mem_univ _, by simpa using lt_of_lt_of_le e hs⟩
  rintro ⟨W,sub,cost,cov⟩
  let key (x : Fin n) := if (ρ.symm x).val < s then (ρ.symm x).val else if x ∈ W then s else s+1
  let σ := Tuple.sort key
  have pos (i : Fin n) (k : ℕ) :
      i.val < (univ.filter fun x => key x ≤ k).card ↔ key (σ i) ≤ k := by
    have cnt : (univ.filter fun x => key x ≤ k).card =
        (univ.filter fun j => (key ∘ σ) j ≤ k).card :=
      card_equiv σ.symm (fun x => by simp)
    rw [cnt]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort key)
  have size (j : ℕ) (hj : j < s) :
      (univ.filter fun x => key x ≤ j).card = j+1 := by
    rw [← start_count (show j+1 ≤ n by omega)]
    apply card_equiv ρ.symm
    intro x
    simp only [start, mem_filter, mem_univ, true_and, key]
    split_ifs <;> omega
  refine ⟨σ,?_,?_⟩
  · intro i hi
    have le := (pos i i.val).mp (by rw [size _ hi]; omega)
    have ge : i.val ≤ key (σ i) := by
      by_contra! bad
      have cut := (pos i (key (σ i))).mpr le_rfl
      rw [size _ (lt_trans bad hi)] at cut
      omega
    have eq : ρ.symm (σ i) = i := by
      apply Fin.ext
      unfold key at le ge
      split_ifs at le ge <;> omega
    exact (ρ.symm_apply_eq.mp eq)
  · intro k hk
    have cnt : (univ.filter fun c => (σ.symm c).val < k).card = k := by
      exact (card_equiv σ.symm (t := start n k) (by intro x; simp [start])).trans (start_count hk)
    apply (ejr_iff hn hn4 hk _ cnt).mpr
    intro due
    have inc : W ⊆ univ.filter fun c => (σ.symm c).val < k := by
      have small : univ.filter (fun x => key x ≤ s) ⊆ W := by
        intro x hx
        by_cases h : (ρ.symm x).val < s
        · exact sub (mem_image.mpr ⟨ρ.symm x,mem_filter.mpr ⟨mem_univ _,h⟩,ρ.apply_symm_apply x⟩)
        · by_contra bad
          have v := (mem_filter.mp hx).2
          simp [key,h,bad] at v
      intro x hx
      have a : key (σ (σ.symm x)) ≤ s := by
        rw [Equiv.apply_symm_apply]
        simp only [key, if_pos hx]
        split <;> omega
      exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le ((pos (σ.symm x) s).mpr a)
        ((card_le_card small).trans (cost.trans (by omega)))⟩
    intro i
    exact (cov i).imp (fun h => inc h) (Or.imp (fun h => inc h) (fun h => inc h))

end EJRCycle

namespace EJRCycle
open EJRCost Finset
variable {n : ℕ}

def turn (hn : 0 < n) (u : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  S.image fun i => atPos hn (u+i)

def flat (hn : 0 < n) (u : ℕ) (A : Finset (Fin n)) : Finset ℕ :=
  (range n).filter fun i => atPos hn (u+i) ∈ A

lemma period (hn : 0 < n) (u i : ℕ) :
    atPos hn (u + i%n) = atPos hn (u+i) := by
  exact Fin.ext (Nat.add_mod_mod _ _ _)

lemma shift_inj (hn : 0 < n) (u i j : ℕ) (hi : i < n) (hj : j < n)
    (e : atPos hn (u+i) = atPos hn (u+j)) : i = j := by
  have a : (u+i)%n = (u+j)%n := congrArg Fin.val e
  have b := congrArg (fun k => (n-u%n+k)%n) a
  rw [Nat.add_mod_mod, Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.add_assoc] at b
  have eq : (n-u%n+u)%n = 0 := by
    rw [← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.mod_lt _ hn).le, Nat.mod_self]
  rw [← Nat.mod_add_mod, eq, Nat.zero_add, Nat.mod_eq_of_lt hi,
    ← Nat.mod_add_mod (n-u%n+u),eq, Nat.zero_add, Nat.mod_eq_of_lt hj] at b
  exact b

lemma flat_turn (hn : 0 < n) (u : ℕ) {S : Finset ℕ} (sub : S ⊆ range n) :
    flat hn u (turn hn u S) = S := by
  ext i
  constructor
  · intro h
    obtain ⟨le,m⟩ := mem_filter.mp h
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    rw [← shift_inj hn u j i (mem_range.mp (sub hj)) (mem_range.mp le) e]
    exact hj
  · intro h
    exact mem_filter.mpr ⟨sub h,mem_image.mpr ⟨i,h,rfl⟩⟩

lemma turn_flat (hn : 0 < n) (u : ℕ) (A : Finset (Fin n)) :
    turn hn u (flat hn u A) = A := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hj).2
  · intro h
    let j := (n-u%n+i.val)%n
    have eq : atPos hn (u+j) = i := by
      apply Fin.ext
      change (u+(n-u%n+i.val)%n)%n = i.val
      rw [Nat.add_mod_mod, ← Nat.add_assoc]
      have m : (u+(n-u%n))%n = 0 := by
        rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt _ hn).le, Nat.mod_self]
      rw [← Nat.mod_add_mod,m, Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),eq.symm ▸ h⟩,eq⟩

lemma turn_card (hn : 0 < n) (u : ℕ) {S : Finset ℕ} (sub : S ⊆ range n) :
    (turn hn u S).card = S.card := by
  exact card_image_of_injOn fun i hi j hj e =>
    shift_inj hn u i j (mem_range.mp (sub hi)) (mem_range.mp (sub hj)) e

lemma flat_card (hn : 0 < n) (u : ℕ) (A : Finset (Fin n)) :
    (flat hn u A).card = A.card := by
  rw [← turn_card hn u (show flat hn u A ⊆ range n from filter_subset _ _), turn_flat]

lemma covers_good (hn : 0 < n) (u : ℕ) (W : Finset ℕ) (z : 0 ∈ W)
    (good : Covers W n) : Good hn (turn hn u W) := by
  have hit (i : ℕ) (h : i%n ∈ W) : atPos hn (u+i) ∈ turn hn u W :=
    mem_image.mpr ⟨i%n,h,period hn u i⟩
  have localCover (i : ℕ) :
      atPos hn (u+i) ∈ turn hn u W ∨ atPos hn (u+i+1) ∈ turn hn u W ∨
        atPos hn (u+i+2) ∈ turn hn u W := by
    rw [Nat.add_assoc u i 1,Nat.add_assoc u i 2]
    by_cases e : i%n+2<n
    · rcases good (i%n) e with h|h|h
      · exact Or.inl (hit i h)
      · exact Or.inr (Or.inl (hit _ (by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show i%n+1<n by omega)]; exact h)))
      · exact Or.inr (Or.inr (hit _ (by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt e]; exact h)))
    · have b := Nat.mod_lt i hn
      rcases (show i%n+1=n ∨ i%n+2=n by omega) with a|a
      · exact Or.inr (Or.inl (hit _ (by rw [← Nat.mod_add_mod, a, Nat.mod_self]; exact z)))
      · exact Or.inr (Or.inr (hit _ (by rw [← Nat.mod_add_mod, a, Nat.mod_self]; exact z)))
  intro i
  let j := n-u%n+i
  have eq (r : ℕ) : atPos hn (u+j+r) = atPos hn (i+r) := by
    apply Fin.ext
    change (u+(n-u%n+i)+r)%n = (i+r)%n
    rw [← Nat.add_assoc u (n-u%n) i, Nat.add_assoc, ← Nat.mod_add_mod (u+(n-u%n)),
      ← Nat.mod_add_mod u n (n-u%n),Nat.add_sub_of_le (Nat.mod_lt _ hn).le,Nat.mod_self,Nat.zero_add]
  have e := localCover j
  rwa [show atPos hn (u+j) = atPos hn i from eq 0, eq 1, eq 2] at e

lemma needed (hn : 0 < n) {S : Finset ℕ} (_sub : S ⊆ range n)
    (ok : Fits hn (turn hn 0 S)) : (run S n).2 ≤ n/2 := by
  obtain ⟨A,hA,sz,cov⟩ := ok
  let W := flat hn 0 A
  have h : ∀ i < n, i ∈ S → i ∈ W :=
    fun i hi h => mem_filter.mpr ⟨mem_range.mpr hi,hA (mem_image.mpr ⟨i,h,rfl⟩)⟩
  have g : Covers W n := by
    intro i hi
    have hit : ∀ j < n, atPos hn j ∈ A → j ∈ W :=
      fun j hj m => mem_filter.mpr ⟨mem_range.mpr hj,by simpa using m⟩
    exact (cov i).imp (hit i (by omega)) (Or.imp (hit _ (by omega)) (hit _ (by omega)))
  exact (lower S W h g).trans ((card_le_card inter_subset_left).trans ((flat_card hn 0 A).le.trans sz))

lemma enough (hn : 0 < n) (u : ℕ) {S : Finset ℕ} (sub : S ⊆ range n)
    (ok : (run S n).2 ≤ n/2) (slack : 0 ∈ S ∨ (run S n).2 < n/2) :
    Fits hn (turn hn u S) := by
  obtain ⟨W,_,seed,cnt,good,_⟩ := upper S n
  rw [inter_eq_left.mpr sub] at seed
  refine ⟨turn hn u (insert 0 W), image_subset_image (seed.trans (subset_insert _ _)),?_,
    covers_good hn u _ (mem_insert_self _ _) ?_⟩
  · apply card_image_le.trans
    rcases slack with h|h
    · rw [insert_eq_of_mem (seed h),cnt]
      exact ok
    · exact (card_insert_le _ _).trans (by omega)
  · intro i hi
    exact (good i hi).imp (fun h => mem_insert_of_mem h)
      (Or.imp (fun h => mem_insert_of_mem h) (fun h => mem_insert_of_mem h))

end EJRCycle

namespace EJRCycle
open EJRCost Finset EJROnline
variable {n s : ℕ}

lemma block_cost (s k : ℕ) :
    3 * (run (range s) k).2 + (run (range s) k).1 = k + 2 * min s k ∧
      (k ≤ s → (run (range s) k).1 = 0) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [advance]
    by_cases m : k < s
    · rw [if_pos (Or.inl (mem_range.mpr m))]
      simp only
      have a := ih.1
      rw [min_eq_right m.le] at a
      rw [min_eq_right (Nat.succ_le_of_lt m)]
      have z := ih.2 m.le
      rw [z] at a
      constructor
      · omega
      · exact fun _ => trivial
    · have a := ih.1
      rw [min_eq_left (le_of_not_gt m)] at a
      rw [min_eq_left (show s ≤ k+1 by omega)]
      simp only [mem_range, m, false_or]
      split <;> simp only <;> omega

lemma all_sets (hn : 0 < n) (mult : 4 ∣ n) (hs : s ≤ n/2) :
    (∀ T : Finset (Fin n), T.card = s → Fits hn T) ↔ s ≤ n / 4 + 1 := by
  obtain ⟨h,hh⟩ := mult
  constructor
  · intro all
    have sub : range s ⊆ range n := range_mono (by omega)
    have c := needed hn sub (all _ ((turn_card hn 0 sub).trans (card_range s)))
    have e := (block_cost s n).1
    have := state_bound (range s) n
    omega
  intro small T ht
  let u : ℕ := if e : T.Nonempty then e.choose.val else 0
  let A := flat hn u T
  have sub : A ⊆ range n := filter_subset _ _
  have sz : A.card = s := (flat_card hn u T).trans ht
  have b := price A n
  rw [inter_eq_left.mpr sub,sz] at b
  have room : 0 ∈ A ∨ (run A n).2 < n/2 := by
    by_cases e : T.Nonempty
    · left
      apply mem_filter.mpr
      refine ⟨mem_range.mpr hn,?_⟩
      have x : atPos hn (u+0) = e.choose := by
        apply Fin.ext
        simp only [u,dif_pos e,atPos,Nat.add_zero,Nat.mod_eq_of_lt e.choose.isLt]
      rw [x]; exact e.choose_spec
    · have z : T = ∅ := not_nonempty_iff_eq_empty.mp e
      rw [z, card_empty] at ht
      right; omega
  have := enough hn u sub (by omega) room
  rwa [turn_flat hn u T] at this

lemma cycle_blind_iff (hn : 0 < n) (mult : 4 ∣ n) (hs : s ≤ n/2)
    {R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)} (rule : Blind R) :
    (∀ π : Equiv.Perm (Fin n), Can hn s ((R π).trans π)) ↔ s ≤ n/4 + 1 := by
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn mult
  have even : 2*(n/2) = n := by obtain ⟨h,h'⟩ := mult; omega
  simp only [can_iff hn hn4 even hs]
  rw [blind_forall rule (Fits hn) (start n s), start_count (show s ≤ n by omega)]
  exact all_sets hn mult hs

end EJRCycle

open EJRCycle EJROnline Finset

theorem ejr_cycle_early_commitments {n : ℕ} (hn : 0 < n) (mult : 4 ∣ n) :
    (∀ k, 2*k < n → ∀ l, 1 ≤ l → ∀ G, ¬ is_ejr_cohesive_group (ballot hn) k l G) ∧
    ∀ (s : ℕ), s ≤ n/2 →
      ∀ R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n), Blind R →
       ((∀ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin n),
         (∀ i : Fin n, i.val < s → σ i = π (R π i)) ∧
         ∀ k ≤ n, is_ejr_committee (ballot hn) k
            (univ.filter fun c => (σ.symm c).val < k)) ↔ s ≤ n/4 + 1) := by
  refine ⟨fun _ he _ hl => no_claim hn he hl, ?_⟩
  intro s hs R rule
  exact cycle_blind_iff hn mult hs rule
