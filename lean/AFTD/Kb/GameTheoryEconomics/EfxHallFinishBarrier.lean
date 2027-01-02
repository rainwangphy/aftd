import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_hall_finish_barrier

Topic: fair_division   Node: f3883212423c

Provenance: original. Related work: OP-7, IN-4063. The two-seat search stalled on a twelve-good market in experiment 103555. The symmetric family in 103561 tests whether step 94 can work by changing a bounded number of seats. Compare arXiv:2312.07241 and arXiv:2609.15358 on reconfiguration between fair allocations and efx_first_offer_seat_changes for a partial starting allocation. Here both endpoints cover all goods and the intermediate objective counts goods on seats neighboring the largest group of maximum deficiency. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For every natural n ≥ 5 use the market EfxBarrier.w n with n agents and n+n goods. Each row values the first n goods at n+1 each and the last n goods at one each. Use EfxDeficit.Cut n (n+n), valid, lists and mass, with the neighborhood nb and deficiency gap of E3130. The theorem proves the conjunction of the following three claims. First, prove strict positivity for every agent i and every good g (0 < EfxBarrier.w n i g). Second, take any two valid cuts Y and Z and any seat sets S and C. Suppose S is the largest group maximizing deficiency in Y (EfxDeficit.PeakAt (lists (w n) Y) S), the deficiency evaluated on that same group S is one, meaning gap (lists (w n) Y) S = 1, Z satisfies Cap (lists (w n) Z) 0, and EfxBarrier.shared Y Z C holds, meaning each seat indexed by C in Y also occurs in Z. If the cardinality of C plus two is at most n, the mass of Y on nb (lists (w n) Y) S is at least n plus the cardinality of C. Third, there exist distinct indices a,b in Fin n, a family Y indexed by Finsets of Fin n and a valid cut Z satisfying Cap (lists (w n) Z) 0. For every C containing neither a nor b, Y C is valid, the full set univ satisfies PeakAt for lists (w n) (Y C) and its deficiency evaluated on the full set univ is one, meaning gap (lists (w n) (Y C)) univ = 1, the mass of Y C on the neighborhood of univ is exactly n plus the cardinality of C, and EfxBarrier.shared (Y C) Z C holds. For arbitrary C and indices j and k, if k differs from both b and j, the good sets in seat k of Y (insert j C) and Y C are equal.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
namespace EfxBarrier

variable {n : ℕ} {a b j : Fin n} {C : Finset (Fin n)}

def X (a b : Fin n) (C : Finset (Fin n)) : Cut n (n+n) :=
  (fun j => if j = b then (univ \ C).image low
    else if j = a then {high a, high b}
    else if j ∈ C then {high j, low j}
    else {high j}, none)

def Z (n : ℕ) : Cut n (n+n) := (fun j => {high j, low j}, none)

lemma X_b (a b : Fin n) (C : Finset (Fin n)) :
    (X a b C).1 b = (univ \ C).image low := by
  simp [X]

lemma X_b_card (a b : Fin n) (C : Finset (Fin n)) :
    ((X a b C).1 b).card = n - C.card := by
  rw [X_b,card_image_of_injective _ low_inj,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

lemma X_a (ab : a ≠ b) (C : Finset (Fin n)) :
    (X a b C).1 a = {high a, high b} := by
  simp [X,ab]

lemma X_eq_Z (ac : a ∉ C) (bc : b ∉ C) (jc : j ∈ C) :
    (X a b C).1 j = (Z n).1 j := by
  have ja : j ≠ a := fun e => ac (e ▸ jc)
  have jb : j ≠ b := fun e => bc (e ▸ jc)
  simp [X,Z,ja,jb,jc]

lemma X_insert (a : Fin n) (C : Finset (Fin n)) {k : Fin n} (kb : k ≠ b) (kj : k ≠ j) :
    (X a b (insert j C)).1 k = (X a b C).1 k := by
  simp [X,kb,kj]

lemma high_in_X (ab : a ≠ b) (C : Finset (Fin n)) (k j : Fin n) :
    high k ∈ (X a b C).1 j ↔ j = if k = b then a else k := by
  have out : high k ∉ (univ \ C).image low := by
    intro h
    obtain ⟨t,_,eq⟩ := mem_image.mp h
    exact distinct k t eq.symm
  simp only [X]
  split_ifs <;> simp only [out,mem_insert,mem_singleton,high_inj.eq_iff,distinct] <;> grind

lemma low_in_X (ac : a ∉ C) (bc : b ∉ C) (k j : Fin n) :
    low k ∈ (X a b C).1 j ↔ j = if k ∈ C then k else b := by
  have out : low k ∈ (univ \ C).image low ↔ k ∉ C := by
    simp [mem_image,low_inj.eq_iff]
  have ne (s : Fin n) : low k ≠ high s := (distinct s k).symm
  simp only [X]
  split_ifs <;> simp only [out,mem_insert,mem_singleton,low_inj.eq_iff,ne] <;> grind

lemma X_valid (ab : a ≠ b) (ac : a ∉ C) (bc : b ∉ C) : valid (X a b C) := by
  refine ⟨?_,?_,by simp [X]⟩
  · intro i j ij
    apply disjoint_left.mpr
    intro g gi gj
    apply ij
    rcases cases_good g with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [high_in_X ab] at gi gj
      exact gi.trans gj.symm
    rw [low_in_X ac bc] at gi gj
    exact gi.trans gj.symm
  intro g
  rcases cases_good g with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨_, (high_in_X ab C k _).mpr rfl⟩
  exact ⟨_, (low_in_X ac bc k _).mpr rfl⟩

lemma Z_valid (n : ℕ) : valid (Z n) := by
  refine ⟨?_,?_,by simp [Z]⟩
  · intro i j ij
    apply disjoint_left.mpr
    intro g gi gj
    change g ∈ ({high i,low i} : Seat n) at gi
    change g ∈ ({high j,low j} : Seat n) at gj
    simp only [mem_insert,mem_singleton] at gi gj
    rcases gi with rfl|rfl <;> rcases gj with h|h
    · exact ij (high_inj h)
    · exact distinct i j h
    · exact distinct j i h.symm
    · exact ij (low_inj h)
  intro g
  rcases cases_good g with ⟨k,rfl⟩|⟨k,rfl⟩ <;> exact ⟨k,by simp [Z]⟩

lemma one_bound (i : Fin n) {B : Seat n} (ct : B.card ≤ 1) :
    EfxTwin.V (w n i) B ≤ (n:ℝ)+1 := by
  by_cases e : B.Nonempty
  · obtain ⟨g,hg⟩ := e
    have sub : B ⊆ {g} := fun x hx => mem_singleton.mpr (card_le_one.mp ct x hx g hg)
    apply (rise (u:=w n) (fun s t => (pos s t).le) i sub).trans
    simp only [EfxTwin.V,additive_valuation,sum_singleton,w]
    split
    · exact le_rfl
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp e]
  simp only [EfxTwin.V,additive_valuation,sum_empty]
  positivity

lemma two_bound (x y : Good n) : ({x,y} : Seat n).card ≤ 2 := by
  have h := card_insert_le x ({y} : Seat n)
  rw [card_singleton] at h
  exact h

lemma high_price (i : Fin n) {B : Seat n} (h : high j ∈ B) :
    (n:ℝ)+1 ≤ EfxTwin.V (w n i) B := by
  have t := rise (u:=w n) (fun s g => (pos s g).le) i (singleton_subset_iff.mpr h)
  simpa [EfxTwin.V,additive_valuation] using t

lemma X_b_bound (a b : Fin n) (C : Finset (Fin n)) (i : Fin n) :
    EfxTwin.V (w n i) ((X a b C).1 b) ≤ (n:ℝ) := by
  rw [X_b,← small_pay i]
  apply rise (u:=w n) (fun s g => (pos s g).le)
  exact image_subset_image sdiff_subset

lemma X_lists (ab : a ≠ b) (C : Finset (Fin n)) (i : Fin n) :
    lists (w n) (X a b C) i = univ.erase b := by
  ext j
  rw [mem_erase,and_iff_left (mem_univ j),edge]
  constructor
  · rintro ⟨A,pa,hp⟩ eqj
    subst j
    have eq : A = (X a b C).1 b := by
      rw [prize,if_neg (by simp [X] : (X a b C).2 ≠ some b)] at pa
      exact pa
    subst A
    have t : test (X a b C) a {high b} := by
      rw [test,if_neg (by simp [X] : (X a b C).2 ≠ some a),X_a ab]
      refine ⟨high a, by simp, ?_⟩
      rw [erase_insert (by simpa using high_inj.ne ab : high a ∉ ({high b} : Seat n))]
    have bad := (hp a _ t).trans (X_b_bound a b C i)
    simp only [EfxTwin.V,additive_valuation,sum_singleton,high_pay] at bad
    linarith
  intro jb
  refine ⟨(X a b C).1 j,by rw [prize,if_neg (by simp [X] : (X a b C).2 ≠ some j)],?_⟩
  have hj : high j ∈ (X a b C).1 j := (high_in_X ab C j j).mpr (by simp [jb])
  intro k B t
  rw [test,if_neg (by simp [X] : (X a b C).2 ≠ some k)] at t
  obtain ⟨g,hg,rfl⟩ := t
  apply le_trans _ (high_price i hj)
  by_cases kb : k = b
  · subst k
    exact (rise (u:=w n) (fun s x => (pos s x).le) i (erase_subset _ _)).trans
      ((X_b_bound a b C i).trans (by linarith))
  have ct : ((X a b C).1 k).card ≤ 2 := by
    simp only [X,if_neg kb]
    split_ifs
    · exact two_bound _ _
    · exact two_bound _ _
    simp
  exact one_bound i (by have := card_erase_lt_of_mem hg;omega)

lemma Z_lists (i : Fin n) : lists (w n) (Z n) i = univ := by
  apply eq_univ_of_forall
  intro j
  refine edge.mpr ⟨(Z n).1 j,by rw [prize,if_neg (by simp [Z] : (Z n).2 ≠ some j)],?_⟩
  intro k B t
  rw [test,if_neg (by simp [Z] : (Z n).2 ≠ some k)] at t
  obtain ⟨g,hg,rfl⟩ := t
  apply le_trans _ (high_price (j:=j) i (by simp [Z] : high j ∈ (Z n).1 j))
  have ct : ((Z n).1 k).card ≤ 2 := two_bound _ _
  exact one_bound i (by have := card_erase_lt_of_mem hg;omega)

end EfxBarrier

open EfxBarrier
namespace EfxBarrier
variable {n : ℕ} {a b : Fin n} {C : Finset (Fin n)}

lemma finalOK (n : ℕ) : Cap (lists (w n) (Z n)) 0 := by
  intro T
  have sub : T ⊆ nb (lists (w n) (Z n)) T :=
    fun i hi => incl hi (by rw [Z_lists]; exact mem_univ _)
  have := card_le_card sub
  unfold gap
  omega

lemma before (ab : a ≠ b) (ac : a ∉ C) (bc : b ∉ C) :
    let Y := X a b C
    valid Y ∧ PeakAt (lists (w n) Y) univ ∧ gap (lists (w n) Y) univ = 1 ∧
      mass Y (nb (lists (w n) Y) univ) = n+C.card ∧ shared Y (Z n) C := by
  classical
  let Y := X a b C
  have v := X_valid ab ac bc
  have nbY : nb (lists (w n) Y) univ = univ.erase b := (allnb _ b).trans (X_lists ab _ b)
  have one : gap (lists (w n) Y) univ = 1 := by
    have h := b.isLt
    unfold gap
    rw [nbY,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  refine ⟨v,⟨?_,fun T _ => subset_univ _⟩,one,?_,fun j jc => ⟨j,X_eq_Z ac bc jc⟩⟩
  · intro T
    rw [one]
    change gap (lists (w n) Y) T ≤ 1
    have sub : T.erase b ⊆ nb (lists (w n) Y) T := by
      intro j hj
      exact incl (mem_erase.mp hj).2 (by rw [show lists (w n) Y j = _ from X_lists ab C j]
                                         exact mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩)
    have le := card_le_card sub
    unfold gap
    by_cases bt : b ∈ T
    · rw [card_erase_of_mem bt] at le
      omega
    rw [erase_eq_of_notMem bt] at le
    omega
  change mass Y (nb (lists (w n) Y) univ) = _
  rw [nbY]
  have t := mass_one v b
  rw [X_b_card] at t
  have le := card_le_univ C
  rw [Fintype.card_fin] at le
  unfold Y
  omega

end EfxBarrier

theorem efx_hall_finish_barrier {n : ℕ} (hn : 5 ≤ n) :
    (∀ i g, 0 < w n i g) ∧
    (∀ Y Z : Cut n (n+n), ∀ S C, valid Y → valid Z →
      PeakAt (lists (w n) Y) S → gap (lists (w n) Y) S = 1 →
      Cap (lists (w n) Z) 0 → shared Y Z C → C.card + 2 ≤ n →
      n + C.card ≤ mass Y (nb (lists (w n) Y) S)) ∧
    ∃ (a b : Fin n) (Y : Finset (Fin n) → Cut n (n+n)) (Z : Cut n (n+n)),
      a ≠ b ∧ valid Z ∧ Cap (lists (w n) Z) 0 ∧
      (∀ C, a ∉ C → b ∉ C → valid (Y C) ∧ PeakAt (lists (w n) (Y C)) univ ∧
        gap (lists (w n) (Y C)) univ = 1 ∧
        mass (Y C) (nb (lists (w n) (Y C)) univ) = n + C.card ∧ shared (Y C) Z C) ∧
      ∀ C j k, k ≠ b → k ≠ j → (Y (insert j C)).1 k = (Y C).1 k := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ab : a ≠ b := by intro eq;have e := congrArg Fin.val eq;exact Nat.zero_ne_one e
  exact ⟨pos,fun _ _ _ _ vy vz pk one ok keep le => efx_hall_finish_mass vy vz pk one ok keep le,
    a,b,X a b,Z n,ab,Z_valid n,finalOK n,fun _ ac bc => before ab ac bc,
    fun C _ _ kb kj => X_insert a C kb kj⟩
