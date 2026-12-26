import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSingleMissingTrap
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedTurnForcesHard
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitTrappedExists
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_single_missing_mixed_trap

Topic: fair_division   Node: 1960aaf4bb17

Provenance: helper lemma. OP-3130, IN-2836. Helper for the attempted split-choice reduction of arXiv:2612.06515, Section 6. Experiments 79721, 79948 and 79950. The same voter appears on both sides of the mixed-turn predicate.

There is a nonnegative additive four-voter instance with a voter a trapped at X,Y in the sense of E3130.Obstacle.trapped for which even allowing each part either to be accepted by a or to be worth at least X to a, one cannot partition the complement of X into three qualifying parts. This is the one-voter specialization of the internal test. The paired test for two distinct voters remains open.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
open E3130 E3130.Spare E3130.Obstacle E3130.Joint Finset
namespace E3130.Twelve

-- Two more padded rejections suffice for the complement of X.
def extraFees (d : ℕ) : List (ℕ × ℕ) :=
  if d = 10 then [(0,2551),(2,119),(5,320),(6,2829),(8,160),(10,287),(11,318)]
  else [(4,560),(6,48),(8,560),(9,560)]

def extraPrice (d g : ℕ) := ((extraFees d).map (fun r => weighted g r.1 r.2)).sum
def extraBound (d : ℕ) := if d = 10 then 38349 else 36002
def extraCuts (d : ℕ) : List ℕ :=
  if d = 10 then [9,74,14,42,392,3080,26,38] else [3,262,14,22,134,102]

def extraTest (d g : ℕ) : Bool :=
  decide (max (mass d + 161) (mass g) + extraPrice d g ≤ extraBound d) ||
    (decide (mass d + 161 < mass g) && (extraCuts d).any (cert d g))

lemma extraRows {d : ℕ} (hd : d = 10 ∨ d = 1030) :
    (mass d + 160 + 3 * extraBound d + extraPrice d d < 141112 + extraPrice d 4095) ∧
    E3130.Nine.allBits (extraTest d) 12 (4095 ^^^ d) 0 = true := by
  rcases hd with rfl|rfl <;> decide +kernel

lemma extraPrice_add {x y : ℕ} (dj : x &&& y = 0) (d : ℕ) :
    extraPrice d (x ||| y) = extraPrice d x + extraPrice d y := by
  unfold extraPrice
  generalize extraFees d = L
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [show weighted (x ||| y) a.1 a.2 = weighted x a.1 a.2 + weighted y a.1 a.2 from
      E3130.Nine.wadd dj _ _]
    omega

-- A cut between the two named prices can be topped up with unit goods
-- to fall strictly between the actual prices, contradicting pairwise fairness.
lemma extraCompanion {D G : Bag} (s : ok rate D G) (dj : Disjoint D G)
    (hd : key D = 10 ∨ key D = 1030) (p : worth rate D ≤ (mass (key D) : ℝ) + 160) :
    worth rate G + extraPrice (key D) (key G) ≤ (extraBound (key D) : ℝ) := by
  have ck := E3130.Nine.allBits_ok (extraRows hd).2 (boundNot (bound G) (key_dj dj.symm)) (bound G)
  rw [Nat.zero_or,extraTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at ck
  rcases ck with h|⟨a,c⟩
  · have r : max ((mass (key D) : ℝ) + 161) (mass (key G) : ℝ) + extraPrice (key D) (key G) ≤
        (extraBound (key D) : ℝ) := by exact_mod_cast h
    apply le_trans _ r
    apply add_le_add_left
    rcases companion s dj with b|b
    · exact le_trans (by linarith only [b,p]) (le_max_left _ _)
    exact b.le.trans (le_max_right _ _)
  obtain ⟨z,_,q⟩ := List.any_eq_true.mp c
  rw [cert,decide_eq_true_eq] at q
  obtain ⟨sub,u,w⟩ := q
  exfalso
  have zs : headSet z ⊆ D ∪ G := by
    intro j hj
    have b := (head_mem j).mp hj
    have h := congrArg (fun r : ℕ => r.testBit j.val) sub
    rw [← key_union] at h
    have z1 : (key (D ∪ G)).testBit j.val = true := by simpa [b.2] using h
    exact ((encode _ _).mp z1).1
  have dl : Disjoint (headSet z) (D \ big) :=
    disjoint_left.mpr fun j hj h => (mem_sdiff.mp h).2 ((head_mem j).mp hj).1
  have l : worth rate D < worth rate (headSet z) + worth rate (D \ big) := by
    rw [mass_key D,mass_of]
    gcongr
  obtain ⟨W,su,lower,upper⟩ := pad _ _ dl _ l (fun j h => unit j (mem_sdiff.mp h).2)
  have gm : (mass (key G) : ℝ) ≤ worth rate G := by
    rw [← mass_of,head_key]
    exact worth_mon _ nn inter_subset_left
  apply gap s (union_subset zs (su.trans (sdiff_subset.trans subset_union_left))) lower _ dj
  rcases upper with eq|le
  · rw [eq,mass_of]
    exact lt_of_lt_of_le (by exact_mod_cast w) gm
  have a' : (mass (key D) : ℝ) + 161 < mass (key G) := by exact_mod_cast a
  linarith only [a',gm,p,le]

lemma unitCap (D : Bag) : worth rate D ≤ (mass (key D) : ℝ) + 160 := by
  have s : D \ big ⊆ small :=
    fun j hj => mem_sdiff.mpr ⟨mem_univ j,(mem_sdiff.mp hj).2⟩
  rw [mass_key D]
  exact add_le_add le_rfl ((worth_mon rate nn s).trans_eq sum_small)

lemma extraReject {k : ℕ} (h : k = 10 ∨ k = 1030) :
    ¬ takes profile 0 (frontBag true k) := by
  intro t
  let D := frontBag true k
  have e : key D = k := by
    change key (headSet k ∪ small) = k
    rw [key_union,key_head (by omega),key_small,Nat.or_zero]
  have hd : key D = 10 ∨ key D = 1030 := by rw [e]; exact h
  have p := unitCap D
  obtain ⟨A,B,C,f,sa,sb,sc⟩ := fourWitness (D:=D) t
  have l : (mass (key D) : ℝ) + 160 + 3 * extraBound (key D) + extraPrice (key D) (key D) <
      (141112 : ℝ) + extraPrice (key D) 4095 := by exact_mod_cast (extraRows hd).1
  have a := extraCompanion sa f.dj hd p
  have b := extraCompanion sb f.bc.dj hd p
  have c := extraCompanion sc f.cd.bc.dj hd p
  rw [sumCode f (extraPrice (key D)) (fun dj => extraPrice_add dj _)] at l
  push_cast at l
  linarith only [l,a,b,c,p,totalFour f]

-- A qualifying part either has named mass at least 35040 − 160 or
-- uses precisely goods 0 and 3 among the named goods.
abbrev possibleMixed (x : ℕ) : Prop := 34880 ≤ mass x ∨ x = 9

def extraFront (x : ℕ) : Bool :=
  decide (possibleMixed x) || (10 :: 1030 :: front true).any (frontMoves 4 x)

lemma extraVerified : E3130.Nine.allBits extraFront 12 3615 0 = true := by
  decide +kernel

def mixedRow (x : ℕ) : Bool :=
  if possibleMixed x then
    E3130.Nine.allBits (fun y => decide (possibleMixed y → ¬possibleMixed ((3615 ^^^ x) ^^^ y)))
      12 (3615 ^^^ x) 0
  else true

lemma mixedVerified : E3130.Nine.allBits mixedRow 12 3615 0 = true := by
  decide +kernel

lemma mixedClass {P : Bag} (dj : Disjoint P (headSet 480))
    (a : eligible profile 0 0 (headSet 480) P) : possibleMixed (key P) := by
  have t : takes profile 0 P ∨ worth rate (headSet 480) ≤ worth rate P := by
    rcases a with (h|h)|h|h
    · exact .inl h
    · exact .inl h
    · exact .inr h
    exact .inr h
  rcases t with t|h
  · have d := key_dj dj
    rw [key_head (by decide)] at d
    have sub : key P &&& 3615 = key P := missMask (bound P) d
    have m := E3130.Nine.allBits_ok extraVerified sub (bound P)
    rw [Nat.zero_or,extraFront,Bool.or_eq_true,decide_eq_true_eq] at m
    rcases m with b|bad
    · exact b
    obtain ⟨k,hk,move⟩ := List.any_eq_true.mp bad
    have padT : takes profile 0 (frontBag true (key P)) := by
      refine epmms_takes_of_subset profile nonneg 0 _ _ ?_ t
      intro j hj
      apply (frontMem j).mpr
      by_cases b : j ∈ big
      · exact .inl ⟨b,(encode P j).mpr ⟨hj,b⟩⟩
      exact .inr ⟨rfl,b⟩
    have win := frontMoves_ok move padT
    rw [List.mem_cons,List.mem_cons] at hk
    rcases hk with h|h|h
    · exact (extraReject (.inl h) win).elim
    · exact (extraReject (.inr h) win).elim
    exact (frontReject (e:=true) h win).elim
  left
  by_contra! lo
  rw [mass_of,show mass 480 = 35040 by decide] at h
  have z : (mass (key P) : ℝ) < 34880 := by exact_mod_cast lo
  norm_num at h
  linarith only [h,unitCap P,z]

lemma noSingleMixed : ¬ mixedTurn profile 0 0 (headSet 480) := by
  rintro ⟨P,Q,R,p,a,b,c⟩
  have l := mixedClass p.cd.bc.dj a
  have m := mixedClass p.ab.cd.bc.dj b
  have n := mixedClass p.bc.ab.cd.bc.dj c
  have d : Disjoint (P ∪ Q ∪ R) (headSet 480) := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨p.cd.bc.dj,p.ab.cd.bc.dj⟩,p.bc.ab.cd.bc.dj⟩
  have cover := congrArg key (unionFour p)
  rw [key_union,key_whole,Nat.or_comm] at cover
  have left := (complement12 cover (key_dj d.symm)).2
  rw [key_head (by decide),union_assoc,key_union] at left
  have dr : Disjoint P (Q ∪ R) := disjoint_union_right.mpr ⟨p.dj,p.bc.dj⟩
  have pair : key P ||| key (Q ∪ R) = 3615 := left.symm
  obtain ⟨sx,rx⟩ := complement12 pair (key_dj dr)
  rw [key_union] at rx
  obtain ⟨sy,ry⟩ := complement12 rx.symm (key_dj p.ab.bc.dj)
  have row := E3130.Nine.allBits_ok mixedVerified sx (bound P)
  rw [Nat.zero_or,mixedRow,if_pos l] at row
  have h := E3130.Nine.allBits_ok row sy (bound Q)
  rw [Nat.zero_or,decide_eq_true_eq,ry] at h
  exact h m n

end E3130.Twelve

theorem epmms_single_missing_mixed_trap : ∃ (m : ℕ) (u : Fin 4 → Fin m → ℝ),
    (∀ k g, 0 ≤ u k g) ∧ ∃ (a : Fin 4) (X Y : E3130.Goods m),
      E3130.Obstacle.trapped u a X Y ∧ ¬ E3130.Joint.mixedTurn u a a X := by
  exact ⟨Twelve.N,Twelve.profile,Twelve.nonneg,0,Twelve.headSet 480,
    Twelve.endSet 3584,Twelve.trap12,Twelve.noSingleMixed⟩
