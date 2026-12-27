import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraRunner
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_two_extra_obstruction

Topic: fair_division   Node: a9fffcf6b38f

Provenance: original. Related work: For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare Theorem 2 of https://hexagonmath.org/2612.03439v2 at n+2 items. The singleton matching and comparison conditions are additional hypotheses here.

For n ≥ 2 agents and n+2 items with arbitrary real set valuations, suppose q assigns one distinct item to each agent, each values its assigned singleton at least as highly as empty, and no other injection weakly improves the singleton value of every agent and strictly improves any one. Let d,e be the two distinct items outside the assignment. Suppose there is no complete EF1 allocation, where each ordered comparison permits at most one deletion in total from the two bundles. Then at least two different agents strictly prefer the pair {d,e} to their assigned singleton. Moreover every agent whose assigned singleton is weakly best among the n assigned singletons strictly prefers that pair to its assigned singleton.
-/

namespace EfMarks
open Finset Ef1SmallPairs
variable {n : ℕ}
local notation "I" => Fin n
local notation "G" => Fin (n+2)
variable {v : Val n} {q : Marks n} {d e : Fin (n+2)}

lemma bigFace (b : Start v q d e) (h : ∀ a, v a {d,e} ≤ v a {q a})
    (i : I) (hi : ∀ l, l ≠ i → v i {q l} ≤ v i {q i,d}) : Solution v := by
  let X (a) := if a = i then ({q i,d,e} : Finset G) else {q a}
  apply realize X
  · apply b.toBoard.full i i
    intro a g
    by_cases ha : a = i
    · subst a; simp [X]
    simp [X,ha]
  have xi : X i = {q i,d,e} := by simp [X]
  have xa (a) (ha : a ≠ i) : X a = {q a} := by simp [X,ha]
  intro a l
  by_cases ha : a = i
  · subst a
    by_cases hl : l = i
    · subst l; exact .inl le_rfl
    rw [xi,xa _ hl]
    exact .inr (.inl ⟨e,by simp,by simpa [erase_insert_of_ne (b.right i),erase_insert_of_ne (b.right i).symm,erase_insert_of_ne b.ne,erase_insert_of_ne b.ne.symm] using hi l hl⟩)
  rw [xa _ ha]
  by_cases hl : l = i
  · rw [hl,xi]
    exact .inr (.inr ⟨q i,by simp,by simpa [b.left i,b.right i] using h a⟩)
  rw [xa _ hl]
  exact b.single (a:=a) (x:=a) le_rfl _

lemma small (b : Start v q d e) (hne : 0 < n)
    (h : ∀ a, v a {d,e} ≤ v a {q a}) : Solution v := by
  by_contra hn
  apply hn
  apply ef1_two_extra_runner b hne
  intro a
  have one : ∃ l, l ≠ a ∧ v a {q a,d} < v a {q l} := by
    by_contra! hh; exact hn (bigFace b h a hh)
  have other : ∃ l, l ≠ a ∧ v a {q a,e} < v a {q l} := by
    by_contra! hh
    exact hn (bigFace b.flip (by simpa [pair_comm e d] using h) a hh)
  obtain ⟨l,hl,hl'⟩ := one
  obtain ⟨j,hj,hj'⟩ := other
  obtain ⟨r,hr,hm⟩ := (univ.erase a).exists_max_image (fun z => v a {q z})
    ⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩
  have best (z : I) (hz : z ≠ a) := hm z (mem_erase.mpr ⟨hz,mem_univ _⟩)
  exact ⟨r,(mem_erase.mp hr).1,best,hl'.le.trans (best l hl),hj'.le.trans (best j hj)⟩

lemma fresh (hq : Function.Injective q) (he : Efficient v q)
    (d : G) (hd : ∀ a, q a ≠ d) (a : I) : v a {d} ≤ v a {q a} := by
  by_contra! h
  let p (i : I) := if i = a then d else q i
  have hin : Function.Injective p := by
    intro x y hxy
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · exact ((hd y).symm (by simpa [p,hx,hy] using hxy)).elim
    · exact ((hd x) (by simpa [p,hx,hy] using hxy)).elim
    exact hq (by simpa [p,hx,hy] using hxy)
  have hle (i) : v i {q i} ≤ v i {p i} := by
    by_cases e : i = a
    · subst i; simpa [p] using h.le
    simp [p,e]
  exact h.not_ge (by simpa [p] using he p hin hle a)

lemma changeMark (b : Board q d e) (j : I) :
    Board (fun a => if a = j then d else q a) (q j) e := by
  constructor
  · intro x y h
    dsimp only at h
    split_ifs at h with hx hy hy
    · exact hx.trans hy.symm
    · exact ((b.left y).symm h).elim
    · exact (b.left x h).elim
    exact b.inj h
  · intro a
    split
    · exact (b.left j).symm
    exact b.inj.ne (by assumption)
  · intro a
    split
    · exact b.ne
    exact b.right _
  exact b.right _

lemma rest (b : Start v q d e) (hn : 2 ≤ n) (j : I) :
    ∃ (p : Marks n) (i : I), Board p d e ∧ i ≠ j ∧
      (∀ a, a ≠ j → v a {q a} ≤ v a {p a}) ∧ v j {p j} ≤ v j {q j} ∧
      (∀ a, a ≠ j → v a {p j} ≤ v a {p a}) ∧
      (∀ a, a ≠ j → v i {p a} ≤ v i {p i}) ∧
      (∀ a, ∃ l, p a = q l) := by
  classical
  let w : Val n := fun a X =>
    if ∃ l, X = {q l} then (if a = j then 0 else v a X)
    else (if a = j then 0 else v a {q a}) - 1
  obtain ⟨p,hp,hm,he⟩ := improve w q b.inj
  have original (a l : I) : w a {q l} = if a = j then 0 else v a {q l} := by
    simp only [w,if_pos (show ∃ z, ({q l} : Finset G) = {q z} from ⟨l,rfl⟩)]
  have fromQ (a : I) : ∃ l, p a = q l := by
    have le := hm a
    rw [original] at le
    by_contra h
    have hf : ¬ ∃ l, ({p a} : Finset G) = {q l} := by simpa using h
    unfold w at le
    rw [if_neg hf] at le
    exact (sub_lt_self _ zero_lt_one).not_ge le
  have val (a l : I) : w a {p l} = if a = j then 0 else v a {p l} := by
    obtain ⟨c,hc⟩ := fromQ l
    rw [hc,original]
  have good (a) (ha : a ≠ j) : v a {q a} ≤ v a {p a} := by
    simpa only [val,original,if_neg ha] using hm a
  have old : v j {p j} ≤ v j {q j} := by
    by_contra! h
    apply h.not_ge
    apply b.eff p hp
    intro a
    by_cases ha : a = j
    · subst a; exact h.le
    exact good _ ha
  have board : Board p d e := by
    refine ⟨hp,fun a => ?_,fun a => ?_,b.ne⟩
    · obtain ⟨l,hl⟩ := fromQ a
      rw [hl]; exact b.left _
    obtain ⟨l,hl⟩ := fromQ a
    rw [hl]; exact b.right _
  have ne : (univ.erase j).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  obtain ⟨i,hi,ht⟩ := sink w p hp he (univ.erase j) ne
  have hij := (mem_erase.mp hi).1
  refine ⟨p,i,board,hij,good,old,?_,?_,fromQ⟩
  · intro a ha
    by_contra! h
    let τ := Equiv.swap a j
    have le (l) : w l {p l} ≤ w l {(p ∘ τ) l} := by
      by_cases x : l = a
      · subst l; simpa [τ,val,ha] using h.le
      by_cases y : l = j
      · subst l; simp [τ,val]
      simp [τ,Equiv.swap_apply_of_ne_of_ne x y]
    exact h.not_ge (by simpa [τ,ha,val] using he _ (hp.comp τ.injective) le a)
  intro a ha
  simpa only [val,if_neg hij] using ht a (mem_erase.mpr ⟨ha,mem_univ _⟩)

lemma large (b : Start v q d e) (hn : 2 ≤ n) (j : I)
    (h : v j {q j} ≤ v j {d,e}) (hpos : v j ∅ ≤ v j {d,e})
    (hl : (∀ i, i ≠ j → v i {d,e} ≤ v i {q i}) ∨
      ∃ r, Top v q r ∧ v r {d,e} ≤ v r {q r} ∧ r ≠ j) : Solution v := by
  obtain ⟨p,l,bp,hlj,hp,hj,hu,htl,hq⟩ := rest b hn j
  have pick : ∃ i, i ≠ j ∧ v i {d,e} ≤ v i {q i} ∧
      ∀ a, a ≠ j → v i {p a} ≤ v i {p i} := by
    rcases hl with hall|⟨r,hr,hv,hrj⟩
    · exact ⟨l,hlj,hall _ hlj,htl⟩
    refine ⟨r,hrj,hv,fun a _ => ?_⟩
    obtain ⟨z,hz⟩ := hq a
    rw [hz]
    exact (hr z).trans (hp _ hrj)
  obtain ⟨i,hij,hi,ht⟩ := pick
  let t : Marks n := fun a => if a = j then d else p a
  have bt : Board t (p j) e := changeMark bp j
  have tj : t j = d := if_pos rfl
  have ta (a) (ha : a ≠ j) : t a = p a := if_neg ha
  apply two bt hij
  · unfold PairOK
    rw [ta i hij,tj]
    refine ⟨ownPair (bp.inj.ne hij) (hi.trans (hp _ hij)),?_⟩
    intro a _ ha
    rw [ta a ha]
    exact ownPair (bp.inj.ne hij) (ht a ha)
  · unfold PairOK
    rw [tj,ta i hij]
    exact ⟨dropLeft (bp.inj.ne hij) (hj.trans h),fun _ _ _ => againstSingle hpos⟩
  intro a _ ha
  unfold SingleOK
  rw [ta a ha,ta i hij,tj]
  refine ⟨dropLeft (bp.inj.ne hij) (hu a ha),dropLeft bp.ne ((b.se _).trans (hp a ha)),?_⟩
  intro l _ hl
  rw [ta l hl]
  obtain ⟨x,hx⟩ := hq a
  obtain ⟨y,hy⟩ := hq l
  rw [hx,hy]
  exact b.single (a:=a) (x:=x) (by rw [← hx]; exact hp a ha) y

lemma leftovers (hq : Function.Injective q) : ∃ d e, Board q d e := by
  have hc : (univ \ univ.image q).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hq,
        card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]; omega
  obtain ⟨d,e,hde,hm⟩ := card_eq_two.mp hc
  have hd : d ∈ univ \ univ.image q := by rw [hm]; simp
  have he : e ∈ univ \ univ.image q := by rw [hm]; simp
  exact ⟨d,e,hq,fun i h => (mem_sdiff.mp hd).2 (mem_image.mpr ⟨i,mem_univ _,h⟩),
    fun i h => (mem_sdiff.mp he).2 (mem_image.mpr ⟨i,mem_univ _,h⟩),hde⟩

lemma obstruction (hn : 2 ≤ n) (ho : ¬ Solution v) (b : Start v q d e)
    (hpos : ∀ a, v a ∅ ≤ v a {q a}) :
    (∃ i j, i ≠ j ∧ v i {q i} < v i {d,e} ∧ v j {q j} < v j {d,e}) ∧
    ∀ r, Top v q r → v r {q r} < v r {d,e} := by
  have hex : ∃ j, v j {q j} < v j {d,e} := by
    by_contra! h
    exact ho (small b (by omega) h)
  obtain ⟨j,hj⟩ := hex
  have he : ∃ i, i ≠ j ∧ v i {q i} < v i {d,e} := by
    by_contra! h
    exact ho (large b hn j hj.le ((hpos _).trans hj.le) (.inl h))
  obtain ⟨i,hi,hu⟩ := he
  refine ⟨⟨i,j,hi,hu,hj⟩,fun r hr => ?_⟩
  by_contra! hv
  have hrj : r ≠ j := by rintro rfl; exact hj.not_ge hv
  exact ho (large b hn j hj.le ((hpos _).trans hj.le) (.inr ⟨r,hr,hv,hrj⟩))

end EfMarks

open EfMarks Ef1SmallPairs in
theorem ef1_two_extra_obstruction {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (n+2)) → ℝ)
    (q : Fin n → Fin (n+2)) (hq : Function.Injective q)
    (hpos : ∀ i, v i ∅ ≤ v i {q i})
    (he : ∀ p : Fin n → Fin (n+2), Function.Injective p →
      (∀ a, v a {q a} ≤ v a {p a}) → ∀ i, v i {p i} ≤ v i {q i})
    (d e : Fin (n+2)) (hd : ∀ i, q i ≠ d) (hf : ∀ i, q i ≠ e) (hne : d ≠ e)
    (ho : ¬ ∃ a : Fin (n+2) → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin (n+2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g)) :
    (∃ i j, i ≠ j ∧ v i {q i} < v i {d,e} ∧ v j {q j} < v j {d,e}) ∧
    ∀ r, (∀ l, v r {q l} ≤ v r {q r}) → v r {q r} < v r {d,e} := by
  exact obstruction hn ho ⟨⟨hq,hd,hf,hne⟩,he,fresh hq he d hd,fresh hq he e hf,
    fun i => .inl (hpos i)⟩ hpos
