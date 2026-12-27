import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraObstruction
import AFTD.Kb.GameTheoryEconomics.Ef1TwoExtraRunner
import AFTD.Kb.GameTheoryEconomics.Ef1PairObstructionForcesStar

/-!
# ef1_two_extra_common_peak

Topic: fair_division   Node: b87f8666748a

Provenance: original. Related work: For OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Compare the n+2 construction in Theorem 2 of https://hexagonmath.org/2612.03439v2. The singleton and support hypotheses here are additional.

With n ≥ 2 agents and n+2 items, suppose there is an assignment of distinct singleton marks to the agents. Each assigned mark is either worth at least empty or is a favorite singleton of its owner. If no complete EF1 allocation exists with one deletion total per comparison, some pair of distinct items is worth strictly more than every singleton for every agent.
-/

namespace EfMarks
open Finset Ef1SmallPairs
variable {n : ℕ} {v : Val n} {q : Marks n} {d e : Fin (n+2)}
local notation "I" => Fin n
local notation "G" => Fin (n+2)

def Safe (v : Val n) (q : Marks n) (i : I) : Prop :=
  v i ∅ ≤ v i {q i} ∨ ∀ x, v i {x} ≤ v i {q i}

lemma Safe.pass {i : I} (h : Safe v q i) {S : Finset G} (hS : v i {q i} ≤ v i S) (x : G) :
    Pass (v i) S {x} := by
  rcases h with u|u
  · exact againstSingle (u.trans hS)
  exact .inl ((u x).trans hS)

lemma Safe.sign {i : I} (h : Safe v q i) : v i ∅ ≤ v i {q i} ∨ ∀ l, v i {q l} ≤ v i ∅ := by
  by_cases u : v i ∅ ≤ v i {q i}
  · exact .inl u
  exact .inr fun _ => ((h.resolve_left u) _).trans (le_of_not_ge u)

lemma Safe.improve {i : I} {p : Marks n} (h : Safe v q i) (hi : v i {q i} ≤ v i {p i}) :
    Safe v p i :=
  h.imp (fun a => a.trans hi) (fun a x => (a x).trans hi)

lemma redistribute (b : Start v q d e) (k j : I) (hkj : k ≠ j)
    (σ : Equiv.Perm I) (hs : ∀ a, a ≠ j → v a {q a} ≤ v a {q (σ a)})
    (hj : ∀ l, v j {q l} ≤ v j {d,e}) (hpos : ∀ a, Safe v q a)
    (hk : ∀ l, v k {q l} ≤ v k {q (σ k)}) (hle : v k {d,e} ≤ v k {q (σ k)}) :
    Solution v := by
  classical
  let w : Val n := fun a X =>
    if ∃ l, X = {q l} then (if a = j then 0 else v a X)
    else (if a = j then 0 else v a {q (σ a)}) - 1
  obtain ⟨p,hp,hm,he⟩ := improve w (q ∘ σ) (b.inj.comp σ.injective)
  have original (a l : I) : w a {q l} = if a = j then 0 else v a {q l} := by
    simp only [w,if_pos (show ∃ z, ({q l} : Finset G) = {q z} from ⟨l,rfl⟩)]
  have fromQ (a : I) : ∃ l, p a = q l := by
    have le := hm a
    simp only [Function.comp_apply,original] at le
    by_contra h
    have hf : ¬ ∃ l, ({p a} : Finset G) = {q l} := by simpa using h
    unfold w at le
    rw [if_neg hf] at le
    exact (sub_lt_self _ zero_lt_one).not_ge le
  have val (a l : I) : w a {p l} = if a = j then 0 else v a {p l} := by
    obtain ⟨c,hc⟩ := fromQ l
    rw [hc,original]
  have better (a) (ha : a ≠ j) : v a {q (σ a)} ≤ v a {p a} := by
    simpa only [Function.comp_apply,val,original,if_neg ha] using hm a
  have good (a) (ha : a ≠ j) := (hs a ha).trans (better a ha)
  have bp : Board p d e := by
    refine ⟨hp,fun a => ?_,fun a => ?_,b.ne⟩
    · obtain ⟨l,hl⟩ := fromQ a
      rw [hl]; exact b.left _
    obtain ⟨l,hl⟩ := fromQ a
    rw [hl]; exact b.right _
  have hu (a : I) (ha : a ≠ j) : v a {p j} ≤ v a {p a} := by
    by_contra! h
    let τ := Equiv.swap a j
    have le (l) : w l {p l} ≤ w l {(p ∘ τ) l} := by
      by_cases x : l = a
      · subst l; simpa [τ,val,ha] using h.le
      by_cases y : l = j
      · subst l; simp [τ,val]
      simp [τ,Equiv.swap_apply_of_ne_of_ne x y]
    exact h.not_ge (by simpa [τ,ha,val] using he _ (hp.comp τ.injective) le a)
  let t : Marks n := fun a => if a = j then d else p a
  have bt : Board t (p j) e := changeMark bp j
  have tj : t j = d := if_pos rfl
  have ta (a) (ha : a ≠ j) : t a = p a := if_neg ha
  apply two bt hkj
  · unfold PairOK
    rw [ta k hkj,tj]
    refine ⟨ownPair (bp.inj.ne hkj) (hle.trans (better _ hkj)),?_⟩
    intro a _ ha
    rw [ta a ha]
    obtain ⟨l,hl⟩ := fromQ a
    rw [hl]
    exact ownPair (bp.inj.ne hkj) ((hk l).trans (better _ hkj))
  · unfold PairOK
    rw [tj,ta k hkj]
    obtain ⟨l,hl⟩ := fromQ j
    exact ⟨dropLeft (bp.inj.ne hkj) (by rw [hl]; exact hj l),
      fun _ _ _ => (hpos j).pass (hj j) _⟩
  intro a _ ha
  unfold SingleOK
  rw [ta a ha,ta k hkj,tj]
  exact ⟨dropLeft (bp.inj.ne hkj) (hu a ha),dropLeft bp.ne ((b.se _).trans (good a ha)),
    fun _ _ _ => (hpos a).pass (good a ha) _⟩

lemma tall (b : Start v q d e) (hn : 2 ≤ n) (ho : ¬ Solution v)
    (hpos : ∀ a, Safe v q a) (k l : I) : v k {q l} < v k {d,e} := by
  classical
  have ht (r : I) (hr : Top v q r) : v r {q r} < v r {d,e} := by
    by_contra! hv
    have hex : ∃ j, v j {q j} < v j {d,e} := by
      by_contra! hh; exact ho (small b (by omega) hh)
    obtain ⟨j,hj⟩ := hex
    have hrj : r ≠ j := by rintro rfl; exact hj.not_ge hv
    rcases hpos j with hp|hp
    · exact ho (large b hn j hj.le (hp.trans hj.le) (.inr ⟨r,hr,hv,hrj⟩))
    exact ho (redistribute b r j hrj (Equiv.refl _) (fun _ _ => le_rfl)
      (fun _ => (hp _).trans hj.le) hpos hr hv)
  by_cases h : Top v q k
  · exact (h l).trans_lt (ht k h)
  obtain ⟨r,_,hr⟩ := (univ : Finset I).exists_max_image (fun a => v k {q a}) ⟨k,mem_univ _⟩
  have best (a) : v k {q a} ≤ v k {q r} := hr a (mem_univ _)
  have hkr : v k {q k} < v k {q r} := lt_of_not_ge fun hle =>
    h (fun a => (best a).trans hle)
  have hrk : r ≠ k := by rintro rfl; exact lt_irrefl _ hkr
  obtain ⟨i,σ,hσ,hi⟩ := endRoute b.inj b.eff hrk
  obtain ⟨hik,hk,he,hg⟩ := hσ.info
  have good (a) (ha : a ≠ i) : v a {q a} ≤ v a {q (σ a)} := by
    by_cases hak : a = k
    · subst a; rw [hk]; exact hkr.le
    rcases hg a hak ha with h'|h'
    · rw [h']
    exact h'.le
  have hit : Top v q i := by
    intro a
    by_cases hak : a = k
    · subst a
      by_contra! h'
      have hm (c) : v c {q c} ≤ v c {(q ∘ σ) c} := by
        by_cases ec : c = i
        · subst c; simp only [Function.comp_apply,he]; exact h'.le
        exact good c ec
      have hc := b.eff _ (b.inj.comp σ.injective) hm k
      exact hkr.not_ge (by simpa [hk] using hc)
    exact hi a hak
  by_contra! hbad
  exact ho (redistribute b k i hik.symm σ good (fun a => (hit a).trans (ht i hit).le)
    hpos (by rw [hk]; exact best) (by rw [hk]; exact hbad.trans (best _)))

end EfMarks

open EfMarks Ef1SmallPairs in
theorem ef1_two_extra_common_peak {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (n+2)) → ℝ)
    (q : Fin n → Fin (n+2)) (hq : Function.Injective q)
    (hpos : ∀ i, v i ∅ ≤ v i {q i} ∨ ∀ x, v i {x} ≤ v i {q i})
    (ho : ¬ ∃ a : Fin (n+2) → Fin n, ∀ i j : Fin n,
      let A : Fin n → Finset (Fin (n+2)) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g)) :
    ∃ d e, d ≠ e ∧ ∀ i x, v i {x} < v i {d,e} := by
  obtain ⟨p,hp,hm,he⟩ := improve v q hq
  obtain ⟨d,e,b⟩ := leftovers hp
  have hv (i) : Safe v p i := Safe.improve (q:=q) (hpos i) (hm i)
  have s : Start v p d e := ⟨b,he,fresh hp he d b.left,fresh hp he e b.right,
    fun a => (hv a).sign⟩
  refine ⟨d,e,b.ne,fun i x => ?_⟩
  have ht := tall s hn ho hv i
  by_cases h : ∃ a, x = p a
  · obtain ⟨a,rfl⟩ := h; exact ht a
  have hx (a) : p a ≠ x := fun u => h ⟨a,u.symm⟩
  exact (fresh hp he x hx i).trans_lt (ht i)
