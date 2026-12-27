import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# paired_chains_efc_envy_freeable

Topic: fair_division   Node: 34182fc76720

Provenance: original. Related work: OP-4563, IN-2947, testing the replication proposal for arXiv:2610.14994 Theorem 5.1. Based on the aligned rounds of OP-4259, used with opposite orders in paired classes. Experiments 82099 and 82229.

For every positive natural n and natural m and k, consider n monotone real valuations on subsets of m indexed goods with value zero on the empty set. Assign each good a label in Fin k × Bool, allowing unused labels. Assume that for each agent i, bundle S, and goods a and b with b absent from S, the same label and index b at most index a, i values S with a inserted at most as much as S with b inserted. There is a complete allocation A admitting nonnegative subsidies that remove all envy, and for every permutation of the agents the allocation obtained by composing that permutation with A is envy-free up to k goods, allowing a separate deletion set from the envied bundle for each ordered pair.
-/

set_option maxHeartbeats 1000000
namespace PairedChains
open Finset
variable {m n k : ℕ}

def col (d : Fin m → Fin k × Bool) (t : Fin k × Bool) :=
  univ.filter fun g => d g = t

def pos (d : Fin m → Fin k × Bool) (g : Fin m) : ℕ :=
  (((col d (d g)).orderIsoOfFin rfl).symm ⟨g,by simp [col]⟩).val

lemma earlier (d : Fin m → Fin k × Bool) {a b : Fin m}
    (h : d a = d b) (p : pos d a ≤ pos d b) : a ≤ b := by
  let E := (col d (d b)).orderIsoOfFin rfl
  let x : col d (d b) := ⟨a,by simp [col,h]⟩
  let y : col d (d b) := ⟨b,by simp [col]⟩
  have e : pos d a = (E.symm x).val := by
    unfold pos
    simp only [Finset.orderIsoOfFin_symm_apply,h,E,x]
  rw [e] at p
  have q : E.symm x ≤ E.symm y := p
  exact (E.symm.le_iff_le.mp q : x ≤ y)

lemma realize (d : Fin m → Fin k × Bool) (a : Fin m) (s : ℕ) (h : s ≤ pos d a) :
    ∃ b, d b = d a ∧ pos d b = s := by
  let E := (col d (d a)).orderIsoOfFin rfl
  let x : col d (d a) := ⟨a,by simp [col]⟩
  let i : Fin (col d (d a)).card := ⟨s, lt_of_le_of_lt h (E.symm x).isLt⟩
  have e : d (E i).val = d a := (mem_filter.mp (E i).property).2
  refine ⟨(E i).val,e,?_⟩
  unfold pos
  have j := congrArg Fin.val (E.symm_apply_apply i)
  simp only [E,Finset.orderIsoOfFin_symm_apply] at j
  simp only [Finset.orderIsoOfFin_symm_apply,e]
  exact j

def turn (b : Bool) (i : Fin n) : Fin n := if b then i.rev else i

lemma back (b : Bool) (i : Fin n) : turn b (turn b i) = i := by
  cases b <;> simp [turn]

def owner (hn : 0 < n) (d : Fin m → Fin k × Bool) (a : Fin m) : Fin n :=
  turn (d a).2 ⟨pos d a % n,Nat.mod_lt _ hn⟩

lemma slot (hn : 0 < n) (d : Fin m → Fin k × Bool) (a : Fin m) (i : Fin n) :
    a ∈ allocation_bundle (owner hn d) i ↔ pos d a % n = (turn (d a).2 i).val := by
  simp only [allocation_bundle,mem_filter,mem_univ,true_and]
  unfold owner
  constructor
  · intro e; rw [← e,back]
  · intro e
    have x : (⟨pos d a % n,Nat.mod_lt _ hn⟩ : Fin n) = turn (d a).2 i := Fin.ext e
    rw [x,back]

def gap (i j : Fin n) : ℕ := if i ≤ j then j.val - i.val else n + j.val - i.val

lemma previous (i j : Fin n) (s : ℕ) (p : s % n = j.val)
    (e : ¬(s < n ∧ j < i)) :
    ∃ t, t + gap i j = s ∧ t % n = i.val := by
  have h : j.val + n * (s / n) = s := by rw [← p,Nat.mod_add_div]
  by_cases d : i ≤ j
  · refine ⟨i.val + n * (s / n),?_,?_⟩
    · rw [gap,if_pos d]; omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  have big : n ≤ s := le_of_not_gt fun ht => e ⟨ht,lt_of_not_ge d⟩
  have a : s / n = (s / n - 1) + 1 := by have := Nat.div_pos big (Nat.zero_lt_of_lt i.isLt); omega
  rw [a,Nat.mul_add,mul_one] at h
  refine ⟨i.val + n * (s / n - 1),?_,?_⟩
  · rw [gap,if_neg d]; omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

def first (hn : 0 < n) (d : Fin m → Fin k × Bool) (i j : Fin n) :=
  (allocation_bundle (owner hn d) j).filter fun a =>
    pos d a < n ∧ turn (d a).2 j < turn (d a).2 i

lemma cost (hn : 0 < n) (d : Fin m → Fin k × Bool) (i j : Fin n) :
    (first hn d i j).card ≤ k := by
  have inj : Set.InjOn (fun a => (d a).1) ↑(first hn d i j) := by
    intro a ha b hb eq
    obtain ⟨aj,an,ax⟩ := mem_filter.mp ha
    obtain ⟨bj,bn,bx⟩ := mem_filter.mp hb
    have same : (d a).2 = (d b).2 := by
      cases e : (d a).2 <;> cases f : (d b).2 <;> simp [turn,e,f] at ax bx ⊢ <;> omega
    have shape : d a = d b := Prod.ext eq same
    have x := (slot hn d a j).mp aj
    have y := (slot hn d b j).mp bj
    rw [Nat.mod_eq_of_lt an,same] at x
    rw [Nat.mod_eq_of_lt bn] at y
    exact le_antisymm (earlier d shape (x.trans y.symm).le) (earlier d shape.symm (y.trans x.symm).le)
  simpa using card_le_card_of_injOn (s := first hn d i j) (t := univ)
    (fun a => (d a).1) (fun _ _ => mem_univ _) inj

lemma match_chain (hn : 0 < n) (d : Fin m → Fin k × Bool) (i j : Fin n) :
    let X := allocation_bundle (owner hn d) j \ first hn d i j
    ∃ f : Fin m → Fin m, Set.InjOn f ↑X ∧
      ∀ a ∈ X, f a ∈ allocation_bundle (owner hn d) i ∧ d (f a) = d a ∧ f a ≤ a := by
  intro X
  have each (a : Fin m) : ∃ b, a ∈ X →
      d b = d a ∧ pos d b + gap (turn (d a).2 i) (turn (d a).2 j) = pos d a ∧
        b ∈ allocation_bundle (owner hn d) i := by
    by_cases h : a ∈ X
    · obtain ⟨aj,rem⟩ := mem_sdiff.mp h
      obtain ⟨t,p,tv⟩ := previous (turn (d a).2 i) _ _ ((slot hn d a j).mp aj)
        (fun u => rem (mem_filter.mpr ⟨aj,u⟩))
      obtain ⟨b,hb,pb⟩ := realize d a t (by omega)
      refine ⟨b,fun _ => ⟨hb,by rw [pb,p],(slot hn d b i).mpr ?_⟩⟩
      rw [hb,pb,tv]
    · exact ⟨a,fun u => (h u).elim⟩
  choose f hf using each
  refine ⟨f,?_,?_⟩
  · intro a ha b hb eq
    obtain ⟨da,pa,_⟩ := hf a ha
    obtain ⟨db,pb,_⟩ := hf b hb
    have same : d a = d b := da.symm.trans ((congrArg d eq).trans db)
    rw [eq,same,pb] at pa
    exact le_antisymm (earlier d same pa.ge) (earlier d same.symm pa.le)
  · intro a ha
    obtain ⟨da,pa,b⟩ := hf a ha
    exact ⟨b,da,earlier d da (by omega)⟩

lemma improve (d : Fin m → Fin k × Bool) (u : Finset (Fin m) → ℝ)
    (monoU : is_monotone_valuation u)
    (swap : ∀ S : Finset (Fin m), ∀ a b, b ∉ S → d b = d a → b ≤ a → u (insert a S) ≤ u (insert b S))
    (X Y : Finset (Fin m)) (disj : Disjoint X Y) (f : Fin m → Fin m)
    (inj : Set.InjOn f ↑X) (ok : ∀ a ∈ X, f a ∈ Y ∧ d (f a) = d a ∧ f a ≤ a) :
    u X ≤ u Y := by
  have aux (S : Finset (Fin m)) (hs : S ⊆ X) (T : Finset (Fin m))
      (ht : T ⊆ Y) (fresh : ∀ a ∈ S, f a ∉ T) : u (S ∪ T) ≤ u Y := by
    induction S using Finset.induction_on generalizing T with
    | empty => simpa using monoU.2 _ _ ht
    | @insert a S ha ih =>
      obtain ⟨ax,sx⟩ := insert_subset_iff.mp hs
      obtain ⟨ay,da,le⟩ := ok a ax
      have new : f a ∉ S ∪ T := by
        intro h
        exact (mem_union.mp h).elim (fun b => disjoint_left.mp disj (sx b) ay)
          (fresh a (mem_insert_self _ _))
      rw [insert_union]
      apply (swap _ _ _ new da le).trans
      rw [← union_insert]
      apply ih sx _ (insert_subset_iff.mpr ⟨ay,ht⟩)
      intro b hb h
      rcases mem_insert.mp h with e | e
      · exact ha (inj (sx hb) ax e ▸ hb)
      · exact fresh b (mem_insert_of_mem hb) e
  simpa using aux X (Subset.refl _) ∅ (empty_subset _) (by simp)
end PairedChains

theorem paired_chains_efc_envy_freeable {n m k : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (d : Fin m → Fin k × Bool)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (swap : ∀ i, ∀ S : Finset (Fin m), ∀ a b, b ∉ S → d b = d a → b ≤ a →
      v i (insert a S) ≤ v i (insert b S)) :
    ∃ A : Fin m → Fin n, allocation_is_envy_freeable v A ∧
      ∀ σ : Equiv.Perm (Fin n), allocation_is_efc k v (σ ∘ A) := by
  let B := PairedChains.owner hn d
  obtain ⟨π,p,nn,he⟩ := PersonalTop.reassign B v
  let A := π.symm ∘ B
  have fiber (i) : allocation_bundle A i = allocation_bundle B (π i) := by
    ext g
    simp [A,allocation_bundle,Equiv.symm_apply_eq]
  refine ⟨A,⟨p,nn,fun i j => ?_⟩,?_⟩
  · rw [fiber,fiber]
    exact he i j
  intro σ i j
  let x := π (σ.symm i)
  let y := π (σ.symm j)
  have fb (z) : allocation_bundle (σ ∘ A) z = allocation_bundle B (π (σ.symm z)) := by
    rw [← fiber]
    ext a
    simp [allocation_bundle,Equiv.eq_symm_apply]
  rw [fb,fb]
  by_cases eq : x = y
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    change v i (allocation_bundle B y \ ∅) ≤ v i (allocation_bundle B x)
    rw [eq,Finset.sdiff_empty]
  refine ⟨PairedChains.first hn d x y,Finset.filter_subset _ _,PairedChains.cost _ _ _ _,?_⟩
  obtain ⟨f,hf,ok⟩ := PairedChains.match_chain hn d x y
  apply PairedChains.improve d (v i) (hv i).2 (swap i) _ _ _ f hf ok
  apply Finset.disjoint_left.mpr
  intro a hj hi
  exact eq ((Finset.mem_filter.mp hi).2.symm.trans
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2)
