import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_single_exclusion_bound

Topic: combinatorics   Node: 9b6fd4402f1d

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Single-row test requested in the OP-4544 campaign. Compare the lifted ball examples in experiments 98134 and 98161.

Fix a prescribed order on t positive labels out of n. A row agreeing with that order up to one deletion excludes at most a fraction t/n of its n!/t! extensions, where exclusion means having no common subsequence of length t.
-/

namespace ULeak
open UBound Finset

private lemma insert_by_rank {n : ℕ} (a b : Word n) (S : Pool n) (x : Fin n)
    (same : Same a b S) (eq : rk a S x = rk b S x) : Same a b (insert x S) := by
  refine fillRank a b (insert x S) {x} (same.mono ?_) ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    exact (mem_insert.mp hz₁).resolve_left fun e => hz₂ (mem_singleton.mpr e)
  intro z hz
  have zx := mem_singleton.mp (mem_inter.mp hz).2
  subst z
  simpa [rk,filter_insert] using eq

-- Extend the predecessors of x in T downwards in the fixed order on S.
-- The resulting initial segment specifies one rank that would match x.
private lemma align_slot {n : ℕ} (a b : Word n) (S T : Pool n) (x : Fin n)
    (sub : T ⊆ S) (agree : Same b a T) :
    ∃ r ≤ S.card, ∀ c : Word n, Same a c S → rk c S x = r → Same b c (insert x T) := by
  classical
  let P := S.filter fun y => ∃ z ∈ T, pos b z < pos b x ∧ pos a y ≤ pos a z
  have ps : P ⊆ S := filter_subset _ _
  have cut (y : Fin n) (hy : y ∈ T) : y ∈ P ↔ pos b y < pos b x := by
    constructor
    · intro h
      obtain ⟨_,z,hz,hzx,hyz⟩ := mem_filter.mp h
      rcases hyz.eq_or_lt with eq | lt
      · have e := pos_inj a eq
        rw [e]
        exact hzx
      exact ((agree y hy z hz).mpr lt).trans hzx
    · exact fun h => mem_filter.mpr ⟨sub hy,y,hy,h,le_rfl⟩
  refine ⟨P.card,card_le_card ps,?_⟩
  intro c co eq
  let C := S.filter fun y => pos c y < pos c x
  have count : C.card = P.card := eq
  have same : P = C := by
    refine eq_of_subset_of_card_le ?_ count.le
    intro y hy
    by_contra ny
    have xy : pos c x ≤ pos c y :=
      le_of_not_gt fun lt => ny (mem_filter.mpr ⟨ps hy,lt⟩)
    obtain ⟨ys,z,hz,zb,yz⟩ := mem_filter.mp hy
    have cp : C ⊆ P := by
      intro w hw
      obtain ⟨ws,wx⟩ := mem_filter.mp hw
      have wy := (co w ws y ys).mpr (lt_of_lt_of_le wx xy)
      exact mem_filter.mpr ⟨ws,z,hz,zb,wy.le.trans yz⟩
    rw [eq_of_subset_of_card_le cp count.ge] at ny
    exact ny hy
  apply insert_by_rank b c T x (agree.trans (co.mono sub))
  unfold rk
  apply congrArg Finset.card
  apply filter_congr
  intro y hy
  rw [← cut y hy, same]
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨sub hy,h⟩⟩

private lemma avoid_steps {n t : ℕ} (b : Word n) (T : Pool n) (tc : T.card+1 = t)
    (k : ℕ) (S : Pool n) (F : Fam n) (ts : T ⊆ S) (cs : S.card+k = n)
    (agree : ∀ c ∈ F, Same b c T) (same : ∀ c ∈ F, ∀ e ∈ F, Same c e S)
    (miss : ∀ c ∈ F, ulam_lcs n b c < t) :
    n * F.card ≤ S.card * n.descFactorial k := by
  classical
  induction k generalizing S F with
  | zero =>
    have full : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]
      omega)
    have one : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro c hc e he
      have co := same c hc e he
      rw [full] at co
      exact fill c e ∅ (by simpa using co) (by simp)
    rw [Nat.descFactorial_zero,mul_one,show S.card = n by omega]
    simpa using Nat.mul_le_mul_left n one
  | succ k ih =>
    by_cases fn : F.Nonempty
    · obtain ⟨a,ha⟩ := id fn
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ S).card by
        rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
        omega)
      have xs : x ∉ S := (mem_sdiff.mp hx).2
      have xt : x ∉ T := fun h => xs (ts h)
      obtain ⟨r,hr,align⟩ := align_slot a b S T x ts (agree a ha)
      let O := (range (S.card+1)).erase r
      have small : O.card ≤ S.card := by
        have mem : r ∈ range (S.card+1) := mem_range.mpr (by omega)
        unfold O
        rw [card_erase_of_mem mem,card_range]
        omega
      have inside (c : Word n) (hc : c ∈ F) : rk c S x ∈ O := by
        have bound : rk c S x ≤ S.card := card_le_card (filter_subset _ _)
        refine mem_erase.mpr ⟨?_,mem_range.mpr (by omega)⟩
        intro eq
        have good := align c (same a ha c hc) eq
        have low : (insert x T).card ≤ ulam_lcs n b c :=
          Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ (insert x T),good⟩)
        rw [card_insert_of_notMem xt,tc] at low
        exact (miss c hc).not_ge low
      obtain ⟨_,_,G,gf,_,bd,val⟩ := pin F fn (fun c => rk c S x) O inside small
      have nextSame (c : Word n) (hc : c ∈ G) (e : Word n) (he : e ∈ G) :
          Same c e (insert x S) :=
        insert_by_rank c e S x (same c (gf hc) e (gf he)) ((val c hc).trans (val e he).symm)
      have step := ih (insert x S) G (fun _ h => mem_insert_of_mem (ts h))
        (by rw [card_insert_of_notMem xs]; omega)
        (fun c hc => agree c (gf hc)) nextSame (fun c hc => miss c (gf hc))
      rw [card_insert_of_notMem xs] at step
      calc
        n * F.card ≤ n * (S.card * G.card) := Nat.mul_le_mul_left _ bd
        _ = S.card * (n * G.card) := by ring
        _ ≤ S.card * ((S.card+1) * n.descFactorial k) := Nat.mul_le_mul_left _ step
        _ = S.card * n.descFactorial (k+1) := by
          rw [Nat.descFactorial_succ,show n-k = S.card+1 by omega]
    rw [not_nonempty_iff_eq_empty.mp fn,card_empty,mul_zero]
    exact Nat.zero_le _

lemma avoid {n t : ℕ} (a b : Word n) (W : Pool n) (wt : W.card = t) (hp : 0 < t)
    (locality : UBound.dist a b W ≤ 1) (F : Fam n) (pure : ∀ c ∈ F, Same a c W)
    (miss : ∀ c ∈ F, ulam_lcs n b c < t) :
    n * F.card ≤ t * n.descFactorial (n-t) := by
  obtain ⟨D,dw,dc,order⟩ := deletion a b W
  obtain ⟨T,td,tc⟩ := exists_subset_card_eq (show t-1 ≤ (W \ D).card by
    rw [card_sdiff_of_subset dw]
    omega)
  have tw : T ⊆ W := td.trans sdiff_subset
  have wn : W.card ≤ n := by simpa using card_le_card (subset_univ W)
  have agree (c : Word n) (hc : c ∈ F) : Same b c T :=
    (order.symm.mono td).trans ((pure c hc).mono tw)
  have bound := avoid_steps b T (show T.card+1 = t by omega) (n-t) W F tw (by omega)
    agree (fun c hc e he => (pure c hc).symm.trans (pure e he)) miss
  rwa [wt] at bound

end ULeak

open UBound Finset

theorem ulam_single_exclusion_bound {n t : ℕ} (a b : Word n) (W : Pool n)
    (wt : W.card = t) (hp : 0 < t) (locality : UBound.dist a b W ≤ 1) :
    n * ((cylinder a (univ \ W)).filter fun c => ulam_lcs n b c < t).card ≤
      t * n.descFactorial (n-t) := by
  classical
  refine ULeak.avoid a b W wt hp locality _ ?_ (fun _ hc => (mem_filter.mp hc).2)
  intro c hc
  have h := (mem_cylinder.mp (mem_filter.mp hc).1).symm
  simpa using h
