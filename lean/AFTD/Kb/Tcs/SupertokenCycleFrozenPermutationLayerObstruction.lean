import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.Support

/-!
# supertoken_cycle_frozen_permutation_layer_obstruction

Topic: graphs   Node: 632f530ab408

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

On a capacity-two five-cycle, four stationary labels can prevent the remaining five labels from completing a permutation within ten moves.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace SupertokenBarriers
variable {n k s : ℕ} [NeZero n]
private def restricted (s : ℕ) (A : Finset (Fin k)) (y : Fin k→Fin n) : ℕ→(Fin k→Fin n)→Bool
  | 0,x => decide (x=y)
  | b+1,x => decide ((∑i, coord (x i) (y i)) ≤ b+1) &&
      (decide (x=y) || (List.finRange k).any (fun i => decide (i∈A) &&
        [x i+1,x i-1].any (fun w => decide (load x w < s) && restricted s A y b (Function.update x i w))))
private theorem restricted_walk (hn : 2 ≤ n) (A : Finset (Fin k)) (y : C n k s)
    (lip : ∀i (a b : Fin n), (cycleGraph n).Adj a b → coord a (y.val i) ≤ coord b (y.val i)+1)
    (b : ℕ) (x : C n k s) (p : (supertoken_graph (cycleGraph n) k s).Walk x y) (h : p.length ≤ b)
    (keep : ∀ z∈p.support, ∀i∉A,z.val i=y.val i) : restricted s A y.val b x.val=true := by
  induction b generalizing x with
  | zero =>
    cases p with
    | nil => simp [restricted]
    | cons _ _ => simp at h
  | succ b ih =>
    have lb := (low (fun i a => coord a (y.val i)) y (fun i => by simp [coord]) lip p).trans h
    simp only [restricted,decide_eq_true lb,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    cases p with
    | nil => exact Or.inl rfl
    | @cons z t w ad p =>
      obtain ⟨i,adj,eq,free⟩ := unroll ad
      have known : ∀ a∈p.support,∀j∉A,a.val j=y.val j := fun a ha => keep a (by simp [ha])
      have ia : i∈A := by
        by_contra e
        exact adj.ne ((keep x (by simp) i e).trans (known t (p.start_mem_support) i e).symm)
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨i,by simp,?_⟩
      simp only [decide_eq_true ia,Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨t.val i,by simpa using (step_cases hn _ _).mp adj,?_⟩
      rw [←eq]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨free,ih t p (by simpa using h) known⟩
end SupertokenBarriers

theorem supertoken_cycle_frozen_permutation_layer_obstruction :
    let x : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,1,2,3,4,1,2,3,4],by decide⟩
    let y : {g : Fin 9→Fin 5 // ∀v,(Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![4,3,0,2,1,1,2,3,4],by decide⟩
    ∀p : (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).Walk x y,
      (∀z∈p.support, ∀i : Fin 9, 5 ≤ i.val → z.val i=y.val i) → 10 < p.length := by
  dsimp only
  let x : SupertokenBarriers.C 5 9 2 := ⟨![0,1,2,3,4,1,2,3,4],by decide⟩
  let y : SupertokenBarriers.C 5 9 2 := ⟨![4,3,0,2,1,1,2,3,4],by decide⟩
  let A := univ.filter fun i : Fin 9 => i.val < 5
  intro p keep
  by_contra! h
  have lip : ∀i (a b : Fin 5), (cycleGraph 5).Adj a b → SupertokenBarriers.coord a (y.val i)≤
      SupertokenBarriers.coord b (y.val i)+1 := by
    have e : ∀i (a : Fin 5), SupertokenBarriers.coord a (y.val i) ≤ SupertokenBarriers.coord (a+1) (y.val i)+1 ∧
        SupertokenBarriers.coord a (y.val i) ≤ SupertokenBarriers.coord (a-1) (y.val i)+1 := by decide
    intro i a b ad
    rcases (SupertokenBarriers.step_cases (by decide) a b).mp ad with rfl|rfl
    · exact (e i a).1
    · exact (e i a).2
  have no : SupertokenBarriers.restricted 2 A y.val 10 x.val=false := by decide
  have yes := SupertokenBarriers.restricted_walk (by decide) A y lip 10 x p h (by
    intro z hz i ni
    exact keep z hz i (by simpa [A] using ni))
  simp [no] at yes
