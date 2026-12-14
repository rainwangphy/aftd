import AFTD.Prelude
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# op3440_three_singleton_gate_vertex_obstruction

Topic: graphs   Node: b30508819649

Provenance: helper lemma. Auxiliary three-contact model in work on OP-3440, arXiv:2612.14683, Conjecture 1. Experiments 61519 and 61520. The example tests a proposed estimate for an exterior component, leaving the original conjecture open.

For each nonempty set X count its outside neighbors plus the number of the three designated gates meeting X. There exists a simple graph on 0 through 11 with singleton gates 0,4,6 where the count is always at least three. There is a simple path P from 0 to 11 of length eleven such that no pair of simple paths from 0 and 6 to 4 covers every vertex of P.
-/

namespace OP3440.GateCheck
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type} [DecidableEq V]

def accepts (N : V → List V) (z : V) (ok : List V → Bool) : ℕ → V → List V → Bool
  | 0, _, _ => false
  | n+1, x, L => if x = z then ok (x :: L) else
      (N x).all fun y => (x :: L).contains y || accepts N z ok n y (x :: L)

lemma sound {G : SimpleGraph V} {N : V → List V}
    (adj : ∀ x y, G.Adj x y → y ∈ N x) (ok : List V → Bool)
    {x z : V} (q : G.Walk x z) (h : q.IsPath)
    (n : ℕ) (hn : q.length < n) (L : List V) (hd : q.support.Disjoint L)
    (hc : accepts N z ok n x L = true) : ok (q.support.reverse ++ L) = true := by
  induction q generalizing L n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => simpa [accepts] using hc
  | @cons x y z e q ih =>
    obtain ⟨ht,hx⟩ := (cons_isPath_iff e q).mp h
    have hxz : x ≠ z := fun he => hx (he.symm ▸ q.end_mem_support)
    cases n with
    | zero => omega
    | succ n =>
      rw [accepts,if_neg hxz,List.all_eq_true] at hc
      have hh := hc y (adj _ _ e)
      have hd' : q.support.Disjoint (x :: L) := by
        intro u hu hu'
        rcases List.mem_cons.mp hu' with rfl|hu'
        · contradiction
        exact hd (by rw [support_cons]; exact List.mem_cons_of_mem _ hu) hu'
      have hny : y ∉ x :: L := fun hy => hd' q.start_mem_support hy
      simp only [Bool.or_eq_true, List.contains_iff_mem, hny, false_or] at hh
      rw [length_cons] at hn
      simpa using ih ht n (by omega) (x :: L) hd' hh

def branch (N : V → List V) (T : Finset V) : V → List V → Bool
  | _, [] => false
  | x, y :: l => (x == y || (N x).contains y) &&
      (if l.isEmpty then decide (y ∈ T) else branch N T y l)

lemma touch {N : V → List V} {T X D : Finset V}
    (hn : ∀ x ∈ X, ∀ y ∈ N x, y ∉ X → y ∈ D)
    {x : V} (hx : x ∈ X) {l : List V} (hl : branch N T x l = true) :
    ∃ y ∈ l, y ∈ D ∪ (X ∩ T) := by
  induction l generalizing x with
  | nil => simp [branch] at hl
  | cons y l ih =>
    rw [branch,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hl
    by_cases hy : y ∈ X
    · by_cases he : l.isEmpty
      · have hT : y ∈ T := by simpa [he] using hl.2
        exact ⟨y,by simp,mem_union_right _ (mem_inter.mpr ⟨hy,hT⟩)⟩
      obtain ⟨u,hu,hm⟩ := ih hy (by simpa [he] using hl.2)
      exact ⟨u,List.mem_cons_of_mem _ hu,hm⟩
    exact ⟨y,by simp,mem_union_left _ (hn x hx y (hl.1.resolve_left (by rintro rfl; contradiction)) hy)⟩

lemma cut [Fintype V] (G : SimpleGraph V) (N : V → List V) (T : Finset V)
    (hadj : ∀ x y, y ∈ N x → G.Adj x y)
    (fan : ∀ x, ∃ l m r : List V, branch N T x l = true ∧ branch N T x m = true ∧
      branch N T x r = true ∧ (∀ u ∈ l, u ∉ m ∧ u ∉ r) ∧ (∀ u ∈ m, u ∉ r))
    (X : Finset V) (hX : X.Nonempty) :
    ∃ D : Finset V, (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
      3 ≤ D.card + (X ∩ T).card := by
  classical
  let D := univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v
  have hd : ∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := fun _ => by simp [D]
  refine ⟨D,hd,?_⟩
  have hn : ∀ x ∈ X, ∀ y ∈ N x, y ∉ X → y ∈ D :=
    fun x hx y hy hh => (hd _).mpr ⟨hh,x,hx,hadj _ _ hy⟩
  obtain ⟨x,hx⟩ := hX
  obtain ⟨l,m,r,hl,hm,hr,h1,h2⟩ := fan x
  obtain ⟨a,ha,ha'⟩ := touch hn hx hl
  obtain ⟨b,hb,hb'⟩ := touch hn hx hm
  obtain ⟨c,hc,hc'⟩ := touch hn hx hr
  have hab : a ≠ b := by rintro rfl; exact (h1 _ ha).1 hb
  have hac : a ≠ c := by rintro rfl; exact (h1 _ ha).2 hc
  have hbc : b ≠ c := by rintro rfl; exact h2 _ hb hc
  have h := card_le_card (show ({a,b,c} : Finset V) ⊆ D ∪ (X ∩ T) from
    insert_subset ha' (insert_subset hb' (singleton_subset_iff.mpr hc')))
  simpa [hab,hac,hbc] using h.trans (card_union_le _ _)

lemma apply_check {n : ℕ} {G : SimpleGraph (Fin n)} {N : Fin n → List (Fin n)}
    (adj : ∀ x y, G.Adj x y → y ∈ N x) (ok : List (Fin n) → Bool)
    {x z : Fin n} (q : G.Walk x z) (h : q.IsPath)
    (hc : accepts N z ok n x [] = true) : ok q.support.reverse = true := by
  have hlen := (isPath_def q |>.mp h).length_le_card
  rw [length_support,Fintype.card_fin] at hlen
  simpa using sound adj ok q h n (by omega) [] (by simp) hc
end OP3440.GateCheck

open SimpleGraph SimpleGraph.Walk Finset OP3440.GateCheck in
theorem op3440_three_singleton_gate_vertex_obstruction :
    ∃ G : SimpleGraph (Fin 12),
      (∀ X : Finset (Fin 12), X.Nonempty →
        ∃ D : Finset (Fin 12), (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
          3 ≤ D.card + (X ∩ {0,4,6}).card) ∧
      ∃ P : G.Walk 0 11, P.IsPath ∧ P.length = 11 ∧
        ¬ ∃ (R : G.Walk 0 4) (S : G.Walk 6 4),
          R.IsPath ∧ S.IsPath ∧ ∀ x ∈ P.support, x ∈ R.support ∨ x ∈ S.support := by
  let N : Fin 12 → List (Fin 12) := ![[1,3],[0,2,4],[1,3,4,8],[0,2,4],
    [1,2,3,5,7,9,11],[4,6,8],[5,7,10],[4,6,8],[2,5,7,9,10,11],[4,8,10],[6,8,9,11],[4,8,10]]
  let G := SimpleGraph.fromRel fun x y => y ∈ N x
  have ha : ∀ x y, G.Adj x y ↔ y ∈ N x := by unfold G N; decide
  have e0 : G.Adj 0 1 := by rw [ha]; unfold N; decide
  have e1 : G.Adj 1 2 := by rw [ha]; unfold N; decide
  have e2 : G.Adj 2 3 := by rw [ha]; unfold N; decide
  have e3 : G.Adj 3 4 := by rw [ha]; unfold N; decide
  have e4 : G.Adj 4 5 := by rw [ha]; unfold N; decide
  have e5 : G.Adj 5 6 := by rw [ha]; unfold N; decide
  have e6 : G.Adj 6 7 := by rw [ha]; unfold N; decide
  have e7 : G.Adj 7 8 := by rw [ha]; unfold N; decide
  have e8 : G.Adj 8 9 := by rw [ha]; unfold N; decide
  have e9 : G.Adj 9 10 := by rw [ha]; unfold N; decide
  have e10 : G.Adj 10 11 := by rw [ha]; unfold N; decide
  let P := cons e0 ( cons e1 ( cons e2 ( cons e3 ( cons e4 ( cons e5 ( cons e6 ( cons e7 ( cons e8 ( cons e9 (e10.toWalk))))))))))
  refine ⟨G,cut G N _ (fun x y => (ha x y).mpr) ?_,P,?_,rfl,?_⟩
  · intro x
    fin_cases x
    · exact ⟨[0],[1,4],[3,2,8,5,6],by unfold N; decide⟩
    · exact ⟨[0],[4],[2,8,5,6],by unfold N; decide⟩
    · exact ⟨[1,0],[4],[8,5,6],by unfold N; decide⟩
    · exact ⟨[0],[4],[2,8,5,6],by unfold N; decide⟩
    · exact ⟨[1,0],[4],[5,6],by unfold N; decide⟩
    · exact ⟨[8,2,1,0],[4],[6],by unfold N; decide⟩
    · exact ⟨[5,8,2,1,0],[7,4],[6],by unfold N; decide⟩
    · exact ⟨[8,2,1,0],[4],[6],by unfold N; decide⟩
    · exact ⟨[2,1,0],[5,4],[7,6],by unfold N; decide⟩
    · exact ⟨[8,2,1,0],[4],[10,6],by unfold N; decide⟩
    · exact ⟨[8,2,1,0],[9,4],[6],by unfold N; decide⟩
    · exact ⟨[8,2,1,0],[4],[10,6],by unfold N; decide⟩
  · rw [isPath_def]
    change ([0,1,2,3,4,5,6,7,8,9,10,11] : List (Fin 12)).Nodup
    decide
  rintro ⟨R,S,hr,hs,h⟩
  let f (L : List (Fin 12)) (i : Fin 12) := if i ∈ L then 1 else 0
  let a (L : List (Fin 12)) := f L 1 + f L 3
  let b (L : List (Fin 12)) := f L 5 + f L 7 + f L 9 + f L 11
  let u (L : List (Fin 12)) := decide (b L = 0 ∨ (a L ≤ 1 ∧ b L ≤ 2))
  let v (L : List (Fin 12)) := decide (b L ≤ 3 ∧ (a L = 0 ∨ b L ≤ 1))
  have hc := fun x y => (ha x y).mp
  have hR := apply_check hc u R hr (by unfold u a b f N; decide +kernel)
  have hS := apply_check hc v S hs (by unfold v a b f N; decide +kernel)
  simp only [u,v,decide_eq_true_eq] at hR hS
  have hit (i : Fin 12) (hi : i ∈ P.support) : 1 ≤ f R.support.reverse i + f S.support.reverse i := by
    rcases h i hi with h1|h1 <;> simp [f,h1]
  have ha' : 2 ≤ a R.support.reverse + a S.support.reverse := by
    unfold a
    have := hit 1 (by simp [P,Adj.toWalk])
    have := hit 3 (by simp [P,Adj.toWalk])
    omega
  have hb' : 4 ≤ b R.support.reverse + b S.support.reverse := by
    unfold b
    have := hit 5 (by simp [P,Adj.toWalk])
    have := hit 7 (by simp [P,Adj.toWalk])
    have := hit 9 (by simp [P,Adj.toWalk])
    have := hit 11 (by simp [P,Adj.toWalk])
    omega
  omega
