import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1OmissionRepair
import AFTD.Kb.GameTheoryEconomics.Ef1ErasureStraddled
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_two_omissions

Topic: fair_division   Node: d32a07fead19

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. Theorems 3 and 4 of https://arxiv.org/pdf/2209.01348#page=16 separately reserve a slot or omit an agent for monotone valuations. Here both an observer and a bundle leave a previously fair allocation. The comparison uses the one-deletion convention of the three-agent paper. Related counterexamples to EF1 itself at n+2 items appear in https://hexagonmath.org/2612.03439v2.

For n ≥ 4 observers and n+1 items the following two assertions hold together. Use EfRestore.Values n (n+1) for arbitrary real valuation profiles v and EfRestore.Parts n (n+1) for indexed lists A of bundles. Full A means every item is in exactly one slot. EfVacant.Test u X Y means that the owner of X passes the EF1 comparison to Y at valuation u with at most one item removed in total. The initial assignment is complete and EF1 exactly when Full A holds and Test (v r) (A r) (A t) holds for every r,t. EfOmit.Drop v A h q means that after omitting observer h and excluding slot q entirely, the other slots can be bijectively assigned to the remaining observers with all EF1 comparisons among those slots passing.
1. For every v suppose Test (v h) {x} {y} for every observer h and every ordered pair of items x,y. Then there exists A with Full A, all the initial comparisons Test (v r) (A r) (A t), and an index i with the following three properties. Slot i has size two. Every slot r distinct from i has size one. For every h, EfOmit.Drop v A h i holds and there exists a q different from i with EfOmit.Drop v A h q.
2. There exists a single profile v with all four of the following properties. Index the n ordinary items by the observers, writing j.castSucc for the item of j and Fin.last n for the extra item.
(a) Every observer values every singleton strictly above the empty bundle.
(b) For each j there exists A with Full A, slot j equal to {Fin.last n, j.castSucc}, slot i equal to {i.castSucc} for every other i, and Test (v i) (A i) (A k) for every i,k.
(c) For every A with Full A and all comparisons Test (v i) (A i) (A k) passing, every i whose slot contains Fin.last n has exactly {Fin.last n, i.castSucc} in that slot.
(d) For every A with Full A, even without the comparison hypothesis, there exist indices i,x,y such that every q satisfying EfOmit.Drop v A i q equals x or y. The two indices x and y need not differ. Thus two deletion choices are optimal.
-/

namespace EfRotate
open Finset EfRestore EfVacant
variable {n : ℕ}

def scores (s : Equiv.Perm (Fin n)) (i : Fin n) (B : Bag (n+1)) : ℝ :=
  if Fin.last n ∈ B then (if B.card = 1 then 3 else 0)
  else if B.card = 0 then 1
  else if B.card = 1 then
    (if i.castSucc ∈ B then 7 else if (s i).castSucc ∈ B then 6 else 5)
  else if B.card = 2 then 4 else if B.card < n then 2 else 0

inductive Shape (A : Parts n (n+1)) : Prop
  | hot (x y : Fin n) (emp : A x = ∅) (pure : Fin.last n ∉ A y)
      (lo : 2 ≤ (A y).card) (hi : (A y).card < n) : Shape A
  | allOrd (x y : Fin n) (eq : A x = {Fin.last n}) (pure : Fin.last n ∉ A y)
      (sz : (A y).card = n) : Shape A
  | giant (x y : Fin n) (emp : A x = ∅) (has : Fin.last n ∈ A y)
      (sz : (A y).card = n+1) : Shape A
  | big (x y j : Fin n) (has : Fin.last n ∈ A x)
      (sz : 3 ≤ (A x).card) (eq : A y = {j.castSucc}) : Shape A
  | small (x y : Fin n) (eq : A x = {Fin.last n}) (pure : Fin.last n ∉ A y)
      (sz : (A y).card = 2) : Shape A
  | special (x j : Fin n) (eq : A x = {Fin.last n,j.castSucc})
      (others : ∀ k : Fin n, k ≠ j → ∃ y, A y = {k.castSucc}) : Shape A

variable {X Y : Bag (n+1)} {s : Equiv.Perm (Fin n)} {i : Fin n}

lemma lose (d : Disjoint X Y) (u w : ℝ)
    (x : scores s i X ≤ u) (y : w < scores s i Y)
    (cutX : ∀ g ∈ X, scores s i (X.erase g) ≤ w)
    (cutY : ∀ g ∈ Y, u < scores s i (Y.erase g))
    (uw : u ≤ w) : ¬ Test (scores s i) X Y := by
  intro t
  rcases (test_iff d).mp t with ⟨Z,rfl|⟨g,hg,rfl⟩,e⟩|⟨Z,rfl|⟨g,hg,rfl⟩,e⟩
  · exact y.not_ge (e.trans (x.trans uw))
  · exact (cutY g hg).not_ge (e.trans x)
  · exact y.not_ge (e.trans (x.trans uw))
  exact y.not_ge (e.trans (cutX g hg))

lemma ord (p : Fin.last n ∉ X) (lo : 0 < X.card) (hi : X.card < n) :
    1 < scores s i X := by
  rw [scores,if_neg p,if_neg (ne_of_gt lo)]
  split_ifs <;> first | omega | norm_num

lemma fresh (j : Fin n) : Fin.last n ≠ j.castSucc := by
  intro h
  have k : n = j.val := congrArg Fin.val h
  omega

lemma hot_fail (p : Fin.last n ∉ Y) (lo : 2 ≤ Y.card) (hi : Y.card < n) :
    ¬ Test (scores s i) ∅ Y := by
  apply lose (by simp) 1 1
  · norm_num [scores]
  · exact ord p (by omega) hi
  · simp
  · intro g hg
    have sz := card_erase_of_mem hg
    exact ord (fun h => p (mem_of_mem_erase h)) (by omega) (by omega)
  exact le_rfl

lemma giant_fail (hn : 4 ≤ n) (has : Fin.last n ∈ X) (sz : X.card = n+1) :
    ¬ Test (scores s i) X ∅ := by
  apply lose (by simp) 0 0
  · have ne : X.card ≠ 1 := by omega
    norm_num [scores,has,ne]
  · norm_num [scores]
  · intro g hg
    have e : (X.erase g).card = n := by rw [card_erase_of_mem hg,sz]; omega
    rw [scores,e]
    split_ifs <;> first | contradiction | omega | norm_num
  · simp
  exact le_rfl

lemma big_fail (j : Fin n) (d : Disjoint X {j.castSucc})
    (has : Fin.last n ∈ X) (sz : 3 ≤ X.card) :
    ¬ Test (scores s i) X {j.castSucc} := by
  apply lose d 0 4
  · norm_num [scores,has,show X.card ≠ 1 by omega]
  · rw [scores,if_neg (mt mem_singleton.mp (fresh j)),card_singleton]
    split_ifs <;> first | contradiction | omega | norm_num
  · intro g hg
    have e : 2 ≤ (X.erase g).card := by rw [card_erase_of_mem hg]; omega
    rw [scores]
    split_ifs <;> first | contradiction | omega | norm_num
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    norm_num [scores]
  norm_num

lemma small_fail (p : Fin.last n ∉ Y) (sz : Y.card = 2) :
    ¬ Test (scores s i) {Fin.last n} Y := by
  apply lose (by simpa using p) 3 3
  · norm_num [scores]
  · norm_num [scores,p,sz]
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    norm_num [scores]
  · intro g hg
    have pure : Fin.last n ∉ Y.erase g := fun h => p (mem_of_mem_erase h)
    have e : (Y.erase g).card = 1 := by rw [card_erase_of_mem hg,sz]
    rw [scores,if_neg pure,e]
    split_ifs <;> first | contradiction | omega | norm_num
  norm_num

lemma all_fail (hn : 4 ≤ n) (p : Fin.last n ∉ Y) (sz : Y.card = n) :
    ¬ Test (scores s i) Y {Fin.last n} := by
  apply lose (by simpa using p) 0 2
  · rw [scores,if_neg p,sz]
    split_ifs <;> first | contradiction | omega | norm_num
  · norm_num [scores]
  · intro g hg
    have pure : Fin.last n ∉ Y.erase g := fun h => p (mem_of_mem_erase h)
    have e := card_erase_of_mem hg
    rw [scores,if_neg pure]
    split_ifs <;> first | contradiction | omega | norm_num
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    norm_num [scores]
  norm_num

lemma pair_fail {k j : Fin n} (ij : i ≠ j) (win : k = i ∨ (k = s i ∧ s i ≠ j)) :
    ¬ Test (scores s i) {Fin.last n,j.castSucc} {k.castSucc} := by
  have jk : j ≠ k := by rcases win with rfl|⟨rfl,h⟩ <;> grind
  have ap : Disjoint ({Fin.last n,j.castSucc} : Bag (n+1)) {k.castSucc} := by
    simp [Ne.symm (fresh k),Ne.symm jk]
  have bound : scores s i {j.castSucc} < scores s i {k.castSucc} := by
    rcases win with rfl|⟨rfl,h⟩
    · simp [scores,fresh,ij]
      split_ifs <;> norm_num
    simp [scores,fresh,ij,h]
    split_ifs <;> norm_num
  apply lose ap 0 (scores s i {j.castSucc})
  · norm_num [scores,fresh]
  · exact bound
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · rw [erase_insert (by simp [fresh])]
    · have er : ({Fin.last n,j.castSucc} : Bag (n+1)).erase j.castSucc = {Fin.last n} := by
        ext t
        simp only [mem_erase,mem_insert,mem_singleton]
        have := fresh j
        grind
      rw [er]
      simp [scores,fresh,ij]
      split_ifs <;> norm_num
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    norm_num [scores]
  simp [scores,fresh,ij]
  split_ifs <;> norm_num


lemma shapes (hn : 4 ≤ n) (A : Parts n (n+1)) (p : Full A) : Shape A := by
  classical
  obtain ⟨a, ha, _⟩ := p (Fin.last n)
  have one {Y : Bag (n+1)} {x : Fin (n+1)} (mx : x ∈ Y) (cy : Y.card = 1) :
      Y = {x} := by
    obtain ⟨y, eq⟩ := card_eq_one.mp cy
    rw [eq] at mx ⊢
    rw [eq_of_mem_singleton mx]
  have ordinary {y : Fin n} (ne : y ≠ a) : Fin.last n ∉ A y :=
    fun hy => ne ((p (Fin.last n)).unique hy ha)
  by_cases empty : ∃ x, A x = ∅
  · obtain ⟨x, ex⟩ := empty
    have xa : x ≠ a := by
      intro e
      exact (show Fin.last n ∉ A x by simp [ex]) (e.symm ▸ ha)
    have pos : 0 < (A a).card := card_pos.mpr ⟨_, ha⟩
    by_cases large : ∃ y, y ≠ a ∧ 2 ≤ (A y).card
    · obtain ⟨y, ya, hy⟩ := large
      have bound : (A y).card + (A a).card ≤ n+1 := by
        rw [← card_union_of_disjoint (EfRestore.apart p ya)]
        simpa using card_le_univ (A y ∪ A a)
      by_cases small : (A y).card < n
      · exact .hot x y ex (ordinary ya) hy small
      exact .allOrd a y (one ha (by omega)) (ordinary ya) (by omega)
    have tiny {y : Fin n} (ya : y ≠ a) : (A y).card ≤ 1 := by
      by_contra! h
      exact large ⟨y, ya, h⟩
    have mx : x ∈ (univ : Finset (Fin n)).erase a :=
      mem_erase.mpr ⟨xa, mem_univ _⟩
    have bound :
        (∑ y ∈ ((univ : Finset (Fin n)).erase a).erase x, (A y).card) ≤ n - 1 - 1 := by
      calc
        _ ≤ ∑ _y ∈ ((univ : Finset (Fin n)).erase a).erase x, (1 : ℕ) :=
          sum_le_sum fun y hy => tiny (mem_erase.mp (mem_erase.mp hy).2).1
        _ = _ := by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem mx,
            card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    have total := EfFork.tally A p
    rw [← sum_erase_add univ (fun y => (A y).card) (mem_univ a),
      ← sum_erase_add _ (fun y => (A y).card) mx, ex, card_empty] at total
    have ca : 3 ≤ (A a).card := by omega
    by_cases whole : A a = univ
    · exact .giant x a ex ha (by simp [whole])
    have missing : ¬∀ z, z ∈ A a := fun all => whole (eq_univ_iff_forall.mpr all)
    obtain ⟨z, hz⟩ := not_forall.mp missing
    obtain ⟨y, hy, _⟩ := p z
    have ya : y ≠ a := by
      intro e
      apply hz
      rwa [e] at hy
    have cy : (A y).card = 1 := le_antisymm (tiny ya) (card_pos.mpr ⟨_, hy⟩)
    obtain ⟨j, ej⟩ := Fin.eq_castSucc_of_ne_last (show z ≠ Fin.last n from
      fun e => hz (e.symm ▸ ha))
    exact .big a y j ha ca (by rw [ej]; exact one hy cy)
  · have nz : ∀ i, (A i).Nonempty :=
      fun i => nonempty_iff_ne_empty.mpr fun e => empty ⟨i, e⟩
    obtain ⟨b, cb, rest⟩ := EfFork.sizes A p nz
    by_cases ba : b = a
    · subst b
      have sz : ((A a).erase (Fin.last n)).card = 1 := by
        rw [card_erase_of_mem ha, cb]
      obtain ⟨z, ez⟩ := card_eq_one.mp sz
      have mz : z ∈ (A a).erase (Fin.last n) := by rw [ez]; exact mem_singleton_self _
      obtain ⟨j, ej⟩ := Fin.eq_castSucc_of_ne_last (mem_erase.mp mz).1
      have pair : A a = {Fin.last n, j.castSucc} := by
        rw [ej, ← ez, insert_erase ha]
      refine .special a j pair ?_
      intro k kj
      obtain ⟨y, hy, _⟩ := p k.castSucc
      have ya : y ≠ a := by
        intro e
        rw [e, pair] at hy
        rcases mem_insert.mp hy with bad | h
        · exact Fin.castSucc_ne_last k bad
        · exact kj (Fin.castSucc_injective n (eq_of_mem_singleton h))
      exact ⟨y, one hy (rest y ya)⟩
    exact .small a b (one ha (rest a (Ne.symm ba))) (ordinary ba) cb

lemma realize (s : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ A : Parts n (n+1), Full A ∧ A j = {Fin.last n, j.castSucc} ∧
      (∀ i, i ≠ j → A i = {i.castSucc}) ∧
      ∀ i k, Test (scores s i) (A i) (A k) := by
  classical
  let A : Parts n (n+1) := fun i =>
    if i = j then {Fin.last n, j.castSucc} else {i.castSucc}
  have atj : A j = {Fin.last n, j.castSucc} := by simp [A]
  have away (i : Fin n) (hi : i ≠ j) : A i = {i.castSucc} := by simp [A, hi]
  have ne (i : Fin n) : Fin.last n ≠ i.castSucc := by
    intro h
    have e : n = i.val := congrArg Fin.val h
    omega
  have mem (i : Fin n) (x : Fin (n+1)) :
      x ∈ A i ↔ x = i.castSucc ∨ (x = Fin.last n ∧ i = j) := by
    by_cases hi : i = j <;> simp [A, hi, or_comm]
  refine ⟨A, ?_, atj, away, ?_⟩
  · intro x
    by_cases hx : x = Fin.last n
    · refine ⟨j, (mem j x).2 (.inr ⟨hx, rfl⟩), ?_⟩
      intro k hk
      rcases (mem k x).1 hk with eq | h
      · exact False.elim (ne k (hx.symm.trans eq))
      · exact h.2
    · have lt : x.val < n := by
        have neq : x.val ≠ n := fun e => hx (Fin.ext e)
        omega
      let i : Fin n := ⟨x.val, lt⟩
      have xi : x = i.castSucc := Fin.ext rfl
      refine ⟨i, (mem i x).2 (.inl xi), ?_⟩
      intro k hk
      rcases (mem k x).1 hk with eq | h
      · have hkval := congrArg (fun r : Fin (n+1) => r.val) (eq.symm.trans xi)
        exact Fin.ext hkval
      · exact False.elim (hx h.1)
  · have top (i : Fin n) : scores s i {i.castSucc} = 7 := by
      simp [scores, ne i]
    have bound (i : Fin n) (B : Bag (n+1)) : scores s i B ≤ 7 := by
      unfold scores
      split_ifs <;> norm_num
    intro i k
    unfold Test
    by_cases hi : i = j
    · subst i
      have hg : Fin.last n ∈ A j := (mem j _).2 (.inr ⟨rfl, rfl⟩)
      have erased : (A j).erase (Fin.last n) = {j.castSucc} := by
        rw [atj]
        exact erase_insert (by simp [ne j])
      refine .inr ⟨Fin.last n, mem_union_left _ hg, ?_⟩
      rw [erased, top]
      exact bound j _
    · left
      rw [away i hi, top]
      exact bound i _

def Sparse (v : Values n (n+1)) (A : Parts n (n+1)) :=
  ∃ i x y, ∀ q, EfOmit.Drop v A i q → q = x ∨ q = y

def Forced (A : Parts n (n+1)) :=
  ∀ i, Fin.last n ∈ A i → A i = {Fin.last n,i.castSucc}

lemma from_pair {A : Parts n (n+1)} (x y : Fin n)
    (h : ∀ i, ¬ Test (scores s i) (A x) (A y)) :
    Sparse (scores s) A ∧ ((∀ i j, Test (scores s i) (A i) (A j)) → Forced A) := by
  refine ⟨⟨x,x,y,?_⟩,fun e => (h x (e x y)).elim⟩
  rintro q ⟨f,_,_,ok⟩
  by_contra! e
  exact h (f x) (ok x (Ne.symm e.1) y (Ne.symm e.2))

lemma special_case {A : Parts n (n+1)} (p : Full A)
    (der : ∀ i, s i ≠ i) (x j : Fin n) (eq : A x = {Fin.last n,j.castSucc})
    (other : ∀ k : Fin n, k ≠ j → ∃ y, A y = {k.castSucc}) :
    Sparse (scores s) A ∧ ((∀ i k, Test (scores s i) (A i) (A k)) → Forced A) := by
  have gx : Fin.last n ∈ A x := by rw [eq]; simp
  have prev : s.symm j ≠ j := by
    intro bad
    exact der j (by simpa only [bad] using s.apply_symm_apply j)
  obtain ⟨y,hy⟩ := other (s.symm j) prev
  constructor
  · refine ⟨j,x,y,?_⟩
    rintro q ⟨f,hf,hq,ok⟩
    by_contra! e
    have ij : f x ≠ j := fun l => e.1 (hf (hq.trans l.symm))
    obtain ⟨t,ht⟩ := other (f x) ij
    have qt : t = q := by
      by_contra nt
      have u := ok x (Ne.symm e.1) t nt
      rw [eq,ht] at u
      exact pair_fail ij (.inl rfl) u
    have ip : f x ≠ s.symm j := by
      intro r
      rw [qt,r] at ht
      exact e.2 ((p (s.symm j).castSucc).unique (by simp [ht]) (by simp [hy]))
    have sj : s (f x) ≠ j := fun h => ip (by rw [← h, s.symm_apply_apply])
    obtain ⟨z,hz⟩ := other (s (f x)) sj
    have zq : z ≠ q := by
      intro l
      rw [qt] at ht
      rw [l,ht] at hz
      exact der (f x) (Fin.castSucc_injective _ (eq_of_mem_singleton
        (show (s (f x)).castSucc ∈ {(f x).castSucc} by rw [hz]; simp)))
    have u := ok x (Ne.symm e.1) z zq
    rw [eq,hz] at u
    exact pair_fail ij (.inr ⟨rfl,sj⟩) u
  intro pass i hi
  have ix : i = x := (p _).unique hi gx
  subst i
  have jx : j = x := by
    by_contra nj
    obtain ⟨z,hz⟩ := other x (Ne.symm nj)
    have u := pass x z
    rw [eq,hz] at u
    exact pair_fail (Ne.symm nj) (.inl rfl) u
  rw [eq,jx]


lemma certify (hn : 4 ≤ n) (der : ∀ i, s i ≠ i) (A : Parts n (n+1)) (p : Full A) :
    Sparse (scores s) A ∧ ((∀ i k, Test (scores s i) (A i) (A k)) → Forced A) := by
  cases shapes hn A p with
  | hot x y emp pure lo hi =>
    exact from_pair x y fun _ => by rw [emp]; exact hot_fail pure lo hi
  | allOrd x y eq pure sz =>
    exact from_pair y x fun _ => by rw [eq]; exact all_fail hn pure sz
  | giant x y emp has sz =>
    exact from_pair y x fun _ => by rw [emp]; exact giant_fail hn has sz
  | big x y j has sz eq =>
    have ne : x ≠ y := by
      intro e
      rw [e,eq] at has
      exact fresh j (mem_singleton.mp has)
    have d := EfRestore.apart p ne
    rw [eq] at d
    exact from_pair x y fun _ => by rw [eq]; exact big_fail j d has sz
  | small x y eq pure sz =>
    exact from_pair x y fun _ => by rw [eq]; exact small_fail pure sz
  | special x j eq other => exact special_case p der x j eq other

end EfRotate

open EfRestore EfRotate EfVacant in
lemma EfRotate.bound (n : ℕ) (hn : 4 ≤ n) :
    ∃ v : Values n (n+1), (∀ i t, v i ∅ < v i {t}) ∧
      (∀ j, ∃ A : Parts n (n+1), Full A ∧ A j = {Fin.last n,j.castSucc} ∧
        (∀ i, i ≠ j → A i = {i.castSucc}) ∧ ∀ i k, Test (v i) (A i) (A k)) ∧
      (∀ A : Parts n (n+1), Full A → (∀ i k, Test (v i) (A i) (A k)) → EfRotate.Forced A) ∧
      (∀ A : Parts n (n+1), Full A → EfRotate.Sparse v A) := by
  have der : ∀ i, finRotate n i ≠ i := by
    intro i
    let _ : NeZero n := ⟨by omega⟩
    rw [finRotate_apply]
    intro h
    have ho : (1 : Fin n) = 0 := add_left_cancel (a := i) (by simpa using h)
    have e := congrArg Fin.val ho
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at e
    omega
  refine ⟨EfRotate.scores (finRotate n), ?_, EfRotate.realize _,
    fun A p => (EfRotate.certify hn der A p).2, fun A p => (EfRotate.certify hn der A p).1⟩
  intro i t
  by_cases ht : t = Fin.last n
  · subst t
    norm_num [EfRotate.scores]
  simp [EfRotate.scores,Ne.symm ht]
  split_ifs <;> norm_num


namespace EfBackup
open Finset
variable {n : ℕ}

lemma extend (R : Fin n → Fin (n+1) → ℝ) (i j : Fin n) (ij : i ≠ j)
    (a b : Fin (n+1)) (ab : a ≠ b)
    (hi : ∀ x, R i x ≤ R i a) (hj : ∀ x, x ≠ a → R j x ≤ R j b) :
    ∃ (f : Fin n → Fin (n+1)) (g : Fin (n+1)), Function.Injective f ∧
      (∀ r, f r ≠ g) ∧ f i = a ∧ f j = b ∧ ∀ r, R r g ≤ R r (f r) := by
  classical
  let F := (univ : Finset (Fin n → Fin (n+1))).filter
    (fun f => Function.Injective f ∧ f i = a ∧ f j = b)
  have hF : F.Nonempty := by
    let e (r : Fin n) := Equiv.swap i.castSucc a r.castSucc
    have he : Function.Injective e :=
      (Equiv.swap i.castSucc a).injective.comp (Fin.castSucc_injective n)
    have ei : e i = a := Equiv.swap_apply_left _ _
    have nej : a ≠ e j := fun h => ij (he (ei.trans h))
    refine ⟨fun r => Equiv.swap (e j) b (e r), mem_filter.mpr
      ⟨mem_univ _, (Equiv.swap (e j) b).injective.comp he, ?_, Equiv.swap_apply_left _ _⟩⟩
    exact (congrArg (Equiv.swap (e j) b) ei).trans (Equiv.swap_apply_of_ne_of_ne nej ab)
  obtain ⟨f, hf, hmax⟩ := F.exists_max_image (fun f => ∑ r, R r (f r)) hF
  obtain ⟨inj, fi, fj⟩ := (mem_filter.mp hf).2
  have hlt : (univ.image f).card < (univ : Finset (Fin (n+1))).card := by
    rw [card_image_of_injective _ inj, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.lt_succ_self n
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  have miss (r : Fin n) : f r ≠ g := fun h => hg (mem_image.mpr ⟨r, mem_univ _, h⟩)
  refine ⟨f, g, inj, miss, fi, fj, ?_⟩
  intro r
  by_cases ri : r = i
  · subst r
    rw [fi]
    exact hi g
  by_cases rj : r = j
  · subst r
    rw [fj]
    exact hj g (fun h => miss i (fi.trans h.symm))
  by_contra! better
  let p (s : Fin n) := Equiv.swap (f r) g (f s)
  have pr : p r = g := Equiv.swap_apply_left _ _
  have same (s : Fin n) (hs : s ≠ r) : p s = f s :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hs (inj h)) (miss s)
  have hp : p ∈ F := mem_filter.mpr ⟨mem_univ _,
    (Equiv.swap (f r) g).injective.comp inj, (same i (Ne.symm ri)).trans fi,
    (same j (Ne.symm rj)).trans fj⟩
  have opt : (∑ s, R s (p s)) ≤ ∑ s, R s (f s) := hmax p hp
  have gain : R r (f r) < R r (p r) := by rw [pr]; exact better
  apply not_lt_of_ge opt
  refine Finset.sum_lt_sum ?_ ⟨r, mem_univ _, gain⟩
  intro s _
  by_cases hs : s = r
  · subst s
    exact gain.le
  · exact le_of_eq (congrArg (R s) (same s hs).symm)

end EfBackup

namespace EfBackup

open Finset

variable {n : ℕ}

lemma pick (R : Fin n → Fin (n+1) → ℝ) (hn : 2 ≤ n) :
    ∃ (f : Fin n → Fin (n+1)) (g : Fin (n+1)) (i j : Fin n),
      Function.Injective f ∧ (∀ r, f r ≠ g) ∧ i ≠ j ∧
      (∀ x, R i x ≤ R i (f i)) ∧ (∀ r, R r g ≤ R r (f r)) ∧
      ((∀ r, r ≠ j → R j (f r) ≤ R j (f i)) ∨
       (∀ r, r ≠ j → R j (f r) ≤ R j g)) := by
  classical
  have firstChoice (r : Fin n) : ∃ a, ∀ z, R r z ≤ R r a := by
    obtain ⟨a, _, h⟩ := Finset.exists_max_image univ (R r) univ_nonempty
    exact ⟨a, fun z => h z (mem_univ _)⟩
  choose x hx using firstChoice
  have secondChoice (r : Fin n) :
      ∃ b, b ≠ x r ∧ ∀ z, z ≠ x r → R r z ≤ R r b := by
    have ne : (univ.erase (x r)).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (mem_univ (x r)), card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb, h⟩ := Finset.exists_max_image _ (R r) ne
    exact ⟨b, (mem_erase.mp hb).1, fun z hz => h z (mem_erase.mpr ⟨hz, mem_univ _⟩)⟩
  choose y hyne hy using secondChoice
  by_cases same : ∃ i j, i ≠ j ∧ x i = x j
  · obtain ⟨i, j, ij, eq⟩ := same
    have ab : x i ≠ y j := by rw [eq]; exact (hyne j).symm
    have best : ∀ z, z ≠ x i → R j z ≤ R j (y j) := by rw [eq]; exact hy j
    obtain ⟨f, g, hf, hg, fi, _, hfree⟩ :=
      extend R i j ij (x i) (y j) ab (hx i) best
    refine ⟨f, g, i, j, hf, hg, ij, ?_, hfree, Or.inl ?_⟩
    · rw [fi]
      exact hx i
    · intro r _
      rw [fi, eq]
      exact hx j _
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ij
    exact same ⟨i, j, ij, eq⟩
  by_cases hit : ∃ i j, i ≠ j ∧ x i = y j
  · obtain ⟨i, j, ij, eq⟩ := hit
    have ab : x i ≠ x j := fun h => ij (inj h)
    obtain ⟨f, g, hf, hg, fi, fj, hfree⟩ :=
      extend R i j ij (x i) (x j) ab (hx i) (fun z _ => hx j z)
    refine ⟨f, g, i, j, hf, hg, ij, ?_, hfree, Or.inl ?_⟩
    · rw [fi]
      exact hx i
    · intro r hr
      have nr : f r ≠ x j := fun h => hr (hf (h.trans fj.symm))
      rw [fi, eq]
      exact hy j _ nr
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ij : i ≠ j := by
    intro h
    have e : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  refine ⟨x, y j, i, j, inj, ?_, ij, hx i, fun r => hx r _, Or.inr ?_⟩
  · intro r
    by_cases rj : r = j
    · subst r
      exact (hyne j).symm
    · exact fun h => hit ⟨r, j, rj, h⟩
  · intro r hr
    exact hy j _ (fun h => hr (inj h))

end EfBackup

namespace EfBackup
open Finset EfRestore EfVacant
variable {n : ℕ} {g : Fin (n+1)} {i j : Fin n}
   {f : Fin n → Fin (n+1)} {A : Parts n (n+1)}

lemma parts (hf : Function.Injective f) (hg : ∀ r, f r ≠ g)
    (pair : A i = {g,f i}) (rest : ∀ r, r ≠ i → A r = {f r}) : Full A := by
  classical
  have mem (r : Fin n) (x : Fin (n+1)) : x ∈ A r ↔ x = f r ∨ (x = g ∧ r = i) := by
    by_cases e : r = i
    · subst r
      simp [pair,or_comm]
    simp [rest r e,e]
  have cover : insert g (univ.image f) = univ := by
    apply eq_univ_of_card
    have ne : g ∉ univ.image f := fun h => by
      obtain ⟨r,_,e⟩ := mem_image.mp h
      exact hg r e
    rw [card_insert_of_notMem ne,card_image_of_injective _ hf,card_univ,
      Fintype.card_fin,Fintype.card_fin]
  intro x
  by_cases ex : x = g
  · refine ⟨i,(mem i x).mpr (.inr ⟨ex,rfl⟩),?_⟩
    intro r hr
    rcases (mem r x).mp hr with h|h
    · exact (hg r (h.symm.trans ex)).elim
    exact h.2
  have mc : x ∈ insert g (univ.image f) := by rw [cover]; exact mem_univ _
  obtain ⟨t,_,ht⟩ := mem_image.mp ((mem_insert.mp mc).resolve_left ex)
  refine ⟨t,(mem t x).mpr (.inl ht.symm),?_⟩
  intro r hr
  have e := ((mem r x).mp hr).resolve_right (fun h => ex h.1)
  exact hf (e.symm.trans ht.symm)

lemma accept_pair {u : Bag (n+1) → ℝ} (hf : Function.Injective f) (hg : ∀ r, f r ≠ g)
    (pair : A i = {g,f i}) (rest : ∀ r, r ≠ i → A r = {f r})
    (r : Fin n) (ok : u {f r} ≤ u {f i} ∨ u {f r} ≤ u {g}) :
    Test u (A i) (A r) := by
  by_cases e : r = i
  · subst r
    exact .inl le_rfl
  apply (test_iff (EfRestore.apart (parts hf hg pair rest) (Ne.symm e))).mpr
  rw [pair,rest r e]
  right
  rcases ok with h|h
  · exact ⟨{f i},.inr ⟨g,by simp,by rw [erase_insert (by simp [Ne.symm (hg i)])]⟩,h⟩
  refine ⟨{g},.inr ⟨f i,by simp,?_⟩,h⟩
  ext t
  simp only [mem_erase,mem_insert,mem_singleton]
  have := hg i
  grind

lemma singles {v : Values n (n+1)} (single : ∀ h x y, Test (v h) {x} {y})
    (rest : ∀ r, r ≠ i → A r = {f r}) (h : Fin n) : EfOmit.Drop v A h i := by
  refine ⟨Equiv.swap i h,(Equiv.swap i h).injective,Equiv.swap_apply_left _ _,?_⟩
  intro x hx y hy
  rw [rest x hx,rest y hy]
  exact single _ _ _

end EfBackup

open EfRestore EfVacant EfBackup in
lemma EfBackup.guarantee {n : ℕ} (hn : 2 ≤ n) (v : Values n (n+1))
    (single : ∀ h x y, Test (v h) {x} {y}) :
    ∃ A : Parts n (n+1), Full A ∧ (∀ r t, Test (v r) (A r) (A t)) ∧
      ∃ i, (A i).card = 2 ∧ (∀ r, r ≠ i → (A r).card = 1) ∧
        ∀ h, EfOmit.Drop v A h i ∧ ∃ q, q ≠ i ∧ EfOmit.Drop v A h q := by
  classical
  obtain ⟨f,g,i,j,hf,hg,ij,top,above,spare⟩ :=
    EfBackup.pick (fun r x => v r {x}) hn
  let A : Parts n (n+1) := fun r => if r = i then {g,f r} else {f r}
  have pair : A i = {g,f i} := by simp [A]
  have rest (r : Fin n) (e : r ≠ i) : A r = {f r} := by simp [A,e]
  have p := EfBackup.parts hf hg pair rest
  have good (r t : Fin n) : Test (v r) (A r) (A t) := by
    by_cases ri : r = i
    · subst r
      exact EfBackup.accept_pair hf hg pair rest t (.inl (top _))
    by_cases ti : t = i
    · subst t
      apply (test_iff (EfRestore.apart p ri)).mpr
      rw [pair,rest r ri]
      refine .inl ⟨{g},.inr ⟨f i,by simp,?_⟩,above r⟩
      ext t
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      have := hg i
      grind
    rw [rest r ri,rest t ti]
    exact single _ _ _
  refine ⟨A,p,good,i,by simp [pair,Ne.symm (hg i)],fun r e => by simp [rest r e],?_⟩
  intro h
  refine ⟨EfBackup.singles single rest h,?_⟩
  by_cases hi : h = i
  · subst h
    refine ⟨j,Ne.symm ij,Equiv.swap j i,(Equiv.swap j i).injective,Equiv.swap_apply_left _ _,?_⟩
    intro x hx y hy
    by_cases xi : x = i
    · subst x
      rw [Equiv.swap_apply_right]
      exact EfBackup.accept_pair hf hg pair rest y
        (spare.imp (fun l => l y hy) (fun l => l y hy))
    rw [Equiv.swap_apply_of_ne_of_ne hx xi]
    exact good x y
  exact ⟨h,hi,id,Function.injective_id,rfl,fun x _ y _ => good x y⟩

open EfRestore EfVacant in
theorem ef1_two_omissions (n : ℕ) (hn : 4 ≤ n) :
    (∀ v : Values n (n+1), (∀ h x y, Test (v h) {x} {y}) →
      ∃ A : Parts n (n+1), Full A ∧ (∀ r t, Test (v r) (A r) (A t)) ∧
        ∃ i, (A i).card = 2 ∧ (∀ r, r ≠ i → (A r).card = 1) ∧
          ∀ h, EfOmit.Drop v A h i ∧ ∃ q, q ≠ i ∧ EfOmit.Drop v A h q) ∧
    (∃ v : Values n (n+1), (∀ i t, v i ∅ < v i {t}) ∧
      (∀ j, ∃ A : Parts n (n+1), Full A ∧ A j = {Fin.last n,j.castSucc} ∧
        (∀ i, i ≠ j → A i = {i.castSucc}) ∧ ∀ i k, Test (v i) (A i) (A k)) ∧
      (∀ A : Parts n (n+1), Full A → (∀ i k, Test (v i) (A i) (A k)) →
        ∀ i, Fin.last n ∈ A i → A i = {Fin.last n,i.castSucc}) ∧
      (∀ A : Parts n (n+1), Full A →
        ∃ i x y, ∀ q, EfOmit.Drop v A i q → q = x ∨ q = y)) := by
  exact ⟨EfBackup.guarantee (by omega), EfRotate.bound n hn⟩
