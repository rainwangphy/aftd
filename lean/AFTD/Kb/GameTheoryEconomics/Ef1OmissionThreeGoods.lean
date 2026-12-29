import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1OmissionRepair
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_omission_three_goods

Topic: fair_division   Node: d40c5376e8be

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. Experiment 89626 led to this obstruction to the universal omission condition. The original EF1 question allows a solution here by separating the three items.

For every n ≥ 4 there are n observers on three items whose scores belong to {0,1,2}, including an observer with only binary scores, such that no partition into n slots has the following property. For every slot q and observer i, discard that slot entirely and exclude that observer. One can then match the remaining n−1 observers and slots with EF1 against all the remaining slots, allowing only one erasure in total per comparison.
-/

namespace EfThreeDrop
open Finset EfRestore EfVacant
variable {n : ℕ}

def score (a b i : Fin n) (B : Bag 3) : ℝ :=
  if i = a ∨ i = b then (if B = ∅ then 0 else 1)
  else if 2 ∈ B then 2 else (if B = ∅ then 1 else 0)

lemma heavy {a b i : Fin n} (e : i = a ∨ i = b) {X : Bag 3} (h : 2 ≤ X.card) :
    ¬ Test (score a b i) ∅ X := by
  have hX : X ≠ ∅ := by intro w; rw [w] at h; simp at h
  rintro (bad | ⟨g,hg,bad⟩)
  · norm_num [score,e,hX] at bad
  have ne : X.erase g ≠ ∅ := by
    have mem : g ∈ X := by simpa using hg
    have k := card_erase_of_mem mem
    intro he
    rw [he,card_empty] at k
    omega
  norm_num [score,e,ne] at bad

lemma light {a b i : Fin n} (e : i ≠ a) (f : i ≠ b) (x : Fin 3) (hx : x ≠ 2) :
    ¬ Test (score a b i) {x} {2} := by
  rintro (bad | ⟨g,hg,bad⟩)
  · norm_num [score,e,f,Ne.symm hx] at bad
  simp only [mem_union,mem_singleton] at hg
  rcases hg with rfl|rfl <;> norm_num [score,e,f,hx,Ne.symm hx] at bad

lemma lose {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (A : Parts n 3) (p : Full A) (hn : 4 ≤ n)
    (all : ∀ i q, EfOmit.Drop (score a b) A i q) : False := by
  choose d hd using fun g => (p g).exists
  have mem (g : Fin 3) (j : Fin n) : g ∈ A j ↔ d g = j :=
    ⟨fun h => (p g).unique (hd g) h,fun e => e ▸ hd g⟩
  by_cases inj : Function.Injective d
  · have sz : (univ.image d).card < (univ : Finset (Fin n)).card := by
      rw [card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
      omega
    obtain ⟨q,_,nq⟩ := exists_mem_notMem_of_card_lt_card sz
    have avoid (g : Fin 3) : d g ≠ q := fun e => nq (mem_image.mpr ⟨g,mem_univ g,e⟩)
    have single (g : Fin 3) : A (d g) = {g} := by
      ext x
      rw [mem,mem_singleton,inj.eq_iff]
    obtain ⟨r,hr,hq,pass⟩ := all a q
    have need (x : Fin 3) (hx : x ≠ 2) : r (d x) = b := by
      have h := pass (d x) (avoid x) (d 2) (avoid 2)
      rw [single,single] at h
      by_contra ne
      exact light (fun e => avoid x (hr (e.trans hq.symm))) ne x hx h
    exact (by decide : (0 : Fin 3) ≠ 1) (inj (hr ((need 0 (by decide)).trans (need 1 (by decide)).symm)))
  have clash : ∃ x y, x ≠ y ∧ d x = d y := by
    by_contra! no
    exact inj fun x y he => Classical.byContradiction fun ne => no x y ne he
  obtain ⟨x,y,xy,eq⟩ := clash
  have big : 2 ≤ (A (d x)).card := by
    have sub : ({x,y} : Bag 3) ⊆ A (d x) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [mem]
      exact hw.elim (fun h => congrArg d h) (fun h => (congrArg d h).trans eq.symm)
    simpa [xy] using card_le_card sub
  obtain ⟨z,hz⟩ : ∃ z, ∀ w : Fin 3, w = x ∨ w = y ∨ w = z := by
    fin_cases x <;> fin_cases y <;> first | contradiction | decide
  obtain ⟨q,ne,cover⟩ : ∃ q, d x ≠ q ∧ ∀ w, d w = d x ∨ d w = q := by
    by_cases zz : d x = d z
    · refine ⟨if d x = a then b else a,?_,?_⟩
      · split <;> grind
      intro w
      left
      rcases hz w with rfl|rfl|rfl <;> grind
    refine ⟨d z,zz,fun w => ?_⟩
    rcases hz w with rfl|rfl|rfl <;> grind
  obtain ⟨r,hr,hq,pass⟩ := all c q
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hr a
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hr b
  have force (t : Fin n) (e : r t = a ∨ r t = b) : t = d x := by
    have nt : t ≠ q := by intro he; rw [he,hq] at e; grind
    by_contra bad
    have emp : A t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have := (mem w t).mp hw
      have := cover w
      grind
    have yes := pass t nt (d x) ne
    rw [emp] at yes
    exact heavy e big yes
  exact ab (hu.symm.trans ((congrArg r ((force u (.inl hu)).trans (force v (.inr hv)).symm)).trans hv))

end EfThreeDrop

open EfRestore EfOmit in
theorem ef1_omission_three_goods {n : ℕ} (hn : 4 ≤ n) :
    ∃ v : Values n 3, (∀ i X, v i X = 0 ∨ v i X = 1 ∨ v i X = 2) ∧
      (∃ i, ∀ X, v i X = 0 ∨ v i X = 1) ∧
      ¬ ∃ A : Parts n 3, Full A ∧ ∀ i q, EfOmit.Drop v A i q := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  refine ⟨EfThreeDrop.score a b,?_,⟨a,?_⟩,?_⟩
  · intro i X
    unfold EfThreeDrop.score
    split_ifs <;> simp
  · intro X
    by_cases e : X = ∅ <;> simp [EfThreeDrop.score,e]
  rintro ⟨A,p,h⟩
  exact EfThreeDrop.lose (a := a) (b := b) (c := c)
    (by simp [a,b]) (by simp [a,c]) (by simp [b,c]) A p hn h
