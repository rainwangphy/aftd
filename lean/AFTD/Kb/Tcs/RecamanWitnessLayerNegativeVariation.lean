import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_witness_layer_negative_variation

Topic: combinatorics   Node: 55f82b03855c

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The level areas are from the source. The strip estimates and decision tree are original.

At each fixed source height r, the number of witnessed rises leaving r+1 is at most the total negative variation of the cumulative area at level r.
-/

namespace RecamanVariation

theorem last_above {N : ℕ} (A : Fin (N+1) → ℤ) (t : Fin N)
    (high : ∃ s≤t.castSucc, A t.castSucc<A s) :
    ∃ d : Fin N, d<t ∧ A d.succ≤A t.castSucc ∧ A t.castSucc<A d.castSucc ∧
      ∀ s≤t.castSucc, A t.castSucc<A s → s≤d.castSucc := by
  classical
  let S:=Finset.univ.filter (fun s => s≤t.castSucc ∧ A t.castSucc<A s)
  obtain ⟨s,st,hs⟩:=high
  have ne : S.Nonempty:=⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,st,hs⟩⟩
  let v:=S.max' ne
  obtain ⟨_,vt,hv⟩:=Finset.mem_filter.mp (Finset.max'_mem S ne)
  have lt : v<t.castSucc := lt_of_le_of_ne vt (by intro eq; change A t.castSucc < A v at hv; rw [eq] at hv; omega)
  let d : Fin N:=⟨v.val,by have le : v.val<t.val:=lt; exact le.trans t.isLt⟩
  have dc : d.castSucc=v := Fin.ext rfl
  have dt : d<t := by change v.val<t.val; exact lt
  have last (j : Fin (N+1)) (jt : j≤t.castSucc) (hj : A t.castSucc<A j) : j≤d.castSucc := by
    rw [dc]
    exact Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jt,hj⟩)
  refine ⟨d,dt,?_,dc ▸ hv,last⟩
  by_contra! up
  have le:= last d.succ (show d.succ≤t.castSucc from dt) up
  exact (show d.castSucc<d.succ from Fin.castSucc_lt_succ).not_ge le

end RecamanVariation

theorem recaman_witness_layer_negative_variation {N : ℕ} (u : Fin (N+1) → ℤ) (r : ℤ) :
    ((finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)).card ≤
      ∑ d : Fin N, (r-u d.castSucc).toNat := by
  classical
  let A:=recaman_level_area u r
  let T:=(finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)
  have supplies (t : Fin N) (ht : t∈T) :
      ∃ d : Fin N, d<t ∧ A d.succ≤A t.castSucc ∧ A t.castSucc<A d.castSucc ∧
      ∀ s≤t.castSucc, A t.castSucc<A s → s≤d.castSucc := by
    obtain ⟨wt,level⟩:=Finset.mem_filter.mp ht
    obtain ⟨s,w⟩:=(Finset.mem_filter.mp wt).2.2
    have h := w.2.1
    have sr : u s=r := by omega
    have eq:=recaman_level_area_difference u r w.1.le
    have area:=w.2.2
    rw [sr] at area
    rw [area] at eq
    apply RecamanVariation.last_above
    exact ⟨s,w.1.le,by dsimp [A]; omega⟩
  let atD (t : Fin N) := if ht : t∈T then Classical.choose (supplies t ht) else t
  have fact (t : Fin N) (ht : t∈T) := Classical.choose_spec (supplies t ht)
  let z (t : Fin N) : Σ _ : Fin N, ℤ := ⟨atD t,A t.castSucc⟩
  let pool:=Finset.univ.sigma (fun d : Fin N => Finset.Ico (A d.succ) (A d.castSucc))
  have into : Set.MapsTo z (T : Set (Fin N)) (pool : Set (Σ _ : Fin N,ℤ)) := by
    intro t ht
    change t∈T at ht
    have h:=fact t ht
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_Ico.mpr ?_⟩
    simpa [z,atD,ht] using And.intro h.2.1 h.2.2.1
  have distinct (a b : Fin N) (ha : a∈T) (hb : b∈T) (ab : a<b) (eq : z a=z b) : False := by
    have ed := congrArg Sigma.fst eq
    have el := congrArg (fun y : Σ _ : Fin N, ℤ => y.2) eq
    change atD a=atD b at ed
    change A a.castSucc=A b.castSucc at el
    have inc:=recaman_level_area_step u r a
    have line: u a.castSucc=r+1 :=(Finset.mem_filter.mp ha).2
    change A a.succ=A a.castSucc+(u a.castSucc-r) at inc
    have fa:=fact a ha
    have fb:=fact b hb
    have dt : atD a<a := by simpa only [atD,dif_pos ha] using fa.1
    have after := fb.2.2.2 a.succ (show a.succ≤b.castSucc from ab) (by omega)
    have le : a.succ≤(atD b).castSucc := by simpa only [atD,dif_pos hb] using after
    rw [←ed] at le
    have zle : a.val+1≤(atD a).val := le
    have zlt : (atD a).val<a.val := dt
    omega
  have inj : Set.InjOn z (T : Set (Fin N)) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact (distinct a b ha hb lt eq).elim
    · exact same
    · exact (distinct b a hb ha gt eq.symm).elim
  have cap:=Finset.card_le_card_of_injOn z into inj
  change T.card≤_
  apply cap.trans
  simp only [pool,Finset.card_sigma,Int.card_Ico]
  apply Finset.sum_le_sum
  intro d _
  have e:=recaman_level_area_step u r d
  change A d.succ=A d.castSucc+(u d.castSucc-r) at e
  rw [e,show A d.castSucc-(A d.castSucc+(u d.castSucc-r))=r-u d.castSucc by ring]
