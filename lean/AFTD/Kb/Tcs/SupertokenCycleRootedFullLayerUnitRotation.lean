import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenGraphSimultaneousCyclicUnitShift
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleSparseDirectionExcessWalk
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_rooted_full_layer_unit_rotation

Topic: graphs   Node: 28a101d3aa99

Provenance: helper lemma. Independent support for the rooted two-layer reduction of odd-cycle Conjecture 4.5, arXiv:2611.06275 (OP-1169).

On a cycle with exactly two labels at every site, a designated set containing one label at each site can be rotated one step in either common direction in exactly n moves, while all other labels keep their endpoints and only a fixed root may hold three.
-/

open Finset SimpleGraph Fin.CommRing TokenCycleBalanced SupertokenRooted
namespace RootedLayer
set_option maxHeartbeats 1600000
variable {n k : ℕ} [NeZero n] {r : Fin n}

abbrev cap (r v : Fin n) := 2 + if v=r then 1 else 0

def put (r : Fin n) (a : Fin k → Fin n) (h : ∀ v, pop univ a v ≤ cap r v) : region k r :=
  ⟨⟨a,fun v => (h v).trans (by unfold cap;split <;> decide)⟩,h⟩

-- Follow pending moves around the cycle. A blocked arrival forces a pending
-- departure, by comparing current and final occupancies at the destination.
lemma shift (f g : Fin n → Fin n) (inv : ∀ u v, f u=v ↔ u=g v)
    (edge : ∀ v, (cycleGraph n).Adj v (f v))
    (orbit : ∀ P : Fin n → Prop, (∀ v, P v → P (f v)) → (∃ v, P v) → ∀ v, P v)
    (y : region k r) (b : ℕ) (x : region k r) (A : Finset (Fin k)) (sz : A.card=b)
    (target : y.val.val = mv A f x.val.val)
    (hole : ∃ v, pop univ x.val.val v < cap r v) :
    ∃ w : ((supertoken_graph (cycleGraph n) k 3).induce (region k r)).Walk x y,
      w.length=b := by
  induction b generalizing A x with
  | zero =>
    have e := card_eq_zero.mp sz
    have eq : y=x := Subtype.ext (Subtype.ext (by rw [target]; funext i; simp [e,mv]))
    subst y
    exact ⟨.nil,rfl⟩
  | succ b ih =>
    have can : ∃ i ∈ A, pop univ x.val.val (f (x.val.val i)) < cap r (f (x.val.val i)) := by
      by_contra! dead
      let U (v : Fin n) := 0 < pop A x.val.val v
      have step (v : Fin n) (hv : U v) : U (f v) := by
        obtain ⟨i,hi⟩ := card_pos.mp hv
        obtain ⟨ia,iv⟩ := mem_filter.mp hi
        have full := dead i ia
        rw [iv] at full
        have count := shifted univ A (subset_univ _) f g inv x.val.val (f v)
        rw [←target,←(inv v (f v)).mp rfl] at count
        have room : pop univ y.val.val (f v) ≤ cap r (f v) := y.property _
        unfold U at *
        omega
      obtain ⟨j,ja⟩ := card_pos.mp (show 0<A.card by omega)
      have all := orbit U step ⟨x.val.val j,card_pos.mpr ⟨j,mem_filter.mpr ⟨ja,rfl⟩⟩⟩
      obtain ⟨u,hu⟩ := hole
      obtain ⟨i,hi⟩ := card_pos.mp (all (g u))
      obtain ⟨ia,iv⟩ := mem_filter.mp hi
      have full := dead i ia
      rw [(inv _ u).mpr iv] at full
      omega
    obtain ⟨i,ia,free⟩ := can
    let t := f (x.val.val i)
    let a := Function.update x.val.val i t
    have count (v) : pop univ a v + (if x.val.val i=v then 1 else 0) =
        pop univ x.val.val v + (if t=v then 1 else 0) :=
      SparseCycleSchedule.upd _ _ _ _
    have valid (v) : pop univ a v ≤ cap r v := by
      have c := count v
      have h : pop univ x.val.val v ≤ cap r v := x.property v
      by_cases e : t=v
      · subst v
        change pop univ x.val.val t < cap r t at free
        rw [if_pos rfl] at c
        omega
      rw [if_neg e] at c
      omega
    let z := put r a valid
    have ad : ((supertoken_graph (cycleGraph n) k 3).induce (region k r)).Adj x z := by
      refine ⟨i,?_,?_⟩
      · change (cycleGraph n).Adj (x.val.val i) (a i)
        simpa [a,t] using edge (x.val.val i)
      intro j ji
      exact (Function.update_of_ne ji _ _).symm
    have goal : y.val.val = mv (A.erase i) f z.val.val := by
      rw [target]
      funext j
      by_cases e : j=i
      · subst j; simp [mv,ia,z,put,a,t]
      simp [mv,e,z,put,a]
    have space : pop univ z.val.val (x.val.val i) < cap r (x.val.val i) := by
      have e : t ≠ x.val.val i := (edge _).ne.symm
      have h := count (x.val.val i)
      rw [if_pos rfl,if_neg e] at h
      change pop univ a _ < _
      have room : pop univ x.val.val (x.val.val i) ≤ cap r (x.val.val i) := x.property _
      omega
    obtain ⟨w,hw⟩ := ih z (A.erase i) (by rw [card_erase_of_mem ia,sz];omega) goal ⟨_,space⟩
    exact ⟨.cons ad w,by simp [hw]⟩

lemma plusAdj (hn : 2 ≤ n) (v : Fin n) : (cycleGraph n).Adj v (v+1) := by
  rw [cycleGraph_adj']
  exact Or.inr (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])

lemma minusOrbit (P : Fin n → Prop) (h : ∀ v,P v → P (v-1)) (ex : ∃ v,P v) (w : Fin n) :
    P w := by
  by_contra bad
  have e := cycPlus (fun v => ¬P v)
    (fun v hn hp => hn (by simpa using h _ hp)) ⟨w,bad⟩
  obtain ⟨v,hv⟩ := ex
  exact e v hv
end RootedLayer

open RootedLayer

theorem supertoken_cycle_rooted_full_layer_unit_rotation (n : ℕ) [NeZero n] (hn : 2≤n)
    (r : Fin n) (x : SupertokenRooted.region (n*2) r) (hx : SupertokenRooted.uniform x.val)
    (F : Finset (Fin (n*2))) (one : ∀ v,TokenCycleBalanced.pop F x.val.val v=1) (forward : Bool) :
    ∃ y : SupertokenRooted.region (n*2) r,SupertokenRooted.uniform y.val ∧
      (∀ i,y.val.val i=if i∈F then (if forward then x.val.val i+1 else x.val.val i-1) else x.val.val i) ∧
      ∃ w : ((supertoken_graph (cycleGraph n) (n*2) 3).induce (SupertokenRooted.region (n*2) r)).Walk x y,
        w.length=n := by
  let f (v : Fin n) := if forward then v+1 else v-1
  let g (v : Fin n) := if forward then v-1 else v+1
  have inv (u v) : f u=v ↔ u=g v := by
    cases forward <;> simp [f,g,sub_eq_iff_eq_add,eq_sub_iff_add_eq]
  have ad (v) : (cycleGraph n).Adj v (f v) := by
    cases forward
    · simpa [f] using (plusAdj hn (v-1)).symm
    exact plusAdj hn v
  have cyc : ∀ P : Fin n → Prop, (∀ v,P v → P (f v)) → (∃ v,P v) → ∀ v,P v := by
    cases forward
    · exact minusOrbit
    exact cycPlus
  have uniformY (v) : pop univ (mv F f x.val.val) v = 2 := by
    have h := shifted univ F (subset_univ _) f g inv x.val.val v
    rw [one,one,hx v] at h
    omega
  let y := put r (mv F f x.val.val) (fun v => by rw [uniformY];exact Nat.le_add_right _ _)
  have sz : F.card=n := by
    rw [← TokenCycleLayers.sumPop F x.val.val]
    simp [one]
  have hr : pop univ x.val.val r < cap r r := by rw [hx r];simp [cap]
  exact ⟨y,uniformY,fun _ => rfl,RootedLayer.shift f g inv ad cyc y n x F sz rfl ⟨r,hr⟩⟩
