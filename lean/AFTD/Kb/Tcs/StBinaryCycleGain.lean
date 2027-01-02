import AFTD.Prelude
import AFTD.Kb.Tcs.StBinaryCutGood
import AFTD.Kb.Tcs.StOrderedCutGain
import AFTD.Kb.Tcs.StBinaryChoice

/-!
# st_binary_cycle_gain

Topic: graphs   Node: 299f36bff9f3

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Compare arXiv:0903.4405 and arXiv:1607.04233 for the general relation between interlacement and circuit partitions. Experiment 103743.

Along a path P take k+1 disjoint cuts forming a cycle on k+1 distinct exterior labels. The initial cut carries k then 0. The ith remaining cut has endpoints adjacent respectively to labels i and i+1, in that order for a false flag and in reverse for true. The physical order may be arbitrary. A nonsingular binary matrix of the order inversions with flags on the diagonal gives a longer path with the same ends containing all of P.
-/

open STBinary STJoin SimpleGraph SimpleGraph.Walk

namespace STBinary

variable {k : ℕ}

def src : Option (Fin k) → Fin (k+1)
  | none => Fin.last k
  | some i => i.castSucc

def dst : Option (Fin k) → Fin (k+1)
  | none => 0
  | some i => i.succ

private theorem src_bij : Function.Bijective (@src k) := by
  constructor
  · rintro (_|i) (_|j) e
    · rfl
    · have E : k = j.val := congrArg Fin.val e
      omega
    · have E : i.val = k := congrArg Fin.val e
      omega
    · exact congrArg some (Fin.ext (show i.val = j.val from congrArg (@Fin.val (k+1)) e))
  · intro i
    by_cases h : i.val < k
    · exact ⟨some ⟨i.val,h⟩, Fin.ext rfl⟩
    · exact ⟨none,Fin.ext (show k = i.val by omega)⟩

private theorem dst_bij : Function.Bijective (@dst k) := by
  constructor
  · rintro (_|i) (_|j) e
    · rfl
    · have E : 0 = j.val+1 := congrArg Fin.val e
      omega
    · have E : i.val+1 = 0 := congrArg Fin.val e
      omega
    · have E : i.val+1 = j.val+1 := congrArg Fin.val e
      exact congrArg some (Fin.ext (Nat.succ.inj E))
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨none,rfl⟩
    | succ i => exact ⟨some i,rfl⟩

def port (b : ℕ) (p : Fin k → Bool → ℕ) (x : Fin k → Bool) :
    Option (Fin k) × Bool → ℕ
  | (none,false) => b
  | (none,true) => b+1
  | (some i,false) => b+1 + p i (x i) + if x i then 1 else 0
  | (some i,true) => b+1 + p i (x i) + if x i then 0 else 1

def lab (a : Option (Fin k) × Bool) : Fin (k+1) :=
  if a.2 then dst a.1 else src a.1

end STBinary

set_option maxHeartbeats 1000000

theorem st_binary_cycle_gain {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (g : Fin (k+1) → V) (inj : Function.Injective g)
    (fresh : ∀ i, g i ∉ P.support)
    (b : ℕ) (p : Fin k → Bool → ℕ) (r : Fin k → Bool)
    (det : (invMatrix p r).det ≠ 0)
    (sep : Function.Injective (port b p r))
    (sub : ∀ z, port b p r z ≤ P.length)
    (adj : ∀ z, G.Adj (P.getVert (port b p r z)) (g (lab z))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  classical
  let h := port b p r
  let f := fun t => lab (Function.invFun h t)
  have hf (a) : f (h a) = lab a :=
    congrArg lab (Function.leftInverse_invFun sep a)
  let D := fun u v => ∃ (i : Option (Fin k)) (s : Bool), u = h (i,s) ∧ v = h (i,!s)
  have sym : ∀ {u v}, D u v → D v u := by
    rintro u v ⟨i,s,rfl,rfl⟩
    exact ⟨i,!s,rfl,by simp⟩
  have edge : ∀ {u v}, D u v → u ≤ P.length ∧ v ≤ P.length ∧ (u+1=v ∨ v+1=u) := by
    rintro u v ⟨i,s,rfl,rfl⟩
    refine ⟨sub _,sub _,?_⟩
    cases i with
    | none => cases s <;> simp [h,port]
    | some i => cases s <;> cases e : r i <;> simp [h,port,e]
  have single : ∀ {u v w}, D u v → D u w → v=w := by
    rintro u v w ⟨i,s,rfl,rfl⟩ ⟨j,t,e,rfl⟩
    obtain ⟨rfl,rfl⟩ : i = j ∧ s = t := Prod.mk.inj (sep e)
    rfl
  have twice (u : ℕ) (_ : Hit D u) : {w | Hit D w ∧ f w = f u}.ncard = 2 := by
    obtain ⟨i,hi⟩ := src_bij.2 (f u)
    obtain ⟨j,hj⟩ := dst_bij.2 (f u)
    have eq : {w | Hit D w ∧ f w = f u} = {h (i,false),h (j,true)} := by
      ext w
      constructor
      · rintro ⟨⟨v,a,s,rfl,rfl⟩,e⟩
        rw [hf] at e
        cases s with
        | false =>
          have ea : a = i := src_bij.1 (e.trans hi.symm)
          simp [ea]
        | true =>
          have ea : a = j := dst_bij.1 (e.trans hj.symm)
          simp [ea]
      · rintro (rfl|hmem)
        · exact ⟨⟨_,i,false,rfl,rfl⟩,(hf _).trans hi⟩
        · change w = _ at hmem
          subst w
          exact ⟨⟨_,j,true,rfl,rfl⟩,(hf _).trans hj⟩
    rw [eq]
    exact Set.ncard_pair (sep.ne (by simp))
  have left (i : Fin k) : h (some i,r i) = b+1 + p i (r i) := by
    cases e : r i <;> simp [h,port,e]
  have right (i : Fin k) : h (some i,!r i) = b+1 + p i (r i)+1 := by
    cases e : r i <;> simp [h,port,e]
  have uniq : Function.Injective (fun i => p i (r i)) := by
    intro i j e
    change p i (r i) = p j (r j) at e
    have a := sep (show h (some i,r i) = h (some j,r j) by rw [left,left,e])
    exact Option.some.inj (Prod.mk.inj a).1
  have sites (t) : D t (t+1) ↔ t = b ∨ ∃ i, t = b+1 + p i (r i) := by
    constructor
    · rintro ⟨_|i,s,e,d⟩
      · left
        cases s <;> simp [h,port] at e d <;> omega
      · right
        refine ⟨i,?_⟩
        cases s <;> cases er : r i <;> simp [h,port,er] at e d ⊢ <;> omega
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨none,false,rfl,rfl⟩
      · exact ⟨some i,r i,(left i).symm,(right i).symm⟩
  have base : (f b).val = k ∧ (f (b+1)).val = 0 := by
    exact ⟨congrArg Fin.val (hf (none,false)),congrArg Fin.val (hf (none,true))⟩
  have ok := st_binary_cut_good P.length b p r uniq det D f sym edge single twice sites base (by
    intro i
    dsimp only
    rw [← right i, ← left i,hf,hf]
    cases er : r i <;> simp [lab,src,dst])
  refine st_ordered_cut_gain xy P hp D f g inj ok ?_
  rintro u ⟨v,i,s,rfl,rfl⟩
  rw [hf]
  exact ⟨fresh _,adj _⟩
