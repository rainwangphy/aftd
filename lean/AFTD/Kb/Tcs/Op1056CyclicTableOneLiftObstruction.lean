import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056AdditiveTwoCheckPenultimateObstruction
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.M

/-!
# op1056_cyclic_table_one_lift_obstruction

Topic: combinatorics   Node: d2298b9e958c

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. A positive signed difference has nonzero labels in both checks, and positive or negative differences from distinct axes never coincide. Restrict the code along the ordered embedding and apply additive separation.

Let a graph product have n information alphabets of sizes at least two followed by d and q, with d≤q and d at most the sum of the n information deficits. Let a verified cyclic two-check code consist of ordered axes each with an alphabet size and two cyclic slopes. If an order-preserving embedding matches every information coordinate to an axis of at least its size and the positive cyclic moduli fit d and q in order, the graph square is not well-covered.
-/

namespace WCPCyclicTable

structure Code where
  D : ℕ
  M : ℕ
  rows : Array (ℕ × ℕ × ℕ)
  deriving Repr, DecidableEq

abbrev Axis (c : Code) := Fin c.rows.size
def size (c : Code) (i : Axis c) := c.rows[i].1
abbrev Digit (c : Code) (i : Axis c) := Fin (size c i)
abbrev G (c : Code) := ZMod c.D × ZMod c.M

def tag (c : Code) (i : Axis c) (x : ℕ) : G c :=
  ((c.rows[i].2.1 : ZMod c.D)*x,(c.rows[i].2.2 : ZMod c.M)*x)
abbrev Dist (c : Code) (i : Axis c) := Fin (size c i-1)
def sig (c : Code) (i : Axis c) (t : Dist c i) := tag c i (t.val+1)

def valid (c : Code) : Prop :=
  0<c.D ∧ 0<c.M ∧
  (∀ i (r : Dist c i),(sig c i r).1 ≠ 0 ∧ (sig c i r).2 ≠ 0) ∧
  ∀ i j : Axis c,i<j → ∀ (r : Dist c i) (s : Dist c j),
    sig c i r≠sig c j s ∧ sig c i r≠ -sig c j s

instance (c : Code) : Decidable (valid c) := by unfold valid; infer_instance

end WCPCyclicTable

namespace WCPCyclicTable

private theorem positive (c : Code) (i : Axis c) (x y : Digit c i) (lt : y < x) :
    ∃ t : Dist c i,tag c i x.val-tag c i y.val=sig c i t := by
  have hx:=x.isLt; have ly : y.val < x.val:=lt
  let t : Dist c i := ⟨x.val-y.val-1,by omega⟩
  refine ⟨t,?_⟩
  have eq : x.val=y.val+(t.val+1) := by dsimp [t]; omega
  rw [eq]
  apply Prod.ext <;> simp [tag,sig,mul_add]

private theorem signed (c : Code) (i : Axis c) (x y : Digit c i) (ne : x ≠ y) :
    ∃ t : Dist c i,tag c i x.val-tag c i y.val=sig c i t ∨ tag c i x.val-tag c i y.val= -sig c i t := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨t,h⟩:=positive c i y x lt
    exact ⟨t,Or.inr (by rw [←h,neg_sub])⟩
  · obtain ⟨t,h⟩:=positive c i x y gt
    exact ⟨t,Or.inl h⟩

theorem injections (c : Code) (v : valid c) (i : Axis c) :
    Function.Injective (fun x : Digit c i => (tag c i x.val).1) ∧
    Function.Injective (fun x : Digit c i => (tag c i x.val).2) := by
  constructor <;> intro x y h <;> by_contra! ne <;> obtain ⟨r,eq|eq⟩:=signed c i x y ne
  · exact (v.2.2.1 i r).1 (by simpa [h] using (congrArg Prod.fst eq).symm)
  · exact (v.2.2.1 i r).1 (by simpa [h] using (congrArg Prod.fst eq).symm)
  · exact (v.2.2.1 i r).2 (by simpa [h] using (congrArg Prod.snd eq).symm)
  · exact (v.2.2.1 i r).2 (by simpa [h] using (congrArg Prod.snd eq).symm)

theorem disjoint (c : Code) (v : valid c) (i j : Axis c) (ij : i < j)
    (x y : Digit c i) (xy : x ≠ y) (z t : Digit c j) (zt : z ≠ t) :
    tag c i x.val-tag c i y.val ≠ tag c j z.val-tag c j t.val := by
  obtain ⟨r,a|a⟩:=signed c i x y xy <;> obtain ⟨s,b|b⟩:=signed c j z t zt <;> rw [a,b]
  · exact (v.2.2.2 i j ij r s).1
  · exact (v.2.2.2 i j ij r s).2
  · intro eq; exact (v.2.2.2 i j ij r s).2 (by simpa using congrArg Neg.neg eq)
  · intro eq; exact (v.2.2.2 i j ij r s).1 (neg_injective eq)

end WCPCyclicTable

open WCPSquare WCPCyclicTable

theorem op1056_cyclic_table_one_lift_obstruction (n : ℕ) (a : Fin (n+2) → ℕ) (c : Code) (v : valid c)
    (idx : Fin n ↪o Axis c) (room : ∀ i,info a i ≤ size c (idx i)) (lo : ∀ i,2 ≤ info a i)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (ord : check₁ a ≤ check₂ a)
    (fit₁ : c.D ≤ check₁ a) (fit₂ : c.M ≤ check₂ a) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  letI : NeZero c.D := ⟨v.1.ne'⟩
  letI : NeZero c.M := ⟨v.2.1.ne'⟩
  let f (i : Fin n) := Fin.castLEEmb (room i)
  let p (i : Fin n) : Fin (info a i) ↪ ZMod c.D :=
    (f i).trans ⟨fun x => (tag c (idx i) x.val).1,(injections c v _).1⟩
  let q (i : Fin n) : Fin (info a i) ↪ ZMod c.M :=
    (f i).trans ⟨fun x => (tag c (idx i) x.val).2,(injections c v _).2⟩
  apply op1056_additive_two_check_penultimate_obstruction n a lo fail ord (ZMod c.D) (ZMod c.M)
    (by simpa using fit₁) (by simpa using fit₂) p q
  intro i j ij x y xy z t zt
  by_contra! both
  have e : tag c (idx i) ((f i) x).val-tag c (idx i) ((f i) y).val=
    tag c (idx j) ((f j) z).val-tag c (idx j) ((f j) t).val := Prod.ext both.1 both.2
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact disjoint c v _ _ (idx.strictMono lt) _ _ ((f i).injective.ne xy) _ _ ((f j).injective.ne zt) e
  · exact disjoint c v _ _ (idx.strictMono gt) _ _ ((f j).injective.ne zt) _ _ ((f i).injective.ne xy) e.symm
