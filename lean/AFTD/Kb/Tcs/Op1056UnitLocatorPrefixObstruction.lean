import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorCarryTemplate
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_unit_locator_prefix_obstruction

Topic: combinatorics   Node: e26089156265

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; consequence of op1056_unit_locator_carry_template and op1056_systematic_blocked_fibre.

Let a be a nondecreasing length-t sequence of alphabet sizes at least two and j a zero-based index at least two where the recursive bound fails. Suppose m is at least two, every positive integer less than t is coprime to m, all alphabets strictly before j have size at most m, and every later alphabet at i is at least (i-j+1)m. Then power t-j of the Cartesian product of the corresponding complete graphs is not well-covered.
-/

theorem op1056_unit_locator_prefix_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (m : ℕ)
    (ha : ∀ i, 2 ≤ a i) (mono : Monotone a) (hj : 2 ≤ j.val) (hm : 2 ≤ m)
    (hu : ∀ k : ℕ, 1 ≤ k → k < t → Nat.Coprime k m)
    (hin : ∀ i, i < j → a i ≤ m)
    (fail : a j ≤ ∑ i∈Finset.Iio j, (a i-1))
    (cap : ∀ i, j < i → (i.val-j.val+1)*m ≤ a i) :
    ¬simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let s := t-j.val-1
  let pre (k : Fin j.val) : Fin t := ⟨k.val,k.isLt.trans j.isLt⟩
  let b (k : Fin j.val) := a (pre k)
  let I := Finset.Iio j
  let P := (i : I) → Fin (a i.val)
  let W := (k : Fin j.val) → Fin (b k)
  let asWord (x : P) (k : Fin j.val) : Fin (b k) := x ⟨pre k,Finset.mem_Iio.mpr k.isLt⟩
  have inj : Function.Injective asWord := by
    intro x y h; funext i
    exact congrFun h ⟨i.val.val,(show i.val < j from Finset.mem_Iio.mp i.property)⟩
  have dpos : 0 < a j := by have := ha j; omega
  obtain ⟨g,hg,hsep⟩ := op1056_unit_locator_carry_template j.val s (a j) m
    (by omega) dpos hm (fun k h₁ h₂ => hu k h₁ (by dsimp [s] at h₂; omega))
    b (fun k => mono (show pre k ≤ j from k.isLt.le))
    (fun k => hin (pre k) k.isLt)
  let chk (w : W) := (∑ i,(w i).val)%(a j)
  let pos (i : Fin t) : Fin j.val ⊕ Option (Fin s) :=
    if h : i.val < j.val then .inl ⟨i.val,h⟩ else
    if eq : i=j then .inr none else .inr (some ⟨i.val-j.val-1,by
      dsimp only [s]; have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
      have := i.isLt; omega⟩)
  let slot : Fin j.val ⊕ Option (Fin s) → ℕ
    | .inl k => k.val
    | .inr none => j.val
    | .inr (some k) => j.val+1+k.val
  have back (i : Fin t) : slot (pos i)=i.val := by
    dsimp only [pos]; split_ifs with h eq
    · rfl
    · subst i; rfl
    · change j.val+1+(i.val-j.val-1)=i.val
      have ne : i.val ≠ j.val := fun e => eq (Fin.ext e); omega
  let raw (w : W) : Fin j.val ⊕ Option (Fin s) → ℕ
    | .inl k => (w k).val
    | .inr none => chk w
    | .inr (some k) => g k w
  have bound (w : W) (i : Fin t) : raw w (pos i) < a i := by
    dsimp only [pos]; split_ifs with h eq
    · exact (w ⟨i.val,h⟩).isLt
    · subst i; exact Nat.mod_lt _ dpos
    · have ji : j < i := lt_of_le_of_ne (show j ≤ i from Nat.le_of_not_gt h) (Ne.symm eq)
      refine (hg _ w).trans_le (le_trans ?_ (cap i ji))
      apply Nat.mul_le_mul_right
      have lt : j.val < i.val := ji
      change i.val-j.val-1+2 ≤ i.val-j.val+1; omega
  let F (x : P) (i : Fin t) : Fin (a i) := ⟨raw (asWord x) (pos i),bound _ i⟩
  have identity (x : P) (i : I) : F x i.val=x i := by
    have h : i.val.val < j.val := (show i.val < j from Finset.mem_Iio.mp i.property)
    apply Fin.ext; dsimp only [F,pos]; rw [dif_pos h]
  have cardI : I.card=j.val := by simp [I]
  rw [←cardI]
  apply op1056_systematic_blocked_fibre t a ha I j (by simp [I])
    (fun i h => mono (le_of_not_gt (by simpa [I] using h))) fail F identity
  intro x y ne
  let w := asWord x
  let v := asWord y
  let A := Finset.univ.filter (fun i => F x i=F y i)
  let B := Finset.univ.filter (fun i => raw w i=raw v i)
  have cardBound : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val (Finset.mem_filter.mp hi).2⟩
    · intro i _ k _ h; exact Fin.ext ((back i).symm.trans ((congrArg slot h).trans (back k)))
  have sep := hsep w v (fun e => ne (inj e))
  have ct : B.card=(Finset.univ.filter (fun k => w k=v k)).card+
      (Finset.univ.filter (fun k => g k w=g k v)).card+(if chk w=chk v then 1 else 0) := by
    rw [← WCPUnitTemplate.marked_card j.val s (fun k => w k=v k) (fun k => g k w=g k v) (chk w=chk v)]
    apply congrArg Finset.card
    ext i
    rcases i with k | (_ | k) <;> simp [B,raw,WCPUnitTemplate.marked,Fin.val_inj]
  have tot := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => F x i=F y i)
  change A.card+hammingDist (F x) (F y)=Finset.univ.card at tot
  simp only [Finset.card_univ,Fintype.card_fin] at tot
  change _+_+(if chk w=chk v then 1 else 0) < j.val at sep
  omega
