import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056AdditiveTwoCheckPenultimateObstruction
import AFTD.Kb.Tcs.Op1056LargestOnlyCarryOneLiftObstruction
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.Op1056PenultimateSystematicSquareObstruction
import AFTD.Kb.Tcs.G

/-!
# op1056_rough_rank_one_lift_obstruction

Topic: combinatorics   Node: 637c584a3f48

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. The final alphabet stores a weighted sum modulo m and one bit of the carry from the unweighted digit sum modulo d. Integer differences at two changed positions cancel in the unweighted sum, leaving a product of their index gap and a digit difference.

For information alphabets bounded by both d and m, suppose d is positive, at most the total deficit and at most the final alphabet q, and 2m≤q. If for every information coordinate i and each positive k≤n−i, k is coprime to m or k(a(i)−1)<m, then the graph square is not well-covered.
-/

namespace WCPRough

theorem scale_inj (b k m : ℕ) (km : 0 < k) (fit : b ≤ m)
    (safe : Nat.Coprime k m ∨ k*(b-1) < m) :
    Function.Injective (fun x : Fin b => (k : ZMod m)*x.val) := by
  intro x y h
  change (k : ZMod m)*x.val=(k : ZMod m)*y.val at h
  rcases safe with co|lim
  · have un : IsUnit (k : ZMod m) := (ZMod.isUnit_iff_coprime k m).mpr co
    have e := un.mul_left_cancel h
    exact (WCPCarrySquare.residue fit).injective e
  · have lx : x.val ≤ b-1:=by have:=x.isLt; omega
    have ly : y.val ≤ b-1:=by have:=y.isLt; omega
    have hx := (Nat.mul_le_mul_left k lx).trans_lt lim
    have hy := (Nat.mul_le_mul_left k ly).trans_lt lim
    rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left km h)

open WCPSquare in
theorem exact_tag {n : ℕ} (b : Fin n → ℕ) (m : ℕ) [NeZero m] (fit : ∀ i,b i ≤ m)
    (rank : ∀ (i : Fin n) (k : ℕ),0 < k → k ≤ n-i.val → Nat.Coprime k m ∨ k*(b i-1) < m) :
    ∃ f : Word b → Fin m,∀ x y : Word b,x ≠ y →
    2 < hammingDist x y+(if (∑ i,(x i).val)=(∑ i,(y i).val) then 0 else 1)+
      (if f x=f y then 0 else 1) := by
  classical
  let p (i : Fin n) : Fin (b i) ↪ ℤ := ⟨fun x => x.val,fun x y h => Fin.ext (Int.ofNat_inj.mp h)⟩
  let q (i : Fin n) : Fin (b i) ↪ ZMod m :=
    ⟨fun x => ((n-i.val : ℕ) : ZMod m)*x.val,
      scale_inj _ _ _ (by have:=i.isLt; omega) (fit i) (rank i _ (by have:=i.isLt; omega) le_rfl)⟩
  have distinct (i j : Fin n) (ij : i < j) (x y : Fin (b i)) (xy : x ≠ y) (z t : Fin (b j)) :
      p i x-p i y ≠ p j z-p j t ∨ q i x-q i y ≠ q j z-q j t := by
    by_contra! h
    have e := congrArg (fun v : ℤ => (v : ZMod m)) h.1
    change (((x.val : ℤ)-y.val : ℤ) : ZMod m)=(((z.val : ℤ)-t.val : ℤ) : ZMod m) at e
    have zeq : (x.val : ZMod m)-y.val=(z.val : ZMod m)-t.val := by simpa [p] using e
    have g:=h.2
    change ((n-i.val : ℕ) : ZMod m)*x.val-((n-i.val : ℕ) : ZMod m)*y.val=
      ((n-j.val : ℕ) : ZMod m)*z.val-((n-j.val : ℕ) : ZMod m)*t.val at g
    rw [←mul_sub,←mul_sub,←zeq] at g
    have jv : i.val < j.val:=ij
    have jj:=j.isLt
    have split : n-i.val=(n-j.val)+(j.val-i.val) := by omega
    rw [split,Nat.cast_add,add_mul,add_eq_left] at g
    have eq : ((j.val-i.val : ℕ) : ZMod m)*x.val=((j.val-i.val : ℕ) : ZMod m)*y.val :=
      sub_eq_zero.mp (by rwa [←mul_sub])
    exact xy (scale_inj _ _ _ (by omega) (fit i) (rank i _ (by omega) (by omega)) eq)
  let f (x : Word b) : Fin m := ⟨(∑ i,q i (x i)).val,ZMod.val_lt _⟩
  refine ⟨f,?_⟩
  intro x y xy
  have sep:=WCPAdditiveChecks.separate p q (fun i j ij u v uv w z wz => by
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact distinct i j lt u v uv w z
    · exact (distinct j i gt w z wz u v).imp Ne.symm Ne.symm) x y xy
  have first : (∑ i,p i (x i))=(∑ i,p i (y i)) ↔ (∑ i,(x i).val)=(∑ i,(y i).val) := by
    change (∑ i,((x i).val : ℤ))=(∑ i,((y i).val : ℤ)) ↔ _
    norm_cast
  have final : f x=f y ↔ (∑ i,q i (x i))=(∑ i,q i (y i)) := by simp [f,Fin.ext_iff,(ZMod.val_injective m).eq_iff]
  simpa only [final,first] using sep

end WCPRough

open WCPSquare WCPRough

theorem op1056_rough_rank_one_lift_obstruction (n : ℕ) (a : Fin (n+2) → ℕ)
    (lo : ∀ i,2 ≤ info a i) (dpos : 0 < check₁ a) (before : ∀ i,info a i ≤ check₁ a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (ord : check₁ a ≤ check₂ a)
    (m : ℕ) (mp : 0 < m) (fit : ∀ i,info a i ≤ m) (budget : 2*m ≤ check₂ a)
    (rank : ∀ (i : Fin n) (k : ℕ),0 < k → k ≤ n-i.val →
      Nat.Coprime k m ∨ k*(info a i-1) < m) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  letI : NeZero m := ⟨mp.ne'⟩
  let b:=info a
  let d:=check₁ a
  let total (x : Word b) := ∑ i,(x i).val
  obtain ⟨f,raw⟩:=exact_tag b m fit rank
  let check (_ : Fin 1) (x : Word b) := (f x).val
  have cnt (x y : Word b) : (Finset.univ.filter (fun i => x i=y i)).card+hammingDist x y=n := by
    have h:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin n))) (fun i => x i=y i)
    simpa [hammingDist] using h
  have template (x y : Word b) (xy : x ≠ y) :
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => check k x=check k y)).card+
      (if (∑ i,(x i).val)%0=(∑ i,(y i).val)%0 then 1 else 0) < n := by
    have sep:=raw x y xy; have count:=cnt x y
    simp only [Nat.mod_zero,check,Fin.val_inj]
    by_cases eq : f x=f y <;> simp [eq] at sep ⊢ <;> split_ifs at sep ⊢ <;> omega
  let u (x : Word b) : Fin d := ⟨total x%d,Nat.mod_lt _ dpos⟩
  let v (x : Word b) : Fin 2 := ⟨(total x/d)%2,Nat.mod_lt _ (by decide)⟩
  let enc := (Fintype.equivFin (Fin m × Fin 2)).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Nat.mul_comm] using budget : Fintype.card (Fin m × Fin 2) ≤ check₂ a))
  let F (x : Word b) := join a x (u x) (enc (f x,v x))
  apply op1056_penultimate_systematic_square_obstruction n a lo fail ord F (fun x => pre_join ..)
  intro x y xy
  have cmp:=op1056_carry_compression_preserves_separation d 0 dpos b before check template x y xy
  have count:=cnt x y
  have t : (Finset.univ.filter (fun k : Fin 1 => check k x=check k y ∧
       (total x/d)%(k.val+2)=(total y/d)%(k.val+2))).card =
       (if f x=f y ∧ v x=v y then 1 else 0) := by
    rw [show (Finset.univ : Finset (Fin 1))={0} from by decide]; simp [check,v,Fin.ext_iff] <;> split_ifs <;> simp
  change _+(Finset.univ.filter (fun k : Fin 1 => check k x=check k y ∧
      (total x/d)%(k.val+2)=(total y/d)%(k.val+2))).card+_  < n at cmp
  rw [t] at cmp
  change 2 < hammingDist (join a _ _ _) (join a _ _ _)
  rw [dist_join]
  simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  change _+(if total x%d=total y%d then 1 else 0) < n at cmp
  have ue : u x=u y ↔ total x%d=total y%d := Fin.ext_iff
  simp only [ue]
  split_ifs at cmp ⊢ <;> omega
