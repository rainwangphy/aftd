import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056SquareWellCoveredOfRectangleExcess
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# op1056_last_pair_square_criterion_from_schedule

Topic: combinatorics   Node: 178d56047f4b

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Assign the B one-coordinate information words distinct penultimate and final symbols. Put the array of two-coordinate words on the remaining rectangle. The matching conditions prove separation and every cell of the omitted information fibre is dominated. A full systematic packing gives the larger size. Combine this obstruction with the counting converse.

Fix a nonempty sorted list of information alphabet sizes at least two, with deficits b_i totaling B. Append alphabet sizes B+s and B+u, for s positive and u at least B+s. Assume that whenever s times u is at most the sum of b_i min(s,b_k) over i<k, an s by u rectangle of distinct support edges exists in which each row and each column is a matching on every support. Under this explicit array-existence hypothesis, the square of the complete-graph product is well-covered if and only if s times u strictly exceeds the displayed sum.
-/

namespace WCPSchedule

def sites {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.1,e.2.1}
def edgeWord {n s u : ℕ} (a : Fin n → ℕ) (lo : ∀ i,2 ≤ a i) (f : Fin s × Fin u → Edge n)
    (ok : valid (fun i => a i-1) f) (z : Fin s × Fin u) (i : Fin n) : Fin (a i) :=
  if h : i=(f z).1 then ⟨(f z).2.2.1+1,by rw [h]; have h : (f z).2.2.1 < a (f z).1-1 := (ok.2.1 z).2.1; omega⟩ else
  if h : i=(f z).2.1 then ⟨(f z).2.2.2+1,by rw [h]; have h : (f z).2.2.2 < a (f z).2.1-1 := (ok.2.1 z).2.2; omega⟩ else
  WCPSquareRows.root a lo i

theorem edge_distances {n s u : ℕ} (a : Fin n → ℕ) (lo : ∀ i,2 ≤ a i) (f : Fin s × Fin u → Edge n)
    (ok : valid (fun i => a i-1) f) :
    (∀ z,hammingDist (WCPSquareRows.root a lo) (edgeWord a lo f ok z)=2) ∧
    Function.Injective (edgeWord a lo f ok) ∧ ∀ z z',z≠z' → (z.1=z'.1 ∨ z.2=z'.2) →
      2 ≤ hammingDist (edgeWord a lo f ok z) (edgeWord a lo f ok z') := by
  classical
  let Z := Fin s × Fin u
  let E (z : Z) := edgeWord a lo f ok z
  let X (z : Z) := (f z).1
  let Y (z : Z) := (f z).2.1
  let α (z : Z) := (f z).2.2.1
  let β (z : Z) := (f z).2.2.2
  have lt (z : Z) : X z < Y z := (ok.2.1 z).1
  have atX (z : Z) : (E z (X z)).val=α z+1 := by simp [E,edgeWord,X,α]
  have atY (z : Z) : (E z (Y z)).val=β z+1 := by
    have ne : (f z).2.1≠(f z).1 := (lt z).ne'
    simp [E,edgeWord,Y,β,ne]
  have nz (z : Z) (i : Fin n) : i∈sites (f z) ↔ (E z i).val≠0 := by
    by_cases h : i=X z
    · subst i; simp [sites,X,atX]
    by_cases g : i=Y z
    · subst i; simp [sites,Y,atY]
    simp [sites,E,edgeWord,WCPSquareRows.root,X,Y] at h g ⊢
    simp [h,g]
  have card (z : Z) : (sites (f z)).card=2 := by
    have ne : (f z).1≠(f z).2.1 := (lt z).ne
    simp [sites,ne]
  have names (z z' : Z) (eq : sites (f z)=sites (f z')) : X z=X z' ∧ Y z=Y z' := by
    have low (v : Z) (i : Fin n) (m : i∈sites (f v)) : X v ≤ i := by
      rcases Finset.mem_insert.mp m with h|h
      · rw [h]
      · rw [Finset.mem_singleton.mp h]; exact (lt _).le
    have same : X z=X z' := le_antisymm (low z _ (by rw [eq]; simp [sites,X])) (low z' _ (by rw [←eq]; simp [sites,X]))
    have h : Y z∈sites (f z') := by rw [←eq]; simp [sites,Y]
    rcases Finset.mem_insert.mp h with h|h
    · exact False.elim ((lt z).ne (same.trans h.symm))
    · exact ⟨same,Finset.mem_singleton.mp h⟩
  refine ⟨?_,?_,?_⟩
  · intro z
    have eq : Finset.univ.filter (fun i => WCPSquareRows.root a lo i≠E z i)=sites (f z) := by
      ext i; rw [nz]; simp [WCPSquareRows.root,Fin.ext_iff,ne_comm]
    change (Finset.univ.filter (fun i => WCPSquareRows.root a lo i≠E z i)).card=2
    rw [eq,card]
  · intro z z' eq
    change E z=E z' at eq
    obtain ⟨e₁,e₂⟩ := names z z' (by ext i; rw [nz,nz,eq])
    have eα : α z=α z' := by
      have h := atX z; rw [eq,e₁,atX] at h; omega
    have eβ : β z=β z' := by
      have h := atY z; rw [eq,e₂,atY] at h; omega
    exact ok.1 (Prod.ext e₁ (Prod.ext e₂ (Prod.ext eα eβ)))
  · intro z z' ne line
    let D := Finset.univ.filter (fun i => E z i≠E z' i)
    change 2 ≤ D.card
    by_cases eq : sites (f z)=sites (f z')
    · obtain ⟨e₁,e₂⟩ := names _ _ eq
      obtain ⟨a',b'⟩ := ok.2.2 z z' ne line e₁ e₂
      have xa : E z (X z)≠E z' (X z) := by
        intro h; have h' := congrArg Fin.val h
        rw [atX,e₁,atX] at h'; exact a' (Nat.add_right_cancel h')
      have yb : E z (Y z)≠E z' (Y z) := by
        intro h; have h' := congrArg Fin.val h
        rw [atY,e₂,atY] at h'; exact b' (Nat.add_right_cancel h')
      exact Finset.one_lt_card.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xa⟩,
        _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yb⟩,(lt z).ne⟩
    · have off (x y : Z) (h : sites (f x)≠sites (f y)) : ∃ i,i∈sites (f x) ∧ i∉sites (f y) := by
        by_contra! no; exact h (Finset.eq_of_subset_of_card_le no (by rw [card,card]))
      obtain ⟨i,ix,iy⟩ := off z z' eq
      obtain ⟨k,ky,kx⟩ := off z' z (Ne.symm eq)
      have xy (x y : Z) (i : Fin n) (hx : i∈sites (f x)) (hy : i∉sites (f y)) : E x i≠E y i := by
        intro er; apply hy; exact (nz y i).mpr (er ▸ (nz x i).mp hx)
      exact Finset.one_lt_card.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy _ _ i ix iy⟩,
        _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm (xy _ _ k ky kx)⟩,fun e => iy (e ▸ ky)⟩

end WCPSchedule

open WCPSquare WCPSquareRows WCPSchedule in
theorem op1056_square_obstruction_of_rectangle (n s u : ℕ) (a : Fin (n+2) → ℕ)
    (hn : 1 ≤ n) (pos : 1 ≤ s) (lo : ∀ i,2 ≤ info a i)
    (first : check₁ a=(∑ i,(info a i-1))+s) (last : check₂ a=(∑ i,(info a i-1))+u)
    (room : check₁ a ≤ u) (f : Fin s × Fin u → Edge n) (ok : valid (fun i => info a i-1) f) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let b := info a
  let B := ∑ i,(b i-1)
  change check₁ a=B+s at first
  change check₂ a=B+u at last
  let Z := Fin s × Fin u
  let A := (Fintype.equivFinOfCardEq (s_card b)).symm
  let X (i : Fin B) := one b lo (A i)
  let Y (z : Z) := edgeWord b lo f ok z
  obtain ⟨two,unique,apart⟩ := edge_distances b lo f ok
  have one (i : Fin B) : hammingDist (root b lo) (X i)=1 := one_dist .. 
  have inj : Function.Injective X := (one_inj b lo).comp A.injective
  let L (i : Fin B) : Fin (check₁ a) := i.castLE (by omega)
  let R (i : Fin B) : Fin (check₂ a) := i.castLE (by omega)
  let V (z : Fin s) : Fin (check₁ a) := ⟨B+z.val,by have := z.isLt; omega⟩
  let W (z : Fin u) : Fin (check₂ a) := ⟨B+z.val,by have := z.isLt; omega⟩
  let near (i : Fin B) := join a (X i) (L i) (R i)
  let far (z : Z) := join a (Y z) (V z.1) (W z.2)
  have injL : Function.Injective L := fun _ _ eq => Fin.ext (congrArg (fun z : Fin (check₁ a) => z.val) eq)
  have injR : Function.Injective R := fun _ _ eq => Fin.ext (congrArg (fun z : Fin (check₂ a) => z.val) eq)
  have injV : Function.Injective V := fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have injW : Function.Injective W := fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have mixed (i : Fin B) (z : Z) : 2 < hammingDist (near i) (far z) := by
    have ne : X i≠Y z := by intro eq; have h := one i; rw [eq] at h; have g : hammingDist (root b lo) (Y z)=2 := two z; omega
    have nv : L i≠V z.1 := by intro eq; have h := congrArg Fin.val eq; change i.val=B+_ at h; have := i.isLt; omega
    have nw : R i≠W z.2 := by intro eq; have h := congrArg Fin.val eq; change i.val=B+_ at h; have := i.isLt; omega
    change 2 < hammingDist (join a _ _ _) (join a _ _ _)
    rw [dist_join,if_neg nv,if_neg nw]; have := hammingDist_pos.mpr ne; omega
  let E := (Finset.univ.image near) ∪ (Finset.univ.image far)
  obtain ⟨big,dec,sep⟩ := op1056_two_recursive_digits_square_packing n a hn lo (by change B < _; omega) (by change 2*B+1 ≤ _; omega)
  apply op1056_blocked_square_information_fibre n a big dec sep (root b lo) E
  · intro x hx y hy ne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have ij : i≠j := fun e => ne (congrArg near e)
      change 2 < hammingDist (join a _ _ _) (join a _ _ _)
      rw [dist_join,if_neg (injL.ne ij),if_neg (injR.ne ij)]; have := hammingDist_pos.mpr (inj.ne ij); omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact mixed i z
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      rw [hammingDist_comm]; exact mixed i z
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
      have zy : z≠y := fun e => ne (congrArg far e)
      change 2 < hammingDist (join a _ _ _) (join a _ _ _)
      rw [dist_join]
      change 2 < hammingDist (Y z) (Y y)+_+_
      by_cases rv : z.1=y.1
      · have cw : z.2≠y.2 := fun e => zy (Prod.ext rv e)
        have ds : 2 ≤ hammingDist (Y z) (Y y) := apart _ _ zy (Or.inl rv)
        rw [if_neg (injW.ne cw)]; omega
      · rw [if_neg (injV.ne rv)]
        by_cases cw : z.2=y.2
        · have ds : 2 ≤ hammingDist (Y z) (Y y) := apart _ _ zy (Or.inr cw)
          omega
        · have ds : 0 < hammingDist (Y z) (Y y) := hammingDist_pos.mpr (unique.ne zy)
          rw [if_neg (injW.ne cw)]; omega
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      intro e; have d := one i; change pre (join a _ _ _)=_ at e; rw [pre_join] at e; simp [e] at d
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      intro e; have d : hammingDist (root b lo) (Y z)=2 := two z
      change pre (join a _ _ _)=_ at e; rw [pre_join] at e; simp [e] at d
  · intro y hy
    let v := y (Fin.last n).castSucc
    let w := y (Fin.last (n+1))
    have vlim := v.isLt; have wlim := w.isLt
    change v.val < check₁ a at vlim; change w.val < check₂ a at wlim
    have close (i : Fin B) (eq : v=L i ∨ w=R i) : ∃ x∈E,hammingDist y x ≤ 2 := by
      refine ⟨near i,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),?_⟩
      rw [WCPSquare.dist,hy,show pre (near i)=X i from pre_join ..,one i]
      simp only [near,join,Fin.lastCases_castSucc,Fin.lastCases_last]
      change 1+(if v=L i then 0 else 1)+(if w=R i then 0 else 1) ≤ 2
      rcases eq with e|e <;> rw [if_pos e] <;> split_ifs <;> omega
    by_cases vz : v.val < B
    · exact close ⟨v.val,vz⟩ (Or.inl (Fin.ext rfl))
    by_cases wz : w.val < B
    · exact close ⟨w.val,wz⟩ (Or.inr (Fin.ext rfl))
    let z : Z := (⟨v.val-B,by omega⟩,⟨w.val-B,by omega⟩)
    have rv : v=V z.1 := Fin.ext (by dsimp [z,V]; omega)
    have cw : w=W z.2 := Fin.ext (by dsimp [z,W]; omega)
    refine ⟨far z,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩),?_⟩
    rw [WCPSquare.dist,hy,show pre (far z)=Y z from pre_join ..,show hammingDist (root b lo) (Y z)=2 from two z]
    simp only [far,join,Fin.lastCases_castSucc,Fin.lastCases_last]
    change 2+(if v=V z.1 then 0 else 1)+(if w=W z.2 then 0 else 1) ≤ 2
    rw [if_pos rv,if_pos cw]

theorem op1056_last_pair_square_criterion_from_schedule (n s u : ℕ) (a : Fin (n+2) → ℕ)
    (hn : 1 ≤ n) (pos : 1 ≤ s)
    (lo : ∀ i : Fin n,2 ≤ a i.castSucc.castSucc) (mono : Monotone (fun i : Fin n => a i.castSucc.castSucc))
    (first : a (Fin.last n).castSucc=(∑ i : Fin n,(a i.castSucc.castSucc-1))+s)
    (last : a (Fin.last (n+1))=(∑ i : Fin n,(a i.castSucc.castSucc-1))+u)
    (room : a (Fin.last n).castSucc ≤ u)
    (supply : s*u ≤ (∑ k : Fin n,∑ i∈Finset.Iio k,(a i.castSucc.castSucc-1)*min s (a k.castSucc.castSucc-1)) →
      ∃ f : Fin s × Fin u → WCPSchedule.Edge n,WCPSchedule.valid (fun i : Fin n => a i.castSucc.castSucc-1) f) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) ↔
      (∑ k : Fin n,∑ i∈Finset.Iio k,(a i.castSucc.castSucc-1)*min s (a k.castSucc.castSucc-1)) < s*u := by
  constructor
  · intro wc; by_contra! bad
    obtain ⟨f,ok⟩ := supply bad
    exact op1056_square_obstruction_of_rectangle n s u a hn pos lo first last room f ok wc
  · intro excess; exact op1056_square_well_covered_of_rectangle_excess n s u a first.ge last.ge excess
