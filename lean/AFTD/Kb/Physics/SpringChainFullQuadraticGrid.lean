import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.V

/-!
# spring_chain_full_quadratic_grid

Topic: classical_mechanics   Node: 6b9187a42ecb

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Sort the eigenbasis and use sign symmetry for the zero center. In the telescoping gap identity the endpoint constant equals the length parameter, so every gap is exactly two by the positive prefix overlap.

For L≥1 there is a tridiagonal system on 0 through 2L with positive inner bonds and bond squares i(2L+1−i) including the zero exterior bonds. For every integer j from zero through L it has an eigenmode normalized at site zero for eigenvalue 2j.
-/

open Finset CradleSegment
set_option maxHeartbeats 2200000
namespace CradleInterior

lemma sorted {n : ℕ} {b : Seq} (c : Chain (2*n) b) :
    ∃ u : Fin (n+1) → ℝ, u 0=0 ∧ (∀ j, ∃ w, mode (2*n) b (u j) w) ∧
      ∀ i : Fin n, 0 ≤ u i.castSucc ∧ u i.castSucc < u i.succ ∧
        (∀ v, 0 ≤ form (2*n) b (u i.castSucc) (u i.succ) v) ∧
        strict (2*n) b (u i.castSucc) (u i.succ) := by
  classical
  obtain ⟨V,f⟩ := spring_chain_segment_forms c
  let s := Finset.univ.image V.L
  have h : s.card = 2*n+1 := by
    rw [show s = Finset.univ.image V.L from rfl,
      Finset.card_image_of_injective _ (CradleSegment.simple c V)]
    simp [CradleSegment.Idx]
  let L := s.orderEmbOfFin h
  have mem (i) : ∃ j, V.L j = L i := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem h i)
    exact ⟨j,e⟩
  have ref : (fun i : Fin (2*n+1) => -L i.rev) = L := by
    refine Finset.orderEmbOfFin_unique h ?_ ?_
    · intro i
      obtain ⟨j,t⟩ := mem i.rev
      obtain ⟨k,a⟩ := CradleSegment.reflected c V j
      rw [t] at a
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,a⟩
    exact fun i j lt => neg_lt_neg (L.strictMono (Fin.rev_lt_rev.mpr lt))
  let u := fun i : Fin (n+1) => L (CradleSegment.mid i)
  have e (i) : ∃ w, CradleSegment.mode (2*n) b (u i) w := by
    obtain ⟨j,t⟩ := mem (CradleSegment.mid i)
    unfold u;rw [←t];exact CradleSegment.normalize c V j
  have z : u 0=0 := by
    have t := congrFun ref (CradleSegment.mid (0 : Fin (n+1)))
    have a : (CradleSegment.mid (0 : Fin (n+1))).rev = CradleSegment.mid (0 : Fin (n+1)) := by
      ext; simp [CradleSegment.mid,Fin.val_rev];omega
    change -L (CradleSegment.mid (0 : Fin (n+1))).rev = u 0 at t
    rw [a] at t
    change -u 0 = u 0 at t
    linarith
  refine ⟨u,z,e,?_⟩
  intro i
  have p : 0 ≤ u i.castSucc := by
    rw [←z];apply L.monotone; apply Fin.le_def.mpr; simp [CradleSegment.mid]
  have l : u i.castSucc < u i.succ := by
    apply L.strictMono;apply Fin.lt_def.mpr;simp [CradleSegment.mid]
  have a (j) : 0 ≤ (V.L j-u i.castSucc)*(V.L j-u i.succ) := by
    have r : V.L j ∈ Set.range L := by
      rw [show Set.range L = _ from s.range_orderEmbOfFin h]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨k,t⟩ := r
    rw [←t]
    rcases le_or_gt k (CradleSegment.mid i.castSucc) with o|o
    · have v : L k ≤ u i.castSucc := L.monotone o
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have w : CradleSegment.mid i.succ ≤ k := by
        change n+i.val+1 ≤ k.val
        change n+i.val < k.val at o
        exact o
      have v : u i.succ ≤ L k := L.monotone w
      exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨q,t⟩ := f _ _ a
  exact ⟨p,l,q,t⟩

end CradleInterior

theorem spring_chain_full_quadratic_grid (L : ℕ) (p : 1 ≤ L) :
    ∃ b : ℕ → ℝ, CradleSegment.Chain (2*L) b ∧
      (∀ i : ℕ, i ≤ 2*L+1 → b i^2=(i:ℝ)*(2*L+1-i)) ∧
      ∀ j : ℕ, j ≤ L → ∃ w, CradleSegment.mode (2*L) b (2*(j:ℝ)) w := by
  let b := fun i : ℕ => Real.sqrt ((i:ℝ)*(2*L+1-i))
  have c : Chain (2*L) b := by
    refine ⟨by simp [b],by simp [b],?_⟩
    intro i hi hi'
    have q : (i:ℝ) ≤ 2*L := by exact_mod_cast hi'
    exact Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
  have law (i : ℕ) (hi : i ≤ 2*L+1) : b i^2=(i:ℝ)*(2*L+1-i) := by
    have h : (i:ℝ) ≤ 2*L+1 := by exact_mod_cast hi
    exact Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  obtain ⟨u,z,m,t⟩ := CradleInterior.sorted c
  have gap (i : Fin L) : u i.succ-u i.castSucc=2 := by
    obtain ⟨_,lt,_,s⟩ := t i
    obtain ⟨v,x⟩ := m i.castSucc
    obtain ⟨w,y⟩ := m i.succ
    have h := CradleSegment.telesc c.z x y (C:=((2*L:ℕ):ℝ))
      (by intro i l r;rw [law _ (by omega),law _ (by omega)];push_cast;ring)
      (by rw [law 1 (by omega)];push_cast;ring) (2*L) (by omega) le_rfl
    have r : S v w (2*L+1)=0 := by
      have q := wr c.z x y (2*L+1) le_rfl
      rw [W,c.e,zero_mul] at q
      exact (mul_eq_zero.mp q.symm).resolve_left (sub_pos.mpr lt).ne'
    have j : J b v w (2*L)=0 := by simp [J,c.e]
    rw [j,law _ (by omega)] at h
    rw [sn] at r
    push_cast at h
    have zero : ((u i.succ-u i.castSucc)^2-4)*(∑ l ∈ range (2*L),S v w (l+1))=0 := by
      rw [h]
      linear_combination -4*(L:ℝ)*r
    have ps : 0 < ∑ l ∈ range (2*L), S v w (l+1) :=
      sum_pos (fun a ha => positive_sum c.z x y lt s _ (by omega) (mem_range.mp ha))
        ⟨0,mem_range.mpr (by omega)⟩
    have sq := (mul_eq_zero.mp zero).resolve_right ps.ne'
    nlinarith
  have exactGrid (j : Fin (L+1)) : u j=2*(j.val:ℝ) := by
    induction j using Fin.induction with
    | zero => simp [z]
    | succ i ih =>
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      rw [Fin.val_castSucc] at ih
      linarith only [gap i,ih]
  refine ⟨b,c,law,fun i hi => ?_⟩
  let j : Fin (L+1) := ⟨i,by omega⟩
  rw [show 2*(i:ℝ)=u j by exact (exactGrid j).symm]
  exact m j
