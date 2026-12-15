import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticGapUpper
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# spring_chain_quadratic_segment_spectrum

Topic: classical_mechanics   Node: d88c20128a7a

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

For n≥1 and B≥2, take the (2n+1)-site zero-diagonal tridiagonal matrix with positive bonds satisfying bᵢ²=(nB)²−(i−n)(i−n−1). There exist n+1 eigenvalues starting at zero with all consecutive gaps in [2,200000B] and modes normalized at the left endpoint.
-/

namespace CradleSegment
open Finset
noncomputable section
variable {n N : ℕ} {b : Seq}

theorem vanish_l (c : Chain N b) (u : Seq) (x : ℝ) (e : ∀ i, i ≤ N → act b u i=x*u i)
    (z : u 0=0) (i) (l : i ≤ N) : u i=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact z
    | succ j =>
      have r := e j (by omega)
      rw [act,ih (j-1) (by omega) (by omega),ih j (by omega) (by omega),mul_zero,mul_zero,zero_add] at r
      exact (mul_eq_zero.mp r).resolve_left (c.p _ (by omega) l).ne'

theorem start (c : Chain N b) (V : Frame N b) (j : Idx N) : V.U j 0 ≠ 0 := by
  intro z
  have e (i : Idx N) : V.U j i.val = 0 := vanish_l c _ _ (V.eig j) z i.val (by omega)
  have k := V.cols j j
  simp [e] at k

theorem simple (c : Chain N b) (V : Frame N b) : Function.Injective V.L := by
  intro i j g
  by_contra ne
  let z := fun t => V.U i t * V.U j 0 - V.U j t * V.U i 0
  have e (t) (ht : t ≤ N) : act b z t = V.L i*z t := by
    have a := V.eig i t ht
    have d := V.eig j t ht
    rw [←g] at d
    unfold act at a d
    unfold act z
    linear_combination V.U j 0*a - V.U i 0*d
  have r (t : Idx N) : V.U i t.val*V.U j 0 = V.U j t.val*V.U i 0 :=
    sub_eq_zero.mp (vanish_l c z _ e (by simp [z,mul_comm]) t.val (by omega))
  have f : (∑ t : Idx N, V.U i t.val * V.U i t.val)*V.U j 0 =
      (∑ t : Idx N, V.U i t.val * V.U j t.val)*V.U i 0 := by
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_assoc,r,mul_assoc]
  rw [V.cols,V.cols,if_neg ne,if_pos rfl,one_mul,zero_mul] at f
  exact start c V j f

theorem normalize (c : Chain N b) (V : Frame N b) (j : Idx N) :
    ∃ u : Seq, mode N b (V.L j) u := by
  refine ⟨fun t => V.U j t/V.U j 0,div_self (start c V j),?_⟩
  intro i l
  unfold act
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,←act,V.eig j i l,mul_div_assoc]

theorem reflected (c : Chain N b) (V : Frame N b) (j) : ∃ k, V.L k = -V.L j := by
  obtain ⟨u,a,d⟩ := normalize c V j
  let w := fun i => (-1:ℝ)^i * u i
  have t (i) (l : i ≤ N) : act b w i = -V.L j*w i := by
    have e := d i l
    unfold act at e
    cases i with
    | zero =>
      simp only [act,w,c.z,zero_mul,zero_add,pow_zero,pow_one] at *
      linarith
    | succ i =>
      unfold act w
      rw [Nat.add_sub_cancel,pow_succ _ (i+1),pow_succ]
      rw [Nat.add_sub_cancel] at e
      linear_combination (-1:ℝ)^i*e
  by_contra! no
  have s (k) : T V w k = 0 := by
    have r : T V (act b w) k = -V.L j*T V w k := by
      unfold T;rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [t _ (by omega)];ring
    rw [proj c] at r
    exact (mul_eq_zero.mp (show (V.L k - -V.L j)*T V w k=0 by linarith)).resolve_left
      (sub_ne_zero.mpr (no k))
  have m := recon V w 0 (by omega)
  simp [s,w,a] at m

theorem upper {B : ℝ} (pb : 1 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    {x : ℝ} {u : Seq} (m : mode (2*n) b x u) : x ≤ 2*n*B := by
  let T := range (2*n+1)
  obtain ⟨i,hi,hm⟩ := exists_max_image T (fun j => |u j|) ⟨0,by simp [T]⟩
  have r : i ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hi)
  have p := hm 0 (by simp [T])
  rw [m.1,abs_one] at p
  have bp : 0 ≤ B := by linarith
  have a (k j : ℕ) (l : k ≤ 2*n+1) (s : k=2*n+1 ∨ j ≤ 2*n) :
      |b k*u j| ≤ n*B*|u i| := by
    by_cases o : k=0
    · rw [o,c.z,zero_mul,abs_zero];positivity
    by_cases y : k=2*n+1
    · rw [y,c.e,zero_mul,abs_zero];positivity
    have w : 0 ≤ ((k:ℝ)-n)*((k:ℝ)-n-1) := by
      rcases le_or_gt k n with h|h
      · have v : (k:ℝ) ≤ n := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have v : (n:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact mul_nonneg (by linarith) (by linarith)
    have q : |b k| ≤ (n:ℝ)*B := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,g k (by omega) (by omega)]
      linarith
    rw [abs_mul]
    exact mul_le_mul q (hm j (mem_range.mpr (by omega))) (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < |u i|)
  have e := congrArg abs (m.2 i r)
  rw [act,abs_mul] at e
  linarith only [e,abs_add_le (b i*u (i-1)) (b (i+1)*u (i+1)),
    a i (i-1) (by omega) (by omega),a (i+1) (i+1) (by omega) (by omega),
    mul_le_mul_of_nonneg_right (le_abs_self x) (abs_nonneg (u i))]

def mid (i : Idx n) : Idx (2*n) := ⟨n+i.val,by omega⟩

theorem lower {B : ℝ} (pn : 1 ≤ n) (pb : 2 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    {x y : ℝ} {u v : Seq} (eu : mode (2*n) b x u) (ev : mode (2*n) b y v)
    (l : x < y) (s : strict (2*n) b x y) : 2 ≤ y-x := by
  let C := ((n:ℝ)*B)^2-(n:ℝ)*((n:ℝ)-1)
  have t : 1 ≤ (n:ℝ) := by exact_mod_cast pn
  refine spring_chain_quadratic_gap_lower (C:=C) (by omega) c.z c.e ?_ ?_ ?_ ?_ eu ev l s
  · unfold C;push_cast
    have a : (n:ℝ)*2 ≤ (n:ℝ)*B := by nlinarith
    nlinarith
  · intro i p q
    rw [g (i+1) (by omega) (by omega),g i p q.le]
    push_cast;ring
  · rw [g 1 (by omega) (by omega)]
    unfold C;push_cast;ring
  · rw [g (2*n) (by omega) le_rfl]
    unfold C;push_cast;ring
end
end CradleSegment

theorem spring_chain_quadratic_segment_spectrum {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 2 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) :
    ∃ u : Fin (n+1) → ℝ, u 0=0 ∧ (∀ j, ∃ w, CradleSegment.mode (2*n) b (u j) w) ∧
      ∀ i : Fin n, 2 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ 200000*B := by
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
  obtain ⟨v,x⟩ := e i.castSucc
  obtain ⟨w,y⟩ := e i.succ
  exact ⟨CradleSegment.lower pn pb c g x y l t,
    spring_chain_quadratic_gap_upper (by linarith) p (CradleSegment.upper (by linarith) c g y) g q⟩
