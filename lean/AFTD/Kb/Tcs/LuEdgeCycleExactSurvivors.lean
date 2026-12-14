import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuShiftSurvivalIff
import AFTD.Kb.Tcs.LuShiftRunStable
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuGirthFactorCriterion
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.G

/-!
# lu_edge_cycle_exact_survivors

Topic: graphs   Node: 3059f4dfdae1

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the fixed-edge counting question in https://doi.org/10.3390/axioms15080626, Problem 1, the half-word criteria in arXiv:2611.16470, and AFTD’s lu_edge_cycle_state_bounds. The count is for the proposed length even if the girth is larger.

Let F be a finite field (F : Type) with (2 : F) ≠ 0. Take natural numbers k,n with k ≥ 2 and either k+4=2*n or k+5=2*n. Suppose also that k+4=2*n or n is odd. For any vertices x,y in LUWalk.V F k with (lazebnik_ustimenko_lambda_graph F k).Adj x y, the number simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) equals (Nat.card F − 1) times lu_pooled_survivor_count F n (n−3).
-/

namespace LUGap
open LUCurve LUShift Polynomial
variable {F : Type} [Field F] {n : ℕ} {K : F} {A B P : F[X]}

lemma straight_free (hs : LUFrac.Straight (n+1) A B) :
    LUShift.Free B (A%B) n := by
  induction n generalizing A B with
  | zero =>
    intro a b e f g hf hg _
    rw [show a=0 by omega] at hf
    rw [show b=0 by omega] at hg
    exact ⟨hf.zero,hg.zero⟩
  | succ n ih =>
    obtain ⟨_,_,hs'⟩ := hs
    have hp : A%B ≠ 0 := hs'.1
    have deg : B.degree = ↑(n+1) := by
      obtain ⟨w,z,l,h,hz,hw,_⟩ := (lu_linear_fraction ..).mp hs'
      rw [←hw,(LUFrac.size w h z hz).1,l]
    have dp : (A%B).degree ≤ ↑n := by
      have lt : (A%B).degree < B.degree := EuclideanDomain.mod_lt A (show B ≠ 0 by
        intro e;rw [e,degree_zero] at deg;exact WithBot.coe_ne_bot deg.symm)
      rw [deg,degree_eq_natDegree hp] at lt
      rw [degree_eq_natDegree hp]
      exact_mod_cast (show (A%B).natDegree ≤ n by
        have : (A%B).natDegree < n+1 := by exact_mod_cast lt
        omega)
    intro a b he f g hf hg hd
    cases b with
    | zero =>
      obtain rfl := hg.zero
      rw [mul_zero,sub_zero] at hd
      refine ⟨?_,rfl⟩
      by_contra ne
      have d := degree_le_of_dvd hd ne
      rw [deg,←he,Nat.add_zero] at d
      exact (not_le.mpr ((degree_lt_iff_coeff_zero f a).mpr hf)) d
    | succ b =>
      obtain ⟨r,er⟩ := hd
      have hr : Low r b := by
        by_cases z : r=0
        · intro i hi; simp [z]
        apply LUShift.quotient_bound deg z er.symm
        apply lt_of_le_of_lt (degree_sub_le ..) (max_lt _ _)
        · exact ((degree_lt_iff_coeff_zero f a).mpr hf).trans_le (by exact_mod_cast (show a ≤ n+1+b by omega))
        rw [degree_mul]
        apply lt_of_le_of_lt (add_le_add_left dp _)
        have h' : (↑n : WithBot ℕ) + g.degree < ↑n + ↑(b+1) := WithBot.add_lt_add_left WithBot.coe_ne_bot
          ((degree_lt_iff_coeff_zero g (b+1)).mpr hg)
        rwa [←Nat.cast_add,show n+(b+1)=n+1+b by omega] at h'
      have rel : A%B ∣ f-B%(A%B)*r := by
        refine ⟨g+B/(A%B)*r,?_⟩
        linear_combination er - r * (EuclideanDomain.div_add_mod B (A%B))
      obtain ⟨ef,ez⟩ := ih hs' a b (by omega) f r hf hr rel
      rw [ef,ez,mul_zero,zero_sub,neg_eq_zero] at er
      exact ⟨ef,(mul_eq_zero.mp er).resolve_left hp⟩

lemma safe_iff (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) (hk : K ≠ 0)
    (h : State n K B P) (hb : B.natDegree=n-1) :
    (∀ i ≤ n-3, ((shift n K)^[i] (B,P)).1.natDegree=n-1) ↔ LUShift.Free B P (n-1) := by
  constructor
  · intro run a b ab
    exact part hk a b ab (by omega) h (fun i _ => lu_shift_run_stable h2 hn hk h run i)
  · intro hf
    apply (lu_shift_survival_iff h2 hn hk h hb (show n-3 ≤ n-2 by omega)).mpr
    rintro ⟨f,g,ne,_,rel,df,dg⟩
    exact ne (hf (n-2-g.natDegree) (g.natDegree+1) (by omega) f g
      (low_of_deg (by omega)) (low_of_deg (by omega)) rel).1

end LUGap

namespace LUGap
open LUEdge Polynomial Finset Classical LUShift
variable {F : Type} [Field F] [Fintype F] {n j : ℕ} {K b : F} {B P : F[X]}

omit [Fintype F] in
lemma regular_of_link {w : List F} (hn : 3 ≤ n) (h : Link n w b B P) :
    regular n (B,P) := by
  have hz := inv_ne_zero (List.prod_ne_zero (fun e => h.nz 0 e rfl))
  let A := C w.prod⁻¹ * lu_transfer w 0 0
  have hs : LUFrac.Straight n A (C b*B) :=
    (lu_linear_fraction ..).mpr ⟨w,w.prod⁻¹,h.len,h.nz,hz,rfl,h.bot⟩
  have hs' := hs.scale 1 b⁻¹ one_ne_zero (inv_ne_zero h.bne)
  rw [map_one,one_mul,←mul_assoc,←map_mul,inv_mul_cancel₀ h.bne,map_one,one_mul] at hs'
  have hh : LUFrac.Straight (n-1+1) A B := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine ⟨natDegree_eq_of_degree_eq_some h.deg,?_⟩
  change LUShift.Free B P (n-1)
  rw [←h.rem]
  exact straight_free hh

lemma pure_eq (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    Nat.card {w : List F // Pure n w} = (Nat.card F-1)*(∑ K ∈ univ.erase (0:F), (safe n K).card) := by
  let U := box (safe (F:=F) n)
  let W := {w : List F // Pure n w}
  have hU : U.card = (Nat.card F-1)*(∑ K ∈ univ.erase (0:F), (safe n K).card) :=
    box_card (n:=n) _ (fun _ _ h => (mem_states h2).mp (mem_filter.mp h).1)
  have upper (w : W) : ∃ t : U, Link n w.val t.val.1 t.val.2.1 t.val.2.2 := by
    obtain ⟨b,K,B,P,hK,hs,h⟩ := of_pure hn w.property
    exact ⟨⟨(b,B,P),mem_product.mpr ⟨mem_erase.mpr ⟨h.bne,mem_univ _⟩,
      mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨hK,mem_univ _⟩,
        mem_filter.mpr ⟨(mem_states h2).mpr hs,regular_of_link hn h⟩⟩⟩⟩,h⟩
  choose f hf using upper
  have hi : Function.Injective f := by
    intro w u he
    have h := hf w
    rw [he] at h
    exact Subtype.ext (h.unique (hf u))
  refine le_antisymm ?_ (bridge h2 hn).1
  have hu : Nat.card U = U.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←hU,←hu]
  exact Nat.card_le_card_of_injective f hi

lemma pooled_eq (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    lu_pooled_survivor_count F n (n-3) = ∑ K ∈ univ.erase (0:F), (safe n K).card := by
  let T := fun K : F => ({K} : Finset F) ×ˢ safe n K
  let S := (univ.erase (0:F)).biUnion T
  have hc : S.card = ∑ K ∈ univ.erase (0:F), (safe n K).card := by
    unfold S
    rw [card_biUnion]
    · simp [T]
    intro K _ L _ ne
    exact disjoint_left.mpr (by rintro ⟨k,x⟩ hk hl; simp only [T,mem_product,mem_singleton] at hk hl;exact ne (hk.1.symm.trans hl.1))
  have hh : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←hc,←hh,lu_pooled_survivor_count]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨k,B,P⟩
  simp only [S,T,mem_biUnion,mem_erase,mem_univ,and_true,mem_product,mem_singleton,safe,
    mem_filter,mem_states h2,regular]
  constructor
  · rintro ⟨hk,h,hb,r⟩
    exact ⟨k,hk,rfl,h,hb,(safe_iff h2 hn hk h hb).mp r⟩
  · rintro ⟨k',hk,rfl,h,hb,hf⟩
    exact ⟨hk,h,hb,(safe_iff h2 hn hk h hb).mpr hf⟩
end LUGap

theorem lu_edge_cycle_exact_survivors {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n) (hb : k+4=2*n ∨ Odd n)
    {x y : LUWalk.V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*n) =
      (Nat.card F-1)*lu_pooled_survivor_count F n (n-3) := by
  let := Fintype.ofFinite F
  have hn : 3 ≤ n := by omega
  rw [lu_edge_cycle_half_word_count hk hkn hb a,LUGap.pooled_eq h2 hn]
  exact LUGap.pure_eq h2 hn
