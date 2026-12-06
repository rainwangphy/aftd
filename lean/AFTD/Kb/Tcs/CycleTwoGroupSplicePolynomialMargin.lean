import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGroupBalancedShortCycleMarginCases
import AFTD.Kb.Tcs.CycleGroupBalancedIntermediateCycleMarginCases
import AFTD.Kb.Tcs.CycleGroupBalancedLongCycleMarginCases
import AFTD.Kb.Tcs.CycleGroupDominantShortCycleMarginCases
import AFTD.Kb.Tcs.CycleGroupDominantSparseMarginCases
import AFTD.Kb.Tcs.CycleGroupDominantDenseMarginCases
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope

/-!
# cycle_two_group_splice_polynomial_margin

Topic: graphs   Node: 7fffd15f0a30

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

Outside the box g≤9 and b≤24, the explicit two-group lower estimate strictly exceeds the resistance-energy cap for all positive arm lengths in nondecreasing order.
-/

open CycleGroupPoly

namespace CycleGroupCertificate

def test (balanced triangle : Bool) (g a b : ℕ) : Prop :=
  let sparse := decide (g ≤ b)
  let n : ℚ := if g ≤ b-a then g else (b:ℚ)-a
  let N : ℚ := if g ≤ b then g else b
  let h : ℚ := if g ≤ b then 1 else (g:ℚ)+a-b
  let u : ℚ := if g ≤ b then a else if g ≤ a+b then (a:ℚ)+b-g else 0
  let d : ℚ := if g ≤ b-a then (b:ℚ)-a-g else 0
  positive balanced triangle sparse g a b n N h u d

theorem flag_irrel (g a b : ℕ) (q : Bool) : test true q g a b ↔ test true false g a b := by
  cases q <;> rfl

end CycleGroupCertificate

open CycleGroupPoly
namespace CycleGroupCertificate

def threshold (balanced triangle : Bool) (g a b : ℚ) : ℚ :=
  if balanced then energy g a b
  else (g^2-(if triangle then 1 else 0))*(3*g+2*(a+b))*a*(2*b+a-1)/(8*g)

def best (sparse : Bool) (g a b n N h u d : ℚ) : ℚ :=
  let W := max (mixed3 sparse false g a b h d) (mixed3 sparse true g a b h d)
  let z := min ((a+b)*g) (4*u*(g+b-a))
  (2*g*(h*path3 g a b n N+W)+h*(u+1)*(g^2-1)*z)/(6*g*h)

theorem key (balanced tri sparse : Bool) (g a b n N h u d : ℚ)
    (hg : 0<g) (hab : 0≤a+b) (hh : 0<h)
    (hp : positive balanced tri sparse g a b n N h u d) :
    threshold balanced tri g a b < best sparse g a b n N h u d := by
  let K := 3*g+(a+b)
  have hK : 0<K := by dsimp [K]; linarith
  let z := min ((a+b)*g) (4*u*(g+b-a))
  have take (al sh : Bool) (hz : (if sh then 4*u*(g+b-a) else (a+b)*g)=z)
      (pos : 0 < difference balanced tri sparse al sh g a b n N h u d) :
      threshold balanced tri g a b < best sparse g a b n N h u d := by
    let num := numerator sparse al sh g a b n N h u d
    have eqn : difference balanced tri sparse al sh g a b n N h u d =
        (24*g*h*(if balanced then K else 1))*(num/(6*g*h)-threshold balanced tri g a b) := by
      unfold difference threshold energy
      dsimp only [num,K]
      have hn : 3*g+(a+b)≠0 := hK.ne'
      cases balanced <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        field_simp [hg.ne',hh.ne',hn] <;> ring
    have den : 0<24*g*h*(if balanced then K else 1) := by
      cases balanced <;> simp only [Bool.false_eq_true,if_false,if_true] <;> positivity
    rw [eqn] at pos
    have hhnum := sub_pos.mp (pos_of_mul_pos_right pos den.le)
    apply lt_of_lt_of_le hhnum
    apply div_le_div_of_nonneg_right _ (by positivity)
    have m : mixed3 sparse al g a b h d ≤
        max (mixed3 sparse false g a b h d) (mixed3 sparse true g a b h d) := by
      cases al
      · exact le_max_left .. 
      · exact le_max_right ..
    dsimp only [num,numerator]
    rw [hz]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) m) (by positivity : 0≤2*g)) (le_refl _)
  rcases le_total ((a+b)*g) (4*u*(g+b-a)) with hs|hs
  · have hz : (a+b)*g=z := (min_eq_left hs).symm
    rcases hp.1 with p|p
    · exact take false false hz p
    · exact take true false hz p
  · have hz : 4*u*(g+b-a)=z := (min_eq_right hs).symm
    rcases hp.2 with p|p
    · exact take false true hz p
    · exact take true true hz p

theorem radius_upper (g : ℕ) : 4*((g*g/4:ℕ):ℚ) ≤ (g:ℚ)^2 := by
  have h := Nat.div_mul_le_self (g*g) 4
  have h' : ((g*g/4:ℕ):ℚ)*4 ≤ (g:ℚ)*g := by exact_mod_cast h
  linarith only [h']

theorem cap_le (g a b : ℕ) (hg : 3 ≤ g) (ha : 1 ≤ a) (tri : Bool) (ht : tri=true → g=3) :
    cap g a b ≤ threshold (decide (b≤2*a)) tri g a b := by
  by_cases hb : b≤2*a
  · simp [cap,threshold,hb]
  · simp only [cap,if_neg hb,decide_eq_false hb,threshold,Bool.false_eq_true,if_false]
    apply le_trans (min_le_right ..)
    have hgr : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
    have hr : 4*((g*g/4:ℕ):ℚ) ≤ (g:ℚ)^2-(if tri then 1 else 0) := by
      cases tri
      · simpa using radius_upper g
      · specialize ht rfl; subst g; norm_num
    have hcoef : 0≤(3*(g:ℚ)+2*((a:ℚ)+b))*a*(2*(b:ℚ)+a-1) := by
      have ha' : (1:ℚ)≤a := by exact_mod_cast ha
      apply mul_nonneg (by positivity)
      linarith only [ha',Nat.cast_nonneg (α:=ℚ) b]
    have hh := mul_le_mul_of_nonneg_left hr hcoef
    unfold diameter
    apply (div_le_div_iff₀ hgr (show 0<8*(g:ℚ) by positivity)).2
    have ph := mul_le_mul_of_nonneg_left hh hgr.le
    linarith only [ph]

end CycleGroupCertificate

open CycleGroupPoly
namespace CycleGroupCertificate
theorem balanced (x y g : ℕ) (hg : 3 ≤ g) (ha : 1 ≤ ((x+y):ℕ)) :
    (g ≤ 9 ∧ (2*x+y) ≤ 24) ∨ test true false g (x+y) (2*x+y) := by
  by_cases h0 : g ≤ (x)
  · let z := g
    have hz : g=z := rfl
    have hzr : (g:ℚ)=(z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : g ≤ (2*x+y)-(x+y) := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ (x+y)+(2*x+y) := by omega
    have hh := cycle_group_balanced_short_cycle_margin_cases.1 w y z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    simp only [test,if_pos hf,if_pos hs,if_pos hn,decide_eq_true hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h1 : g ≤ (x+x)
  · let z := g-(x)
    have hz : g=(x)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x)+z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-(x+y) := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ (x+y)+(2*x+y) := by omega
    have hh := cycle_group_balanced_short_cycle_margin_cases.2 w y z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    simp only [test,if_neg hf,if_pos hs,if_pos hn,decide_eq_true hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h2 : g ≤ (x+x+y)
  · let z := g-(x+x)
    have hz : g=(x+x)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x+x)+z:ℚ) := by exact_mod_cast hz
    let w := y-z
    have hw : y=w+z := by dsimp [w,z]; omega
    have hwr : (y:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-(x+y) := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ (x+y)+(2*x+y) := by omega
    have hh := cycle_group_balanced_intermediate_cycle_margin_cases.1 x w z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    simp only [test,if_neg hf,if_pos hs,if_pos hn,decide_eq_true hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h3 : g ≤ (x+x+y+x)
  · let z := g-(x+x+y)
    have hz : g=(x+x+y)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x+x+y)+z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-(x+y) := by omega
    have hs : ¬ g ≤ (2*x+y) := by omega
    have hn : g ≤ (x+y)+(2*x+y) := by omega
    have hh := cycle_group_balanced_intermediate_cycle_margin_cases.2 w y z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    simp only [test,if_neg hf,if_neg hs,if_pos hn,decide_eq_false hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h4 : g ≤ (x+x+y+x+y)
  · let z := g-(x+x+y+x)
    have hz : g=(x+x+y+x)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x+x+y+x)+z:ℚ) := by exact_mod_cast hz
    let w := y-z
    have hw : y=w+z := by dsimp [w,z]; omega
    have hwr : (y:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-(x+y) := by omega
    have hs : ¬ g ≤ (2*x+y) := by omega
    have hn : g ≤ (x+y)+(2*x+y) := by omega
    have hh := cycle_group_balanced_long_cycle_margin_cases.1 x w z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    simp only [test,if_neg hf,if_neg hs,if_pos hn,decide_eq_false hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  let z := g-(x+x+y+x+y)
  have hz : g=(x+x+y+x+y)+z := by dsimp [z]; omega
  have hzr : (g:ℚ)=((x+x+y+x+y)+z:ℚ) := by exact_mod_cast hz
  have hf : ¬ g ≤ (2*x+y)-(x+y) := by omega
  have hs : ¬ g ≤ (2*x+y) := by omega
  have hn : ¬ g ≤ (x+y)+(2*x+y) := by omega
  have hh := cycle_group_balanced_long_cycle_margin_cases.2 x y z (by omega) (by omega)
  rcases hh with h|h
  · left; omega
  right
  simp only [test,if_neg hf,if_neg hs,if_neg hn,decide_eq_false hs]
  convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr]
end CycleGroupCertificate

open CycleGroupPoly
namespace CycleGroupCertificate
theorem dominant (x y g : ℕ) (hg : 3 ≤ g) (ha : 1 ≤ x) :
    (g ≤ 9 ∧ (2*x+y) ≤ 24) ∨ ∃ q : Bool, (q=true → g=3) ∧ test false q g x (2*x+y) := by
  by_cases h0 : g ≤ (x)
  · let z := g
    have hz : g=z := rfl
    have hzr : (g:ℚ)=(z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : g ≤ (2*x+y)-x := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ x+(2*x+y) := by omega
    by_cases ht : g=3
    · have hh := cycle_group_dominant_short_cycle_margin_cases.1 w y (by omega) (by omega)
      rcases hh with h|h
      · left; omega
      right
      refine ⟨true,fun _ => ht,?_⟩
      have htR : (g:ℚ)=3 := by exact_mod_cast ht
      simp only [test,if_pos hf,if_pos hs,if_pos hn,decide_eq_true hs]
      convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr,htR]
    · have hh := cycle_group_dominant_short_cycle_margin_cases.2 w y z (by omega) (by omega) (by omega)
      rcases hh with h|h
      · left; omega
      right
      refine ⟨false,by simp,?_⟩
      simp only [test,if_pos hf,if_pos hs,if_pos hn,decide_eq_true hs]
      convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h1 : g ≤ (x+y)
  · let z := g-(x)
    have hz : g=(x)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x)+z:ℚ) := by exact_mod_cast hz
    let w := y-z
    have hw : y=w+z := by dsimp [w,z]; omega
    have hwr : (y:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : g ≤ (2*x+y)-x := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ x+(2*x+y) := by omega
    have hh := cycle_group_dominant_sparse_margin_cases.1 x w z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    refine ⟨false,by simp,?_⟩
    simp only [test,if_pos hf,if_pos hs,if_pos hn,decide_eq_true hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h2 : g ≤ (x+y+x)
  · let z := g-(x+y)
    have hz : g=(x+y)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x+y)+z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-x := by omega
    have hs : g ≤ (2*x+y) := by omega
    have hn : g ≤ x+(2*x+y) := by omega
    have hh := cycle_group_dominant_sparse_margin_cases.2 w y z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    refine ⟨false,by simp,?_⟩
    simp only [test,if_neg hf,if_pos hs,if_pos hn,decide_eq_true hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  by_cases h3 : g ≤ (x+y+x+x)
  · let z := g-(x+y+x)
    have hz : g=(x+y+x)+z := by dsimp [z]; omega
    have hzr : (g:ℚ)=((x+y+x)+z:ℚ) := by exact_mod_cast hz
    let w := x-z
    have hw : x=w+z := by dsimp [w,z]; omega
    have hwr : (x:ℚ)=(w:ℚ)+z := by exact_mod_cast hw
    have hf : ¬ g ≤ (2*x+y)-x := by omega
    have hs : ¬ g ≤ (2*x+y) := by omega
    have hn : g ≤ x+(2*x+y) := by omega
    have hh := cycle_group_dominant_dense_margin_cases.1 w y z (by omega) (by omega)
    rcases hh with h|h
    · left; omega
    right
    refine ⟨false,by simp,?_⟩
    simp only [test,if_neg hf,if_neg hs,if_pos hn,decide_eq_false hs]
    convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr,hwr]
  let z := g-(x+y+x+x)
  have hz : g=(x+y+x+x)+z := by dsimp [z]; omega
  have hzr : (g:ℚ)=((x+y+x+x)+z:ℚ) := by exact_mod_cast hz
  have hf : ¬ g ≤ (2*x+y)-x := by omega
  have hs : ¬ g ≤ (2*x+y) := by omega
  have hn : ¬ g ≤ x+(2*x+y) := by omega
  have hh := cycle_group_dominant_dense_margin_cases.2 x y z (by omega) (by omega)
  rcases hh with h|h
  · left; omega
  right
  refine ⟨false,by simp,?_⟩
  simp only [test,if_neg hf,if_neg hs,if_neg hn,decide_eq_false hs]
  convert h using 1 <;> congr 1 <;> push_cast at * <;> first | rfl | omega | linarith only [hzr]
end CycleGroupCertificate

open CycleGroupPoly
namespace CycleGroupCertificate
theorem of_test (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b)
    (q : Bool) (hq : q=true → g=3) (hp : test (decide (b≤2*a)) q g a b) :
    cap g a b < lower g a b := by
  have hn : ((min g (b-a):ℕ):ℚ) = if g≤b-a then (g:ℚ) else (b:ℚ)-a := by
    split_ifs with h
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega),Nat.cast_sub hab]
  have hN : ((min g b:ℕ):ℚ) = if g≤b then (g:ℚ) else b := by
    split_ifs with h
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
  have hu : ((a+b-g:ℕ):ℚ) = if g≤a+b then (a:ℚ)+b-g else 0 := by
    split_ifs with h
    · rw [Nat.cast_sub h,Nat.cast_add]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  have hd : ((b-a-g:ℕ):ℚ) = if g≤b-a then (b:ℚ)-a-g else 0 := by
    split_ifs with h
    · rw [Nat.cast_sub h,Nat.cast_sub hab]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
  have hh : 0<(if g≤b then (1:ℚ) else (g:ℚ)+a-b) := by
    split_ifs with h
    · norm_num
    · have h' : (b:ℚ) < g := by exact_mod_cast (show b<g by omega)
      linarith only [h',Nat.cast_nonneg (α:=ℚ) a]
  have e := key _ _ _ (g:ℚ) a b _ _ _ _ _ (by exact_mod_cast (show 0<g by omega))
    (by positivity) hh hp
  apply lt_of_le_of_lt (cap_le g a b hg ha q hq)
  unfold lower
  rw [hn,hN,hu,hd]
  exact e
end CycleGroupCertificate

theorem cycle_two_group_splice_polynomial_margin (g a b : ℕ) (hg : 3 ≤ g) (ha : 1 ≤ a) (hab : a ≤ b) :
    (g ≤ 9 ∧ b ≤ 24) ∨ CycleGroupPoly.cap g a b < CycleGroupPoly.lower g a b := by
  by_cases h : b≤2*a
  · let x := b-a
    let y := 2*a-b
    have hA : x+y=a := by dsimp [x,y]; omega
    have hB : 2*x+y=b := by dsimp [x,y]; omega
    have H := CycleGroupCertificate.balanced x y g hg (by omega)
    rw [hA,hB] at H
    rcases H with H|H
    · exact Or.inl H
    · right; apply CycleGroupCertificate.of_test g a b hg ha hab false (by simp)
      simpa only [decide_eq_true h] using H
  · let y := b-2*a
    have hB : 2*a+y=b := by dsimp [y]; omega
    have H := CycleGroupCertificate.dominant a y g hg ha
    rw [hB] at H
    rcases H with H|⟨q,hq,H⟩
    · exact Or.inl H
    · right; apply CycleGroupCertificate.of_test g a b hg ha hab q hq
      simpa only [decide_eq_false h] using H
