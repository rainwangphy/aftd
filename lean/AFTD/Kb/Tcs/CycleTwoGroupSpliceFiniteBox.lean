import AFTD.Prelude
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.M

/-!
# cycle_two_group_splice_finite_box

Topic: graphs   Node: c5acbad5feb4

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

In the finite range of girths three through nine and positive arm lengths a ≤ b ≤ 24, either the closed lower estimate or the exact cycle splice gain strictly exceeds the global relocation cap.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
open Finset
namespace CycleInteger

def total (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  match n with
  | 0 => 0
  | n+1 => total n f+f n

theorem total_cast (n : ℕ) (f : ℕ → ℤ) : ((total n f:ℤ):ℚ)=∑ i ∈ range n,(f i:ℚ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,Int.cast_add,ih,sum_range_succ]

def coord (g t a i : ℕ) : ℤ := (i:ℤ)*(i-t)+(a:ℤ)*(t-a)+(g:ℤ)*|(i:ℤ)-a|
def idx (g a b : ℕ) : ℤ :=
  let t := a+b
  let f := coord g t 0
  let h := coord g t a
  let p := total (t+1) (fun j => total j (fun i => |f j-f i|-|h j-h i|))
  let mix := fun j : ℕ =>
    let z := (t:ℤ)*j*((g:ℤ)-j)
    if j=0 then 0 else (g:ℤ)*(g+t)*a*b+
      total (t+1) (fun i => |z-(g:ℤ)*f i|-|z-(g:ℤ)*h i|)
  (g:ℤ)*p+total g mix

theorem coord_cast (g t a i : ℕ) : ((coord g t a i:ℤ):ℚ)=SpliceLine.coord g t a i := by
  simp [coord,SpliceLine.coord,Int.cast_abs]

theorem idx_cast (g a b : ℕ) (hg : 0<g) : ((idx g a b:ℤ):ℚ)=(g:ℚ)*CycleGain.model g a b := by
  let t := a+b
  let Z (j : ℕ) : ℚ := ((a:ℚ)+b)*j*((g:ℚ)-j)
  have hg' : 0<(g:ℚ) := by exact_mod_cast hg
  have scaled (j i : ℕ) (h : ℕ) : |Z j-(g:ℚ)*SpliceLine.coord g t h i|=
      (g:ℚ)*|((a:ℚ)+b)*((j:ℚ)*((g:ℚ)-j)/g)-SpliceLine.coord g t h i| := by
    calc
      _ = |(g:ℚ)*(((a:ℚ)+b)*((j:ℚ)*((g:ℚ)-j)/g)-SpliceLine.coord g t h i)| := by
        congr 1;unfold Z t;push_cast;field_simp [hg'.ne'] <;> ring
      _ = _ := by rw [abs_mul,abs_of_pos hg']
  unfold idx CycleGain.model
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  conv_rhs => rw [mul_add]
  congr 1
  · simp only [hitting_splice_path_pair_gain,SpliceLine.pairs,total_cast,Int.cast_sub,Int.cast_abs,coord_cast]
  · rw [total_cast]
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl;intro j hj
    by_cases h0 : j=0
    · simp [h0,CycleGain.term]
    · simp only [if_neg h0,CycleGain.term,Int.cast_add,Int.cast_mul,Int.cast_natCast,total_cast,
        Int.cast_sub,Int.cast_abs,coord_cast,SpliceLine.mixed,Nat.cast_add]
      change (g:ℚ)*((g:ℚ)+((a:ℚ)+b))*a*b+
        (∑ i ∈ range (t+1),(|Z j-(g:ℚ)*SpliceLine.coord g t 0 i|-|Z j-(g:ℚ)*SpliceLine.coord g t a i|))=_
      simp_rw [scaled,←mul_sub]
      rw [←mul_sum]
      conv_rhs => rw [mul_add]
      congr 1 <;> ring

def wins (g a b : ℕ) : Bool :=
  let t : ℤ := (a:ℤ)+b
  let k : ℤ := 3*g+t
  let m := idx g a b
  decide (t^2*((g:ℤ)^2-1)*(2*k^2+t^2)<24*k*m) ||
    (decide (2*a<b) && decide ((k+t)*a*(2*(b:ℤ)+a-1)*(g*g/4:ℕ)<2*m))

theorem of_wins (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hw : wins g a b=true) :
    CycleGroupPoly.cap g a b < CycleGain.model g a b := by
  let T : ℚ := (a:ℚ)+b
  let K : ℚ := 3*(g:ℚ)+T
  let M := CycleGain.model g a b
  have hg' : 0<(g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have hk : 0<K := by dsimp [K,T]; positivity
  simp only [wins,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hw
  rcases hw with h|⟨hdom,h⟩
  · have he : T^2*((g:ℚ)^2-1)*(2*K^2+T^2)<24*K*(idx g a b:ℤ) := by
      dsimp [T,K];exact_mod_cast h
    rw [idx_cast g a b (by omega)] at he
    have hE : CycleGroupPoly.energy g a b<M := by
      change T^2*((g:ℚ)^2-1)/(12*g)*(K+T^2/(2*K))<M
      apply (mul_lt_mul_iff_right₀ (show 0<24*(g:ℚ)*K by positivity)).mp
      have eqn : 24*(g:ℚ)*K*(T^2*((g:ℚ)^2-1)/(12*g)*(K+T^2/(2*K)))=T^2*((g:ℚ)^2-1)*(2*K^2+T^2) := by
        field_simp [hg'.ne',hk.ne'] <;> ring
      rw [eqn];dsimp [M];linarith only [he]
    unfold CycleGroupPoly.cap;split
    · exact hE
    · exact (min_le_left ..).trans_lt hE
  · have he : (K+T)*a*(2*(b:ℚ)+a-1)*((g*g/4:ℕ):ℚ)<2*(idx g a b:ℤ) := by
      have e := (Int.cast_lt (R:=ℚ)).2 h
      push_cast at e;exact e
    rw [idx_cast g a b (by omega)] at he
    rw [CycleGroupPoly.cap,if_neg (by omega : ¬ b≤2*a)]
    apply (min_le_right ..).trans_lt
    unfold CycleGroupPoly.diameter;apply (div_lt_iff₀ hg').2
    dsimp [K,T] at he;linarith only [he]

end CycleInteger

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast3 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 3 a b < lower 3 a b ∨ wins 3 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast4 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 4 a b < lower 4 a b ∨ wins 4 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast5 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 5 a b < lower 5 a b ∨ wins 5 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast6 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 6 a b < lower 6 a b ∨ wins 6 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast7 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 7 a b < lower 7 a b ∨ wins 7 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast8 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 8 a b < lower 8 a b ∨ wins 8 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleInteger
namespace CycleGroupSmall
theorem fast9 : ∀ a b : Fin 25, 1≤a.val → a.val≤b.val →
    cap 9 a b < lower 9 a b ∨ wins 9 a b=true := by
  decide +kernel
end CycleGroupSmall

open CycleGroupPoly CycleGain

theorem cycle_two_group_splice_finite_box (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) (h : g≤9 ∧ b≤24) :
    cap g a b < lower g a b ∨ cap g a b < model g a b := by
  obtain ⟨hg',hb⟩ := h
  let i : Fin 25 := ⟨a,by omega⟩
  let j : Fin 25 := ⟨b,by omega⟩
  interval_cases g
  · exact (CycleGroupSmall.fast3 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast4 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast5 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast6 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast7 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast8 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
  · exact (CycleGroupSmall.fast9 i j ha hab).imp_right (CycleInteger.of_wins _ _ _ (by decide) ha)
