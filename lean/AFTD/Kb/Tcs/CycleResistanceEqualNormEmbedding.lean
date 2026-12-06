import AFTD.Prelude

/-!
# cycle_resistance_equal_norm_embedding

Topic: graphs   Node: 9706157e395b

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The effective resistance kernel of the g-cycle is squared Euclidean distance between g equal-norm vectors of squared norm (g²−1)/(12g).
-/

open Finset
namespace CycleEmbedding
theorem moments (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ))=(n:ℝ)*(n-1)/2 ∧
    (∑ i ∈ range n, (i:ℝ)^2)=(n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [sum_range_succ,sum_range_succ,h.1,h.2]
    push_cast; constructor <;> ring

noncomputable def saw (g i : ℕ) : ℝ := ((i:ℝ)-((g:ℝ)-1)/2)/g

theorem energy (g : ℕ) (hg : 0<g) :
    (∑ i ∈ range g, (saw g i)^2)=((g:ℝ)^2-1)/(12*g) := by
  have hn : (g:ℝ)≠0 := by exact_mod_cast hg.ne'
  have he (i : ℕ) : (saw g i)^2 =
      ((i:ℝ)^2+(1-(g:ℝ))*i+((g:ℝ)-1)^2/4)/(g:ℝ)^2 := by
    unfold saw; ring
  simp_rw [he]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,(moments g).1,(moments g).2,
    sum_const,card_range,nsmul_eq_mul]
  field_simp; ring

theorem split (n d : ℕ) (A B : ℝ) :
    (∑ i ∈ range (n+d), if i<n then A else B)=(n:ℝ)*A+d*B := by
  rw [sum_range_add]
  have he : (∑ i ∈ range n, if i<n then A else B)=∑ i ∈ range n,A :=
    sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
  rw [he]
  simp only [show ∀ j : ℕ, ¬ n+j<n by omega,if_false,sum_const,card_range,nsmul_eq_mul]

theorem displacement (g : ℕ) (hg : 0<g) (d : Fin g) :
    (∑ i : Fin g, (saw g (i+d).val-saw g i.val)^2) =
      (d.val:ℝ)*((g:ℝ)-d.val)/g := by
  have hn : (g:ℝ)≠0 := by exact_mod_cast hg.ne'
  have hd := d.isLt
  let A := ((d.val:ℝ)/g)^2
  let B := (((d.val:ℝ)-g)/g)^2
  have point (i : Fin g) : (saw g (i+d).val-saw g i.val)^2 =
      if i.val<g-d.val then A else B := by
    rw [saw,saw,Fin.val_add_eq_ite]
    by_cases hh : i.val<g-d.val
    · rw [if_neg (by omega),if_pos hh]; dsimp [A]; push_cast; ring
    · rw [if_pos (by omega),if_neg hh,Nat.cast_sub (by omega)]; dsimp [B]; push_cast; ring
  simp_rw [point]
  rw [show (∑ i : Fin g, if i.val<g-d.val then A else B) = (∑ i ∈ range g, if i<g-d.val then A else B) from Fin.sum_univ_eq_sum_range (fun i : ℕ => if i<g-d.val then A else B) g]
  have hh := split (g-d.val) d.val A B
  rw [Nat.sub_add_cancel hd.le] at hh
  rw [hh,Nat.cast_sub hd.le]; dsimp [A,B]; field_simp; ring
end CycleEmbedding

open CycleEmbedding

theorem cycle_resistance_equal_norm_embedding (g : ℕ) (hg : 3≤g) :
    ∃ X : Fin g → EuclideanSpace ℝ (Fin g),
      (∀ v, ‖X v‖^2=((g:ℝ)^2-1)/(12*g)) ∧
      ∀ v w, let d : ℝ := (v-w).val
             ‖X v-X w‖^2=d*((g:ℝ)-d)/g := by
  letI : NeZero g := ⟨by omega⟩
  let X (v : Fin g) := WithLp.toLp 2 (fun j : Fin g => saw g (j+v).val)
  refine ⟨X,?_,?_⟩
  · intro v
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin g, (saw g (j+v).val)^2)=_
    calc
      _ = ∑ j : Fin g, (saw g j.val)^2 := by
        simpa only [Equiv.coe_addRight] using (Equiv.sum_comp (Equiv.addRight v) (fun j : Fin g => (saw g j.val)^2))
      _ = _ := (Fin.sum_univ_eq_sum_range (fun i : ℕ => (saw g i)^2) g).trans (energy g (by omega))
  · intro v w
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin g, (saw g (j+v).val-saw g (j+w).val)^2)=_
    let d := v-w
    have he (j : Fin g) : j+v=(j+w)+d := by dsimp [d]; abel
    simp_rw [he]
    calc
      _ = ∑ j : Fin g, (saw g (j+d).val-saw g j.val)^2 := by
        simpa only [Equiv.coe_addRight] using
          (Equiv.sum_comp (Equiv.addRight w) (fun j : Fin g => (saw g (j+d).val-saw g j.val)^2))
      _ = _ := displacement g (by omega) d
