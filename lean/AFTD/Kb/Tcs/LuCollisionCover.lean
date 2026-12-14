import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# lu_collision_cover

Topic: graphs   Node: f3d74d067cf9

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

Let W and S⊆T be finite sets. For each u in T take two functions from W to a finite abelian group G. Suppose for each family, each distinct pair of inputs collides at most |T|/|G| times over u in T. If 2|T||G|<|S||W|, then at some u in S the sum of the two images is the whole group.
-/

namespace LUCover
open Finset Classical
variable {U I G : Type} [Fintype G]
noncomputable section

def energy (W : Finset I) (f : I → G) :=
  ∑ b ∈ W, ∑ c ∈ W, if f c = f b then 1 else (0:ℕ)

omit [Fintype G] in
lemma bound (W : Finset I) (f : I → G) : W.card^2 ≤ (W.image f).card * energy W f := by
  let v := fun x => (W.filter fun i => f i=x).card
  have m : ∀ i ∈ W, f i ∈ W.image f := fun _ hi => mem_image_of_mem _ hi
  have a : ∑ x ∈ W.image f, v x = W.card := by
    simpa [v] using sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
  have b : ∑ x ∈ W.image f, v x ^ 2 = energy W f := by
    have e : energy W f = ∑ i ∈ W, v (f i) := by simp [energy,v]
    rw [e,←sum_fiberwise_of_maps_to m]
    apply sum_congr rfl
    intro x _
    rw [sum_congr rfl (g:=fun _ => v x) (fun i hi => congrArg v (mem_filter.mp hi).2),
      sum_const,smul_eq_mul,pow_two]
  have t := sum_mul_sq_le_sq_mul_sq (W.image f) (fun _ => (1:ℕ)) v
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,a,b] using t

def Balanced (T : Finset U) (W : Finset I) (f : U → I → G) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
    Fintype.card G * (T.filter fun u => f u i = f u j).card ≤ T.card

lemma total (T : Finset U) (W : Finset I) (f : U → I → G) (h : Balanced T W f) :
    ∑ u ∈ T, Fintype.card G * energy W (f u) ≤
      T.card * W.card^2 + T.card * W.card * Fintype.card G := by
  let q := Fintype.card G
  have v (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
      ∑ u ∈ T, q * (if f u j = f u i then 1 else (0:ℕ)) ≤
        T.card + (if j=i then q*T.card else 0) := by
    rw [←mul_sum,←sum_filter,sum_const,smul_eq_mul,mul_one]
    by_cases e : j=i
    · simp [e]
    simpa only [if_neg e,add_zero] using h j hj i hi e
  have t := sum_le_sum fun i hi => sum_le_sum (v i hi)
  unfold energy
  simp only [mul_sum]
  rw [sum_comm]
  apply le_trans _ (le_trans t ?_)
  · apply sum_le_sum
    intro i hi
    rw [sum_comm]
  · have e (i) (hi : i ∈ W) :
        ∑ j ∈ W, (T.card + if j=i then q*T.card else 0) = W.card*T.card+q*T.card := by
      rw [sum_add_distrib]
      simp [hi]
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
    unfold q
    exact le_of_eq (by ring)

lemma large_image (T S : Finset U) (hs : S ⊆ T) (W : Finset I)
    (f g : U → I → G) (hf : Balanced T W f) (hg : Balanced T W g)
    (sz : 2*T.card*Fintype.card G < S.card*W.card) :
    ∃ u ∈ S, Fintype.card G < 2*(W.image (f u)).card ∧
      Fintype.card G < 2*(W.image (g u)).card := by
  by_contra! fail
  let q := Fintype.card G
  have cost (u) (_ : u ∈ T) :
      2*W.card^2 + (if u ∈ S then W.card^2 else 0) ≤
        q*energy W (f u) + q*energy W (g u) := by
    have e (k : I → G) : W.card^2 ≤ q * energy W k :=
      (bound W k).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    have d (k : I → G) (l : 2*(W.image k).card ≤ q) : 2*W.card^2 ≤ q * energy W k :=
      (Nat.mul_le_mul_left 2 (bound W k)).trans
        (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ l)
    have a := e (f u)
    have b := e (g u)
    split
    next h =>
      by_cases r : q < 2*(W.image (f u)).card
      · have := d (g u) (fail u h r)
        omega
      · have := d (f u) (le_of_not_gt r)
        omega
    next => omega
  have eq : T.filter (· ∈ S) = S := by ext u; simp [and_iff_right_of_imp (show u ∈ S → u ∈ T from fun h => hs h)]
  have h := sum_le_sum cost
  rw [sum_add_distrib,←sum_filter,eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul,sum_add_distrib] at h
  unfold q at h
  have w : 0 < W.card := by by_contra! hl; simp [Nat.eq_zero_of_le_zero hl] at sz
  have z := Nat.mul_lt_mul_of_pos_right sz w
  linarith only [total T W f hf,total T W g hg,h,z]

end
end LUCover

open Finset LUCover Classical in
theorem lu_collision_cover {U I G : Type} [AddCommGroup G] [Fintype G]
    (T S : Finset U) (hs : S ⊆ T) (W : Finset I)
    (f g : U → I → G) (hf : Balanced T W f) (hg : Balanced T W g)
    (sz : 2*T.card*Fintype.card G < S.card*W.card) :
    ∃ u ∈ S, ∀ x : G, ∃ i ∈ W, ∃ j ∈ W, f u i + g u j = x := by
  obtain ⟨u,hu,a,b⟩ := large_image T S hs W f g hf hg sz
  refine ⟨u,hu,fun x => ?_⟩
  let V := (W.image (g u)).image fun y => x-y
  have cv : V.card = (W.image (g u)).card :=
    card_image_of_injective _ (fun _ _ e => sub_right_inj.mp e)
  have e := card_union_add_card_inter (W.image (f u)) V
  have lt := card_le_univ (W.image (f u) ∪ V)
  have pos : 0 < (W.image (f u) ∩ V).card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨h,k⟩ := mem_inter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨z,hz,ez⟩ := mem_image.mp k
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact ⟨i,hi,j,hj,eq_sub_iff_add_eq.mp ez.symm⟩
