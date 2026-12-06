import AFTD.Prelude

/-!
# weighted_translates_absolute_deviation_bound

Topic: graphs   Node: 9f199757d6c7

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For a finite family of equidistributed absolute-deviation rows, averaging their inputs at fixed nonnegative weights and translating every entry down by c adds at most the row length times c to the total deviation.
-/

open Finset

theorem weighted_translates_absolute_deviation_bound {I V : Type*} [Fintype I] [Fintype V]
    (w : I → ℚ) (F : I → V → ℚ) (F₀ : V → ℚ) (T q c : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=T) (hT : 0<T) (hc : 0≤c)
    (he : ∀ i, (∑ v, |T*F i v-q|)=∑ v, |T*F₀ v-q|) :
    (∑ v, |(∑ i, w i*F i v)-c-q|) ≤ (∑ v, |T*F₀ v-q|)+(Fintype.card V:ℚ)*c := by
  classical
  let p (v : V) := ∑ i,w i*F i v
  have point (v : V) : T*|p v-q| ≤ ∑ i,w i*|T*F i v-q| := by
    have eqn : T*(p v-q)=∑ i,w i*(T*F i v-q) := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,hs]
      congr 1
      dsimp [p]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    calc
      _ = |T*(p v-q)| := by rw [abs_mul,abs_of_nonneg hT.le]
      _ = |∑ i,w i*(T*F i v-q)| := congrArg abs eqn
      _ ≤ _ := by
        simpa only [abs_mul,abs_of_nonneg (hw _)] using abs_sum_le_sum_abs (fun i => w i*(T*F i v-q)) univ
  have hsum := sum_le_sum (s:=univ) (fun v _ => point v)
  rw [←mul_sum,sum_comm] at hsum
  simp_rw [←mul_sum,he] at hsum
  rw [←sum_mul,hs] at hsum
  have main := le_of_mul_le_mul_left hsum hT
  have shift (v : V) : |p v-c-q| ≤ |p v-q|+c := by
    have h' := abs_add_le (p v-q) (-c)
    rw [abs_neg,abs_of_nonneg hc] at h'
    convert h' using 1 <;> congr 1 <;> ring
  have al := sum_le_sum (s:=univ) (fun v _ => shift v)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at al
  exact al.trans (add_le_add main (le_refl _))
