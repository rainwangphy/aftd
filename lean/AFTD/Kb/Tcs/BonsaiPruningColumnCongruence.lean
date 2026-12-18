import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiPruningColumnSpec
import AFTD.Kb.Tcs.BonsaiPruningColumn
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_pruning_column_congruence

Topic: combinatorics   Node: 0ecf62aa994b

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Use the denominator argument from bonsai_hook_row_congruence on both sides of an exponent. Experiments 66035 and 66087.

Take two ancestor orders on n vertices with equal leaf counts and excess at most e through deficit k<n. If the moments agree through deficit 2j+e≤k and M is divisible by every positive integer through j+e, n−j divides M times every coefficient of the difference of their jth pruning columns and M times its value at every integer.
-/

namespace BonsaiUnconditional
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
private def hits (A : V → V → Prop) (s : Finset V) :=
  univ.filter fun x => ∀ y ∈ s, A x y
private def misses (A : V → V → Prop) (s : Finset V) :=
  hits (fun x y => ¬ A x y) s
private def missed (A : V → V → Prop) (s : Finset V) := (misses A s).card
private def common (A : V → V → Prop) (s : Finset V) := (hits A s).card

open Polynomial in
private def layer (A : V → V → Prop) (m : ℕ) : Polynomial ℤ :=
  ∑ s ∈ (univ : Finset V).powersetCard m, C (common A s : ℤ) * X^missed A s


private theorem row_eq (A : V → V → Prop) (m : ℕ) :
    bonsai_hook_row A m = layer A m := by
  unfold bonsai_hook_row layer
  apply sum_congr rfl
  intro s _
  unfold missed misses hits common
  congr 1 <;> simp only [hits] <;> rfl


open Polynomial in
private theorem read_layer {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) :
    (∑ j ∈ range (n+1), ((bonsai_hook_row A m).coeff j:ℚ) / ((n-j:ℕ):ℚ)) = bonsai_hook_moment A m := by
  rw [row_eq]
  unfold layer bonsai_hook_moment
  simp_rw [finsetSum_coeff,Int.cast_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  have cm : {u : Fin n | ∀ v ∈ s, A u v}.ncard = common A s := by
    rw [show {u : Fin n | ∀ v ∈ s, A u v} =
        ((hits A s) : Set (Fin n)) by ext; simp [hits],
      Set.ncard_coe_finset]; rfl
  have hu : {u : Fin n | ∃ v ∈ s, A u v}.ncard = n - missed A s := by
    let M := misses A s
    have e : {u : Fin n | ∃ v ∈ s, A u v} = ((Mᶜ : Finset (Fin n)) : Set (Fin n)) := by
      ext u
      simp [M,misses,hits]
    rw [e,Set.ncard_coe_finset,card_compl,Fintype.card_fin]
    rfl
  have hj : missed A s ≤ n := by
    unfold missed
    simpa using card_le_univ (misses A s)
  rw [cm,hu,sum_eq_single_of_mem (missed A s) (mem_range.mpr (by omega))]
  · simp [coeff_C_mul_X_pow]
  · intro j _ h
    simp [coeff_C_mul_X_pow,h]


open Polynomial in
private theorem higher {n m i : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hi : n-m < i) :
    (bonsai_hook_row A m).coeff i = 0 := by
  rw [row_eq,layer,finsetSum_coeff]
  refine sum_eq_zero ?_
  intro S hS
  have sub : misses A S ⊆ Sᶜ := by
    intro y hy
    simp only [misses,hits,mem_filter,mem_univ,true_and] at hy
    exact mem_compl.mpr (fun h => hy y h (hA.1 _))
  have hl : missed A S ≤ (Sᶜ).card := card_le_card sub
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hS).2] at hl
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

private theorem clear_sum {N Z : ℕ} {a : ℤ} {s : Finset ℕ} {b : ℕ → ℤ} {d : ℕ → ℕ}
    (hn : 0 < N) (hd : ∀ i ∈ s, 0 < d i)
    (hz : ∀ i ∈ s, d i ∣ Z)
    (eq : (a:ℚ)/N + ∑ i ∈ s, (b i:ℚ)/(d i) = 0) :
    (N:ℤ) ∣ (Z:ℤ)*a := by
  let w := ∑ i ∈ s, ((Z / d i:ℕ):ℤ)*b i
  have h : (Z:ℚ)*(∑ i ∈ s, (b i:ℚ)/(d i)) = (w:ℚ) := by
    unfold w
    rw [mul_sum,Int.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    have t : (0:ℚ) < d i := by exact_mod_cast hd i hi
    have e : ((Z / d i:ℕ):ℚ) * d i = Z := by exact_mod_cast Nat.div_mul_cancel (hz i hi)
    rw [Int.cast_mul,Int.cast_natCast,← mul_div_assoc,div_eq_iff t.ne']
    rw [← e]
    ring
  have hq : (0:ℚ) < N := by exact_mod_cast hn
  have he := congrArg (fun x : ℚ => (Z:ℚ)*x) eq
  rw [mul_add,h,mul_zero,← mul_div_assoc] at he
  have e : (Z:ℚ)*a = N*(-(w:ℚ)) := by
    rw [mul_comm (N:ℚ)]
    exact (div_eq_iff hq.ne').mp (eq_neg_of_add_eq_zero_left he)
  exact ⟨-w,by exact_mod_cast e⟩

private theorem project {N L : ℕ} {a : ℤ} {s : Finset ℕ} {b : ℕ → ℤ} {d : ℕ → ℕ}
    (hn : 0 < N) (hd : ∀ i ∈ s, 0 < d i)
    (hl : ∀ i ∈ s, N.gcd (d i) ∣ L)
    (eq : (a:ℚ)/N + ∑ i ∈ s, (b i:ℚ)/(d i) = 0) :
    (N:ℤ) ∣ (L:ℤ)*a := by
  let G := N.gcd L
  let co := fun i => d i / N.gcd (d i)
  let M := ∏ i ∈ s, co i
  have ng : G ∣ N := Nat.gcd_dvd_left _ _
  have lg : G ∣ L := Nat.gcd_dvd_right _ _
  have cp : Nat.Coprime (N/G) M := by
    apply Nat.Coprime.prod_right
    intro i hi
    have e : N.gcd (d i) ∣ G := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (hl i hi)
    have div : N/G ∣ N/N.gcd (d i) := by
      rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]
      have := Nat.mul_dvd_mul e (dvd_refl (N/G))
      rwa [Nat.mul_div_cancel' ng] at this
    exact Nat.Coprime.of_dvd_left div
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn))
  have dm (i) (hi : i ∈ s) : d i ∣ L*M := by
    have h : co i ∣ M := dvd_prod_of_mem co hi
    have div := Nat.mul_dvd_mul (hl i hi) h
    unfold co at div
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at div
  have div := clear_sum hn hd dm eq
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,
      mul_comm L M,mul_assoc] at div
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  have dl : G ∣ L*a.natAbs := dvd_mul_of_dvd_left lg _
  have l := Nat.div_dvd_div ng div
  rw [Nat.mul_div_assoc _ dl] at l
  have t := Nat.mul_dvd_mul_left G (cp.dvd_of_dvd_mul_left l)
  rwa [Nat.mul_div_cancel' ng,Nat.mul_div_cancel' dl] at t

private theorem row_both {n m j M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hm : 0 < m) (hn : m ≤ n) (hj : j ≤ n-m)
    (hl : ∀ i : ℕ, 0 < i → i ≤ max j (n-m-j) → i ∣ M)
    (he : bonsai_hook_moment A m = bonsai_hook_moment B m) :
    ((n-j:ℕ):ℤ) ∣ (M:ℤ)*((bonsai_hook_row A m).coeff j - (bonsai_hook_row B m).coeff j) := by
  let c (i : ℕ) := (bonsai_hook_row A m).coeff i - (bonsai_hook_row B m).coeff i
  let d (i : ℕ) := n-i
  let S := (range (n-m+1)).erase j
  have h : (∑ i ∈ range (n+1), (c i:ℚ)/d i) = 0 := by
    simp only [c,d,Int.cast_sub,sub_div,Finset.sum_sub_distrib,read_layer,he,sub_self]
  have nj : j ∉ S := notMem_erase _ _
  have sub : insert j S ⊆ range (n+1) := by
    intro i hi
    simp only [mem_insert,S,mem_erase,mem_range] at hi
    exact mem_range.mpr (by omega)
  have hz (i : ℕ) (hi : i ∈ range (n+1)) (ne : i ∉ insert j S) :
      (c i:ℚ) / d i = 0 := by
    simp only [mem_insert,S,mem_erase,mem_range] at ne
    have gt : n-m < i := by omega
    simp [c,higher hA gt,higher hB gt]
  rw [← sum_subset sub hz,sum_insert nj] at h
  refine project (d:=d) (s:=S) (b:=c) (by omega) ?_ ?_ h
  · intro i hi
    have l := mem_range.mp (mem_erase.mp hi).2
    unfold d; omega
  · intro i hi
    have l := mem_range.mp (mem_erase.mp hi).2
    have ne := (mem_erase.mp hi).1
    unfold d
    have a := Nat.gcd_dvd_left (n-j) (n-i)
    have b := Nat.gcd_dvd_right (n-j) (n-i)
    by_cases lt : j < i
    · exact (Nat.dvd_sub a b).trans (hl _ (by omega) (by omega))
    · exact (Nat.dvd_sub b a).trans (hl _ (by omega) (by omega))

open Polynomial
private theorem expansion (P Q : Polynomial ℕ) (r : ℕ) (hQ : Q.coeff 0 = 1) :
    ((P*Q).coeff r : ℤ) =
      (∑ i ∈ range r, (P.coeff i:ℤ)*(Q.coeff (r-i):ℤ)) + (P.coeff r:ℤ) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp [hQ]

private theorem cancel {P P' Q : Polynomial ℕ} {m M r : ℕ}
    (hQ : Q.coeff 0 = 1)
    (h : ∀ i ≤ r, (m:ℤ) ∣ (M:ℤ)*(((P*Q).coeff i:ℤ) - ((P'*Q).coeff i:ℤ))) :
    (m:ℤ) ∣ (M:ℤ)*((P.coeff r:ℤ) - (P'.coeff r:ℤ)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have a := h r le_rfl
    rw [expansion P Q r hQ,expansion P' Q r hQ,add_sub_add_comm,mul_add] at a
    refine (dvd_add_right ?_).mp a
    rw [← sum_sub_distrib,Finset.mul_sum]
    refine Finset.dvd_sum ?_
    intro i hi
    have z := mem_range.mp hi
    rw [← sub_mul,← mul_assoc]
    exact dvd_mul_of_dvd_left (ih i z (fun w hw => h w (by omega))) _

private theorem result {n k e j M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hk : k < n) (hj : 2*j+e ≤ k)
    (ha : bonsai_hook_excess_bound A k e) (hb : bonsai_hook_excess_bound B k e)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hm : ∀ i : ℕ, i ≤ 2*j+e → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i))
    (hd : ∀ i : ℕ, 0 < i → i ≤ j+e → i ∣ M) :
    (∀ i : ℕ, ((n-j:ℕ):ℤ) ∣ (M:ℤ) * (((bonsai_pruning_column A k e j).coeff i : ℤ) -
      ((bonsai_pruning_column B k e j).coeff i : ℤ))) ∧
    ∀ z : ℤ, ((n-j:ℕ):ℤ) ∣ (M:ℤ) * ((bonsai_pruning_column A k e j).eval₂
      (Nat.castRingHom ℤ) z - (bonsai_pruning_column B k e j).eval₂ (Nat.castRingHom ℤ) z) := by
  obtain ⟨a,f⟩ := bonsai_pruning_column_spec hA hk ha j
  obtain ⟨b,g⟩ := bonsai_pruning_column_spec hB hk hb j
  rw [hl] at f
  have hdv (i : ℕ) : ((n-j:ℕ):ℤ) ∣ (M:ℤ) * (((bonsai_pruning_column A k e j).coeff i : ℤ) -
      ((bonsai_pruning_column B k e j).coeff i : ℤ)) := by
    by_cases le : i ≤ 2*j+e
    · refine cancel (Q:=(X+1)^(n-j-bonsai_fringe_count B 1-e)) ?_ ?_
      · rw [coeff_X_add_one_pow]; simp
      intro r hr
      rw [← f r (by omega),← g r (by omega)]
      by_cases z : j ≤ n-(n-r)
      · exact row_both hA hB (by omega) (by omega) z
          (fun v hv hv' => hd v hv (by omega)) (hm r (by omega))
      · simp [higher hA (lt_of_not_ge z),higher hB (lt_of_not_ge z)]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt a (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt b (by omega))]
      simp
  refine ⟨hdv,?_⟩
  intro z
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le a),
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le b),← sum_sub_distrib,Finset.mul_sum]
  refine Finset.dvd_sum ?_
  intro i _
  rw [← sub_mul,← mul_assoc]
  exact dvd_mul_of_dvd_left (hdv i) _

end
end BonsaiUnconditional

theorem bonsai_pruning_column_congruence {n k e j M : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hk : k < n) (hj : 2*j+e ≤ k)
    (ha : bonsai_hook_excess_bound A k e) (hb : bonsai_hook_excess_bound B k e)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hm : ∀ i : ℕ, i ≤ 2*j+e → bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i))
    (hd : ∀ i : ℕ, 0 < i → i ≤ j+e → i ∣ M) :
    (∀ i : ℕ, ((n-j:ℕ):ℤ) ∣ (M:ℤ) * (((bonsai_pruning_column A k e j).coeff i : ℤ) -
      ((bonsai_pruning_column B k e j).coeff i : ℤ))) ∧
    ∀ z : ℤ, ((n-j:ℕ):ℤ) ∣ (M:ℤ) * ((bonsai_pruning_column A k e j).eval₂
      (Nat.castRingHom ℤ) z - (bonsai_pruning_column B k e j).eval₂ (Nat.castRingHom ℤ) z) := by
  exact BonsaiUnconditional.result hA hB hk hj ha hb hl hm hd
