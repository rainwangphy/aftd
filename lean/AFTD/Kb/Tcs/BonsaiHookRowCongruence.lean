import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.M

/-!
# bonsai_hook_row_congruence

Topic: combinatorics   Node: 32f09600a70d

Provenance: helper lemma. OP-3598, arithmetic for the loss of unintegrated coefficients. Motivated by experiments 65764 and 65814.

Let A and B be two inclusive rooted ancestor orders on Fin n. Suppose m, j and L are natural numbers with 0 < m ≤ n and j ≤ n−m. Assume every positive integer at most n−m−j divides L. If hook m agrees and the raw hook polynomials at m agree in every coefficient of exponent below j, then n−j divides L times the coefficient of exponent j in the first polynomial minus L times the same coefficient in the second, over the integers.
-/

namespace BonsaiResidue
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

end
end BonsaiResidue

theorem bonsai_hook_row_congruence {n m j L : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hm : 0 < m) (hn : m ≤ n) (hj : j ≤ n-m)
    (hl : ∀ i : ℕ, 0 < i → i ≤ n-m-j → i ∣ L)
    (he : bonsai_hook_moment A m = bonsai_hook_moment B m)
    (hs : ∀ i : ℕ, i < j → (bonsai_hook_row A m).coeff i = (bonsai_hook_row B m).coeff i) :
    ((n-j:ℕ):ℤ) ∣ (L:ℤ)*((bonsai_hook_row A m).coeff j - (bonsai_hook_row B m).coeff j) := by
  let c (i : ℕ) := (bonsai_hook_row A m).coeff i - (bonsai_hook_row B m).coeff i
  let d (i : ℕ) := n-i
  let S := Finset.Ioc j (n-m)
  have h : (∑ i ∈ Finset.range (n+1), (c i:ℚ)/d i) = 0 := by
    simp only [c,d,Int.cast_sub,sub_div,Finset.sum_sub_distrib,
      BonsaiResidue.read_layer,he,sub_self]
  have nj : j ∉ S := by simp [S]
  have sub : insert j S ⊆ Finset.range (n+1) := by
    intro i hi
    simp only [Finset.mem_insert,S,Finset.mem_Ioc] at hi
    exact Finset.mem_range.mpr (by omega)
  have hz (i : ℕ) (hi : i ∈ Finset.range (n+1)) (ne : i ∉ insert j S) :
      (c i:ℚ) / d i = 0 := by
    simp only [Finset.mem_insert,S,Finset.mem_Ioc] at ne
    by_cases t : i < j
    · simp [c,hs i t]
    · have gt : n-m < i := by omega
      simp [c,BonsaiResidue.higher hA gt,BonsaiResidue.higher hB gt]
  rw [← Finset.sum_subset sub hz,Finset.sum_insert nj] at h
  refine BonsaiResidue.project (d:=d) (s:=S) (b:=c) (by omega) ?_ ?_ h
  · intro i hi
    obtain ⟨u,v⟩ := Finset.mem_Ioc.mp hi
    unfold d
    omega
  · intro i hi
    obtain ⟨u,v⟩ := Finset.mem_Ioc.mp hi
    have div := Nat.dvd_sub (Nat.gcd_dvd_left (n-j) (n-i)) (Nat.gcd_dvd_right (n-j) (n-i))
    exact div.trans (hl _ (by omega) (by omega))
