import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiHookRowCongruence
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_leaf_polynomial_window

Topic: combinatorics   Node: 5f4414784254

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiments 67051, 67054 and 67071. Reuses the arithmetic of bonsai_hook_row_congruence. A leaf bound gives a growing region of exact recovery.

Let n,L,k be naturals. If n−k exceeds 2L times 2^(4L) times (k+1)^(2L(L+1)), then for every pair of inclusive rooted ancestor orders on Fin n each with at most L leaves, equality of hook moments at every order n−i with i≤k implies equality of the full raw hook polynomials at every order n−i with i≤k.
-/

namespace BonsaiDivisor
set_option maxHeartbeats 3200000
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


open Polynomial
lemma separate {n m r b k : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (mn : m ≤ n) (hk : n-m ≤ k) (hbnd : b*(k+1)^r < m)
    (e : bonsai_hook_moment A m = bonsai_hook_moment B m)
    (u : (bonsai_hook_row A m - bonsai_hook_row B m).support.card ≤ r)
    (v : ∀ i, |(bonsai_hook_row A m - bonsai_hook_row B m).coeff i| ≤ (b:ℤ)) :
    bonsai_hook_row A m = bonsai_hook_row B m := by
  let f := bonsai_hook_row A m - bonsai_hook_row B m
  let s := f.support
  have bd (i : ℕ) (hi : i ∈ s) : i ≤ n-m := by
    by_contra! h
    exact mem_support_iff.mp hi (by unfold f; rw [coeff_sub,higher ha h,higher hb h,sub_self])
  have z : (∑ i ∈ s, (f.coeff i:ℚ)/((n-i:ℕ):ℚ)) = 0 := by
    rw [sum_subset (show s ⊆ range (n+1) from fun i hi =>
      mem_range.mpr (by have := bd i hi; omega)) (fun i _ no => by
        have hi := notMem_support_iff.mp no
        simp [hi])]
    simp only [f,coeff_sub,Int.cast_sub,sub_div,sum_sub_distrib,read_layer,e,sub_self]
  by_contra ne
  have g : s.Nonempty := support_nonempty.mpr (sub_ne_zero.mpr ne)
  let j := s.min' g
  have hj := min'_mem s g
  have b0 : j ≤ n-m := bd j hj
  let T := s.erase j
  let M := ∏ i ∈ T, (i-j)
  have p (i : ℕ) (hi : i ∈ T) : j < i ∧ i ≤ n-m := by
    obtain ⟨a,h⟩ := mem_erase.mp hi
    exact ⟨lt_of_le_of_ne (min'_le s i h) a.symm,bd i h⟩
  have c : 0<M := Finset.prod_pos fun i h => Nat.sub_pos_of_lt (p i h).1
  have y : M ≤ (k+1)^r := by
    calc
      M ≤ ∏ _ ∈ T, (k+1) := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by have := p i hi; omega)
      _ = (k+1)^T.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by omega) ((card_le_card (erase_subset j s)).trans u)
  have dv : ((n-j:ℕ):ℤ) ∣ (M:ℤ)*f.coeff j := by
    rw [←add_sum_erase _ _ hj] at z
    refine project (d:=fun i => n-i) (s:=T) (b:=f.coeff) (by omega)
      (fun i hi => by have := p i hi; omega) ?_ z
    intro i hi
    have l := p i hi
    have d := Nat.dvd_sub (Nat.gcd_dvd_left (n-j) (n-i)) (Nat.gcd_dvd_right (n-j) (n-i))
    rw [show n-j-(n-i)=i-j by omega] at d
    exact d.trans (dvd_prod_of_mem (fun x => x-j) hi)
  have nz : f.coeff j ≠ 0 := mem_support_iff.mp hj
  have low := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (Int.natCast_ne_zero.mpr c.ne') nz))
    ((dvd_abs _ _).mpr dv)
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg M)] at low
  have large := low.trans (mul_le_mul_of_nonneg_left (v j) (Int.natCast_nonneg M))
  have e : n-j ≤ M*b := by exact_mod_cast large
  have t := e.trans (Nat.mul_le_mul_right b y)
  rw [Nat.mul_comm _ b] at t
  omega
end
end BonsaiDivisor

theorem bonsai_leaf_polynomial_window {n L k : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (p : {x | ∀ y, A x y → x=y}.ncard ≤ L)
    (q : {x | ∀ y, B x y → x=y}.ncard ≤ L)
    (hb : 2*L*2^(4*L)*(k+1)^(2*L*(L+1)) < n-k)
    (he : ∀ i ≤ k, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∀ i ≤ k, bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have a := bonsai_sparse_hook_difference (m:=n-i) hA hB p q (by omega) (by omega)
      (fun j hj lj => by
        have u := ih (n-j) (by omega) (by omega)
        rwa [Nat.sub_sub_self lj] at u)
    exact BonsaiDivisor.separate (k:=k) (b:=2*L*2^(4*L)) hA hB (by omega) (by omega)
      (r:=2*L*(L+1)) (by omega) (he i hi) a.1 (by push_cast; exact a.2)
