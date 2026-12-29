import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveTwo
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveThree
import AFTD.Kb.Tcs.OaSinglyEvenInvolutionFixedSubarray
import AFTD.Kb.Tcs.OaTenThreeGroupBound
import AFTD.Kb.Tcs.OaTenFiveGroupBound
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.G

/-!
# oa_ten_column_group_order

Topic: combinatorics   Node: c38a14e3dca2

Provenance: original. Related work: OP-4505, arXiv:2612.40199, Section 1. Recovery of the interrupted IN-2788 proof. Related symmetry searches in experiments 79016, 79023, 79287 and 79573. The group acts without permuting columns.

Assume a finite group acts on the rows of an index-one orthogonal array of strength three with five columns and ten symbols, inducing a permutation of the ten symbols separately in each column. Assume the action on the five alphabets taken together is faithful. Then the group order divides nine or divides fifty.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
-- Each involution acts as five disjoint swaps, so the sign kernel has odd order.
theorem oa_sign_split {G : Type} [Group G] [Fintype G]
    (u : G →* Equiv.Perm (Fin 10))
    (hf : ∀ g : G, g ^ 2 = 1 → g ≠ 1 → ∀ x, u g x ≠ x) :
    ∃ K : Subgroup G, K.Normal ∧ ¬ 2 ∣ Nat.card K ∧
      (Fintype.card G = Nat.card K ∨ Fintype.card G = 2 * Nat.card K) := by
  let s : G →* ℤˣ := Equiv.Perm.sign.comp u
  refine ⟨s.ker, inferInstance, ?_, ?_⟩
  · intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
    have hx2 : x ^ 2 = 1 := by rw [← hx, pow_orderOf_eq_one]
    have hg : (x : G) ^ 2 = 1 := congrArg (fun y : s.ker => (y : G)) hx2
    have hn : (x : G) ≠ 1 := by
      intro he
      have hx1 : x = 1 := Subtype.ext he
      simp [hx1] at hx
    have hu : (u x) ^ 2 = 1 := by rw [← map_pow, hg, map_one]
    have hc : Fintype.card (Function.fixedPoints (u x)) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun y => hf x hg hn y y.property⟩
    have hs : Equiv.Perm.sign (u x) = 1 := x.property
    rw [Equiv.Perm.sign_of_pow_two_eq_one hu, hc, Fintype.card_fin] at hs
    exact (by decide : (-1 : ℤˣ) ^ ((10 - 0) / 2 : ℕ) ≠ 1) hs
  · have hi : s.ker.index ∣ 2 := by
      rw [Subgroup.index_ker, ← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
      exact s.range.card_subgroup_dvd_card
    rw [← Nat.card_eq_fintype_card, ← s.ker.index_mul_card]
    rcases (Nat.dvd_prime Nat.prime_two).mp hi with h | h
    · exact Or.inl (by rw [h, one_mul])
    · exact Or.inr (by rw [h])

-- normal

open scoped Pointwise in
theorem oa_normal_five_conflict {G : Type} [Group G] [Fintype G]
    (P : Subgroup G) [P.Normal] (hp : IsPGroup 5 P)
    (u : G →* Equiv.Perm (Fin 10)) (hm : ∃ p : P, ∃ x, u p.val x ≠ x)
    (g : G) (hg : g ^ 3 = 1) (hf : ∀ x y, u g x = x → u g y = y → x = y) :
    False := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : MulAction G (Fin 10) := MulAction.compHom _ u
  obtain ⟨p, x, hx⟩ := hm
  let A : Set (Fin 10) := MulAction.orbit P x
  have size : A.ncard = 5 := by
    have lo : 1 < A.ncard := (Set.one_lt_ncard A.toFinite).mpr
      ⟨p • x, MulAction.mem_orbit x p, x, MulAction.mem_orbit_self x, hx⟩
    have hi : A.ncard ≤ 10 := by
      simpa [Nat.card_eq_fintype_card] using A.ncard_le_card
    obtain ⟨k, hk⟩ := hp.card_orbit x
    change A.ncard = 5 ^ k at hk
    have small : k ≤ 1 := by
      by_contra! h
      have hpow : (5 : ℕ) ^ 2 ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) h
      omega
    have nk : k ≠ 0 := by
      intro he
      rw [he,pow_zero] at hk
      omega
    rw [show k = 1 by omega, pow_one] at hk
    exact hk
  have cube : g * g * g = 1 := by simpa [pow_succ] using hg
  -- A translate different from the orbit must be its complement.
  have stable : g • A = A := by
    have block : MulAction.IsBlock G A := MulAction.IsBlock.orbit_of_normal (N := P) x
    rcases block.smul_eq_or_disjoint g with he | hd
    · exact he
    have hcomp : g • A = Aᶜ := by
      refine Set.eq_of_subset_of_ncard_le (fun _ hy hz => Set.disjoint_left.mp hd hy hz) ?_
      rw [Set.ncard_compl, Set.ncard_smul_set, size, Nat.card_eq_fintype_card, Fintype.card_fin]
    have twice : g • (g • A) = A := by
      rw [hcomp, Set.smul_set_compl, hcomp, compl_compl]
    calc
      g • A = g • (g • (g • A)) := congrArg (fun B : Set (Fin 10) => g • B) twice.symm
      _ = A := by rw [← mul_smul, ← mul_smul, cube, one_smul]
  -- A permutation of five letters whose cube is the identity fixes at least two.
  let f : Function.End A := fun y => ⟨g • y.val, by
    have hy : g • y.val ∈ g • A := Set.smul_mem_smul_set y.property
    rwa [stable] at hy⟩
  have hf3 : f ^ (3 ^ 1 : ℕ) = 1 := by
    funext y
    apply Subtype.ext
    change g • (g • (g • y.val)) = y.val
    rw [← mul_smul, ← mul_smul, cube, one_smul]
  have hm3 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) (f := f) hf3
  have hsize : Fintype.card A = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, size]
  have lone : Fintype.card (Function.fixedPoints f) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    have ha : f a.val = a.val := a.property
    have hb : f b.val = b.val := b.property
    exact hf a.val.val b.val.val (congrArg Subtype.val ha) (congrArg Subtype.val hb)
  unfold Nat.ModEq at hm3
  omega

-- unique

theorem oa_five_normal {G : Type} [Group G] [Fintype G]
    (hd : Fintype.card G ∣ 225) (h5 : 5 ∣ Fintype.card G) :
    ∃ P : Subgroup G, P.Normal ∧ IsPGroup 5 P ∧ P ≠ ⊥ := by
  have hp : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨hp⟩
  rw [← Nat.card_eq_fintype_card] at hd h5
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
  have h225 : Nat.card (Sylow 5 G) ∣ 225 :=
    P.card_dvd_index.trans ((P : Subgroup G).index_dvd_card.trans hd)
  have hcop : Nat.Coprime (Nat.card (Sylow 5 G)) (5 ^ 2) :=
    hp.coprime_pow_of_not_dvd (not_dvd_card_sylow 5 G)
  have h9 : Nat.card (Sylow 5 G) ∣ 9 :=
    hcop.dvd_of_dvd_mul_left (show Nat.card (Sylow 5 G) ∣ 5 ^ 2 * 9 from h225)
  have hle : Nat.card (Sylow 5 G) ≤ 1 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 9) h9
    have hm := card_sylow_modEq_one 5 G
    change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hm
    have h6 : Nat.card (Sylow 5 G) ≠ 6 := by
      intro he
      rw [he] at h9
      exact (by decide : ¬ 6 ∣ 9) h9
    omega
  let _ : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hle
  exact ⟨P.toSubgroup, P.normal_of_subsingleton, P.isPGroup', P.ne_bot_of_dvd_card h5⟩

theorem oa_factor_split {n : ℕ} (hd : n ∣ 225) (h : 3 ∣ n → 5 ∣ n → False) :
    n ∣ 9 ∨ n ∣ 25 := by
  by_cases h3 : 3 ∣ n
  · have hc : Nat.Coprime n (5 ^ 2) :=
      (show Nat.Prime 5 by decide).coprime_pow_of_not_dvd (h h3)
    exact Or.inl (hc.dvd_of_dvd_mul_left (show n ∣ 5 ^ 2 * 9 from hd))
  · have hc : Nat.Coprime n (3 ^ 2) :=
      (show Nat.Prime 3 by decide).coprime_pow_of_not_dvd h3
    exact Or.inr (hc.dvd_of_dvd_mul_left (show n ∣ 3 ^ 2 * 25 from hd))

-- points
namespace OAaction
variable {G D : Type} [Group G] [Fintype D] [MulAction G D] (R : D → Fin 5 → Fin 10)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (u : Fin 5 → G →* Equiv.Perm (Fin 10))
    (eq : ∀ g d i, R (g • d) i = u i g (R d i))
    (faith : ∀ g, g ≠ 1 → ∃ i x, u i g x ≠ x)
include hR eq faith

theorem count_one (g : G) (hg : g ≠ 1) (pos : ∀ i, ∃ x, u i g x = x) :
    ∀ i, Fintype.card {x // u i g x = x} = 1 := by
  obtain ⟨h,hpos,card,sub⟩ := fixed_array R hR (fun d => g • d) (fun i => u i g) (eq g) pos
  have bound := fixed_bound R hR (fun d => g • d) (fun i => u i g) (eq g) pos (faith g hg) h card
  have ht : h ≠ 2 := by
    rintro rfl
    exact not_has_index_one_oa_three_five_two (sub (by decide))
  have hs : h ≠ 3 := by
    rintro rfl
    exact not_has_index_one_oa_three_five_three (sub (by decide))
  exact fun i => (card i).trans (by omega)

theorem odd_prime {p n : ℕ} [hp : Fact p.Prime] (g : G) (hg : g ≠ 1)
    (pow : g ^ p ^ n = 1) (nd : ¬ p ∣ 10) :
    p = 3 ∧ ∀ i x y, u i g x = x → u i g y = y → x = y := by
  have hpow (i) : u i g ^ p ^ n = 1 := by rw [← map_pow,pow,map_one]
  have pos (i) : ∃ x, u i g x = x :=
    Equiv.Perm.exists_fixed_point_of_prime (by simpa only [Fintype.card_fin] using nd) (hpow i)
  have card := count_one R hR u eq faith g hg pos
  constructor
  · have hm := fixed_mod _ (hpow 0)
    rw [card 0] at hm
    have hd : p ∣ 9 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 10)).mp hm
    have h : p ∣ 3 := hp.out.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd)
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h
  · intro i x y hx hy
    exact congrArg Subtype.val ((Fintype.card_le_one_iff.mp (card i).le)
      (⟨x,hx⟩ : {z // u i g z = z}) ⟨y,hy⟩)

theorem free_five {n : ℕ} (g : G) (pow : g ^ 5 ^ n = 1) (d : D) (hd : g • d = d) :
    g = 1 := by
  by_contra hg
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pos (i) : ∃ x, u i g x = x := ⟨R d i,(eq g d i).symm.trans (congrArg (fun z => R z i) hd)⟩
  have card := count_one R hR u eq faith g hg pos 0
  have hpow : (u 0 g) ^ 5 ^ n = 1 := by rw [← map_pow,pow,map_one]
  have hm := fixed_mod _ hpow
  rw [card] at hm
  exact (by decide : ¬ (1 ≡ 10 [MOD 5])) hm

theorem free_two (g : G) (pow : g ^ 2 = 1) (hg : g ≠ 1) (i x) : u i g x ≠ x := by
  intro hx
  have ht : Function.Involutive (fun d : D => g • d) := by
    intro d
    change g • g • d = d
    rw [← mul_smul, ← pow_two, pow, one_smul]
  have hu (j) : u j g ^ 2 = 1 := by rw [← map_pow,pow,map_one]
  obtain ⟨h,lo,hi,_⟩ := oa_singly_even_involution_fixed_subarray (by decide : 10 % 4 = 2)
    R hR _ ht (fun j => u j g) hu (eq g) (faith g hg) ⟨i,x,hx⟩
  omega

end OAaction

-- factors
namespace OAaction

theorem prime_witness {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hd : p ∣ Nat.card G) : ∃ g : G, g ≠ 1 ∧ g ^ p = 1 := by
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  exact ⟨g,fun he => hp.out.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr he)),
    hg ▸ pow_orderOf_eq_one g⟩

theorem sylow_exp {G : Type} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (h : Nat.card P ≤ p ^ 2) : (Nat.card G).factorization p ≤ 2 := by
  rw [P.card_eq_multiplicity] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h

variable {G D : Type} [Group G] [Fintype D] [MulAction G D] (R : D → Fin 5 → Fin 10)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (u : Fin 5 → G →* Equiv.Perm (Fin 10))
    (eq : ∀ g d i, R (g • d) i = u i g (R d i))
    (faith : ∀ g, g ≠ 1 → ∃ i x, u i g x ≠ x)
include hR eq faith

theorem odd_dvd [Fintype G] (hodd : ¬ 2 ∣ Nat.card G) :
    Nat.card G ∣ 225 := by
  classical
  apply (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (by decide : 225 ≠ 0)).mp
  intro p
  by_cases hp : p.Prime
  case neg =>
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  by_cases hd : p ∣ Nat.card G
  case neg =>
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
  let _ : Fact p.Prime := ⟨hp⟩
  have alt : p = 3 ∨ p = 5 := by
    by_cases h : p ∣ 10
    · rcases hp.dvd_mul.mp (show p ∣ 2*5 from h) with h2|h5
      · apply False.elim
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2 ▸ hd)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)
    obtain ⟨g,hg,hpow⟩ := prime_witness hd
    exact Or.inl (odd_prime R hR u eq faith (p := p) (n := 1) g hg (by rwa [pow_one]) h).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  rcases alt with rfl|rfl
  · have h3 := oa_ten_three_group_bound P.isPGroup' ((u 0).comp P.toSubgroup.subtype)
      (fun g hg => by
        obtain ⟨n,hn⟩ := P.isPGroup' g
        have pw : (g : G) ^ 3 ^ n = 1 := congrArg P.toSubgroup.subtype hn
        exact (odd_prime R hR u eq faith (g : G) (fun h => hg (Subtype.ext h)) pw
          (by decide)).2 0)
    rw [← Nat.card_eq_fintype_card] at h3
    exact (sylow_exp P h3).trans ((show 2 ≤ (3^2 : ℕ).factorization 3 from
      by rw [Nat.prime_three.factorization_pow]; simp).trans
      ((Nat.factorization_le_iff_dvd (by decide : 3^2 ≠ 0) (by decide : 225 ≠ 0)).mpr (by decide) 3))
  · have h5 := oa_ten_five_group_bound P.isPGroup' R hR
      (fun i => (u i).comp P.toSubgroup.subtype) (fun g => eq g.val) (fun g d hdg => by
        obtain ⟨n,hn⟩ := P.isPGroup' g
        have pw : (g : G) ^ 5 ^ n = 1 := congrArg P.toSubgroup.subtype hn
        exact Subtype.ext (free_five R hR u eq faith (g : G) pw d hdg))
    rw [← Nat.card_eq_fintype_card] at h5
    exact (sylow_exp P h5).trans ((show 2 ≤ (5^2 : ℕ).factorization 5 from
      by rw [(show Nat.Prime 5 by decide).factorization_pow]; simp).trans
      ((Nat.factorization_le_iff_dvd (by decide : 5^2 ≠ 0) (by decide : 225 ≠ 0)).mpr (by decide) 5))

theorem odd_order [Fintype G] (hodd : ¬ 2 ∣ Nat.card G) :
    Nat.card G ∣ 9 ∨ Nat.card G ∣ 25 := by
  have hd := odd_dvd R hR u eq faith hodd
  apply oa_factor_split hd
  intro h3 h5
  obtain ⟨P,normal,hp,hne⟩ := oa_five_normal (G := G)
    (by rwa [← Nat.card_eq_fintype_card]) (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨p,hp1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨i,x,hx⟩ := faith p.val (fun h => hp1 (Subtype.ext h))
  obtain ⟨g,hg,pow⟩ := prime_witness h3
  exact oa_normal_five_conflict P hp (u i) ⟨p,x,hx⟩ g pow
    ((odd_prime R hR u eq faith (p := 3) (n := 1) g hg pow (by decide)).2 i)

end OAaction

open OAaction

theorem oa_ten_column_group_order {G D : Type} [Group G] [Fintype G] [Fintype D]
    [MulAction G D] (R : D → Fin 5 → Fin 10)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (u : Fin 5 → G →* Equiv.Perm (Fin 10))
    (eq : ∀ g d i, R (g • d) i = u i g (R d i))
    (faith : ∀ g, g ≠ 1 → ∃ i x, u i g x ≠ x) :
    Fintype.card G ∣ 9 ∨ Fintype.card G ∣ 50 := by
  classical
  obtain ⟨K,normal,hodd,index⟩ := oa_sign_split (u 0) (fun g h n => free_two R hR u eq faith g h n 0)
  have alt := odd_order (G := K) R hR (fun i => (u i).comp K.subtype) (fun g => eq g.val)
    (fun g hg => faith g.val (fun he => hg (Subtype.ext he))) hodd
  by_cases h25 : Nat.card K ∣ 25
  · right
    rcases index with hi|hi
    · rw [hi]
      exact h25.trans (by decide)
    · rw [hi]
      exact Nat.mul_dvd_mul_left 2 h25
  have h9 := alt.resolve_right h25
  left
  rcases index with hi|hi
  · exact hi ▸ h9
  exfalso
  have hk : K ≠ ⊥ := by
    rintro rfl
    exact h25 (by simp)
  obtain ⟨k,hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
  have hp : IsPGroup 3 K := IsPGroup.of_card_dvd_pow (show Nat.card K ∣ 3^2 from h9)
  let _ : MulAction K (Fin 10) := MulAction.compHom (Fin 10) ((u 0).comp K.subtype)
  obtain ⟨a,ha⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (Fin 10)
    (by norm_num [Nat.card_eq_fintype_card])
  have fix (t : K) : u 0 t.val a = a := MulAction.mem_fixedPoints.mp ha t
  obtain ⟨n,hn⟩ := hp k
  have pw : k.val ^ 3 ^ n = 1 := congrArg K.subtype hn
  have un := (odd_prime R hR u eq faith k.val (fun h => hk1 (Subtype.ext h)) pw (by decide)).2 0
  obtain ⟨g,hg,g2⟩ := prime_witness (G := G) (p := 2)
    (by rw [Nat.card_eq_fintype_card, hi]; exact dvd_mul_right _ _)
  apply free_two R hR u eq faith g g2 hg 0 a
  apply un _ a _ (fix k)
  have hf := fix ⟨g⁻¹ * k.val * g,normal.conj_mem' k.val k.property g⟩
  change u 0 (g⁻¹ * k.val * g) a = a at hf
  rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at hf
  exact (u 0 g).symm_apply_eq.mp hf
