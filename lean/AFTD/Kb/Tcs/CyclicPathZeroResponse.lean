import AFTD.Prelude

/-!
# cyclic_path_zero_response

Topic: combinatorics   Node: 9b90b4068390

Provenance: helper lemma. OP-4854, IN-3777. Endpoint lemma for two cyclic paths. Motivated by the endpoint criterion in arXiv:2611.40762 §3 and the coprime cycle shifts in OP-3393. Experiment 98163.

Let q be odd and at least 3. Suppose a, a+b and the natural difference b−a are coprime to q and 2(a+b) divides q−1. A function on residues modulo q with values in the two-element field vanishes at zero. If the sum of the four translates by ±a and ±b vanishes everywhere except possibly at zero, a and b, then the function also vanishes at both a and b.
-/

namespace CP
open Finset
variable {q : ℕ} [NeZero q]
abbrev B := ZMod 2
def op (a b : ZMod q) (x : ZMod q → B) (t : ZMod q) : B :=
  x (t+a) + x (t-a) + (x (t+b) + x (t-b))

lemma zadd (a b : B) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = b := by rw [← add_assoc, h, zero_add]
  rintro rfl
  exact CharTwo.add_self_eq_zero _

lemma translate (x : ZMod q → B) (a : ZMod q) : ∑ u, x (u+a) = ∑ u, x u :=
  Equiv.sum_comp (Equiv.addRight a) x

lemma constant {d : ZMod q} (hd : IsUnit d) (x : ZMod q → B)
    (h : ∀ u, x (u+d) = x u) (u : ZMod q) : x u = x 0 := by
  have iter (m : ℕ) : x ((m : ZMod q)*d) = x 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  have e := iter (u * ↑(hd.unit⁻¹) : ZMod q).val
  rw [ZMod.natCast_zmod_val, mul_assoc, show (↑(hd.unit⁻¹) : ZMod q) * d = 1 from Units.inv_mul hd.unit, mul_one] at e
  exact e

lemma total (a b : ZMod q) (x : ZMod q → B) : ∑ t, op a b x t = 0 := by
  simp only [op, sub_eq_add_neg, sum_add_distrib, translate, CharTwo.add_self_eq_zero]

omit [NeZero q] in
lemma diff (a b : ZMod q) (x : ZMod q → B) (u : ZMod q) :
    op a b x (u+a) =
     (x u + x (u+(a-b))) + (x (u+(a+b)) + x (u+(a+b)+(a-b))) := by
  rw [op, add_sub_cancel_right,
    show u+(a+b)+(a-b) = u+a+a by abel, show u+(a-b) = u+a-b by abel, ← add_assoc u a b]
  abel

lemma kernel (odd : Odd q) {a b : ZMod q} (hp : IsUnit (a+b)) (hm : IsUnit (a-b))
    (x : ZMod q → B) (hz : x 0 = 0) (hx : ∀ u, u ≠ 0 → op a b x u = 0) : x = 0 := by
  have all (t) : op a b x t = 0 := by
    by_cases h : t = 0
    · subst t
      have z := total a b x
      rwa [sum_eq_single (0 : ZMod q) (fun j _ hj => hx j hj) (by simp)] at z
    exact hx t h
  let g := fun u => x u + x (u+(a-b))
  have inv (u) : g (u+(a+b)) = g u := by
    have e := all (u+a)
    rw [diff, zadd] at e
    exact e.symm
  have c := constant hp g inv
  have sum : ∑ t, g t = 0 := by
    simp only [g, sum_add_distrib, translate, CharTwo.add_self_eq_zero]
  have gz : g 0 = 0 := by
    rw [show (∑ t, g t) = ∑ _t : ZMod q, g 0 from sum_congr rfl (fun i _ => c i),
      sum_const, card_univ, ZMod.card] at sum
    obtain ⟨k, hk⟩ := odd
    have eq := congrArg (fun m : ℕ => m • g 0) hk
    change q • g 0 = (2*k+1) • g 0 at eq
    rw [two_mul, add_smul, add_smul, CharTwo.add_self_eq_zero, one_smul, zero_add] at eq
    exact eq.symm.trans sum
  funext u
  have hinv (t) : x (t+(a-b)) = x t := ((zadd _ _).mp ((c t).trans gz)).symm
  exact (constant hm x hinv u).trans hz

end CP
namespace CP
open Finset
variable {q : ℕ} [NeZero q]

lemma reindex {d : ZMod q} (hd : IsUnit d) (b : ZMod q) (g : ZMod q → B) :
    ∑ i ∈ range q, g (b + i*d) = ∑ t, g t := by
  let f : Fin q → ZMod q := fun i => b + (i.val : ZMod q) * d
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j e => ?_, by rw [Fintype.card_fin, ZMod.card]⟩
    have eq := congrArg ZMod.val (hd.mul_right_cancel (add_left_cancel
      (show b + (i.val : ZMod q)*d = b + (j.val : ZMod q)*d from e)))
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at eq
    exact Fin.ext eq
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => g (b + (i : ZMod q)*d))]
  exact Equiv.sum_comp (Equiv.ofBijective f bij) g

lemma paired (f : ℕ → B) (k : ℕ)
    (h : ∀ j, j < k → f (2*j+1) + f (2*j+2) = 0) :
    ∑ i ∈ range (2*k+1), f i = f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega, sum_range_succ, sum_range_succ,
      ih (fun j lt => h j (by omega)), add_assoc, h k (by omega), add_zero]

omit [NeZero q] in
lemma avoid {a b m j : ℕ} (odd : Odd q) (hd : IsUnit ((a : ZMod q)+b))
    (size : q = 2*(m*(a+b))+1) (hj : j < m*(a+b)) :
    ((2*j+2 : ℕ) : ZMod q) * (a+b : ZMod q) ≠ a := by
  intro eq
  have e : ((2*(m*(a+b))+1 : ℕ) : ZMod q) = 0 := by rw [← size, ZMod.natCast_self]
  have zero : ((2*(j+1+m*a) : ℕ) : ZMod q) = 0 := by
    apply hd.mul_right_cancel
    rw [zero_mul]
    push_cast at eq e ⊢
    linear_combination eq + (a : ZMod q) * e
  have dv := (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
    ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  have lt := Nat.le_of_dvd (by omega : 0 < j+1+m*a) dv
  rw [Nat.mul_add m a b] at hj size
  omega

lemma endpointEq {a b : ℕ} (odd : Odd q) (hp : Nat.Coprime (a+b) q)
    (hd : 2*(a+b) ∣ q-1) (x : ZMod q → B)
    (hx : ∀ t : ZMod q, t ≠ 0 → t ≠ a → t ≠ b → op a b x t = 0) : x a = x b := by
  obtain ⟨m, hm⟩ := hd
  have pos := NeZero.pos q
  have size : q = 2*(m*(a+b))+1 := by
    rw [mul_assoc, mul_comm (a+b)] at hm
    omega
  have hu : IsUnit ((a : ZMod q)+b) := by
    rw [← Nat.cast_add]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hp
  let d : ZMod q := a+b
  let g : ZMod q → B := fun t => x t + x (t+(a-b : ZMod q))
  let f : ℕ → B := fun i => g (b + (i : ZMod q)*d)
  have cancel (j : ℕ) (hj : j < m*(a+b)) : f (2*j+1) + f (2*j+2) = 0 := by
    let u : ZMod q := b + ((2*j+1 : ℕ) : ZMod q) * d
    have cut : u + a = ((2*j+2 : ℕ) : ZMod q) * d := by
      unfold u d
      push_cast
      ring
    have next : u + d = b + ((2*j+2 : ℕ) : ZMod q) * d := by
      unfold u
      push_cast
      ring
    have nz : ((2*j+2 : ℕ) : ZMod q)*d ≠ 0 := by
      intro e
      have iz := hu.mul_right_cancel (e.trans (zero_mul d).symm)
      have l := congrArg ZMod.val iz
      rw [ZMod.val_natCast_of_lt (by omega : 2*j+2 < q), ZMod.val_zero] at l
      omega
    have miss := avoid odd hu size hj
    have miss' := avoid (a := b) (b := a) (m := m) (j := j) odd
      (by rw [add_comm]; exact hu) (by rwa [add_comm b]) (by rwa [add_comm b])
    rw [add_comm (b : ZMod q)] at miss'
    have h := hx _ nz miss miss'
    rw [← cut, diff] at h
    change g u + g (u + d) = 0 at h
    rw [next] at h
    exact h
  have s : ∑ i ∈ range q, f i = 0 := by
    change ∑ i ∈ range q, g (b + (i : ZMod q)*d) = 0
    rw [reindex hu]
    simp only [g, sum_add_distrib, translate, CharTwo.add_self_eq_zero]
  have z : f 0 = 0 := (paired f _ cancel).symm.trans (by rw [← size]; exact s)
  symm
  simpa only [f, g, Nat.cast_zero, zero_mul, add_zero,
    show (b : ZMod q) + (a-b) = a by abel, zadd] using z
end CP
namespace CP
open Finset
variable {q : ℕ} [NeZero q]
lemma shift (x y : ZMod q → B) (d : ZMod q) :
    ∑ t, x t * y (t-d) = ∑ t, y t * x (t+d) := by
  rw [← translate (fun t => x t * y (t-d)) d]
  simp only [add_sub_cancel_right, mul_comm]

lemma alternating (a b : ZMod q) (x : ZMod q → B) :
    ∑ t, x t * op a b x t = 0 := by
  simp only [op, mul_add, sum_add_distrib, shift, CharTwo.add_self_eq_zero]

lemma dual (a b : ZMod q) (x y : ZMod q → B) :
    ∑ t, x t * op a b y t = ∑ t, y t * op a b x t := by
  simp only [op, mul_add, sum_add_distrib, shift]
  abel

lemma solve (odd : Odd q) {a b : ZMod q} (hp : IsUnit (a+b)) (hm : IsUnit (a-b))
    (ha : a ≠ 0) : ∃ y : ZMod q → B, y 0 = 0 ∧
      ∀ u, u ≠ 0 → op a b y u = if u = a then 1 else 0 := by
  let F : (ZMod q → B) → (ZMod q → B) := fun f u => if u = 0 then f 0 else op a b f u
  have inj : Function.Injective F := by
    intro f g eq
    apply sub_eq_zero.mp
    apply kernel odd hp hm
    · have e := congrFun eq 0
      exact sub_eq_zero.mpr (by simpa [F] using e)
    intro u hu
    have e := congrFun eq u
    simp only [F, if_neg hu] at e
    exact (show op a b (f-g) u = op a b f u - op a b g u by
      simp only [op, Pi.sub_apply]; abel).trans (sub_eq_zero.mpr e)
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp inj) (fun u => if u = a then 1 else 0)
  exact ⟨y, by simpa [F, Ne.symm ha] using congrFun hy 0,
    fun u hu => by simpa only [F, if_neg hu] using congrFun hy u⟩

lemma probe {a b : ZMod q} {y : ZMod q → B}
    (hy : ∀ u, u ≠ 0 → op a b y u = if u = a then 1 else 0)
    (x : ZMod q → B) (hz : x 0 = 0) : ∑ t, x t * op a b y t = x a := by
  have e (u) : x u * op a b y u = if u = a then x u else 0 := by
    by_cases h : u = 0
    · subst u; simp [hz]
    rw [hy u h]
    split <;> simp
  simp only [e, sum_ite_eq', mem_univ, if_true]
end CP
namespace CP

lemma diffunit {q a b : ℕ} (hq : 3 ≤ q) (hm : Nat.Coprime (b-a) q) :
    IsUnit ((a : ZMod q)-b) := by
  have le : a ≤ b := by
    by_contra! lt
    rw [Nat.sub_eq_zero_of_le lt.le, Nat.coprime_zero_left] at hm
    omega
  have u := (ZMod.isUnit_iff_coprime _ _).mpr hm
  rw [Nat.cast_sub le] at u
  simpa using u.neg

lemma sumunit {q a b : ℕ} (hp : Nat.Coprime (a+b) q) :
    IsUnit ((a : ZMod q)+b) := by
  rw [← Nat.cast_add]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hp

end CP

theorem cyclic_path_zero_response {q a b : ℕ} [NeZero q] (hq : 3 ≤ q)
    (odd : Odd q) (hp : Nat.Coprime (a+b) q) (hm : Nat.Coprime (b-a) q)
    (ha : Nat.Coprime a q) (hd : 2*(a+b) ∣ q-1)
    (x : ZMod q → ZMod 2) (hz : x 0 = 0)
    (hx : ∀ u : ZMod q, u ≠ 0 → u ≠ a → u ≠ b →
      x (u+a) + x (u-a) + (x (u+b) + x (u-b)) = 0) :
    x a = 0 ∧ x b = 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  have ne : (a : ZMod q) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).mpr ha).ne_zero
  obtain ⟨y, hy, src⟩ := CP.solve odd (CP.sumunit hp) (CP.diffunit hq hm) ne
  have ya : y a = 0 := (CP.probe src y hy).symm.trans (CP.alternating _ _ y)
  have yb : y b = 0 := by
    rw [← CP.endpointEq odd hp hd y, ya]
    intro t ht nat _
    rw [src t ht, if_neg nat]
  have xa : x a = 0 := by
    rw [← CP.probe src x hz, CP.dual]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : u = 0
    · rw [hu, hy, zero_mul]
    by_cases hua : u = a
    · rw [hua, ya, zero_mul]
    by_cases hub : u = b
    · rw [hub, yb, zero_mul]
    rw [show CP.op (a : ZMod q) b x u = 0 from hx u hu hua hub, mul_zero]
  exact ⟨xa, (CP.endpointEq odd hp hd x hx).symm.trans xa⟩
