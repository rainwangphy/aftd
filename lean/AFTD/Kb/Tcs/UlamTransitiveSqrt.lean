import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveGrowth
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_transitive_sqrt

Topic: combinatorics   Node: 0155d1e6883e

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Uniform explicit square-root regime of the finite bound ulam_transitive_growth. This partially answers the original question for growing diameter without assuming invariance under arbitrary permutations of d labels.

For t=n−d≥2^270 with t²≥1458n, every family of Ulam diameter at most d invariant under a transitive group of relabelings has strictly fewer than n!/t! members.
-/

namespace UGrow
open Finset UBound

lemma price {h n q : ℕ} (cost : 9*n*q ≤ h*h) :
    n.choose h * q^h ≤ h.factorial := by
  have up : h^h ≤ 3^h * h.factorial := by
    have e : Real.exp (h : ℝ) ≤ (3:ℝ)^h := by
      rw [← Real.exp_one_pow h]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (h : ℝ) (Nat.cast_nonneg h) h).trans e
    have le := (div_le_iff₀ (show (0:ℝ) < h.factorial by positivity)).mp ratio
    exact_mod_cast le
  have ch : h.factorial * n.choose h ≤ n^h := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^h*h.factorial by positivity)
  calc
    _ = 9^h * (h.factorial*n.choose h) * q^h := by ring
    _ ≤ 9^h * n^h * q^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ch)
    _ = (9*n*q)^h := by rw [mul_pow,mul_pow]
    _ ≤ (h*h)^h := Nat.pow_le_pow_left cost _
    _ = h^h*h^h := by rw [mul_pow]
    _ ≤ (3^h * h.factorial) * (3^h * h.factorial) := Nat.mul_le_mul up up
    _ = 9^h*h.factorial*h.factorial := by
      rw [show (9:ℕ) = 3*3 by decide,mul_pow]; ring

lemma excess {q h r b t : ℕ} (tpos : 0 < t) (hq : 2 ≤ q)
    (large : t^9 < q^b) (fit : b*t ≤ 9*(h*r)) :
    t.factorial < (q^h)^r := by
  have nine : (t^t)^9 < ((q^h)^r)^9 := by
    calc
      _ = (t^9)^t := by rw [← pow_mul,← pow_mul,mul_comm t 9]
      _ < (q^b)^t := Nat.pow_lt_pow_left large tpos.ne'
      _ = q^(b*t) := (pow_mul q b t).symm
      _ ≤ q^(9*(h*r)) := Nat.pow_le_pow_right (by omega) fit
      _ = _ := by rw [mul_comm 9 _,pow_mul,pow_mul]
  apply lt_of_le_of_lt (Nat.factorial_le_pow t)
  exact lt_of_not_ge (fun le => nine.not_ge (Nat.pow_le_pow_left le _))

lemma large_s {s t q : ℕ} (hs : 64 ≤ s) (hq : 2 ≤ q)
    (top : t < 2^11 * (s+1)^2 * q) : t^9 < q^(6*s) := by
  have bound (u : ℕ) (hu : 64 ≤ u) :
      (2^11 * (u+1)^2)^9 ≤ 2^(6*u-9) := by
    induction u, hu using Nat.le_induction with
    | base => decide +kernel
    | succ u hu ih =>
      have cube : (u+2)^3 ≤ 2 * (u+1)^3 := by
        have h := Nat.pow_le_pow_left (show 4 * (u+2) ≤ 5 * (u+1) by omega) 3
        rw [mul_pow, mul_pow] at h
        norm_num at h
        omega
      have step : (u+2)^18 ≤ 2^6 * (u+1)^18 := by
        calc
          (u+2)^18 = ((u+2)^3)^6 := pow_mul _ 3 6
          _ ≤ (2 * (u+1)^3)^6 := Nat.pow_le_pow_left cube 6
          _ = 2^6 * (u+1)^18 := by rw [mul_pow, ← pow_mul (u+1)]
      have splitPow (v : ℕ) : (2^11 * v^2)^9 = (2^11)^9 * v^18 := by
        rw [mul_pow, ← pow_mul v]
      rw [splitPow] at ih ⊢
      calc
        _ ≤ (2^11)^9 * (2^6 * (u+1)^18) := Nat.mul_le_mul_left _ step
        _ = 2^6 * ((2^11)^9 * (u+1)^18) := mul_left_comm _ _ _
        _ ≤ 2^6 * 2^(6*u-9) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [← pow_add, show 6 + (6*u-9) = 6*(u+1)-9 by omega]
  calc
    t^9 < (2^11 * (s+1)^2 * q)^9 := Nat.pow_lt_pow_left top (by decide)
    _ = (2^11 * (s+1)^2)^9 * q^9 := mul_pow _ _ _
    _ ≤ q^(6*s-9) * q^9 :=
      Nat.mul_le_mul_right _ ((bound s hs).trans (Nat.pow_le_pow_left hq _))
    _ = q^(6*s) := by rw [← pow_add, Nat.sub_add_cancel (show 9 ≤ 6*s by omega)]

lemma scale {n t : ℕ} (hn : 0 < n) (ht : 2^270 ≤ t) (bal : 4*t ≤ 3*n+4)
    (above : 1458*n ≤ t*t) :
    ∃ h r q : ℕ, 9*n*q ≤ h*h ∧ (r-1)*h ≤ n ∧
      (r-1)*h*((r-1)*h) ≤ n*(t+1-(h+h)) ∧ h+h ≤ t+1 ∧ t.factorial < (q^h)^r := by
  let s := Nat.sqrt (n/t)
  let q := t*t/(729*n)
  let h := t/8
  have tp : 0 < t := by omega
  have hs : 8*h ≤ t := by dsimp [h]; omega
  have hs' : t ≤ 9*h := by dsimp [h]; omega
  have qp : 2 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 729*n)).mpr
    nlinarith
  have price' : 9*n*q ≤ h*h := by
    have a : q*(729*n) ≤ t*t := Nat.div_mul_le_self _ _
    nlinarith [Nat.mul_le_mul hs' hs']
  have nl : s^2*t ≤ n :=
    (Nat.le_div_iff_mul_le tp).mp (Nat.sqrt_le' _)
  have nu : n < (s+1)^2*t :=
    (Nat.div_lt_iff_lt_mul tp).mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self s))
  have top : t < 2^11 * (s+1)^2 * q := by
    have e : t*t < (q+1)*(729*n) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self q)
    have z : t*t < 2^11*(s+1)^2*q*t := by
      calc
        _ < (q+1)*(729*n) := e
        _ ≤ (q+1)*(729*((s+1)^2*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ nu.le)
        _ = ((q+1)*729)*((s+1)^2*t) := by ring
        _ ≤ (2^11*q)*((s+1)^2*t) := Nat.mul_le_mul_right _ (by omega)
        _ = 2^11*(s+1)^2*q*t := by ring
    exact Nat.lt_of_mul_lt_mul_right z
  let c := t+1-(h+h)
  have clo : 3*t + 4 ≤ 4*c := by dsimp [c]; omega
  have small {x : ℕ} (room : x*x ≤ n*c) : x ≤ n := by
    have cn : c ≤ n := by dsimp [c]; omega
    by_contra! bad
    exact (Nat.mul_lt_mul_of_lt_of_lt bad (cn.trans_lt bad)).not_ge room
  by_cases far : 64 ≤ s
  · have room : (6*s-1)*h*((6*s-1)*h) ≤ n*c := by
      have le : (6*s-1)*h ≤ s*t :=
        (Nat.mul_le_mul_right h (Nat.sub_le (6*s) 1)).trans (by rw [mul_comm 6 s,mul_assoc]; exact Nat.mul_le_mul_left s (by omega))
      have le' : 4*((6*s-1)*h) ≤ 3*(s*t) := by
        nlinarith [Nat.mul_le_mul_left s hs,Nat.mul_le_mul_right h (Nat.sub_le (6*s) 1)]
      have le'' : 4*((6*s-1)*h) ≤ 4*(s*c) := by
        nlinarith [Nat.mul_le_mul_left s clo]
      calc
        _ ≤ s*t*(s*c) := Nat.mul_le_mul le (by omega)
        _ = s^2*t*c := by ring
        _ ≤ n*c := Nat.mul_le_mul_right _ nl
    refine ⟨h,6*s,q,price',small room,room,by omega,excess tp qp (large_s far qp top) ?_⟩
    nlinarith [Nat.mul_le_mul_right (6*s) hs']
  have room : (9-1)*h*((9-1)*h) ≤ n*c := by
    have lt : 4*t ≤ 3*n+4 := bal
    have a := Nat.mul_le_mul_right t lt
    have b := Nat.mul_le_mul_left n clo
    have c' : (9-1)*h ≤ t := by omega
    have tn : t ≤ n := by omega
    apply (Nat.mul_le_mul c' c').trans
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = 4*t*t := by ring
      _ ≤ (3*n+4)*t := a
      _ = n*(3*t)+4*t := by ring
      _ ≤ n*(3*t)+4*n := Nat.add_le_add_left (Nat.mul_le_mul_left 4 tn) _
      _ = n*(3*t+4) := by ring
      _ ≤ n*(4*c) := b
      _ = _ := by ring
  refine ⟨h,9,q,price',small room,room,by omega,?_⟩
  have upper : t < 2^23*q := by
    have a : (s+1)^2 ≤ 64^2 := Nat.pow_le_pow_left (by omega) _
    exact top.trans_le (Nat.mul_le_mul_right _ (by omega))
  have lb : 2^207 ≤ q := by omega
  have large : t^9 < q^10 := by
    calc
      _ < (2^23*q)^9 := Nat.pow_lt_pow_left upper (by decide)
      _ = 2^207*q^9 := by rw [mul_pow,← pow_mul]
      _ ≤ q*q^9 := Nat.mul_le_mul_right _ lb
      _ = q^10 := by ring
  apply excess tp qp large
  dsimp [h]
  omega

lemma band {n d t : ℕ} (hn : 0 < n) (sz : n = d + t) (F : Fam n) (ne : F.Nonempty)
    (ok : Anti F d)
    (tr : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F) :
    4*t ≤ 3*n + 4 := by
  obtain ⟨a,ha⟩ := ne
  -- An even prefix of size twice the rounded-down quarter works in all residues.
  let k := n / 4
  let S := univ.filter fun x => pos a x < 2*k
  have quarter : 4*k ≤ n := by omega
  have size : S.card = 2*k := by
    calc
      _ = (univ.filter fun x : Fin n => x.val < 2*k).card :=
        Finset.card_equiv a.symm (fun x => by unfold S; rw [mem_filter,mem_filter]; simp [pos])
      _ = 2*k := by rw [Fin.card_filter_val_lt, min_eq_right (show 2*k ≤ n by omega)]
  have small : S.card * S.card ≤ n * k := by
    rw [size]
    calc
      (2*k)*(2*k) = 4*k*k := by ring
      _ ≤ n*k := Nat.mul_le_mul_right _ quarter
  obtain ⟨g,keep,overlap⟩ := low hn F tr S small
  have front (x : Fin n) : x ∈ S.image g ↔ pos (a.trans g) x < 2*k := by
    change x ∈ S.image g ↔ pos a (g.symm x) < 2*k
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [g.symm_apply_apply]
      exact (mem_filter.mp hz).2
    · intro hx
      exact mem_image.mpr ⟨g.symm x,mem_filter.mpr ⟨mem_univ _,hx⟩,g.apply_symm_apply x⟩
  obtain ⟨D,sub,eq,agree⟩ := deletion a (a.trans g) univ
  have bound : D.card ≤ d := eq.le.trans (dist_of_lcs (ok a ha _ (keep a ha)))
  let U := (S ∩ S.image g) ∪ D
  have cap : U.card ≤ k + d := (card_union_le _ _).trans (Nat.add_le_add overlap bound)
  have one : S ⊆ U ∨ S.image g ⊆ U := by
    by_cases firstSide : S ⊆ U
    · exact Or.inl firstSide
    right
    obtain ⟨x,xs,xu⟩ := not_subset.mp firstSide
    intro y yg
    by_contra yu
    have xd : x ∉ D := fun z => xu (mem_union_right _ z)
    have yd : y ∉ D := fun z => yu (mem_union_right _ z)
    have xg : x ∉ S.image g := fun z => xu (mem_union_left _ (mem_inter.mpr ⟨xs,z⟩))
    have ys : y ∉ S := fun z => yu (mem_union_left _ (mem_inter.mpr ⟨z,yg⟩))
    have xa : pos a x < 2*k := (mem_filter.mp xs).2
    have ya : 2*k ≤ pos a y := le_of_not_gt fun z => ys (mem_filter.mpr ⟨mem_univ _,z⟩)
    have xb : 2*k ≤ pos (a.trans g) x := le_of_not_gt fun z => xg ((front x).mpr z)
    have yb := (front y).mp yg
    have lt := (agree x (mem_sdiff.mpr ⟨mem_univ _,xd⟩) y
      (mem_sdiff.mpr ⟨mem_univ _,yd⟩)).mp (xa.trans_le ya)
    exact (yb.trans_le xb).asymm lt
  have sufficesBound : 2*k ≤ k+d := by
    rcases one with left|right
    · exact size.symm.le.trans ((card_le_card left).trans cap)
    have le := (card_le_card right).trans cap
    rwa [card_image_of_injective _ g.injective,size] at le
  omega

end UGrow
open Finset UBound

theorem ulam_transitive_sqrt {n d t : ℕ} (size : n = d+t)
    (F : Fam n) (ok : Anti F d)
    (tr : ∀ x y : Fin n, ∃ g : Word n, g x = y ∧ ∀ a ∈ F, a.trans g ∈ F)
    (large : 2^270 ≤ t) (above : 1458*n ≤ t*t) :
    F.card * t.factorial < n.factorial := by
  by_cases ne : F.Nonempty
  · have hn : 0 < n := by omega
    have bal := UGrow.band hn size F ne ok tr
    obtain ⟨h,r,q,cost,rn,room,hht,gt⟩ := UGrow.scale hn large bal above
    have vh := UGrow.price cost
    have vk := (Nat.mul_le_mul_right (q^h) (Nat.choose_le_choose h rn)).trans vh
    have bd := ulam_transitive_growth (r := r) hn size F ok tr vh le_rfl vk room (by omega)
    exact (Nat.mul_lt_mul_of_pos_left gt (card_pos.mpr ne)).trans_le bd
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,zero_mul]
  exact Nat.factorial_pos _
