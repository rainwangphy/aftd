import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamDenseAnticode
import AFTD.Kb.Tcs.UlamRobustStructure
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_support_stability

Topic: combinatorics   Node: da39f008bcca

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Stability version of ulam_shared_supports needed after discarding a small fraction of rows in the local argument.

Suppose n=d+t with t at least four, t>2^54 (128 J²)^6. Associate at most J extra labels to each permutation in a family F. Assume every pair agrees on t labels chosen from a fixed t-set W and the extras associated to both. If F has at least 2t/(2t+1) times n falling d members, then there is one common order on t labels throughout the family.
-/

namespace ULocal
open Finset UBound

-- Retain three quarters in the collision estimate of UlamLiftedBallStrict.
private lemma ball_desc_loss (n k : ℕ) :
    n * n^k ≤ n * n.descFactorial k + k^2 * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have one : n * n.descFactorial k ≤ n.descFactorial (k+1) + k * n^k := by
      rw [Nat.descFactorial_succ]
      calc
        _ ≤ (n - k + k) * n.descFactorial k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [add_mul]
          exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    have inc : k^2 + k ≤ (k+1)^2 := by nlinarith
    rw [pow_succ n k]
    linarith only [Nat.mul_le_mul_left n ih, Nat.mul_le_mul_left n one,
      Nat.mul_le_mul_right (n^k*n) inc]

private lemma ball_desc_lower {m e : ℕ} (small : 4*e^2 < m) :
    3*m^e < 4*m.descFactorial e := by
  have mp : 0 < m := by omega
  have pw : 0 < m^e := by positivity
  by_contra! no
  linarith only [ball_desc_loss m e, Nat.mul_le_mul_left m no,
    Nat.mul_lt_mul_of_pos_right small pw]

lemma ball_loss {m e t h : ℕ} (eq : m = e+t) (he : 0 < h) (ht : 4 ≤ t)
    (room : 2^54*e^6 < m) (H : Fam m) (b : Word m) (Q : Pool m)
    (cover : Q.card + 2*h = e) (inside : ∀ a ∈ H, UBound.dist a b (univ \ Q) ≤ h) :
    (2*t+1)*H.card < (2*t)*m.descFactorial e := by
  by_cases h1 : h = 1
  · subst h
    have large := UBound.one_bound H b Q inside
    rw [show m - Q.card - 1 = t+1 by omega] at large
    have rhs : m.descFactorial e = (t+1)*(t+2)*m.descFactorial Q.card := by
      rw [show e = Q.card + 1 + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ,
        show m - (Q.card + 1) = t+1 by omega, show m - Q.card = t+2 by omega, ← mul_assoc]
    have ratio : (2*t+1)*((t+1)^2+1) < (2*t)*((t+1)*(t+2)) := by
      nlinarith only [ht, Nat.mul_le_mul_left t ht]
    have pos : 0 < m.descFactorial Q.card := Nat.descFactorial_pos.mpr (by omega)
    calc
      _ ≤ (2*t+1)*(((t+1)^2+1)*m.descFactorial Q.card) := Nat.mul_le_mul_left _ large
      _ = (2*t+1)*((t+1)^2+1)*m.descFactorial Q.card := (mul_assoc _ _ _).symm
      _ < (2*t)*((t+1)*(t+2))*m.descFactorial Q.card := Nat.mul_lt_mul_of_pos_right ratio pos
      _ = _ := by rw [rhs, mul_assoc (2*t)]
  have small : 4*e^2 < m :=
    (Nat.mul_le_mul (show 4 ≤ (2 : ℕ)^54 by decide)
      (Nat.pow_le_pow_right (by omega : 0 < e) (by decide : 2 ≤ 6))).trans_lt room
  have bound := UBound.large_twice H b Q (h := h) (by omega) cover small inside
  have lower := ball_desc_lower small
  have gap : 3*H.card < 2*m.descFactorial e := by omega
  calc
    _ ≤ (3*t)*H.card := Nat.mul_le_mul_right _ (by omega)
    _ = t*(3*H.card) := by ring
    _ < t*(2*m.descFactorial e) := Nat.mul_lt_mul_of_pos_left gap (by omega)
    _ = _ := by ring

end ULocal

namespace ULocal
open UBound Finset

-- The power estimate from ulam_dense_anticode with a factor two reserved
-- for the possible shortfall in the size of the family.
private lemma stability_power {m e : ℕ} (he : 0 < e) (room : 2^54*e^6 < m) :
    2*(2^50*e^6*m^(e-1)) < m.descFactorial e := by
  have quad : 4*e^2 < m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right he (show 2 ≤ 6 by decide))) room
    norm_num
  have pw : 0 < m^(e-1) := Nat.pow_pos (by omega)
  have low : 4*(2^50*e^6*m^(e-1)) < m^e := by
    calc
      _ = 2^52*e^6*m^(e-1) := by ring
      _ < m*m^(e-1) := Nat.mul_lt_mul_of_pos_right (by omega) pw
      _ = m^e := by rw [← pow_succ',show e-1+1=e by omega]
  have high := desc_lower quad
  omega

private lemma stability_dense {m e t M : ℕ} {ι : Type} [DecidableEq ι]
    (u : ι → Word m) (F : Finset ι) (eq : m = e+t) (ht : 4 ≤ t)
    (room : 2^54*e^6 < m) (anti : Dense u F e) (cap : Cap u F M) (mp : 0 < M)
    (big : (2*t)*(M*m.descFactorial e) ≤ (2*t+1)*F.card) :
    ∃ R : Pool m, ∃ b : Word m, R.card = e ∧ ∀ i ∈ F, Same (u i) b (univ \ R) := by
  classical
  have half : M*m.descFactorial e ≤ 2*F.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    calc
      _ ≤ (2*t+1)*F.card := big
      _ ≤ (2*t*2)*F.card := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have weak : 2^51*e^6 < m := by omega
  by_cases z : e = 0
  · subst e
    rw [Nat.descFactorial_zero,mul_one] at half
    have fp : 0 < F.card := by omega
    have trivialCap : Cap u F F.card := by
      intro S sf
      by_cases ne : S.Nonempty
      · have pos : 1 ≤ (S.image u).card := card_pos.mpr (ne.image u)
        exact (card_le_card sf).trans (by simpa using Nat.mul_le_mul_left F.card pos)
      simp [not_nonempty_iff_eq_empty.mp ne]
    exact sharp u F weak anti trivialCap fp (by simp)
  have he := Nat.pos_of_ne_zero z
  have large : M*(2^50*e^6*m^(e-1)) < F.card := by
    have strict : 2*(M*(2^50*e^6*m^(e-1))) < 2*F.card := by
      calc
        _ = M*(2*(2^50*e^6*m^(e-1))) := by ring
        _ < M*m.descFactorial e := Nat.mul_lt_mul_of_pos_left (stability_power he room) mp
        _ ≤ _ := half
    exact Nat.lt_of_mul_lt_mul_left strict
  obtain ⟨R,h,b,cover,inside⟩ := ulam_robust_structure u F he (by omega) anti cap large
  have zero : h = 0 := by
    by_contra! h0
    have small := ball_loss eq (Nat.pos_of_ne_zero h0) ht room (F.image u) b R cover
      (by rintro _ hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; exact inside i hi)
    apply (Nat.mul_lt_mul_of_pos_left small mp).not_ge
    calc
      M*((2*t)*m.descFactorial e) = (2*t)*(M*m.descFactorial e) := by ring
      _ ≤ (2*t+1)*F.card := big
      _ ≤ (2*t+1)*(M*(F.image u).card) := Nat.mul_le_mul_left _ (cap F Subset.rfl)
      _ = M*((2*t+1)*(F.image u).card) := by ring
  exact ⟨R,b,by omega,fun i hi => UBound.same_zero (by have := inside i hi; omega)⟩

lemma project_stable {n d t : ℕ} (F : Fam n) (Y : Pool n) (ty : t ≤ Y.card)
    (dn : n = d+t) (ht : 4 ≤ t) (room : 2^54*(Y.card-t)^6 < Y.card)
    (anti : ∀ a ∈ F, 128*(F.filter fun b => Y.card-t < UBound.dist a b Y).card ≤ F.card)
    (big : (2*t)*n.descFactorial d ≤ (2*t+1)*F.card) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ a ∈ F, Same a v V := by
  classical
  let m := Y.card
  let M := n.descFactorial (n-m)
  have mn : m ≤ n := by simpa using card_le_univ Y
  have eq : n.descFactorial d = M*m.descFactorial (m-t) := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (show n-m ≤ d by omega)
    rw [show n-(n-m)=m by omega,show d-(n-m)=m-t by omega,mul_comm] at h
    exact h.symm
  have mp : 0 < M := Nat.descFactorial_pos.mpr (Nat.sub_le n m)
  obtain ⟨u,e,_,rel,measure,limit,onto⟩ := project Y (m := m) rfl
  have near : Dense u F (m-t) := by
    intro a ha
    simpa only [measure] using anti a ha
  rw [eq] at big
  obtain ⟨R,b,rc,keep⟩ := stability_dense u F (show m = (m-t)+t by omega)
    ht room near (limit F) mp big
  obtain ⟨v,vb⟩ := onto b
  let S := (univ \ R).image e
  have sc : S.card = t := by
    unfold S
    rw [card_image_of_injective _ e.injective,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,rc]
    omega
  refine ⟨S,v,sc,?_⟩
  intro a ha
  exact (rel a v (univ \ R)).mp (by rw [vb]; exact keep a ha)

end ULocal
open Finset UBound

theorem ulam_support_stability {n d t J : ℕ} (dn : n = d+t) (F : Fam n)
    (W : Pool n) (R : Word n → Pool n) (wt : W.card = t)
    (size : ∀ a ∈ F, (R a).card ≤ J) (room : 2^54*(128*J^2)^6 < t) (ht : 4 ≤ t)
    (common : ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ W ∪ (R a ∩ R b), t ≤ S.card ∧ Same a b S)
    (big : (2*t)*n.descFactorial d ≤ (2*t+1)*F.card) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ a ∈ F, Same a v V := by
  have ne : F.Nonempty := by
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    have large := (Nat.mul_pos (show 0 < 2*t by omega) pos).trans_le big
    exact card_pos.mp (Nat.pos_of_mul_pos_left large)
  obtain ⟨Y,wy,ys,h⟩ := ULocal.heavy F W R ne wt size common
  have ty := wt.symm.le.trans (card_le_card wy)
  have lim : 2^54*(Y.card-t)^6 < Y.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (room.trans_le ty)
    omega
  exact ULocal.project_stable F Y ty dn ht lim h big
