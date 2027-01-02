import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSharedSupports
import AFTD.Kb.Tcs.UlamDenseAnticode
import AFTD.Kb.Tcs.UlamRobustStructure
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_support_radius_one

Topic: combinatorics   Node: 3a791fa30988

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

In the setting of ulam_support_stability suppose t≥64, n=d+t, and the family has size at least four fifths of n!/t!. The common t-subsequences are supported on the union of a fixed t-set with the intersection of row supports each of size at most J, with 2^54(128J²)^6<t. Then there is h equal to zero or one and a set of t+2h labels where every member has distance at most h from one fixed order.
-/

namespace ULocal
open UBound Finset

-- Apply the collision estimate to two consecutive samples. This replaces
-- a factor of two by its square root without taking a real square root.
private lemma radius_one_loss {m e k : ℕ} (small : 16*e^2 < m) (up : 2*k ≤ m^e) :
    5*k < 4*m.descFactorial e := by
  have quad : 4*(e+e)^2 < m := by
    rw [show 4*(e+e)^2 = 16*e^2 by ring]
    exact small
  have low := UBound.desc_lower quad
  have prod := Nat.descFactorial_mul_descFactorial (n := m) (show e ≤ e+e by omega)
  rw [show e+e-e = e by omega] at prod
  rw [pow_add, ← prod] at low
  have cmp := Nat.mul_le_mul_right (m.descFactorial e)
    (Nat.descFactorial_le e (Nat.sub_le m e))
  by_contra! no
  nlinarith only [Nat.mul_le_mul no no, Nat.mul_le_mul up up, low, cmp,
    Nat.zero_le (k*k)]

private lemma radius_one_dense {m e M : ℕ} {ι : Type} [DecidableEq ι]
    (u : ι → Word m) (F : Finset ι) (room : 2^54*e^6 < m)
    (anti : Dense u F e) (cap : Cap u F M) (mp : 0 < M)
    (big : 4*(M*m.descFactorial e) ≤ 5*F.card) :
    ∃ (Q : Pool m) (b : Word m) (h : ℕ), Q.card + 2*h = e ∧ h ≤ 1 ∧
      ∀ i ∈ F, UBound.dist (u i) b (univ \ Q) ≤ h := by
  classical
  by_cases z : e = 0
  · subst e
    rw [Nat.descFactorial_zero,mul_one] at big
    have fp : 0 < F.card := by omega
    have trivialCap : Cap u F F.card := by
      intro S sf
      by_cases ne : S.Nonempty
      · have pos : 1 ≤ (S.image u).card := card_pos.mpr (ne.image u)
        exact (card_le_card sf).trans (by simpa using Nat.mul_le_mul_left F.card pos)
      simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨Q,b,eq,same⟩ := sharp u F (e := 0) (by omega) anti trivialCap fp (by simp)
    exact ⟨Q,b,0,by omega,by omega,fun i hi => (UBound.dist_zero (same i hi)).le⟩
  have he := Nat.pos_of_ne_zero z
  have small : 16*e^2 < m := by
    refine lt_of_le_of_lt (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right he (show 2 ≤ 6 by decide))) room
    norm_num
  have quad : 4*e^2 < m := by omega
  have pw : 0 < m^(e-1) := Nat.pow_pos (by omega)
  have low : 4*(2^50*e^6*m^(e-1)) < m^e := by
    calc
      _ = 2^52*e^6*m^(e-1) := by ring
      _ < m*m^(e-1) := Nat.mul_lt_mul_of_pos_right (by omega) pw
      _ = m^e := by rw [← pow_succ', show e-1+1=e by omega]
  have high := UBound.desc_lower quad
  have strict : 2*(2^50*e^6*m^(e-1)) < m.descFactorial e := by omega
  have large : M*(2^50*e^6*m^(e-1)) < F.card := by
    have step := Nat.mul_lt_mul_of_pos_left strict mp
    rw [mul_left_comm M 2] at step
    omega
  obtain ⟨Q,h,b,cover,inside⟩ := ulam_robust_structure u F he (by omega) anti cap large
  refine ⟨Q,b,h,cover,?_,inside⟩
  by_contra! highRadius
  have bound := UBound.large_twice (F.image u) b Q (h := h) (by omega) cover quad
    (by rintro _ hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; exact inside i hi)
  have loss := radius_one_loss small bound
  apply (Nat.mul_lt_mul_of_pos_left loss mp).not_ge
  calc
    M*(4*m.descFactorial e) = 4*(M*m.descFactorial e) := mul_left_comm _ _ _
    _ ≤ 5*F.card := big
    _ ≤ 5*(M*(F.image u).card) := Nat.mul_le_mul_left _ (cap F Subset.rfl)
    _ = M*(5*(F.image u).card) := mul_left_comm _ _ _

private lemma radius_one_project {n d t : ℕ} (F : Fam n) (Y : Pool n)
    (ty : t ≤ Y.card) (dn : n = d+t) (room : 2^54*(Y.card-t)^6 < Y.card)
    (anti : ∀ a ∈ F, 128*(F.filter fun b => Y.card-t < UBound.dist a b Y).card ≤ F.card)
    (big : 4*n.descFactorial d ≤ 5*F.card) :
    ∃ (V : Pool n) (b : Word n) (h : ℕ), V.card = t+2*h ∧ h ≤ 1 ∧
      ∀ a ∈ F, UBound.dist a b V ≤ h := by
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
  obtain ⟨Q,b,h,qc,h1,keep⟩ := radius_one_dense u F room near (limit F) mp big
  obtain ⟨v,vb⟩ := onto b
  let V := (univ \ Q).image e
  have vc : V.card = t+2*h := by
    unfold V
    rw [card_image_of_injective _ e.injective,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    omega
  refine ⟨V,v,h,vc,h1,?_⟩
  intro a ha
  have kh := keep a ha
  rw [← vb] at kh
  obtain ⟨D,_,eqD,ok⟩ := deletion (u a) (u v) (univ \ Q)
  have size : (D.image e).card ≤ h := by
    rw [card_image_of_injective _ e.injective,eqD]
    exact kh
  refine (UBound.dist_le (U := D.image e) (((rel a v _).mp ok).mono ?_)).trans size
  intro x hx
  obtain ⟨xy,nd⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp xy
  exact mem_image_of_mem e (mem_sdiff.mpr ⟨hi,fun h => nd (mem_image_of_mem e h)⟩)

end ULocal
open Finset UBound

theorem ulam_support_radius_one {n d t J : ℕ} (dn : n = d+t) (F : Fam n)
    (W : Pool n) (R : Word n → Pool n) (wt : W.card = t)
    (size : ∀ a ∈ F, (R a).card ≤ J) (room : 2^54*(128*J^2)^6 < t) (ht : 64 ≤ t)
    (common : ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ W ∪ (R a ∩ R b), t ≤ S.card ∧ Same a b S)
    (big : 4*n.descFactorial d ≤ 5*F.card) :
    ∃ (V : Pool n) (b : Word n) (h : ℕ), V.card = t+2*h ∧ h ≤ 1 ∧
      ∀ a ∈ F, UBound.dist a b V ≤ h := by
  have ne : F.Nonempty := by
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    exact card_pos.mp (by omega)
  obtain ⟨Y,wy,ys,h⟩ := ULocal.heavy F W R ne wt size common
  have ty := wt.symm.le.trans (card_le_card wy)
  have lim : 2^54*(Y.card-t)^6 < Y.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (room.trans_le ty)
    omega
  exact ULocal.radius_one_project F Y ty dn lim h big
