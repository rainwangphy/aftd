import AFTD.Prelude
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuSplitLinearFirstPair
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.LuRoughRootWindowVariance

/-!
# lu_cube_paired_windows

Topic: graphs   Node: 30227f8f15ba

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Controlling loss of the last compatible local choices at successive paired tests over a fixed field. Experiments 62948 and 62949.

Over a finite field of size q≥5, fix B nonzero with deg B+1=e+2d, a polynomial C of degree <d, and i<r≤d. For Y of degree <d impose the first i split tests at both X^e Y(X²) and X^e(C−Y)(X²) modulo B. These tests and the analogous i+1 paired tests are exactly membership of the top r slots in respective sets S,T of size at least (q−2)^r with 3|S|≤5|T|.
-/

set_option maxHeartbeats 1200000

namespace LUCube
open Polynomial Finset Classical LUCount LUPoly LUCover
noncomputable section
variable {F : Type} [Field F] [Fintype F] {P A B : F[X]} {n r : ℕ} {K : F}

open LUGap LUHeads
variable {d e i : ℕ}
def both (B C : F[X]) (e i : ℕ) (Y : F[X]) : Prop :=
  splitTest B (subst2 e Y) i ∧ splitTest B (subst2 e (C-Y)) i

def describes (d : ℕ) (S : Finset (Fin i → F)) (f : F[X] → Prop) : Prop :=
  ∀ Y : F[X], Y.degree < ↑d → (f Y ↔ headVec d i Y ∈ S)

lemma windows {C : F[X]} (b0 : B ≠ 0) (hb : B.natDegree+1=e+2*d)
    (hc : C.degree < ↑d) (hi : i ≤ d) :
    ∃ S : Finset (Fin i → F), describes d S (both B C e i) := by
  obtain ⟨T,_,h⟩ := lu_exact_split_windows b0 hb hi
  refine ⟨T.filter (fun v => headVec d i C - v ∈ T),fun Y hy => ?_⟩
  have eq : headVec d i (C-Y) = headVec d i C-headVec d i Y := by ext; simp [headVec]
  rw [both,mem_filter,h Y hy,h _ ((degree_sub_le ..).trans_lt (max_lt hc hy)),eq]

omit [Field F] in
lemma fibres (S : Finset (Fin i → F)) (T : Finset (Fin (i+1) → F)) (q : ℕ)
    (f : ∀ w ∈ S, ∃ D : Finset F, q ≤ D.card ∧
      ∀ x ∈ D, Fin.cons (α:=fun _ : Fin (i+1) => F) x w ∈ T) :
    S.card*q ≤ T.card := by
  let g := Fin.tail (α:=fun _ : Fin (i+1) => F)
  have l (w) (hw : w ∈ S) : q ≤ (T.filter fun v => g v=w).card := by
    obtain ⟨D,hd,u⟩ := f w hw
    refine hd.trans (card_le_card_of_injOn (fun x => Fin.cons (α:=fun _ : Fin (i+1) => F) x w) ?_ ?_)
    · intro x hx
      exact mem_filter.mpr ⟨u x hx,by simp [g]⟩
    · intro x _ y _ he
      simpa using congrFun he 0
  have u := sum_le_sum l
  rw [sum_const,smul_eq_mul] at u
  apply u.trans
  have a := sum_fiberwise T g (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at a
  exact le_trans (sum_le_sum_of_subset (subset_univ S)) a.le

lemma branch {C : F[X]} (b0 : B≠0) (hb : B.natDegree+1=e+2*d)
    (hc : C.degree < ↑d) (hi : i<d)
    {S : Finset (Fin i → F)} {T : Finset (Fin (i+1) → F)}
    (s : describes d S (both B C e i)) (t : describes d T (both B C e (i+1))) :
    S.card*(Nat.card F-2) ≤ T.card := by
  apply fibres
  intro w hw
  obtain ⟨Y,hy,rfl⟩ := realize (show i≤d by omega) w
  obtain ⟨a,b⟩ := (s Y hy).mpr hw
  obtain ⟨z,j⟩ := forbidden b0 hb hi hy a
  obtain ⟨u,k⟩ := forbidden b0 hb hi ((degree_sub_le C Y).trans_lt (max_lt hc hy)) b
  let v := C.coeff (d-i-1)-u
  refine ⟨(univ.erase z).erase v,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    apply le_trans _ pred_card_le_card_erase
    rw [card_erase_of_mem (mem_univ z),card_univ]
    omega
  intro x hx
  obtain ⟨xv,p⟩ := mem_erase.mp hx
  have xz := (mem_erase.mp p).1
  obtain ⟨Z,hz,eq⟩ := realize hi (Fin.cons (α:=fun _ : Fin (i+1) => F) x (headVec d i Y))
  have eq' : headVec d i Z=headVec d i Y := by
    rw [←tail_head hi,eq];simp
  have e' : Z.coeff (d-i-1)=x := by
    simpa [headVec, Nat.sub_sub] using congrFun eq 0
  have h : headVec d i (C-Z)=headVec d i (C-Y) := by
    ext l
    simp only [headVec,coeff_sub]
    rw [show Z.coeff (d-i+l.val)=Y.coeff (d-i+l.val) from congrFun eq' l]
  rw [←eq,←t Z hz]
  refine ⟨(j Z hz eq').mpr (e' ▸ xz), (k _ ((degree_sub_le ..).trans_lt (max_lt hc hz)) h).mpr ?_⟩
  rw [coeff_sub,e']
  intro eq
  apply xv
  unfold v
  linear_combination -eq


lemma grow {S : Finset (Fin i → F)} {f : F[X] → Prop}
    (s : describes d S f) (hi : i ≤ r) (hr : r ≤ d) :
    ∃ T : Finset (Fin r → F), T.card = S.card * Nat.card F^(r-i) ∧ describes d T f := by
  induction r, hi using Nat.le_induction with
  | base => exact ⟨S,by simp,s⟩
  | succ j hj ih =>
    obtain ⟨U,hu,u⟩ := ih (by omega)
    let H := fun v : Fin (j+1) → F => Fin.tail (α:=fun _ : Fin (j+1) => F) v
    let T := univ.filter fun v => H v ∈ U
    have h : T.card = (U ×ˢ (univ : Finset F)).card := by
      refine card_bij' (fun v _ => (H v,v 0))
        (fun p _ => Fin.cons (α:=fun _ : Fin (j+1) => F) p.2 p.1) ?_ ?_ ?_ ?_
      · exact fun v hv => mem_product.mpr ⟨(mem_filter.mp hv).2,mem_univ _⟩
      · intro p hp
        simpa [T,H] using (mem_product.mp hp).1
      · intro v _
        simp [H]
      · intro p _
        simp [H]
    refine ⟨T,?_,?_⟩
    · rw [h,card_product,card_univ,hu,show j+1-i=j-i+1 by omega,pow_succ,
        Nat.card_eq_fintype_card,mul_assoc]
    intro Y hy
    simp only [T,mem_filter,mem_univ,true_and,H,tail_head hr,u Y hy]

lemma size {C : F[X]} (b0 : B≠0) (hb : B.natDegree+1=e+2*d)
    (hc : C.degree < ↑d) (hi : i≤d) {S : Finset (Fin i → F)}
    (s : describes d S (both B C e i)) : (Nat.card F-2)^i ≤ S.card := by
  induction i with
  | zero =>
    rw [pow_zero]
    have y : (0:F[X]).degree < ↑d := by simp
    exact card_pos.mpr ⟨headVec d 0 0,(s _ y).mp ⟨LUAffine.initial b0 _,LUAffine.initial b0 _⟩⟩
  | succ j ih =>
    obtain ⟨U,h⟩ := windows b0 hb hc (show j ≤ d by omega)
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (ih (by omega) h)).trans (branch b0 hb hc hi h s)

end
end LUCube

open Polynomial Finset Classical LUCube in
theorem lu_cube_paired_windows {F : Type} [Field F] [Fintype F] {i r d e : ℕ} {B C : F[X]}
    (hq : 5≤Nat.card F) (b0 : B≠0) (hb : B.natDegree+1=e+2*d)
    (hc : C.degree < ↑d) (hi : i<r) (hr : r ≤ d) :
    ∃ S T : Finset (Fin r → F), describes d S (both B C e i) ∧
      describes d T (both B C e (i+1)) ∧
      (Nat.card F-2)^r ≤ S.card ∧ (Nat.card F-2)^r ≤ T.card ∧ 3*S.card ≤ 5*T.card := by
  obtain ⟨U,u⟩ := windows b0 hb hc (show i≤d by omega)
  obtain ⟨V,v⟩ := windows b0 hb hc (show i+1≤d by omega)
  obtain ⟨S,hs,s⟩ := grow u hi.le hr
  obtain ⟨T,ht,t⟩ := grow v hi hr
  have m {a : ℕ} (ha : a≤r) : (Nat.card F-2)^r ≤ (Nat.card F-2)^a * Nat.card F^(r-a) := by
    calc
      _ = (Nat.card F-2)^a * (Nat.card F-2)^(r-a) := by rw [←pow_add,Nat.add_sub_of_le ha]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  refine ⟨S,T,s,t,?_,?_,?_⟩
  · rw [hs]
    exact (m hi.le).trans (Nat.mul_le_mul_right _ (LUCube.size b0 hb hc (by omega) u))
  · rw [ht]
    exact (m hi).trans (Nat.mul_le_mul_right _ (LUCube.size b0 hb hc (by omega) v))
  have z := branch b0 hb hc (show i<d by omega) u v
  have y : 3 * Nat.card F ≤ 5 * (Nat.card F - 2) := by omega
  rw [hs,ht,show r-i=r-(i+1)+1 by omega,pow_succ]
  nlinarith only [Nat.mul_le_mul_right (U.card*Nat.card F^(r-(i+1))) y,
    Nat.mul_le_mul_right (5*Nat.card F^(r-(i+1))) z]
