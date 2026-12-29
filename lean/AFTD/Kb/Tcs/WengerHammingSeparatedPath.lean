import AFTD.Prelude
import AFTD.Kb.Tcs.WengerPrimeNarrowCycles
import AFTD.Kb.Tcs.WengerMomentGridCoordinates
import AFTD.Kb.Tcs.HammingPathPrescribedDifferences

/-!
# wenger_hamming_separated_path

Topic: graphs   Node: fb801c9bce5e

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Prescribed distances within a prime cell.

For every field of prime order p at least seven, each k equal to p^p or p^p−1, and each 0≤d<p, there is a simple alternating path of k words F→F and k coordinate lines. Each line is encoded by its direction and the preceding word off that direction. It contains the next word whenever one follows. Outside the terminal direction a, the initial and last words differ exactly at a+3i for 1≤i≤d.
-/

namespace WGHam
open Finset
variable {F : Type*} [Field F] {n k p : ℕ}

def near (a b : F) : Prop := b-a=1 ∨ b-a = -1 ∨ b-a=2 ∨ b-a = -2

lemma sym {a b : F} (h : near a b) : near b a := by
  unfold near at *
  rw [← neg_sub b a]
  rcases h with h|h|h|h <;> simp [h]

lemma spread [CharP F p] (hp : 7 ≤ p) (e : F) (d : ℕ) (hd : d < p) :
    let t := fun i : ℕ => e+(i : F)*3
    Set.InjOn t (Set.Iic d) ∧ ∀ i < d, ¬ near (t i) (t (i+1)) := by
  intro t
  have ne (a : ℕ) (ha : 0<a) (h : a<p) : (a : F) ≠ 0 := by
    intro he
    have he' := (CharP.cast_eq_zero_iff F p _).mp he
    exact (Nat.not_le.mpr h) (Nat.le_of_dvd ha he')
  have h3 : (3 : F) ≠ 0 := by simpa using ne 3 (by omega) (by omega)
  refine ⟨?_,?_⟩
  · intro i hi j hj hij
    have h : (i : F) * 3 = (j : F) * 3 := add_left_cancel hij
    exact CharP.natCast_injOn_Iio F p (Set.mem_Iio.mpr (lt_of_le_of_lt hi hd))
      (Set.mem_Iio.mpr (lt_of_le_of_lt hj hd)) (mul_right_cancel₀ h3 h)
  · intro i _ h
    unfold near at h
    rw [show t (i+1)-t i=3 by simp only [t,Nat.cast_add,Nat.cast_one]; ring] at h
    rcases h with h|h|h|h
    · apply ne 2 (by omega) (by omega)
      push_cast
      linear_combination h
    · apply ne 4 (by omega) (by omega)
      push_cast
      linear_combination h
    · apply ne 1 (by omega) (by omega)
      push_cast
      linear_combination h
    · apply ne 5 (by omega) (by omega)
      push_cast
      linear_combination h

lemma exception [Fintype F] (y : ℕ → Fin (n+1) → F)
    (hn : 0 < n) (hy : Set.InjOn y (Set.Iio k))
    (hk : Fintype.card (Fin (n+1) → F) ≤ k+1)
    (hk' : 0 < k) :
    ∃ j < k, ∀ z : Fin (n+1) → F, z 0 ≠ y j 0 → ∃ i < k, y i = z := by
  classical
  let S := (range k).image y
  have sc : S.card = k := by
    rw [show S = (range k).image y by rfl,card_image_of_injOn,card_range]
    intro i hi j hj
    exact hy (mem_range.mp hi) (mem_range.mp hj)
  have small : Sᶜ.card ≤ 1 := by rw [card_compl,sc]; omega
  by_cases h : ∀ z : Fin (n+1) → F, z ∈ S
  · refine ⟨0,hk',fun z _ => ?_⟩
    simpa [S] using h z
  push Not at h
  obtain ⟨z,hz⟩ := h
  let w : Fin (n+1) → F := Fin.cons (α := fun _ => F) (z 0) (fun i => z i.succ + 1)
  have nw : w ≠ z := by
    intro e
    have h1 := congrFun e (Fin.succ ⟨0,by omega⟩)
    dsimp only [w] at h1
    rw [Fin.cons_succ] at h1
    exact one_ne_zero (add_left_cancel (h1.trans (add_zero _).symm))
  have yw : w ∈ S := by
    by_contra hw
    exact nw (card_le_one.mp small w (mem_compl.mpr hw) z (mem_compl.mpr hz))
  obtain ⟨j,hj,ej⟩ := mem_image.mp yw
  refine ⟨j,mem_range.mp hj,fun u hu => ?_⟩
  have hs : u ∈ S := by
    by_contra hh
    have h := card_le_one.mp small u (mem_compl.mpr hh) z (mem_compl.mpr hz)
    apply hu
    simp [ej,h,w]
  simpa [S] using hs

def cut (k a i : ℕ) := if a+1+i < k then a+1+i else a+1+i-k

lemma cut_data {a : ℕ} (ha : a < k) :
    Set.InjOn (cut k a) (Set.Iio k) ∧ (∀ i < k, cut k a i < k) ∧
    (∀ j < k, ∃ i < k, cut k a i=j) ∧ cut k a (k-1)=a ∧ (cut k a 0=a+1 ∨ (a+1=k ∧ cut k a 0=0)) ∧
    ∀ i, i+1 < k → cut k a (i+1)=cut k a i + 1 ∨
      (cut k a i+1=k ∧ cut k a (i+1)=0) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj h
    change i < k at hi
    change j < k at hj
    unfold cut at h
    split_ifs at h <;> omega
  · intro i hi; unfold cut; split_ifs <;> omega
  · intro j hj
    by_cases e : j≤a
    · refine ⟨k+j-(a+1),by omega,?_⟩
      unfold cut; split_ifs <;> omega
    · refine ⟨j-(a+1),by omega,?_⟩
      unfold cut; split_ifs <;> omega
  · unfold cut; split_ifs <;> omega
  · unfold cut; split_ifs <;> omega
  · intro i hi; unfold cut; split_ifs <;> omega

end WGHam

open WGHam
set_option maxHeartbeats 1700000

theorem wenger_hamming_separated_path (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp7 : 7 ≤ p)
    (k : ℕ) (hk : k = p^p ∨ k = p^p-1) (d : ℕ) (hd : d < p) :
    ∃ (x : ℕ → F → F) (t : ℕ → F), Set.InjOn x (Set.Iio k) ∧
      (∀ i < k, ∀ j < k, t i = t j → (∀ z, z ≠ t i → x i z = x j z) → i=j) ∧
      (∀ i, i+1 < k → ∀ z, z ≠ t i → x (i+1) z = x i z) ∧
      (∀ z, z ≠ t (k-1) → (x 0 z ≠ x (k-1) z ↔
        ∃ i < d, t (k-1)+((i+1 : ℕ) : F)*3 = z)) := by
  classical
  let m := p-2
  have hm : m+2=p := by dsimp [m]; omega
  obtain ⟨X,Y,hX,hY,hXi,hYi,hstep,hnear⟩ :=
    wenger_prime_narrow_cycles F p hp hf (by omega) m hm k hk
  have hk' : 0 < k := by
    have := Nat.pow_le_pow_right hp.pos (show 1 ≤ p by omega)
    rw [pow_one] at this
    omega
  have hc : Fintype.card (Fin (m+2) → F) ≤ k+1 := by
    rw [Fintype.card_fun,Fintype.card_fin,hf,hm]
    omega
  obtain ⟨a,ha,hmiss⟩ := exception Y (by omega) hYi hc hk'
  obtain ⟨T,hT⟩ := wenger_moment_grid_coordinates F (m+1) (by omega)
  let D := fun y : Fin (m+2) → F => y 0
  let L := fun (v : F → F) (y : Fin (m+2) → F) =>
    ∀ j : Fin (m+1), y j.succ = y 0 * T.symm v j.castSucc - T.symm v j.succ
  have agree {v w : F → F} {y : Fin (m+2) → F} (hv : L v y) (hw : L w y) :
      ∀ z, z ≠ D y → v z = w z := by
    have e := (hT (T.symm v) (T.symm w) (D y)).mp (fun j => (hv j).symm.trans (hw j))
    simpa using e
  have unique {v w : F → F} {y z : Fin (m+2) → F} (hv : L v y) (hw : L w z)
      (he : D y=D z) (eq : ∀ s, s ≠ D y → v s=w s) : y=z := by
    have ht := (hT (T.symm v) (T.symm w) (D y)).mpr (by simpa using eq)
    funext j
    cases j using Fin.cases with
    | zero => exact he
    | succ j =>
      rw [hv j,hw j]
      change y 0=z 0 at he
      change D y * _ - _ = z 0 * _ - _
      rw [ht]
      exact congrArg (fun t => t * T.symm w j.castSucc - T.symm w j.succ) he
  have left (i : ℕ) (hi : i < k) : L (T (X i)) (Y i) := by
    intro j
    rw [T.symm_apply_apply]
    exact eq_sub_of_add_eq (hstep i hi j).1
  have right (i : ℕ) (hi : i < k) : L (T (X (i+1))) (Y i) := by
    intro j
    rw [T.symm_apply_apply]
    exact eq_sub_of_add_eq (hstep i hi j).2
  obtain ⟨inj,lt,surj,last,start,next⟩ := cut_data ha
  let x := fun i => T (X (cut k a i))
  let l := fun i => Y (cut k a i)
  have xi : Set.InjOn x (Set.Iio k) := by
    intro i hi j hj e
    exact inj hi hj (hXi (lt i hi) (lt j hj) (T.injective e))
  have li : Set.InjOn l (Set.Iio k) := by
    intro i hi j hj e
    exact inj hi hj (hYi (lt i hi) (lt j hj) e)
  have xl (i : ℕ) (hi : i < k) : L (x i) (l i) := left _ (lt i hi)
  have move (i : ℕ) (hi : i+1 < k) : L (x (i+1)) (l i) ∧ near (D (l i)) (D (l (i+1))) := by
    have h : L (T (X (cut k a i+1))) (l i) ∧ near (D (l i)) (D (Y (cut k a i+1))) :=
      ⟨right _ (lt i (by omega)),hnear _ (lt i (by omega))⟩
    rcases next i hi with e|⟨e,e'⟩
    · simpa only [x,l,e] using h
    · rw [e,hX,hY] at h
      simpa only [x,l,e'] using h
  have init : L (x 0) (Y a) ∧ near (D (Y a)) (D (l 0)) := by
    have h : L (T (X (a+1))) (Y a) ∧ near (D (Y a)) (D (Y (a+1))) :=
      ⟨right _ ha,hnear _ ha⟩
    rcases start with e|⟨e,e'⟩
    · simpa only [x,l,e] using h
    · rw [e,hX,hY] at h
      simpa only [x,l,e'] using h
  let t := fun i : ℕ => D (Y a)+(i : F)*3
  obtain ⟨tin,far⟩ := spread hp7 (D (Y a)) d hd
  have t0 : t 0 = D (Y a) := by simp [t]
  have avail (i : ℕ) (hi : i < d) (v : F → F) :
      ∃ r < k, D (l r)=t (i+1) ∧ L v (l r) := by
    let y : Fin (m+2) → F := Fin.cons (α := fun _ => F) (t (i+1))
      (fun j => t (i+1) * T.symm v j.castSucc - T.symm v j.succ)
    have y0 : D y = t (i+1) := by simp [D,y]
    have ne : D y ≠ D (Y a) := by
      rw [y0,← t0]
      intro h
      have := tin (show i+1 ≤ d by omega) (show 0 ≤ d by omega) h
      omega
    obtain ⟨j,hj,ej⟩ := hmiss y ne
    obtain ⟨r,hr,er⟩ := surj j hj
    have he : l r=y := by simp only [l,er,ej]
    refine ⟨r,hr,he.symm ▸ y0,?_⟩
    rw [he]
    intro u
    simp [y]
  obtain ⟨v,b,vi,bi,vl,vr,last',diff⟩ :=
    hamming_path_prescribed_differences D L agree near sym k d t tin far x l xi li xl
      (fun i hi => (move i hi).1) (by rw [t0]; exact init.2)
      (fun i hi hi' => by
        have h := (move (i-1) (by omega)).2
        rwa [show i-1+1=i by omega] at h) avail
  have be : b (k-1)=Y a := by rw [last']; simp only [l,last]
  refine ⟨v,fun i => D (b i),vi,?_,?_,?_⟩
  · intro i hi j hj he eq
    exact bi hi hj (unique (vl i hi) (vl j hj) he eq)
  · intro i hi
    exact agree (vr i hi) (vl i (by omega))
  · intro z hz
    dsimp only at hz ⊢
    rw [be] at hz ⊢
    have e := agree init.1 (show L (v (k-1)) (Y a) by rw [← be]; exact vl _ (by omega)) z hz
    rw [← e]
    exact diff z
