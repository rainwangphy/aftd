import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# rank_pair_sorted_shifts

Topic: social_choice   Node: 7e2fa6e5a396

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. First parity theorem for the rank-pair problem. See https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 for the unshifted question. Experiments 101426–101427. The second column is stretched by sorted deviations.

For any natural n, let T and L be integer lists on Fin n with T strictly increasing and L nondecreasing. Suppose there is a permutation Q on Fin n with T(i)−2i=L(Q(i)) for all i, using zero-based indices. Then the number of ordered pairs of permutations A,B on Fin n satisfying T(i)=A(i)+B(i)+L(B(i)) for every i is one modulo two.
-/

open Finset
open scoped Classical

namespace RankOdd

noncomputable section

variable {n : ℕ}

abbrev Pair (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

def sq (u : Fin n → ℤ) := ∑ i, (u i)^2

def base (T : Fin n → ℤ) (P : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  T i - 2 * (P i).val

def shifts (T : Fin n → ℤ) (x : Pair n) (j : Fin n) : ℤ :=
  T (x.2.symm j) - (x.1 (x.2.symm j)).val - j.val

def count (T L : Fin n → ℤ) : ZMod 2 :=
  ∑ x : Pair n, if shifts T x = L then 1 else 0

def orbit (u : Fin n → ℤ) := univ.image (fun Q : Equiv.Perm (Fin n) => u ∘ Q)

lemma sq_orbit {u v : Fin n → ℤ} (h : v ∈ orbit u) : sq v = sq u := by
  obtain ⟨P,_,rfl⟩ := mem_image.mp h
  exact Equiv.sum_comp P (fun i => (u i)^2)

lemma same_orbit (u v : Fin n → ℤ) (P : Equiv.Perm (Fin n)) :
    v ∘ P ∈ orbit u ↔ v ∈ orbit u := by
  simp only [orbit, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨Q, e⟩
    exact ⟨P.symm.trans Q, by funext i; simpa using congrFun e (P.symm i)⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨P.trans Q, rfl⟩

lemma sorted_unique {u v : Fin n → ℤ} (hu : Monotone u) (hv : Monotone v)
    (h : v ∈ orbit u) : v = u := by
  have eq := sq_orbit h
  obtain ⟨P,_,rfl⟩ := mem_image.mp h
  have le := (hv.monovary hu).sum_mul_comp_perm_le_sum_mul (σ := P)
  have small : (∑ i, (u (P i) - u i)^2) ≤ 0 := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
    simp only [sq,Function.comp_apply,pow_two] at eq le ⊢
    linarith
  funext i
  have : (u (P i) - u i)^2 ≤ 0 :=
    (single_le_sum (f:=fun j => (u (P j) - u j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans small
  exact sub_eq_zero.mp (by nlinarith : u (P i) - u i = 0)

lemma diagonal {T : Fin n → ℤ} (st : StrictMono T) (P : Equiv.Perm (Fin n))
    (le : sq (base T P) ≤ sq (base T (Equiv.refl _))) : P = Equiv.refl _ := by
  have h : Monotone (fun i : Fin n => (i.val : ℤ)) := by intro i j ij; dsimp; omega
  have hs : Monotone (fun i : Fin n => T i - (i.val : ℤ)) := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have := st (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      omega
  have bound := (hs.monovary h).sum_mul_comp_perm_le_sum_mul (σ := P)
  have eq := Equiv.sum_comp P (fun i => (i.val : ℤ)^2)
  have small : (∑ i, ((P i).val - (i.val : ℤ))^2) ≤ 0 := by
    simp only [sq, base, Equiv.refl_apply,sub_sq,mul_pow, sum_sub_distrib,sum_add_distrib,
      sub_mul, mul_assoc, ← mul_sum] at le bound ⊢
    have h1 (i : Fin n) (x : ℤ) : T i * (2*x) = 2 * (T i * x) := by ring
    have h2 (i : Fin n) : ((P i).val : ℤ) * i.val = (i.val : ℤ) * (P i).val := mul_comm _ _
    simp only [pow_two,h1,h2,← mul_sum] at eq le bound ⊢
    linarith
  ext i
  have : ((P i).val - (i.val : ℤ))^2 ≤ 0 :=
    (single_le_sum (f:=fun j => ((P j).val - (j.val : ℤ))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans small
  have e : (↑(P i).val : ℤ) - (i.val : ℤ) = 0 := by nlinarith
  simpa using sub_eq_zero.mp e

lemma double (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul]

lemma orbit_sum (T u : Fin n → ℤ) :
    ∑ v ∈ orbit u, count T v =
    ∑ P : Equiv.Perm (Fin n), if base T P ∈ orbit u then (1 : ZMod 2) else 0 := by
  let f (x : Pair n) : ZMod 2 := if shifts T x ∈ orbit u then 1 else 0
  have h : ∑ v ∈ orbit u, count T v = ∑ x : Pair n, f x := by
    unfold count
    rw [sum_comm]
    simp [f]
  have diag (P : Equiv.Perm (Fin n)) :
      f (P,P) = if base T P ∈ orbit u then 1 else 0 := by
    have e : shifts T (P,P) = base T P ∘ P.symm := by
      funext i
      simp [shifts,base]; ring
    simp only [f,e,same_orbit]
  have flip (x : Pair n) : f x = f x.swap := by
    have e : shifts T x = shifts T x.swap ∘ (x.2.symm.trans x.1) := by
      funext i
      simp [shifts]; ring
    unfold f
    simp only [e,same_orbit]
  let g (x : Pair n) : ZMod 2 := if x.1 = x.2 then 0 else f x
  have cancel : ∑ x : Pair n, g x = 0 := by
    apply sum_ninvolution Prod.swap
    · intro x
      by_cases c : x.1 = x.2
      · simp [g,c]
      · simpa [g,c,Ne.symm c,← flip x] using double (f x)
    · intro x gx he
      have hh : x.2 = x.1 := congrArg Prod.fst he
      exact gx (by simp [g,hh])
    · exact fun _ => mem_univ _
    · exact fun x => Prod.swap_swap x
  have v : ∑ P : Equiv.Perm (Fin n), (if base T P ∈ orbit u then (1 : ZMod 2) else 0) =
      ∑ x : Pair n, (if x.1 = x.2 then f x else 0) := by
    rw [Fintype.sum_prod_type]
    simp [diag]
  rw [h,v]
  trans ∑ x : Pair n, (g x + (if x.1 = x.2 then f x else 0))
  · exact sum_congr rfl (fun x _ => by by_cases c : x.1 = x.2 <;> simp [g,c])
  rw [sum_add_distrib,cancel,zero_add]

def shift (u : Fin n → ℤ) (W : Equiv.Perm (Fin n)) (j : Fin n) :=
  u (W.symm j) + ((W.symm j).val : ℤ) - j.val

def twist (W : Equiv.Perm (Fin n)) : Equiv.Perm (Pair n) where
  toFun x := (x.1,x.2.trans W)
  invFun x := (x.1,x.2.trans W.symm)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

lemma match_twist (T L : Fin n → ℤ) (x : Pair n) (W : Equiv.Perm (Fin n)) :
    shifts T (twist W x) = shift L W ↔ shifts T x = L := by
  have e : shifts T (twist W x) = shift (shifts T x) W := by
    funext j
    simp [shifts,twist,shift]
  rw [e]
  constructor
  · intro h
    funext i
    have eq := congrFun h (W i)
    simpa [shift] using eq
  · exact fun h => congrArg (fun v => shift v W) h

lemma shuffle (T L : Fin n → ℤ) (W : Equiv.Perm (Fin n)) :
    count T (shift L W) = count T L := by
  unfold count
  rw [← Equiv.sum_comp (twist W)]
  apply sum_congr rfl
  intro x _
  simp only [match_twist]

lemma collision {T L : Fin n → ℤ} {i j : Fin n}
    (ne : i ≠ j) (equal : L i + i.val = L j + j.val) : count T L = 0 := by
  let W := Equiv.swap i j
  have fix : shift L W = L := by
    funext a
    by_cases ai : a = i
    · simp only [ai,shift,W,Equiv.symm_swap,Equiv.swap_apply_left]; omega
    by_cases aj : a = j
    · simp only [aj,shift,W,Equiv.symm_swap,Equiv.swap_apply_right]; omega
    simp [shift,W,Equiv.swap_apply_of_ne_of_ne ai aj]
  unfold count
  apply sum_ninvolution (twist W)
  · intro x
    have e := match_twist T L x W
    rw [fix] at e
    simp only [e,double]
  · intro x _ h
    have e := congrArg (fun z : Pair n => z.2 (x.2.symm i)) h
    exact ne (by simpa [twist,W] using e.symm)
  · exact fun _ => mem_univ _
  · intro x
    ext <;> simp [twist,W]

lemma unsorted {T L : Fin n → ℤ} (nz : count T L ≠ 0) (uns : ¬Monotone L) :
    ∃ v, count T v ≠ 0 ∧ sq v < sq L := by
  cases n with
  | zero => exact (uns fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.monotone_iff_le_succ] at uns
    push Not at uns
    obtain ⟨a,ea⟩ := uns
    let i := a.castSucc
    let j := a.succ
    have ij : i < j := Fin.castSucc_lt_succ
    have val : (j.val : ℤ) = i.val + 1 := by simp [i,j]
    have dec : L j < L i := ea
    have diff : L j + 1 < L i := by
      by_contra! h
      exact nz (collision ij.ne (by omega))
    let v := shift L (Equiv.swap i j)
    refine ⟨v,by simpa only [v,shuffle] using nz,?_⟩
    have vi : v i = L j + 1 := by
      simp only [v,shift,Equiv.symm_swap,Equiv.swap_apply_left]; omega
    have vj : v j = L i - 1 := by
      simp only [v,shift,Equiv.symm_swap,Equiv.swap_apply_right]; omega
    let A := ({i,j} : Finset (Fin (n+1)))
    have sub : A ⊆ univ := subset_univ _
    have eq : (∑ k ∈ univ \ A, v k ^ 2) = ∑ k ∈ univ \ A, L k ^ 2 := by
      apply sum_congr rfl
      intro k hk
      simp [A] at hk
      simp [v,shift,Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    unfold sq
    rw [← sum_sdiff sub, ← sum_sdiff (f := fun k => L k ^ 2) sub,eq]
    simp [A,ij.ne,vi,vj]
    nlinarith

lemma self_orbit (v : Fin n → ℤ) : v ∈ orbit v :=
  mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩

lemma orbit_le {T : Fin n → ℤ} (st : StrictMono T) (u : Fin n → ℤ)
    (le : sq u ≤ sq (base T (Equiv.refl _))) :
    ∑ v ∈ orbit u, count T v =
      if base T (Equiv.refl _) ∈ orbit u then (1 : ZMod 2) else 0 := by
  rw [orbit_sum]
  apply sum_eq_single_of_mem _ (mem_univ _)
  intro P _ ne
  exact if_neg (fun h => ne (diagonal st P ((sq_orbit h).le.trans le)))

lemma in_image {T u : Fin n → ℤ} (nz : count T u ≠ 0) :
    u ∈ univ.image (shifts T) := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact mem_image.mpr ⟨x,mem_univ _,by by_contra! h; simp [h] at hx⟩

lemma main {T L : Fin n → ℤ} (st : StrictMono T) (ord : Monotone L)
    (re : base T (Equiv.refl _) ∈ orbit L) : count T L = 1 := by
  let V := (univ.image (shifts T)).filter fun v => count T v ≠ 0
  have mem {v : Fin n → ℤ} (h : count T v ≠ 0) : v ∈ V := mem_filter.mpr ⟨in_image h,h⟩
  have a := orbit_le st L (sq_orbit re).symm.le
  rw [if_pos re] at a
  obtain ⟨v,hv,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ w ∈ orbit L, count T w) ≠ 0 by rw [a]; exact one_ne_zero)
  obtain ⟨u,hu,least⟩ := exists_min_image V sq ⟨v,mem nz⟩
  have nu := (mem_filter.mp hu).2
  have sorted {w : Fin n → ℤ} (nw : count T w ≠ 0) (e : sq w = sq u) : Monotone w := by
    by_contra bad
    obtain ⟨x,nx,lt⟩ := unsorted nw bad
    exact (not_lt_of_ge (least x (mem nx))) (lt.trans_eq e)
  have su := sorted nu rfl
  have only : ∑ w ∈ orbit u, count T w = count T u := by
    refine sum_eq_single_of_mem _ (self_orbit u) ?_
    intro w hw ne
    by_contra! nw
    exact ne (sorted_unique su (sorted nw (sq_orbit hw)) hw)
  have le := least v (mem nz)
  rw [sq_orbit hv,← sq_orbit re] at le
  rw [orbit_le st u le] at only
  by_cases e : base T (Equiv.refl _) ∈ orbit u
  · obtain ⟨P,_,eq⟩ := mem_image.mp re
    rw [← eq] at e
    have same := sorted_unique su ord ((same_orbit u L P).mp e)
    rw [same,← only,if_pos (eq ▸ e)]
  · rw [if_neg e] at only
    exact (nu only.symm).elim

end
end RankOdd

theorem rank_pair_sorted_shifts (n : ℕ) (T L : Fin n → ℤ)
    (st : StrictMono T) (ord : Monotone L)
    (re : ∃ Q : Equiv.Perm (Fin n), ∀ i, T i - 2 * (i.val : ℤ) = L (Q i)) :
    (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if ∀ i, T i = (x.1 i).val + ((x.2 i).val : ℤ) + L (x.2 i) then (1 : ZMod 2) else 0) = 1 := by
  obtain ⟨Q,hQ⟩ := re
  have mem : RankOdd.base T (Equiv.refl _) ∈ RankOdd.orbit L :=
    mem_image.mpr ⟨Q,mem_univ _,funext fun i => (hQ i).symm⟩
  refine Eq.trans ?_ (RankOdd.main st ord mem)
  apply sum_congr rfl
  intro x _
  have test : RankOdd.shifts T x = L ↔
      ∀ i, T i = (x.1 i).val + ((x.2 i).val : ℤ) + L (x.2 i) := by
    constructor
    · intro e i
      have eq := congrFun e (x.2 i)
      simp only [RankOdd.shifts,Equiv.symm_apply_apply] at eq
      omega
    · intro e
      funext j
      have eq := e (x.2.symm j)
      simp only [Equiv.apply_symm_apply] at eq
      unfold RankOdd.shifts
      omega
  simp only [test]
