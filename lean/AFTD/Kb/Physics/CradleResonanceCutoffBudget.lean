import AFTD.Prelude
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.Physics.CradleModulatedCarrierPolynomial

/-!
# cradle_resonance_cutoff_budget

Topic: classical_mechanics   Node: ae0b28962e17

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. For the arbitrary-length reflected trial in OP-3551, choose the largest admissible cutoff on each scale. At any fixed positive level r there is at most one resonant m by the integer norm in the quadratic field. Thus failure at r excludes at most O(Br) scales. Charge each chosen k to failure at k+1 and sum the geometric series.

For natural L and positive natural B, real u, and three real centers per integer m, choose natural cutoffs k(l) on the scales l=0,…,L with the sum of 2 to the power −k(l) at most 1000B. Each l is at least Bk(l) from both endpoints. For every nonzero integer m with |m|≤2^(4k(l)) for which u+m√2 is within 1/(100·2^(8k(l))) of an integer, l has distance at least Bk(l) to all three centers of m.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleCut

theorem separation {M : ℝ} (hm : 1 ≤ M) {d : ℤ} (hd : d ≠ 0)
    (hdm : |(d:ℝ)| ≤ 2*M) (p : ℤ) :
    1/(20*M) < |(d:ℝ)*Real.sqrt 2 - p| := by
  by_contra! h
  have irr := irrational_sqrt_two.intCast_mul hd
  have hn : 2*d^2-p^2 ≠ 0 := by
    intro he
    have eq : ((d:ℝ)*Real.sqrt 2)^2 = (p:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have : 2*(d:ℝ)^2-(p:ℝ)^2 = 0 := by exact_mod_cast he
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact irr.ne_int p h
    · exact irr.ne_int (-p) (by rwa [Int.cast_neg])
  have low : 1 ≤ |2*(d:ℝ)^2-(p:ℝ)^2| := by exact_mod_cast Int.one_le_abs hn
  have hx : |(d:ℝ)*Real.sqrt 2| ≤ 4*M := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hq : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    exact (mul_le_mul hdm hq (Real.sqrt_nonneg _) (by linarith)).trans (by linarith)
  have pm : 0 < M := by linarith
  have hs : |(d:ℝ)*Real.sqrt 2 - p| ≤ M := h.trans
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have hy : |(d:ℝ)*Real.sqrt 2 + p| ≤ 9*M := by
    rw [abs_le] at hx hs ⊢
    constructor <;> linarith
  have ht := mul_le_mul h hy (abs_nonneg _) (by positivity)
  rw [← abs_mul, show ((d:ℝ)*Real.sqrt 2 - p)*((d:ℝ)*Real.sqrt 2 + p) =
    2*(d:ℝ)^2-(p:ℝ)^2 by
      rw [mul_comm,← sq_sub_sq,mul_pow, Real.sq_sqrt (by norm_num)]; ring] at ht
  have : 1/(20*M)*(9*M) < 1 := by field_simp; norm_num
  exact (not_lt_of_ge low) (ht.trans_lt this)

def hit (u : ℝ) (r : ℕ) (m : ℤ) : Prop :=
  m ≠ 0 ∧ |m| ≤ (2:ℤ)^(4*r) ∧
    ∃ j : ℤ, |u+(m:ℝ)*Real.sqrt 2-(j:ℝ)| ≤ 1/(100*2^(8*r))

theorem unique {u : ℝ} {r : ℕ} {m n : ℤ} (hm : hit u r m) (hn : hit u r n) : m = n := by
  obtain ⟨_,mm,j,hj⟩ := hm
  obtain ⟨_,mn,i,hi⟩ := hn
  by_contra h
  let M := (2:ℝ)^(4*r)
  have pm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have pm' : 0 < M := by linarith
  have mm' : |(m:ℝ)| ≤ M := by unfold M; exact_mod_cast mm
  have mn' : |(n:ℝ)| ≤ M := by unfold M; exact_mod_cast mn
  have b : |((m-n:ℤ):ℝ)| ≤ 2*M := by
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith)
  have ht := separation pm (sub_ne_zero.mpr h) b (j-i)
  rw [Int.cast_sub,Int.cast_sub,show ((m:ℝ)-n)*Real.sqrt 2-(j-i) =
    (u+(m:ℝ)*Real.sqrt 2-j)-(u+(n:ℝ)*Real.sqrt 2-i) by ring] at ht
  have hu := (abs_sub _ _).trans (add_le_add hj hi)
  have hpow : (2:ℝ)^(8*r) = M^2 := by
    unfold M
    rw [← pow_mul,show 8*r=4*r*2 by omega]
  rw [hpow] at hu
  have he := ht.trans_le hu
  field_simp at he
  linarith

noncomputable def band (L d : ℕ) (x : ℝ) : Finset ℕ :=
  (range (L+1)).filter fun l => |(l:ℝ)-x| < d

theorem size (L d : ℕ) (x : ℝ) : #(band L d x) ≤ 2*d+1 := by
  by_cases h : (band L d x).Nonempty
  · let a := (band L d x).min' h
    have ha := (mem_filter.mp (min'_mem _ h)).2
    change |(a:ℝ)-x| < d at ha
    have sub : band L d x ⊆ Icc a (a+2*d) := by
      intro i hi
      refine mem_Icc.mpr ⟨min'_le _ _ hi,?_⟩
      have hb := (mem_filter.mp hi).2
      have hh : (i:ℝ) ≤ a+2*(d:ℝ) := by linarith [(abs_lt.mp ha).1,(abs_lt.mp hb).2]
      exact_mod_cast hh
    refine (card_le_card sub).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega

def valid (L B : ℕ) (u : ℝ) (C : ℤ → Fin 3 → ℝ) (l r : ℕ) : Prop :=
  B*r ≤ l ∧ B*r ≤ L-l ∧ ∀ m, hit u r m → ∀ i, (B:ℝ)*(r:ℝ) ≤ |(l:ℝ)-C m i|

theorem count (L B r : ℕ) (u : ℝ) (C : ℤ → Fin 3 → ℝ) (s : Finset ℕ)
    (hs : ∀ l ∈ s, l ≤ L ∧ ¬valid L B u C l r) :
    #s ≤ 5*(2*(B*r)+1) := by
  obtain ⟨m,hm⟩ : ∃ m : ℤ, ∀ j, hit u r j → j = m := by
    by_cases h : ∃ m, hit u r m
    · obtain ⟨m,hm⟩ := h
      exact ⟨m,fun _ hj => unique hj hm⟩
    exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩
  let d := B*r
  let S := fun i => band L d (C m i)
  have sub : s ⊆ (band L d 0 ∪ band L d L) ∪ univ.biUnion S := by
    intro l hl
    obtain ⟨le,h⟩ := hs l hl
    have mem : l ∈ range (L+1) := mem_range.mpr (by omega)
    by_contra bad
    simp only [mem_union, mem_biUnion,mem_univ,true_and] at bad
    apply h
    refine ⟨?_,?_,?_⟩
    · by_contra! hi
      apply bad
      exact Or.inl (Or.inl (mem_filter.mpr ⟨mem,by rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hi⟩))
    · by_contra! hi
      apply bad
      refine Or.inl (Or.inr (mem_filter.mpr ⟨mem,?_⟩))
      rw [abs_sub_comm, ← Nat.cast_sub le]
      exact_mod_cast hi
    · intro j hj i
      rw [hm j hj,← Nat.cast_mul]
      by_contra! hi
      exact bad (Or.inr ⟨i,mem_filter.mpr ⟨mem,hi⟩⟩)
  have hc : #(univ.biUnion S) ≤ 3*(2*d+1) := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => size L d (C m i)).trans ?_)
    simp
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (size L d 0) (size L d L))) hc).trans
      (by unfold d; omega)))

end CradleCut
open CradleCut

theorem cradle_resonance_cutoff_budget (L B : ℕ) (pb : 1 ≤ B) (u : ℝ)
    (centers : ℤ → Fin 3 → ℝ) :
    ∃ k : ℕ → ℕ, (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 1000*B ∧
      ∀ l ≤ L, B*k l ≤ l ∧ B*k l ≤ L-l ∧
        ∀ m : ℤ, m ≠ 0 → |m| ≤ (2:ℤ)^(4*k l) →
          (∃ j : ℤ, |u+(m:ℝ)*Real.sqrt 2-(j:ℝ)| ≤ 1/(100*2^(8*k l))) →
          ∀ i : Fin 3, (B:ℝ)*(k l:ℝ) ≤ |(l:ℝ)-centers m i| := by
  classical
  let k := fun l => Nat.findGreatest (valid L B u centers l) L
  have good (l : ℕ) : valid L B u centers l (k l) :=
    Nat.findGreatest_spec (Nat.zero_le L) (by simp [valid,abs_nonneg])
  have bnd (l : ℕ) : k l ≤ l :=
    (Nat.le_mul_of_pos_left _ pb).trans (good l).1
  refine ⟨k,?_,fun l _ => ⟨(good l).1,(good l).2.1,fun m h1 h2 h3 =>
    (good l).2.2 m ⟨h1,h2,h3⟩⟩⟩
  have im : ∀ l ∈ range (L+1), k l ∈ range (L+1) := fun l hl =>
    mem_range.mpr (lt_of_le_of_lt (bnd l) (mem_range.mp hl))
  let T := fun r : ℕ => 40*(B:ℝ)*(r+2)/(2:ℝ)^r
  rw [← sum_fiberwise_of_maps_to im]
  calc
    _ ≤ ∑ r ∈ range (L+1), (T r-T (r+1)) := by
      refine sum_le_sum fun r _ => ?_
      let s := (range (L+1)).filter fun l => k l = r
      have hs : ∀ l ∈ s, l ≤ L ∧ ¬valid L B u centers l (r+1) := by
        intro l hl
        obtain ⟨mem,eq⟩ := mem_filter.mp hl
        have hl' : l ≤ L := Nat.le_of_lt_succ (mem_range.mp mem)
        refine ⟨hl',fun h => ?_⟩
        have hle : r+1 ≤ L := (Nat.le_mul_of_pos_left _ pb).trans (h.1.trans hl')
        exact Nat.findGreatest_is_greatest (P:=valid L B u centers l)
          (show k l < r+1 by omega) hle h
      have hc := CradleCut.count L B (r+1) u centers s hs
      have hpos : 1 ≤ B*(r+1) := Nat.mul_pos pb (Nat.succ_pos _)
      have hcr : (#s:ℝ) ≤ 20*(B:ℝ)*(r+1) := by
        have : #s ≤ 20*B*(r+1) := by rw [mul_assoc]; omega
        exact_mod_cast this
      change (∑ l ∈ s, (1:ℝ)/2^(k l)) ≤ _
      rw [sum_congr (s₂:=s) (g:=fun _ => (1:ℝ)/2^r) rfl
        (fun i hi => by rw [(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul]
      unfold T
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_range_sub']
      have h : 0 ≤ T (L+1) := by unfold T; positivity
      refine (sub_le_self _ h).trans ?_
      simp only [T,Nat.cast_zero,zero_add,pow_zero,div_one]
      linarith [(Nat.cast_nonneg (α:=ℝ) B)]
