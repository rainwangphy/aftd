import AFTD.Prelude
import AFTD.Kb.Physics.CradleSparseRotationRepairs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# cradle_adaptive_rotation_repairs

Topic: classical_mechanics   Node: 14cc1596d4f7

Provenance: helper lemma. OP-3551 campaign on uniform contrast for the inverse method of arXiv:2008.01685, Sections III–V. Choose the longest initial near-rotation block and apply sparse repair with a carry. Local validity passes to subintervals, so every near-rotation window meets at most two blocks. Arbitrary windows have only two partial blocks and bounded total imbalance in between.

For any sequence d of real numbers in [−1/2,1/2) through N terms and incoming carry |z|≤1/2 there is a sequence v obtained by changing each of the first N entries by 0 or ±1 with |z+∑v|≤1/2. For every nonempty interval [i,j) in those terms, of length L, the absolute sum of v is at most 11000√L. If there exists w with dₖ−w−k(√2−1) within 1/√L of an integer throughout this interval then at most 4004√L of its entries changed.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleRepair
open Finset
noncomputable section

def Good (d : ℕ → ℝ) (i j : ℕ) : Prop :=
  ∃ w : ℝ, ∀ k ∈ Ico i j, ∃ l : ℤ,
    |d k-w-(k:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)

def edits (d v : ℕ → ℝ) (k : ℕ) : ℝ := if v k ≠ d k then 1 else 0

theorem shrink {d : ℕ → ℝ} {a b i j : ℕ} (hi : a ≤ i) (hj : j ≤ b)
    (hij : i < j) (h : Good d a b) : Good d i j := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,fun k hk => ?_⟩
  obtain ⟨l,hl⟩ := hw k (mem_Ico.mpr (by rw [mem_Ico] at hk; omega))
  have hp : 0 < j-i := by omega
  exact ⟨l,hl.trans (one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast (show j-i ≤ b-a by omega))))⟩

theorem reindex {a b : ℕ} (i j : Fin (b-a))
    (f : ℕ → ℝ) :
    ∑ k ∈ Icc i j, f (a+k.val) = ∑ k ∈ Ico (a+i.val) (a+j.val+1), f k := by
  apply sum_bij (fun k _ => a+k.val)
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_Ico]
    omega
  · intro k _ l _ h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro k hk
    rw [mem_Ico] at hk
    exact ⟨⟨k-a,by omega⟩,mem_Icc.mpr (by simp [Fin.le_def]; omega),by simp; omega⟩
  · intros; rfl

theorem block {a b : ℕ} (hab : a < b) (d : ℕ → ℝ)
    (ran : ∀ k ∈ Ico a b, -1/2 ≤ d k ∧ d k < 1/2)
    (h : Good d a b) (z : ℝ) (hz : |z| ≤ 1/2) :
    ∃ v : ℕ → ℝ,
      (∀ k ∈ Ico a b, v k=d k ∨ v k=d k+1 ∨ v k=d k-1) ∧
      |z+∑ k ∈ Ico a b, v k| ≤ 1/2 ∧
      ∀ i j : ℕ, a ≤ i → i < j → j ≤ b →
        |∑ k ∈ Ico i j, v k| ≤ 5000*Real.sqrt ((j-i:ℕ):ℝ) ∧
        ∑ k ∈ Ico i j, edits d v k ≤ 2002*Real.sqrt ((j-i:ℕ):ℝ) := by
  obtain ⟨w,hw⟩ := h
  let t := fun k : Fin (b-a) => d (a+k.val)
  have rot (k : Fin (b-a)) : ∃ l : ℤ,
      |t k-(w+a*(Real.sqrt 2-1))-(k.val:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt ((b-a:ℕ):ℝ) := by
    obtain ⟨l,hl⟩ := hw (a+k.val) (mem_Ico.mpr (by omega))
    refine ⟨l,?_⟩
    push_cast at hl
    convert hl using 2
    unfold t
    ring
  obtain ⟨u,hu,hs,hc⟩ := cradle_sparse_rotation_repairs (by omega : 1 ≤ b-a) t _ z hz
    (fun k => ran _ (mem_Ico.mpr (by omega))) rot
  let v (k : ℕ) := if h : k-a < b-a then u ⟨k-a,h⟩ else 0
  have ve (k : Fin (b-a)) : v (a+k.val) = u k := by simp [v]
  refine ⟨v,?_,?_,?_⟩
  · intro k hk
    rw [mem_Ico] at hk
    have e := hu ⟨k-a,by omega⟩
    rw [← ve] at e
    simpa [t,Nat.add_sub_of_le hk.1] using e
  · have eq : ∑ k : Fin (b-a), u k = ∑ k ∈ Ico a b, v k := by
      apply sum_bij (fun k _ => a+k.val)
      · intro k _; rw [mem_Ico]; omega
      · intro k _ l _ h; exact Fin.ext (Nat.add_left_cancel h)
      · intro k hk
        rw [mem_Ico] at hk
        exact ⟨⟨k-a,by omega⟩,mem_univ _,Nat.add_sub_of_le hk.1⟩
      · intro k _; exact (ve k).symm
    rwa [← eq]
  intro i j hi hij hj
  let x : Fin (b-a) := ⟨i-a,by omega⟩
  let y : Fin (b-a) := ⟨j-1-a,by omega⟩
  have ex : a+x.val=i := by dsimp [x]; omega
  have ey : a+y.val+1=j := by dsimp [y]; omega
  have eq (f : ℕ → ℝ) : ∑ k ∈ Icc x y, f (a+k.val) = ∑ k ∈ Ico i j, f k := by
    rw [reindex x y,ex,ey]
  obtain ⟨he,hr⟩ := hc x y (by omega)
  have hL : (Icc x y).card = j-i := by rw [Fin.card_Icc]; omega
  rw [hL] at he hr
  constructor
  · rw [← eq]
    simpa only [ve] using he
  rw [← eq]
  simp only [edits,ve,sum_boole]
  apply hr.trans
  have hl : 1 ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  have hs' : 1 ≤ Real.sqrt ((j-i:ℕ):ℝ) := by simpa using Real.sqrt_le_sqrt hl
  have hu' : Real.sqrt ((j-i:ℕ):ℝ) ≤ Real.sqrt ((b-a:ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show j-i ≤ b-a by omega))
  have hh : ((j-i:ℕ):ℝ)/Real.sqrt ((b-a:ℕ):ℝ) ≤ Real.sqrt ((j-i:ℕ):ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm.le.trans
      (mul_le_mul_of_nonneg_left hu' (by positivity))
  rw [mul_div_assoc]
  linarith

end
end CradleRepair

namespace CradleRepair
open Finset

theorem greedy (d : ℕ → ℝ) (N : ℕ) (ran : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2)
    (a : ℕ) (ha : a ≤ N) (z : ℝ) (hz : |z| ≤ 1/2) :
    ∃ v : ℕ → ℝ,
      (∀ k ∈ Ico a N, v k=d k ∨ v k=d k+1 ∨ v k=d k-1) ∧
      |z+∑ k ∈ Ico a N, v k| ≤ 1/2 ∧
      (∀ j, a < j → j ≤ N →
        |z+∑ k ∈ Ico a j, v k| ≤ 5001*Real.sqrt ((j-a:ℕ):ℝ) ∧
        (Good d a j → ∑ k ∈ Ico a j, edits d v k ≤ 2002*Real.sqrt ((j-a:ℕ):ℝ))) ∧
      ∀ i j : ℕ, a ≤ i → i < j → j ≤ N →
        |∑ k ∈ Ico i j, v k| ≤ 11000*Real.sqrt ((j-i:ℕ):ℝ) ∧
        (Good d i j → ∑ k ∈ Ico i j, edits d v k ≤ 4004*Real.sqrt ((j-i:ℕ):ℝ)) := by
  classical
  by_cases he : a=N
  · subst a
    refine ⟨d,by simp,by simpa using hz,?_,?_⟩
    · intro j hj hj'; omega
    · intro i j hi hij hj; omega
  let S := (Icc (a+1) N).filter (Good d a)
  have hS : S.Nonempty := by
    refine ⟨a+1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩⟩
    refine ⟨d a-a*(Real.sqrt 2-1),fun k hk => ⟨0,?_⟩⟩
    rw [mem_Ico] at hk
    obtain rfl : k=a := by omega
    rw [Int.cast_zero,show d k-(d k-k*(Real.sqrt 2-1))-k*(Real.sqrt 2-1)-0 = 0 by ring,
      abs_zero]
    positivity
  let b := S.max' hS
  obtain ⟨hb,hg⟩ := mem_filter.mp (show b ∈ S from max'_mem S hS)
  obtain ⟨hab,hbn⟩ := mem_Icc.mp hb
  have mx (j : ℕ) (hj : b < j) (hs : j ≤ N) (hg' : Good d a j) : False :=
    hj.not_ge (le_max' S j (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hg'⟩))
  obtain ⟨u,hu,hz',hw⟩ := block (show a < b by omega) d
    (fun k hk => ran k (by rw [mem_Ico] at hk; omega)) hg z hz
  obtain ⟨t,ht,he',htp,htg⟩ := greedy d N ran b hbn _ hz'
  let v (k : ℕ) := if k < b then u k else t k
  have L (i j) (h : j ≤ b) : ∑ k ∈ Ico i j, v k = ∑ k ∈ Ico i j, u k :=
    sum_congr rfl fun k hk => if_pos (lt_of_lt_of_le (mem_Ico.mp hk).2 h)
  have R (i j) (h : b ≤ i) : ∑ k ∈ Ico i j, v k = ∑ k ∈ Ico i j, t k :=
    sum_congr rfl fun k hk => if_neg (not_lt.mpr (h.trans (mem_Ico.mp hk).1))
  have E (i j) (h : j ≤ b) : ∑ k ∈ Ico i j, edits d v k = ∑ k ∈ Ico i j, edits d u k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [edits,v,if_pos (lt_of_lt_of_le (mem_Ico.mp hk).2 h)]
  have T (i j) (h : b ≤ i) : ∑ k ∈ Ico i j, edits d v k = ∑ k ∈ Ico i j, edits d t k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [edits,v,if_neg (not_lt.mpr (h.trans (mem_Ico.mp hk).1))]
  have one (i j : ℕ) (h : i < j) : 1 ≤ Real.sqrt ((j-i:ℕ):ℝ) := by
    have hh : 1 ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j-i by omega)
    simpa using Real.sqrt_le_sqrt hh
  have all (j) (h : b ≤ j) :
      z+∑ k ∈ Ico a j, v k = (z+∑ k ∈ Ico a b, u k)+∑ k ∈ Ico b j, t k := by
    rw [← sum_Ico_consecutive _ (by omega : a ≤ b) h,L a b le_rfl,R b j le_rfl,add_assoc]
  refine ⟨v,?_,by rwa [all N hbn],?_,?_⟩
  · intro k hk
    rw [mem_Ico] at hk
    by_cases h : k < b
    · simp only [v,if_pos h]
      exact hu k (mem_Ico.mpr (by omega))
    simp only [v,if_neg h]
    exact ht k (mem_Ico.mpr (by omega))
  · intro j hj hj'
    by_cases h : j ≤ b
    · rw [L a j h,E a j h]
      obtain ⟨h1,h2⟩ := hw a j le_rfl hj h
      exact ⟨(abs_add_le _ _).trans (by linarith [one a j hj]),fun _ => h2⟩
    rw [all j (by omega)]
    have s : Real.sqrt ((j-b:ℕ):ℝ) ≤ Real.sqrt ((j-a:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show j-b ≤ j-a by omega))
    exact ⟨(htp j (by omega) hj').1.trans (by linarith),fun g => (mx j (by omega) hj' g).elim⟩
  intro i j hi hij hj
  by_cases h : j ≤ b
  · rw [L i j h,E i j h]
    obtain ⟨h1,h2⟩ := hw i j hi hij h
    exact ⟨h1.trans (by linarith [one i j hij]),fun _ => h2.trans (by linarith [one i j hij])⟩
  by_cases h' : b ≤ i
  · rw [R i j h',T i j h']
    exact htg i j h' hij hj
  have ib : i < b := by omega
  have bj : b < j := by omega
  rw [← sum_Ico_consecutive v ib.le bj.le,L i b le_rfl,R b j le_rfl,
    ← sum_Ico_consecutive (edits d v) ib.le bj.le,E i b le_rfl,T b j le_rfl]
  obtain ⟨h1,h2⟩ := hw i b hi ib le_rfl
  obtain ⟨h3,h4⟩ := htp j bj hj
  have s : Real.sqrt ((j-b:ℕ):ℝ) ≤ Real.sqrt ((j-i:ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show j-b ≤ j-i by omega))
  have s' : Real.sqrt ((b-i:ℕ):ℝ) ≤ Real.sqrt ((j-i:ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show b-i ≤ j-i by omega))
  constructor
  · have hv (x y : ℝ) : |y| ≤ |x+y|+|x| := by simpa using abs_sub (x+y) x
    refine (abs_add_le _ _).trans ?_
    linarith [hv (z+∑ k ∈ Ico a b, u k) (∑ k ∈ Ico b j, t k),one i j hij]
  intro g
  linarith [h4 (shrink ib.le le_rfl bj g)]
termination_by N-a
decreasing_by
  change N-b < N-a
  omega

end CradleRepair

theorem cradle_adaptive_rotation_repairs (N : ℕ) (d : ℕ → ℝ)
    (ran : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2) (z : ℝ) (hz : |z| ≤ 1/2) :
    ∃ v : ℕ → ℝ,
      (∀ k < N, v k=d k ∨ v k=d k+1 ∨ v k=d k-1) ∧
      |z+∑ k ∈ range N, v k| ≤ 1/2 ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        |∑ k ∈ Ico i j, v k| ≤ 11000*Real.sqrt ((j-i:ℕ):ℝ) ∧
        ((∃ w : ℝ, ∀ k ∈ Ico i j, ∃ l : ℤ,
          |d k-w-(k:ℝ)*(Real.sqrt 2-1)-(l:ℝ)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)) →
          ((Ico i j |>.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt ((j-i:ℕ):ℝ)) := by
  obtain ⟨v,hv,hs,_,hc⟩ := CradleRepair.greedy d N ran 0 (Nat.zero_le _) z hz
  refine ⟨v,fun k hk => hv k (by simp [hk]),by simpa using hs,fun i j hij hj => ?_⟩
  obtain ⟨e,f⟩ := hc i j (Nat.zero_le _) hij hj
  exact ⟨e,fun h => by simpa only [CradleRepair.edits,sum_boole] using f h⟩
