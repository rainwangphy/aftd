import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mixed_manna_minimum_deficit_structure

Topic: fair_division   Node: baf8c321c28b

Provenance: original. Related work: OP-13, arXiv:1807.10684. The nonnegative allocation case is Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna. The deficit minimization and pairwise cost arguments address instances with no such allocation.

For any signed additive instance with a positive number of agents, let each deficit be the positive part of minus own utility. Some Pareto-optimal allocation minimizes their sum and then their sum of squares. For each ordered pair i,j either EF1 holds or i is negative, values the bundle of j at most at minus the deficit of j, and owns two distinct items that everyone strictly dislikes and both cost j strictly more than i.
-/

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

omit [Fintype N] in
theorem own_neg (v : N → M → ℝ) (a : M → N) (hp : efficient v a)
    (i : N) (x : M) (hx : a x = i) (hneg : v i x < 0) : ∀ j, v j x < 0 := by
  intro j
  by_contra! hj
  have hji : j ≠ i := fun h => by subst j; exact hneg.not_ge hj
  have hm : x ∈ allocation_bundle a i := by simp [allocation_bundle,hx]
  obtain ⟨b,hb,hi,hk⟩ := transfer v a j i hji {x} (singleton_subset_iff.mpr hm)
  simp only [sum_singleton] at hb hi
  have he : value v a i i < value v b i i := by linarith only [hi,hneg]
  refine hp ⟨b,?_,i,he⟩
  intro k
  by_cases hkj : k = j
  · subst k
    rw [hb]
    exact le_add_of_nonneg_right hj
  by_cases hki : k = i
  · subst k
    exact he.le
  exact (hk k hkj hki).symm.le

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

theorem protect (v : N → M → ℝ) (P : N → Prop) (a : M → N)
    (ha : ∀ i, ¬ P i → 0 ≤ value v a i i)
    (hneg : ∀ b : M → N, (∀ i, P i → value v a i i ≤ value v b i i) →
      (∀ i, ¬ P i → 0 ≤ value v b i i) → ∀ i, P i → value v b i i < 0) :
    ∃ b, efficient v b ∧ (∀ i, P i → value v a i i ≤ value v b i i) ∧
      (∀ i, ¬ P i → 0 ≤ value v b i i) ∧
      ∀ i, ¬ P i → ∀ j, value v b i j ≤ value v b i i ∨
        ∃ x ∈ allocation_bundle b i ∪ allocation_bundle b j,
          (∑ g ∈ (allocation_bundle b j).erase x, v i g) ≤
            ∑ g ∈ (allocation_bundle b i).erase x, v i g := by
  classical
  let d := fun i => if P i then value v a i i else 0
  have start (i) : 0 ≤ value v a i i - d i := by
    apply sub_nonneg.mpr
    by_cases hi : P i
    · simp [d,hi]
    · simpa [d,hi] using ha i hi
  obtain ⟨b, hb, hp, hm⟩ := MixedManna.select (fun b i => value v b i i - d i) ⟨a,start⟩
  have keep (i) (hi : P i) : value v a i i ≤ value v b i i := by
    simpa [d,hi] using sub_nonneg.mp (hb i)
  have pos (i) (hi : ¬ P i) : 0 ≤ value v b i i := by
    simpa [d,hi] using sub_nonneg.mp (hb i)
  have eff : efficient v b := by
    rintro ⟨c,hc,i,hi⟩
    exact hp ⟨c,fun k => sub_le_sub (hc k) le_rfl,i,by linarith only [hi]⟩
  refine ⟨b,eff,keep,pos,?_⟩
  intro i hi j
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  have hi0 := pos i hi
  by_cases hj : 0 < value v b j j
  · have hj' : ¬ P j := fun he => hj.not_ge (hneg b keep pos j he).le
    have move (t : Finset M) (ht : t ⊆ allocation_bundle b j) (hx : 0 < ∑ g ∈ t, v i g) :
        (∑ g ∈ t, v i g) * value v b j j ≤
          (value v b i i + ∑ g ∈ t, v i g) * ∑ g ∈ t, v j g := by
      obtain ⟨c,ci,cj,ck⟩ := transfer v b i j hij t ht
      by_cases hpos : 0 < value v c j j
      · have e := hm c i j hij (fun k ki kj => by rw [ck k ki kj])
          (by rw [ci]; linarith only [hx]) (by simpa [d,hj'] using hpos)
        simp only [d,hi,hj',if_false,sub_zero,ci,cj] at e
        linarith only [e]
      · have e : value v b j j ≤ ∑ g ∈ t, v j g := by linarith only [hpos,cj]
        exact mul_le_mul (le_add_of_nonneg_left hi0) e hj.le (add_nonneg hi0 hx.le)
    rcases MixedManna.deletion (allocation_bundle b j) (v i) (v j) _ hi0 hj move with e|⟨x,hx,he⟩
    · exact Or.inl e
    have hx' : x ∉ allocation_bundle b i :=
      fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x,mem_union_right _ hx,by rw [erase_eq_of_notMem hx']; exact he⟩
  · left
    by_contra! he
    obtain ⟨c,ci,cj,ck⟩ := transfer v b i j hij (allocation_bundle b j) (Subset.refl _)
    have hlt : value v b i i < value v c i i := by
      rw [ci]
      exact lt_add_of_pos_right _ (hi0.trans_lt he)
    refine eff ⟨c,?_,i,hlt⟩
    intro k
    by_cases hki : k = i
    · subst k
      exact hlt.le
    by_cases hkj : k = j
    · subst k
      rw [cj]
      change value v b j j ≤ value v b j j - value v b j j
      linarith only [hj]
    exact (ck k hki hkj).symm.le

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

noncomputable def loss (v : N → M → ℝ) (a : M → N) (i : N) : ℝ :=
  max 0 (-value v a i i)

def balanced (v : N → M → ℝ) (a : M → N) : Prop :=
  ∀ b : M → N, ((∑ k, loss v a k) ≤ ∑ k, loss v b k) ∧
    ((∑ k, loss v a k) = (∑ k, loss v b k) →
      (∑ k, (loss v a k)^2) ≤ ∑ k, (loss v b k)^2)

theorem best_loss [Nonempty N] (v : N → M → ℝ) :
    ∃ b, efficient v b ∧ balanced v b ∧
      ∀ i, 0 ≤ value v b i i → ∀ j, value v b i j ≤ value v b i i ∨
        ∃ x ∈ allocation_bundle b i ∪ allocation_bundle b j,
          (∑ g ∈ (allocation_bundle b j).erase x, v i g) ≤
            ∑ g ∈ (allocation_bundle b i).erase x, v i g := by
  classical
  let D := fun a : M → N => ∑ k, loss v a k
  obtain ⟨z,_,hz⟩ := exists_min_image univ D univ_nonempty
  let S := univ.filter fun a => D a = D z
  obtain ⟨a,ha,hm⟩ := exists_min_image S (fun a => ∑ k, (loss v a k)^2)
    ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have da := (mem_filter.mp ha).2
  have best (c : M → N) : D a ≤ D c := da.trans_le (hz c (mem_univ _))
  have opt : balanced v a := by
    intro c
    exact ⟨best c,fun h => hm c (mem_filter.mpr ⟨mem_univ _,h.symm.trans da⟩)⟩
  let P := fun i => value v a i i < 0
  have same (c : M → N) (hc : ∀ i, P i → value v a i i ≤ value v c i i)
      (hn : ∀ i, ¬ P i → 0 ≤ value v c i i) (i : N) : loss v c i = loss v a i := by
    have le (k : N) : loss v c k ≤ loss v a k := by
      by_cases hk : P k
      · exact max_le_max le_rfl (neg_le_neg (hc k hk))
      · exact (max_le le_rfl (neg_nonpos.mpr (hn k hk))).trans (le_max_left _ _)
    by_contra h
    exact (best c).not_gt (sum_lt_sum (fun k _ => le k)
      ⟨i,mem_univ _,lt_of_le_of_ne (le i) h⟩)
  have neg (c : M → N) (hc : ∀ i, P i → value v a i i ≤ value v c i i)
      (hn : ∀ i, ¬ P i → 0 ≤ value v c i i) (i : N) (hi : P i) :
      value v c i i < 0 := by
    by_contra! h
    have eq := same c hc hn i
    change value v a i i < 0 at hi
    rw [loss,loss,max_eq_left (neg_nonpos.mpr h),
      max_eq_right (neg_pos.mpr hi).le] at eq
    exact (neg_pos.mpr hi).ne eq
  obtain ⟨b,he,hb,hn,hf⟩ := protect v P a (fun _ h => le_of_not_gt h) neg
  refine ⟨b,he,?_,fun i hi => hf i (fun h => hi.not_gt (neg b hb hn i h))⟩
  intro c
  simpa only [same b hb hn] using opt c

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N]
theorem sum_pair {I : Type} [Fintype I] [DecidableEq I] (x y : I → ℝ)
    (i j : I) (hij : i ≠ j) (hk : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    (∑ k, x k) - ∑ k, y k = x i + x j - (y i + y j) := by
  have hj : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have split_sum (u : I → ℝ) :
      (∑ k, u k) = u i + u j + ∑ k ∈ (univ.erase i).erase j, u k := by
    rw [← add_sum_erase univ u (mem_univ i), ← add_sum_erase _ u hj, add_assoc]
  have same : (∑ k ∈ (univ.erase i).erase j, x k) = ∑ k ∈ (univ.erase i).erase j, y k :=
    sum_congr rfl fun k h => hk k (mem_erase.mp (mem_erase.mp h).2).1 (mem_erase.mp h).1
  rw [split_sum x,split_sum y,same,add_sub_add_right_eq_sub]

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

omit [DecidableEq M] in
theorem pair_min (v : N → M → ℝ) (a : M → N) (ha : balanced v a)
    (b : M → N) (i j : N) (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → k ≠ j → value v b k k = value v a k k) :
    loss v a i + loss v a j ≤ loss v b i + loss v b j ∧
    (loss v a i + loss v a j = loss v b i + loss v b j →
      (loss v a i)^2 + (loss v a j)^2 ≤ (loss v b i)^2 + (loss v b j)^2) := by
  have he (k : N) (ki : k ≠ i) (kj : k ≠ j) : loss v a k = loss v b k := by
    rw [loss,loss,hk k ki kj]
  have hsum := MixedManna.sum_pair (loss v a) (loss v b) i j hij he
  constructor
  · linarith only [hsum,(ha b).1]
  intro h
  have eq : (∑ k, loss v a k) = ∑ k, loss v b k := by linarith only [hsum,h]
  have sq := MixedManna.sum_pair (fun k => (loss v a k)^2) (fun k => (loss v b k)^2) i j hij
    (fun k ki kj => congrArg (fun x : ℝ => x^2) (he k ki kj))
  linarith only [sq,(ha b).2 eq]

theorem pay (v : N → M → ℝ) (a : M → N) (ha : balanced v a)
    (i j : N) (hij : i ≠ j) (x : M) (hx : x ∈ allocation_bundle a i)
    (hn : v i x < 0) (hc : v i x ≤ v j x) (hd : value v a i i - v i x < 0) :
    loss v a i + v i x ≤ loss v a j := by
  obtain ⟨b,bj,bi,bk⟩ := transfer v a j i hij.symm {x} (singleton_subset_iff.mpr hx)
  simp only [sum_singleton] at bi bj
  obtain ⟨hmin,hsq⟩ := pair_min v a ha b i j hij (fun k ki kj => bk k kj ki)
  have hi : loss v b i = loss v a i + v i x := by
    have hv : value v a i i < 0 := by linarith only [hn,hd]
    rw [loss,loss,bi,max_eq_right (neg_nonneg.mpr hd.le),max_eq_right (neg_nonneg.mpr hv.le)]
    ring
  have hj : loss v b j ≤ loss v a j - v i x := by
    rw [loss,loss,bj]
    have h₁ := le_max_left (0 : ℝ) (-value v a j j)
    have h₂ := le_max_right (0 : ℝ) (-value v a j j)
    exact max_le (by linarith only [h₁,hn]) (by linarith only [h₂,hc])
  have eq : loss v b j = loss v a j - v i x := by linarith only [hi,hj,hmin]
  have h := hsq (by rw [hi,eq];ring)
  rw [hi,eq] at h
  by_contra! hgt
  have hf := mul_neg_of_neg_of_pos hn (sub_pos.mpr hgt)
  linarith only [h,hf]

theorem upper (v : N → M → ℝ) (a : M → N) (ha : balanced v a)
    (i j : N) (hij : i ≠ j) (hi : value v a i i < 0) :
    value v a i j ≤ -loss v a j := by
  obtain ⟨b,bi,bj,bk⟩ := transfer v a i j hij (allocation_bundle a j) (Subset.refl _)
  have hmin := (pair_min v a ha b i j hij bk).1
  have hz : loss v b j = 0 := by
    rw [loss,bj]
    change max 0 (-(value v a j j - value v a j j)) = 0
    simp
  have hj : 0 ≤ loss v a j := le_max_left _ _
  have li : loss v a i = -value v a i i := max_eq_right (neg_nonneg.mpr hi.le)
  have hn : value v b i i < 0 := by
    by_contra! h
    have he : loss v b i = 0 := max_eq_left (neg_nonpos.mpr h)
    linarith only [hmin,hz,li,hj,hi,he]
  have li' : loss v b i = -value v b i i := max_eq_right (neg_nonneg.mpr hn.le)
  change value v b i i = value v a i i + value v a i j at bi
  linarith only [hmin,li,li',hz,bi]

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

theorem trade (v : N → M → ℝ) (a : M → N) (ha : balanced v a)
    (i j : N) (hij : i ≠ j) (hi : value v a i i < 0)
    (hc : ∀ x ∈ allocation_bundle a i, ∀ y ∈ allocation_bundle a i,
      v i x < 0 → v i y < 0 → v j x < v i x → v j y < v i y → x = y) :
    ∃ x ∈ allocation_bundle a i, value v a i j ≤ ∑ g ∈ (allocation_bundle a i).erase x, v i g := by
  have ht := upper v a ha i j hij hi
  have hn : value v a i j ≤ 0 := ht.trans (neg_nonpos.mpr (le_max_left _ _))
  by_contra! bad
  have exp (x) (hx : x ∈ allocation_bundle a i) (he : v i x < 0) : v j x < v i x := by
    by_contra! e
    have hu := bad x hx
    rw [erase_value,if_pos (mem_filter.mp hx).2] at hu
    have hpay := pay v a ha i j hij x hx he e (hu.trans_le hn)
    have li : loss v a i = -value v a i i := max_eq_right (neg_nonneg.mpr hi.le)
    linarith only [ht,li,hpay,hu]
  have first : ∃ x ∈ allocation_bundle a i, v i x < 0 := by
    by_contra! h
    exact hi.not_ge (sum_nonneg h)
  obtain ⟨x,hx,he⟩ := first
  have second : ∃ y ∈ (allocation_bundle a i).erase x, v i y < 0 := by
    by_contra! h
    exact ((bad x hx).trans_le hn).not_ge (sum_nonneg h)
  obtain ⟨y,hy,hv⟩ := second
  obtain ⟨hne,hm⟩ := mem_erase.mp hy
  exact hne (hc y hm x hx hv he (exp y hm hv) (exp x hx he))

end MixedManna

theorem mixed_manna_minimum_deficit_structure (n m : ℕ) (hn : 0 < n) (v : Fin n → Fin m → ℝ) :
    let U := fun (a : Fin m → Fin n) i j => additive_valuation (v i) (bundle_of a j)
    let D := fun (a : Fin m → Fin n) i => max 0 (-U a i i)
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_po v a ∧
      (∀ b : Fin m → Fin n, ((∑ k, D a k) ≤ ∑ k, D b k) ∧
        ((∑ k, D a k) = (∑ k, D b k) → (∑ k, (D a k)^2) ≤ ∑ k, (D b k)^2)) ∧
      ∀ i j, U a i j ≤ U a i i ∨
        (∃ x ∈ bundle_of a i ∪ bundle_of a j,
          additive_valuation (v i) ((bundle_of a j).erase x) ≤
            additive_valuation (v i) ((bundle_of a i).erase x)) ∨
        (U a i i < 0 ∧ U a i j ≤ -D a j ∧
         ∃ x ∈ bundle_of a i, ∃ y ∈ bundle_of a i, x ≠ y ∧
           (∀ k, v k x < 0) ∧ (∀ k, v k y < 0) ∧ v j x < v i x ∧ v j y < v i y) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,hp,ha,hf⟩ := MixedManna.best_loss v
  refine ⟨a,hp,ha,?_⟩
  intro i j
  by_cases hi : 0 ≤ MixedManna.value v a i i
  · exact (hf i hi j).imp_right Or.inl
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  right
  by_cases hc : ∀ x ∈ allocation_bundle a i, ∀ y ∈ allocation_bundle a i,
      v i x < 0 → v i y < 0 → v j x < v i x → v j y < v i y → x = y
  · obtain ⟨x,hx,he⟩ := MixedManna.trade v a ha i j hij (lt_of_not_ge hi) hc
    have hx' : x ∉ bundle_of a j :=
      fun hxj => hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hxj).2)
    exact Or.inl ⟨x,Finset.mem_union_left _ hx,by rw [Finset.erase_eq_of_notMem hx']; exact he⟩
  push Not at hc
  obtain ⟨x,hx,y,hy,h1,h2,h3,h4,hne⟩ := hc
  exact Or.inr ⟨lt_of_not_ge hi,MixedManna.upper v a ha i j hij (lt_of_not_ge hi),x,hx,y,hy,hne,
    MixedManna.own_neg v a hp i x (Finset.mem_filter.mp hx).2 h1,
    MixedManna.own_neg v a hp i y (Finset.mem_filter.mp hy).2 h2,h3,h4⟩
