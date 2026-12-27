import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimumDeficitStructure
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mixed_manna_cost_owner_structure

Topic: fair_division   Node: f3bf3baa5203

Provenance: original. Related work: OP-13, arXiv:1807.10684. The nonnegative allocation case is Theorem 4 of The Surprising Frontier of Fairness and Efficiency for Mixed Manna. The deficit minimization and pairwise cost arguments address instances with no such allocation.

For arbitrary signed additive values, designate one minimum-cost recipient for each item strictly disliked by everyone. There exists a Pareto-optimal allocation minimizing the sum of deficits, where a deficit is the positive part of minus own utility. For any failed EF1 comparison from i to j, agent i has negative utility and values the bundle of j at most at minus the deficit of j. Every negative item held by i is universally disliked and designated for i, and there are at least two such items.
-/

namespace MixedManna
open Finset

theorem select_tie {N A : Type} [Fintype N] [DecidableEq N] [Fintype A]
    (U : A → N → ℝ) (score : A → ℕ) (h : ∃ a, ∀ i, 0 ≤ U a i) :
    ∃ a, (∀ i, 0 ≤ U a i) ∧
      (¬ ∃ b, (∀ i, U a i ≤ U b i) ∧ ∃ i, U a i < U b i) ∧
      (∀ (b : A) (i j : N), i ≠ j →
        (∀ k, k ≠ i → k ≠ j → U b k = U a k) →
        U a i < U b i → 0 < U b j → U b i * U b j ≤ U a i * U a j) ∧
      (∀ b : A, (∀ i, U b i = U a i) → score b ≤ score a) := by
  classical
  obtain ⟨c,hc,hp,hm⟩ := MixedManna.select U h
  let S := univ.filter fun b => U b = U c
  have mem (b : A) : b ∈ S ↔ U b = U c := by simp [S]
  obtain ⟨a,ha,best⟩ := exists_max_image S score ⟨c,(mem c).mpr rfl⟩
  refine ⟨a,?_⟩
  rw [(mem a).mp ha]
  exact ⟨hc,hp,hm,fun b hb => best b ((mem b).mpr (funext hb))⟩

end MixedManna

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N] [Fintype N]

noncomputable def surplus (v : N → M → ℝ) (a : M → N) (i : N) :=
  max 0 (value v a i i)

def minimumLoss (v : N → M → ℝ) (a : M → N) : Prop :=
  ∀ b, (∑ i, loss v a i) ≤ ∑ i, loss v b i

def agreements (f a : M → N) := (univ.filter fun g => a g = f g).card

theorem choose_best [Nonempty N] (v : N → M → ℝ) (f : M → N) :
    ∃ b, efficient v b ∧ minimumLoss v b ∧
      (∀ a, (∑ i, loss v a i) ≤ ∑ i, loss v b i →
        (∀ i, surplus v a i = surplus v b i) → agreements f a ≤ agreements f b) ∧
      ∀ i, 0 ≤ value v b i i → ∀ j, value v b i j ≤ value v b i i ∨
        ∃ x ∈ allocation_bundle b i ∪ allocation_bundle b j,
          (∑ g ∈ (allocation_bundle b j).erase x, v i g) ≤
            ∑ g ∈ (allocation_bundle b i).erase x, v i g := by
  classical
  let S := {a : M → N // minimumLoss v a}
  obtain ⟨z,_,hz⟩ := exists_min_image univ (fun a => ∑ i, loss v a i) univ_nonempty
  let x : S := ⟨z,fun a => hz a (mem_univ _)⟩
  obtain ⟨u,_,hp,hm,hbest⟩ := select_tie (fun a : S => surplus v a.val)
    (fun a => agreements f a.val) ⟨x,fun _ => le_max_left _ _⟩
  let b := u.val
  have hb : minimumLoss v b := u.property
  have opt (a) (h : (∑ i, loss v a i) ≤ ∑ i, loss v b i) : minimumLoss v a :=
    fun c => h.trans (hb c)
  have eff : efficient v b := by
    rintro ⟨c,hc,i,hi⟩
    have le (k : N) : loss v c k ≤ loss v b k := max_le_max le_rfl (neg_le_neg (hc k))
    have hmin := opt c (sum_le_sum fun k _ => le k)
    have eq : loss v c i = loss v b i := by
      by_contra hn
      exact (hb c).not_gt (sum_lt_sum (fun k _ => le k)
        ⟨i,mem_univ _,lt_of_le_of_ne (le i) hn⟩)
    have hn : 0 ≤ value v b i i := by
      by_contra! h
      have lt : loss v c i < loss v b i := by
        rw [loss,loss,max_eq_right (neg_nonneg.mpr h.le)]
        exact max_lt (neg_pos.mpr h) (neg_lt_neg hi)
      exact lt.ne eq
    have gain : surplus v b i < surplus v c i :=
      (max_eq_right hn).trans_lt (hi.trans_le (le_max_right _ _))
    exact hp ⟨⟨c,hmin⟩,fun k => max_le_max le_rfl (hc k),i,gain⟩
  refine ⟨b,eff,hb,fun a ha => hbest ⟨a,opt a ha⟩,?_⟩
  intro i hi0 j
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  by_cases hj : 0 < value v b j j
  · have move (t : Finset M) (ht : t ⊆ allocation_bundle b j) (hx : 0 < ∑ g ∈ t, v i g) :
        (∑ g ∈ t, v i g) * value v b j j ≤
          (value v b i i + ∑ g ∈ t, v i g) * ∑ g ∈ t, v j g := by
      obtain ⟨c,ci,cj,ck⟩ := transfer v b i j hij t ht
      by_cases hpos : 0 < value v c j j
      · have gain : value v b i i < value v c i i := by rw [ci]; exact lt_add_of_pos_right _ hx
        have hci := hi0.trans gain.le
        have hmin : minimumLoss v c := by
          apply opt
          apply sum_le_sum
          intro k _
          by_cases ki : k = i
          · subst k
            exact max_le_max le_rfl (neg_le_neg gain.le)
          by_cases kj : k = j
          · subst k
            exact (max_le le_rfl (neg_nonpos.mpr hpos.le)).trans (le_max_left _ _)
          rw [loss,loss,ck k ki kj]
        have e : surplus v c i * surplus v c j ≤ surplus v b i * surplus v b j :=
          hm ⟨c,hmin⟩ i j hij (fun k ki kj => by
            change surplus v c k = surplus v b k
            rw [surplus,surplus,ck k ki kj])
            ((max_eq_right hi0).trans_lt (gain.trans_le (le_max_right _ _)))
            (hpos.trans_le (le_max_right _ _))
        simp only [surplus,max_eq_right hi0,max_eq_right hj.le,max_eq_right hci,
          max_eq_right hpos.le] at e
        rw [ci,cj] at e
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

theorem align (v : N → M → ℝ) (a f : M → N) (ha : minimumLoss v a)
    (hb : ∀ b, (∑ i, loss v b i) ≤ ∑ i, loss v a i →
      (∀ i, surplus v b i = surplus v a i) → agreements f b ≤ agreements f a)
    (i : N) (x : M) (hx : a x = i) (hn : v i x < 0)
    (he : value v a i i - v i x < 0) (hc : v i x ≤ v (f x) x) :
    f x = i := by
  classical
  let j := f x
  by_contra h
  have hij : i ≠ j := Ne.symm h
  let b := Function.update a x j
  have hu (k : N) : value v b k k = value v a k k - (if i = k then v k x else 0) +
      (if j = k then v k x else 0) := by
    dsimp only [b]
    rw [change_owner,mute_value,hx]
  have hi : value v b i i = value v a i i - v i x := by
    rw [hu,if_pos rfl,if_neg hij.symm,add_zero]
  have hj : value v b j j = value v a j j + v j x := by
    rw [hu,if_neg hij,sub_zero,if_pos rfl]
  have other (k : N) (ki : k ≠ i) (kj : k ≠ j) : value v b k k = value v a k k := by
    rw [hu,if_neg ki.symm,if_neg kj.symm,sub_zero,add_zero]
  have hav : value v a i i < 0 := by linarith only [hn,he]
  have li : loss v b i = loss v a i + v i x := by
    rw [loss,loss,hi,max_eq_right (neg_nonneg.mpr he.le),max_eq_right (neg_nonneg.mpr hav.le)]
    ring
  have eq := MixedManna.sum_pair (loss v b) (loss v a) i j hij (fun k ki kj => by
    rw [loss,loss,other k ki kj])
  have best := ha b
  have jneg : value v a j j ≤ 0 := by
    by_contra! hp
    have l1 : loss v a j = 0 := max_eq_left (neg_nonpos.mpr hp.le)
    have l2 : loss v b j < -v i x := by
      rw [loss,hj]
      change v i x ≤ v j x at hc
      exact max_lt (neg_pos.mpr hn) (by linarith only [hp,hc])
    linarith only [l1,l2,li,eq,best]
  have hj' : value v b j j ≤ 0 := by
    by_contra! hp
    have l2 : loss v b j = 0 := max_eq_left (neg_nonpos.mpr hp.le)
    have l1 : 0 ≤ loss v a j := le_max_left _ _
    linarith only [l1,l2,li,eq,best,hn]
  have lj : loss v b j = loss v a j - v j x := by
    rw [loss,loss,max_eq_right (neg_nonneg.mpr hj'),max_eq_right (neg_nonneg.mpr jneg),hj]
    ring
  have sum_le : (∑ k, loss v b k) ≤ ∑ k, loss v a k := by
    change v i x ≤ v j x at hc
    linarith only [li,lj,hc,eq]
  have same (k) : surplus v b k = surplus v a k := by
    by_cases ki : k = i
    · subst k
      rw [surplus,surplus,hi,max_eq_left he.le,max_eq_left hav.le]
    by_cases kj : k = j
    · subst k
      rw [surplus,surplus,max_eq_left hj',max_eq_left jneg]
    rw [surplus,surplus,other k ki kj]
  apply (hb b sum_le same).not_gt
  apply card_lt_card
  constructor
  · intro g hg
    obtain ⟨hm,hg⟩ := mem_filter.mp hg
    have hgx : g ≠ x := by
      intro e
      subst g
      exact hij (hx.symm.trans hg)
    exact mem_filter.mpr ⟨hm,by rw [show b g = a g from Function.update_of_ne hgx _ _,hg]⟩
  · intro sub
    have hx' : b x = f x := Function.update_self _ _ _
    have he' := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,hx'⟩))).2
    exact hij (hx.symm.trans he')

theorem minimum_upper (v : N → M → ℝ) (a : M → N) (ha : minimumLoss v a)
    (i j : N) (hij : i ≠ j) (hi : value v a i i < 0) :
    value v a i j ≤ -loss v a j := by
  obtain ⟨b,bi,bj,bk⟩ := transfer v a i j hij (allocation_bundle a j) (Subset.refl _)
  have eq := MixedManna.sum_pair (loss v b) (loss v a) i j hij (fun k ki kj => by rw [loss,loss,bk k ki kj])
  have hmin : loss v a i + loss v a j ≤ loss v b i + loss v b j := by linarith only [eq,ha b]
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

theorem mixed_manna_cost_owner_structure (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (f : Fin m → Fin n)
    (cheap : ∀ g, (∀ k, v k g < 0) → ∀ i, v i g ≤ v (f g) g) :
    let U := fun (a : Fin m → Fin n) i j => additive_valuation (v i) (bundle_of a j)
    let D := fun (a : Fin m → Fin n) i => max 0 (-U a i i)
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_po v a ∧
      (∀ b : Fin m → Fin n, (∑ i, D a i) ≤ ∑ i, D b i) ∧
      ∀ i j, U a i j ≤ U a i i ∨
        (∃ x ∈ bundle_of a i ∪ bundle_of a j,
          additive_valuation (v i) ((bundle_of a j).erase x) ≤
            additive_valuation (v i) ((bundle_of a i).erase x)) ∨
        (U a i i < 0 ∧ U a i j ≤ -D a j ∧
          (∀ x ∈ bundle_of a i, v i x < 0 → (∀ k, v k x < 0) ∧ f x = i) ∧
          ∃ x y, x ≠ y ∧ (∀ k, v k x < 0) ∧ (∀ k, v k y < 0) ∧
            a x = i ∧ a y = i ∧ f x = i ∧ f y = i) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨a,hp,ha,hb,hf⟩ := MixedManna.choose_best v f
  refine ⟨a,hp,ha,?_⟩
  intro i j
  by_cases hi : 0 ≤ MixedManna.value v a i i
  · exact (hf i hi j).imp_right Or.inl
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  have ht := MixedManna.minimum_upper v a ha i j hij (lt_of_not_ge hi)
  have hj : MixedManna.value v a i j ≤ 0 := ht.trans (neg_nonpos.mpr (le_max_left _ _))
  right
  by_cases good : ∃ x ∈ allocation_bundle a i, 0 ≤ ∑ g ∈ (allocation_bundle a i).erase x, v i g
  · obtain ⟨x,hx,he⟩ := good
    have hx' : x ∉ bundle_of a j :=
      fun hxj => hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hxj).2)
    exact Or.inl ⟨x,Finset.mem_union_left _ hx,by
      rw [Finset.erase_eq_of_notMem hx']
      exact hj.trans he⟩
  push Not at good
  have agree (x) (hx : x ∈ allocation_bundle a i) (hn' : v i x < 0) :
      (∀ k, v k x < 0) ∧ f x = i := by
    have he := (Finset.mem_filter.mp hx).2
    have un := MixedManna.own_neg v a hp i x he hn'
    have h := good x hx
    rw [MixedManna.erase_value,if_pos he] at h
    exact ⟨un,MixedManna.align v a f ha hb i x he hn' h (cheap x un i)⟩
  obtain ⟨x,hx,hv⟩ := MixedManna.neg_item v a hp i (lt_of_not_ge hi)
  have hm : x ∈ allocation_bundle a i := by simp [allocation_bundle,hx]
  have second : ∃ y ∈ (allocation_bundle a i).erase x, v i y < 0 := by
    by_contra! h
    exact (good x hm).not_ge (Finset.sum_nonneg h)
  obtain ⟨y,hy,he⟩ := second
  obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hu,hf'⟩ := agree y hm' he
  exact Or.inr ⟨lt_of_not_ge hi,ht,agree,y,x,hne,hu,hv,(Finset.mem_filter.mp hm').2,hx,
    hf',(agree x hm (hv i)).2⟩
