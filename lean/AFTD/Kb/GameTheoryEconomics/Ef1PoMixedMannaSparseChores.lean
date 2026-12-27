import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaCostOwnerStructure
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimumDeficitStructure
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsEf1
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIsPo
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.Op3440RunPriceDuality

/-!
# ef1_po_mixed_manna_sparse_chores

Topic: fair_division   Node: edf80a7eeded

Provenance: original. Related work: OP-13, arXiv:1807.10684. The split at n universal chores is also used for ex-ante envy freeness and ex-post EF1 in arXiv:2607.10232, Section 5. Here the second guarantee is integral Pareto optimality. The price argument adapts the shortest paths of op3440_run_price_duality from integer costs to real differences of logarithms.

Let n be positive. For any finite collection of indivisible items with arbitrary real additive values to n agents, if at most n items have strictly negative value to every agent, a complete EF1 and Pareto-optimal allocation exists. All other items, including those valued negatively by some agents, are unrestricted.
-/

namespace MixedManna
open Finset
variable {N : Type}

-- Real costs on the complete relation, adapting op3440_run_price_duality.
noncomputable def pathCost (c : N → N → ℝ) : N → List N → ℝ
  | _, [] => 0
  | i, j :: l => c i j + pathCost c j l

theorem path_rotate [DecidableEq N] {i : N} {l : List N} (h : (i :: l).Nodup) :
    (i :: l).map (i :: l).formPerm = l ++ [i] := by
  apply List.ext_getElem
  · simp
  intro k hk h'
  rw [List.getElem_map]
  by_cases he : k < l.length
  · rw [List.getElem_append_left he,
      List.formPerm_apply_lt_getElem _ h _ (by simpa using he),List.getElem_cons_succ]
  · have eq : k = l.length := by simp only [List.length_map,List.length_cons] at hk; omega
    subst k
    simp

theorem path_strip [DecidableEq N] (c : N → N → ℝ) (p : Equiv.Perm N)
    (i j : N) (u v : List N) (h : (i :: u).Nodup) (he : (i :: u).map p = u ++ [j]) :
    pathCost c i (u ++ j :: v) = (∑ z ∈ (i :: u).toFinset, c z (p z)) + pathCost c j v := by
  induction u generalizing i with
  | nil =>
    have e : p i = j := by simpa using he
    simp [pathCost,e]
  | cons k u ih =>
    rw [List.map_cons,List.cons_append,List.cons.injEq] at he
    rw [List.cons_append,pathCost,List.toFinset_cons,sum_insert (by simpa using h.notMem),
      ih k h.of_cons he.2,he.1,add_assoc]

theorem potentials [Fintype N] [DecidableEq N] (c : N → N → ℝ)
    (hz : ∀ i, c i i = 0) (h : ∀ p : Equiv.Perm N, 0 ≤ ∑ i, c i (p i)) :
    ∃ d : N → ℝ, ∀ i j, d j ≤ d i + c i j := by
  classical
  let L := {l : List N // l.Nodup}
  let T (i : N) := (univ : Finset L).filter fun l => (i :: l.val).Nodup
  have opt (i : N) : ∃ l : List N, (i :: l).Nodup ∧
      ∀ b : List N, (i :: b).Nodup → pathCost c i l ≤ pathCost c i b := by
    have ht : (T i).Nonempty := ⟨⟨[],by simp⟩,by simp [T]⟩
    obtain ⟨l,hl,hm⟩ := exists_min_image (T i) (fun l => pathCost c i l.val) ht
    exact ⟨l.val,(mem_filter.mp hl).2,fun b hb => hm ⟨b,hb.of_cons⟩
      (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩
  choose l hl using opt
  refine ⟨fun i => -pathCost c i (l i),?_⟩
  intro i j
  suffices hs : pathCost c i (l i) ≤ pathCost c i (j :: l j) by
    rw [pathCost] at hs
    linarith only [hs]
  have hn := (hl j).1
  by_cases hi : i ∈ j :: l j
  · obtain ⟨u,v,e⟩ := List.append_of_mem hi
    rw [e] at hn ⊢
    have hd := List.nodup_append'.mp hn
    have hu : (i :: u).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hd.2.2 hm (by simp),hd.1⟩
    let p := (i :: u).formPerm
    have nonneg : 0 ≤ ∑ z ∈ (i :: u).toFinset, c z (p z) := by
      refine (h p).trans_eq (Eq.symm ?_)
      apply sum_subset (subset_univ _)
      intro z _ hz'
      have hp : p z = z := List.formPerm_apply_of_notMem (by simpa using hz')
      rw [hp,hz]
    rw [path_strip c p i i u v hu (path_rotate hu)]
    exact ((hl i).2 v hd.2.1).trans (le_add_of_nonneg_left nonneg)
  · exact (hl i).2 _ (List.nodup_cons.mpr ⟨hi,hn⟩)

end MixedManna

namespace MixedManna
open Finset

theorem assign {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
    [Nonempty N] (v : N → M → ℝ) (S : Finset M) (hn : S.card ≤ Fintype.card N)
    (hs : ∀ g ∈ S, ∀ i, v i g < 0) :
    ∃ (f : M → N) (w : N → ℝ), (∀ i, 0 < w i) ∧ Set.InjOn f (↑S : Set M) ∧
      ∀ g ∈ S, ∀ i, w i * v i g ≤ w (f g) * v (f g) g := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card N by simpa using hn)
  let W (k j : N) := ∑ g : ↥S, if e g = k then Real.log (-v j g.val) else 0
  have row (g : ↥S) (j : N) : W (e g) j = Real.log (-v j g.val) := by
    simp [W,e.injective.eq_iff]
  obtain ⟨p,_,best⟩ := exists_min_image (univ : Finset (Equiv.Perm N))
    (fun r => ∑ k, W k (r k)) ⟨Equiv.refl N,mem_univ _⟩
  let c (i j : N) := W (p.symm i) j - W (p.symm i) i
  have hz (i : N) : c i i = 0 := sub_self _
  have nonneg (q : Equiv.Perm N) : 0 ≤ ∑ i, c i (q i) := by
    rw [← Equiv.sum_comp p (fun i => c i (q i))]
    simp only [c,Equiv.symm_apply_apply,sum_sub_distrib]
    exact sub_nonneg.mpr (best (p.trans q) (mem_univ _))
  obtain ⟨d,hd⟩ := potentials c hz nonneg
  let f (g : M) := if h : g ∈ S then p (e ⟨g,h⟩) else Classical.arbitrary N
  have fg (g : M) (hg : g ∈ S) : f g = p (e ⟨g,hg⟩) := dif_pos hg
  refine ⟨f,fun i => Real.exp (-d i),fun i => Real.exp_pos _,?_,?_⟩
  · intro x hx y hy he
    rw [fg x hx,fg y hy] at he
    exact congrArg Subtype.val (e.injective (p.injective he))
  · intro g hg j
    have bound := hd (f g) j
    have idx : p.symm (f g) = e ⟨g,hg⟩ := by rw [fg g hg,Equiv.symm_apply_apply]
    simp only [c,idx,row] at bound
    have he : -d (f g) + Real.log (-v (f g) g) ≤ -d j + Real.log (-v j g) := by
      linarith only [bound]
    have hp := Real.exp_le_exp.mpr he
    rw [Real.exp_add,Real.exp_add,Real.exp_log (neg_pos.mpr (hs g hg (f g))),
      Real.exp_log (neg_pos.mpr (hs g hg j)),mul_neg,mul_neg] at hp
    exact neg_le_neg_iff.mp hp

end MixedManna

theorem ef1_po_mixed_manna_sparse_chores (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ)
    (hc : (Finset.univ.filter (fun g => ∀ i, v i g < 0)).card ≤ n) :
    ∃ a : Fin m → Fin n, ef1_po_mixed_manna_is_ef1 v a ∧ ef1_po_mixed_manna_is_po v a := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let S := Finset.univ.filter (fun g => ∀ i, v i g < 0)
  obtain ⟨f,w,hw,hf,hm⟩ := MixedManna.assign v S (by simpa using hc)
    (fun g hg => (Finset.mem_filter.mp hg).2)
  let u (i : Fin n) (g : Fin m) := w i * v i g
  have neg (g : Fin m) (e : ∀ i, u i g < 0) : g ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i
    by_contra! he
    exact (e i).not_ge (mul_nonneg (hw i).le he)
  obtain ⟨a,hp,_,hfair⟩ := mixed_manna_cost_owner_structure n m hn u f
    (fun g hg => hm g (neg g hg))
  have ha : MixedManna.fair u a := by
    intro i j
    rcases hfair i j with he | he | ⟨_,_,_,x,y,hne,hx,hy,_,_,fx,fy⟩
    · exact Or.inl he
    · exact Or.inr he
    exact (hne (hf (neg x hx) (neg y hy) (fx.trans fy.symm))).elim
  change MixedManna.efficient u a at hp
  change ∃ b : Fin m → Fin n, MixedManna.fair v b ∧ MixedManna.efficient v b
  simp only [MixedManna.fair,MixedManna.efficient,MixedManna.value,u,← Finset.mul_sum] at ha hp
  refine ⟨a,?_,?_⟩
  · intro i j
    rcases ha i j with e | ⟨g,hg,e⟩
    · exact Or.inl ((mul_le_mul_iff_right₀ (hw i)).mp e)
    · exact Or.inr ⟨g,hg,(mul_le_mul_iff_right₀ (hw i)).mp e⟩
  · rintro ⟨b,he,i,hi⟩
    exact hp ⟨b,fun k => mul_le_mul_of_nonneg_left (he k) (hw k).le,
      i,mul_lt_mul_of_pos_left hi (hw i)⟩
