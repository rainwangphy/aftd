import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# op3440_run_price_duality

Topic: graphs   Node: ee0144591bca

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of disjoint runs and tests of the gate length conditions.

Let E be a reflexive relation on a finite type and let w be integer weights on ordered pairs, zero on the diagonal. Assume every permutation sending each index to an E-successor has total weight at most zero. There are integer prices p such that w(i,j)+p(j) is at most p(i) on every pair in E.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Reprice
open Finset
variable {ι : Type*}

def profit (w : ι → ι → ℤ) : ι → List ι → ℤ
  | _, [] => 0
  | x, y :: l => w x y + profit w y l

def legal (E : ι → ι → Prop) : ι → List ι → Prop
  | _, [] => True
  | x, y :: l => E x y ∧ legal E y l

lemma next_map [DecidableEq ι] {x : ι} {l : List ι} (h : (x :: l).Nodup) :
    (x :: l).map (x :: l).formPerm = l ++ [x] := by
  apply List.ext_getElem
  · simp
  intro i hi h'
  rw [List.getElem_map]
  by_cases he : i < l.length
  · rw [List.getElem_append_left he,
      List.formPerm_apply_lt_getElem _ h _ (by simpa using he),List.getElem_cons_succ]
  · have ei : i = l.length := by simp only [List.length_map,List.length_cons] at hi; omega
    subst i
    simp

lemma strip [DecidableEq ι] {E : ι → ι → Prop} (w : ι → ι → ℤ)
    (f : Equiv.Perm ι) (a b : ι) (u v : List ι)
    (h : (a :: u).Nodup) (he : (a :: u).map f = u ++ [b])
    (hok : legal E a (u ++ b :: v)) :
    (∀ i ∈ a :: u, E i (f i)) ∧ legal E b v ∧
      profit w a (u ++ b :: v) = (∑ i ∈ (a :: u).toFinset, w i (f i)) + profit w b v := by
  induction u generalizing a with
  | nil =>
    have e : f a = b := by simpa using he
    simpa [profit,e,legal] using hok
  | cons c u ih =>
    rw [List.map_cons,List.cons_append,List.cons.injEq] at he
    rw [List.cons_append,legal] at hok
    obtain ⟨ok,rest,eq⟩ := ih c h.of_cons he.2 hok.2
    refine ⟨?_, rest, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · rw [he.1]; exact hok.1
      · exact ok _ hi
    · rw [List.cons_append,profit,List.toFinset_cons,sum_insert (by simpa using h.notMem),
        eq,he.1,add_assoc]

end OP3440.Reprice
set_option maxHeartbeats 1400000

open Finset in
theorem op3440_run_price_duality {ι : Type*} [Fintype ι] (E : ι → ι → Prop)
    (w : ι → ι → ℤ) (he : ∀ i, E i i) (hw : ∀ i, w i i = 0)
    (h : ∀ σ : Equiv.Perm ι, (∀ i, E i (σ i)) → (∑ i, w i (σ i)) ≤ 0) :
    ∃ p : ι → ℤ, ∀ i j, E i j → w i j + p j ≤ p i := by
  classical
  let L := {l : List ι // l.Nodup}
  let T (x : ι) := (univ : Finset L).filter fun l =>
    (x :: l.val).Nodup ∧ OP3440.Reprice.legal E x l.val
  have opt (x : ι) : ∃ l : List ι, (x :: l).Nodup ∧ OP3440.Reprice.legal E x l ∧
      ∀ b : List ι, (x :: b).Nodup → OP3440.Reprice.legal E x b →
        OP3440.Reprice.profit w x b ≤ OP3440.Reprice.profit w x l := by
    have ht : (T x).Nonempty := ⟨⟨[],by simp⟩,by simp [T,OP3440.Reprice.legal]⟩
    obtain ⟨l,hl,hm⟩ := exists_max_image (T x) (fun l => OP3440.Reprice.profit w x l.val) ht
    have hh := (mem_filter.mp hl).2
    exact ⟨l.val,hh.1,hh.2,fun b hb hok => hm ⟨b,hb.of_cons⟩
      (mem_filter.mpr ⟨mem_univ _,hb,hok⟩)⟩
  choose l hl using opt
  refine ⟨fun x => OP3440.Reprice.profit w x (l x),?_⟩
  intro x y hxy
  have hn := (hl y).1
  have he' : OP3440.Reprice.legal E x (y :: l y) := ⟨hxy,(hl y).2.1⟩
  change OP3440.Reprice.profit w x (y :: l y) ≤ _
  by_cases hx : x ∈ y :: l y
  · obtain ⟨u,v,e⟩ := List.append_of_mem hx
    rw [e] at hn he' ⊢
    have hnod := List.nodup_append'.mp hn
    have hxu : (x :: u).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hnod.2.2 hm (by simp),hnod.1⟩
    let σ := (x :: u).formPerm
    obtain ⟨ok,hv,eq⟩ := OP3440.Reprice.strip w σ x x u v hxu
      (OP3440.Reprice.next_map hxu) he'
    have fix {i : ι} (hi : i ∉ x :: u) : σ i = i := List.formPerm_apply_of_notMem hi
    have hσ := h σ (by
      intro i
      by_cases hi : i ∈ x :: u
      · exact ok i hi
      · rw [fix hi]; exact he i)
    have hz : (∑ i ∈ (x :: u).toFinset, w i (σ i)) ≤ 0 := by
      apply le_trans _ hσ
      apply le_of_eq
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [fix (by simpa using hi),hw]
    rw [eq]
    exact (add_le_of_nonpos_left hz).trans ((hl x).2.2 v hnod.2.1 hv)
  · exact (hl x).2.2 _ (List.nodup_cons.mpr ⟨hx,hn⟩) he'
