import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoDeepWindowExpansionProperty
import AFTD.Kb.Tcs.RecamanFreeWindowHasTwo
import AFTD.Kb.Tcs.RecamanDeepTwoVacancyWordCertificate
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_two_deep_window_expansion

Topic: combinatorics   Node: d887f4cbb398

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9. Strict expansion of deep witness intervals after the canonical shallow matching.

Any two distinct deep witnessed rises have at least three distinct unreserved descents in the union of their latest witness intervals.
-/

namespace RecamanPairSearch
open ShallowFrontier ShallowTag

theorem decode_min_by {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (small : (recaman_deep_free_window_descents u t).card≤ 2)
    (d : Fin N) (hd : d∈recaman_deep_free_window_descents u t)
    (least : ∀ e∈recaman_deep_free_window_descents u t, d≤ e) :
    ∀ (C : List (List Char)), (∀ (s : Fin (N+1)), (w : finite_walk_witness u s t) →
      (∀ k, finite_walk_witness u k t → k ≤ s) → vacancies u s.val (t.val-s.val)≤2 →
      afterFirstFree (tags u s.val (t.val-s.val+1))∈C) → tags u d.val (t.val+1-d.val)∈C := by
  intro C decode
  classical
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hit).2.2
  let Z := Finset.univ.filter (fun i => finite_walk_witness u i t)
  have ne : Z.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let s := Z.max' ne
  have w : finite_walk_witness u s t := (Finset.mem_filter.mp (Finset.max'_mem Z ne)).2
  have last (k) (hk : finite_walk_witness u k t) : k≤ s :=
    Finset.le_max' Z k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have use (e : Fin N) (free : ShallowFrontier.free u e) (se : s.val≤ e.val) (et : e< t) :
      e∈recaman_deep_free_window_descents u t :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr free,et,fun k hk => (last k hk).trans se⟩
  have card : vacancies u s.val (t.val-s.val)≤ 2 := by
    have c := recaman_interval_unreserved_descent_count u s t.castSucc w.1.le
    simp only [Fin.val_castSucc,Fin.castSucc_lt_castSucc_iff] at c
    rw [c]
    apply le_trans (Finset.card_le_card ?_) small
    intro e he
    obtain ⟨f,se,et⟩ := Finset.mem_filter.mp he
    exact use e (Finset.mem_sdiff.mp f) se et
  have code := decode s w last card
  obtain ⟨freeD,dt,after⟩ := Finset.mem_filter.mp hd
  have uf : free u d := Finset.mem_sdiff.mp freeD
  have sd : s.val≤ d.val := after s w
  have dt' : d.val< t.val := dt
  let k := d.val-s.val
  let n := t.val+1-d.val
  have sk : s.val+k=d.val := by dsimp [k]; omega
  have kn : k+n=t.val-s.val+1 := by dsimp [k,n]; omega
  have npos : 0< n := by dsimp [n]; omega
  have noU (c : Char) (hc : c∈tags u s.val k) : (c != 'U')=true := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have ik := List.mem_range.mp hi
    have lt : s.val+i< d.val := by omega
    let e : Fin N := ⟨s.val+i,by have := d.isLt; omega⟩
    have cne : tag u e.val ≠ 'U' := by
      intro ev
      have he := use e ((tag_free_iff u hu e).mp ev) (by dsimp [e]; omega) (by change s.val+i< t.val; omega)
      have wrong := least e he
      change d.val≤ s.val+i at wrong
      omega
    simpa only [bne_iff_ne] using cne
  have letter := (tag_free_iff u hu d).mpr uf
  have head : tags u d.val n='U'::tags u (d.val+1) (n-1) := by
    (conv_lhs => rw [show n=1+(n-1) by omega,tags_add,tags_one,letter]) <;> rfl
  rw [←kn,tags_add,sk] at code
  unfold afterFirstFree at code
  rw [List.dropWhile_append_of_pos noU,head] at code
  change ('U'::tags u (d.val+1) (n-1))∈C at code
  change tags u d.val n∈C
  rwa [head]

theorem decode_min {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u) (t : Fin N)
    (hit : t∈finite_walk_witnessed_up_steps u) (deep : t∉recaman_shallow_witness_targets u)
    (small : (recaman_deep_free_window_descents u t).card≤ 2)
    (d : Fin N) (hd : d∈recaman_deep_free_window_descents u t)
    (least : ∀ e∈recaman_deep_free_window_descents u t, d≤ e) :
    tags u d.val (t.val+1-d.val)∈codes :=
  decode_min_by u hu t hit deep small d hd least codes (deep_primitive_decoded u hu t hit deep)

end RecamanPairSearch

theorem recaman_two_deep_window_expansion : recaman_two_deep_window_expansion_property := by
  classical
  intro N u hu a b ne hitA hitB deepA deepB
  let A := recaman_deep_free_window_descents u a
  let B := recaman_deep_free_window_descents u b
  change 3≤ (A∪B).card
  by_contra! short
  have lowerA : 2≤ A.card := recaman_free_window_has_two u hu a hitA deepA
  have lowerB : 2≤ B.card := recaman_free_window_has_two u hu b hitB deepB
  have sa : A⊆A∪B := Finset.subset_union_left
  have sb : B⊆A∪B := Finset.subset_union_right
  have equalA : A=A∪B := Finset.eq_of_subset_of_card_le sa (by omega)
  have equalB : B=A∪B := Finset.eq_of_subset_of_card_le sb (by omega)
  have eq : A=B := equalA.trans equalB.symm
  have capA : A.card≤ 2 := (Finset.card_le_card sa).trans (by omega)
  have capB : B.card≤ 2 := (Finset.card_le_card sb).trans (by omega)
  have non : A.Nonempty := Finset.card_pos.mp (by omega)
  let d := A.min' non
  have ha : d∈A := Finset.min'_mem _ _
  have hb : d∈B := eq ▸ ha
  have least (x : Fin N) (hx : x∈A) : d≤ x := Finset.min'_le _ _ hx
  have xa := RecamanPairSearch.decode_min u hu a hitA deepA capA d ha least
  have xb := RecamanPairSearch.decode_min u hu b hitB deepB capB d hb (fun e he => least e (by rwa [eq]))
  have pref (s t : Fin N) (st : s≤ t) : ShallowTag.tags u d.val (s.val+1-d.val) <+:
      ShallowTag.tags u d.val (t.val+1-d.val) := by
    have le : s.val≤ t.val := st
    let n := s.val+1-d.val
    have de : t.val+1-d.val=n+((t.val+1-d.val)-n) := by dsimp [n]; omega
    conv_rhs => rw [de,ShallowTag.tags_add]
    exact List.prefix_append _ _
  have same : ShallowTag.tags u d.val (a.val+1-d.val)=ShallowTag.tags u d.val (b.val+1-d.val) := by
    rcases le_total a b with h|h
    · exact RecamanPairSearch.sound_code _ xa _ xb (pref a b h)
    · exact (RecamanPairSearch.sound_code _ xb _ xa (pref b a h)).symm
  have len := congrArg List.length same
  simp only [ShallowTag.tags_len] at len
  have da : d.val< a.val := (Finset.mem_filter.mp ha).2.1
  have db : d.val< b.val := (Finset.mem_filter.mp hb).2.1
  exact ne (Fin.ext (by omega))
