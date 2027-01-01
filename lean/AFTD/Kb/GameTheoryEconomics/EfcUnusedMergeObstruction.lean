import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# efc_unused_merge_obstruction

Topic: fair_division   Node: e0cbf42086ec

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Experiment 93968 on merging columns unused by an optimal assignment.

For n at least two, q at least two and c less than q, there is a partition of n+q goods into n distinct private anchors and q other goods, with normalized monotone values in {0,1,3,10}. Each agent values its own singleton anchor at three, other singleton anchors at zero, and every subset of the q other goods at most one. If all q other goods share a slot j with any anchor, every EFc allocation admits a strictly welfare-improving swap involving j and cannot be supported by payments. There is a split with every agent retaining its anchor and no agent receiving the entire set of q other goods that is envy-free, EFc and supportable.
-/

set_option maxHeartbeats 700000
namespace SpareAnchors
open Finset
variable {n m c : ℕ} (a : Fin n → Fin m) (B : Finset (Fin m))

noncomputable def score (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  if B ⊆ S ∧ a (finRotate n i) ∈ S then 10
  else if a i ∈ S then 3 else if (B ∩ S).Nonempty then 1 else 0

lemma mono (i : Fin n) : is_monotone_valuation (score a B i) := by
  refine ⟨by simp [score], ?_⟩
  intro S T st
  have u : B ⊆ S ∧ a (finRotate n i) ∈ S → B ⊆ T ∧ a (finRotate n i) ∈ T :=
    fun h => ⟨h.1.trans st,st h.2⟩
  have w : a i ∈ S → a i ∈ T := fun h => st h
  have z : (B ∩ S).Nonempty → (B ∩ T).Nonempty :=
    fun h => h.mono (inter_subset_inter (Subset.refl _) st)
  unfold score
  split_ifs <;> norm_num <;> grind

lemma rotated (hn : 2 ≤ n) (j : Fin n) : j ≠ finRotate n j := by
  let : NeZero n := j.neZero
  rw [finRotate_apply]
  intro e
  have l : (0 : Fin n) = 1 := add_left_cancel ((add_zero j).trans e)
  have r := congrArg Fin.val l
  simp only [Fin.val_zero,Fin.val_one'] at r
  rw [Nat.mod_eq_of_lt hn] at r
  omega

lemma owns (A : Fin m → Fin n) (j : Fin n) (allB : B ⊆ allocation_bundle A j)
    (large : c < B.card) (fair : allocation_is_efc c (score a B) A) :
    ∀ k, A (a k) = j → k = j := by
  intro k ak
  by_contra ne
  have miss : a k ∉ allocation_bundle A k :=
    fun h => ne (((mem_filter.mp h).2).symm.trans ak)
  have no : ¬ (B ∩ allocation_bundle A k).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨hb,hk⟩ := mem_inter.mp hx
    exact ne (((mem_filter.mp hk).2).symm.trans (mem_filter.mp (allB hb)).2)
  have small : ¬ B ⊆ allocation_bundle A k := by
    intro t
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
    exact no ⟨x,mem_inter.mpr ⟨hx,t hx⟩⟩
  have zero : score a B k (allocation_bundle A k) = 0 := by
    simp [score,small,miss,no]
  obtain ⟨R,_,lim,le⟩ := fair k j
  obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ B ⊆ R from
    fun t => large.not_ge ((card_le_card t).trans lim))
  have hit : (B ∩ (allocation_bundle A j \ R)).Nonempty :=
    ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨allB hx,out⟩⟩⟩
  rw [zero,score,if_pos hit] at le
  split_ifs at le <;> norm_num at le

lemma no_merge (hn : 2 ≤ n) (large : c < B.card)
    (A : Fin m → Fin n) (j : Fin n) (allB : B ⊆ allocation_bundle A j)
    (anchor : ∃ k, A (a k) = j) (fair : allocation_is_efc c (score a B) A) :
    ¬ allocation_is_envy_freeable (score a B) A ∧
      ∃ i, score a B i (allocation_bundle A i) + score a B j (allocation_bundle A j) <
        score a B i (allocation_bundle A j) + score a B j (allocation_bundle A i) := by
  have own := owns a B A j allB large fair
  obtain ⟨k,hk⟩ := anchor
  have aj : A (a j) = j := by
    have e := own k hk
    rw [e] at hk
    exact hk
  let i := (finRotate n).symm j
  have nextI : finRotate n i = j := Equiv.apply_symm_apply _ _
  have ne : i ≠ j := fun e => rotated hn i (e.trans nextI.symm)
  have off : ¬ B ⊆ allocation_bundle A i := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt large)
    exact ne (((mem_filter.mp (h hx)).2).symm.trans (mem_filter.mp (allB hx)).2)
  have absent : a (finRotate n j) ∉ allocation_bundle A j :=
    fun h => rotated hn j (own _ (mem_filter.mp h).2).symm
  have one : score a B i (allocation_bundle A i) ≤ 3 := by
    simp only [score,off,false_and,if_false]
    split_ifs <;> norm_num
  have two : score a B j (allocation_bundle A j) ≤ 3 := by
    simp only [score,absent,and_false,if_false]
    split_ifs <;> norm_num
  have big : score a B i (allocation_bundle A j) = 10 := by
    have h : a (finRotate n i) ∈ allocation_bundle A j :=
      mem_filter.mpr ⟨mem_univ _,by rw [nextI,aj]⟩
    exact if_pos ⟨allB,h⟩
  have pos : 0 ≤ score a B j (allocation_bundle A i) := by
    unfold score
    split_ifs <;> norm_num
  refine ⟨?_,i,by linarith only [one,two,big,pos]⟩
  rintro ⟨p,_,pay⟩
  linarith only [one,two,big,pos,pay i j,pay j i]

end SpareAnchors


open SpareAnchors

open Finset in
/-- For n at least two, q at least two and c less than q, there is a partition of n+q goods into n distinct private anchors and q other goods, with normalized monotone values in {0,1,3,10}. Each agent values its own singleton anchor at three, other singleton anchors at zero, and every subset of the q other goods at most one. If all q other goods share a slot j with any anchor, every EFc allocation admits a strictly welfare-improving swap involving j and cannot be supported by payments. There is a split with every agent retaining its anchor and no agent receiving the entire set of q other goods that is envy-free, EFc and supportable. -/
theorem efc_unused_merge_obstruction {n q c : ℕ} (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hc : c < q) :
    ∃ (a : Fin n → Fin (n+q)) (B : Finset (Fin (n+q)))
      (v : Fin n → Finset (Fin (n+q)) → ℝ),
      Function.Injective a ∧ B.card = q ∧ (∀ i, a i ∉ B) ∧
      (∀ x, x ∈ B ∨ ∃ i, x = a i) ∧
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        (∀ S, v i S = 0 ∨ v i S = 1 ∨ v i S = 3 ∨ v i S = 10)) ∧
      (∀ i j, v i {a j} = if i = j then 3 else 0) ∧
      (∀ i S, S ⊆ B → v i S ≤ 1) ∧
      (∀ (A : Fin (n+q) → Fin n) j, B ⊆ allocation_bundle A j →
        (∃ k, A (a k) = j) → allocation_is_efc c v A →
          ¬ allocation_is_envy_freeable v A ∧
          ∃ i, v i (allocation_bundle A i) + v j (allocation_bundle A j) <
            v i (allocation_bundle A j) + v j (allocation_bundle A i)) ∧
      ∃ A : Fin (n+q) → Fin n, (∀ i, A (a i) = i) ∧
        (∀ j, ¬ B ⊆ allocation_bundle A j) ∧
        (∀ i j, v i (allocation_bundle A j) ≤ v i (allocation_bundle A i)) ∧
        allocation_is_efc c v A ∧ allocation_is_envy_freeable v A := by
  classical
  let a := (Fin.castAdd q : Fin n → Fin (n+q))
  let B := (univ.image a)ᶜ
  have inj : Function.Injective a := Fin.castAdd_injective _ _
  have size : B.card = q := by
    unfold B
    rw [card_compl,card_image_of_injective _ inj,card_univ,
      Fintype.card_fin,Fintype.card_fin]
    omega
  have out (i) : a i ∉ B := fun h => mem_compl.mp h (mem_image_of_mem a (mem_univ i))
  have large : c < B.card := by omega
  refine ⟨a,B,score a B,inj,size,out,?_,?_,?_,?_,no_merge a B hn large,?_⟩
  · intro x
    by_cases h : x ∈ univ.image a
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      exact Or.inr ⟨i,e.symm⟩
    exact Or.inl (mem_compl.mpr h)
  · intro i
    refine ⟨by simp [score],mono a B i,?_⟩
    intro S
    unfold score
    split_ifs <;> simp
  · intro i j
    have small : ¬ B ⊆ {a j} := by
      intro h
      have r := card_le_card h
      rw [card_singleton] at r
      omega
    have miss : ¬ (B ∩ {a j}).Nonempty := by
      rintro ⟨x,hx⟩
      obtain ⟨hb,e⟩ := mem_inter.mp hx
      exact out j (mem_singleton.mp e ▸ hb)
    simp only [score,small,false_and,if_false,miss,mem_singleton,inj.eq_iff]
  · intro i S h
    have notin (j) : a j ∉ S := fun u => out j (h u)
    simp only [score,notin,and_false,if_false]
    split <;> norm_num
  · let s : Fin q → Fin n := fun x => if x.val = 0 then ⟨0,by omega⟩ else ⟨1,hn⟩
    let A : Fin (n+q) → Fin n := Fin.addCases (motive := fun _ => Fin n) (fun i => i) s
    have aa (i : Fin n) : A (a i) = i := by
      simp only [A,a,Fin.addCases_left]
    have extra (x : Fin q) : Fin.natAdd n x ∈ B := by
      apply mem_compl.mpr
      intro h
      obtain ⟨i,_,e⟩ := mem_image.mp h
      have eq := congrArg Fin.val e
      simp only [a,Fin.val_castAdd,Fin.val_natAdd] at eq
      omega
    have no (j) : ¬ B ⊆ allocation_bundle A j := by
      intro t
      have d := ((mem_filter.mp (t (extra ⟨0,by omega⟩))).2).trans
        (mem_filter.mp (t (extra ⟨1,hq⟩))).2.symm
      simp only [A,Fin.addCases_right] at d
      simp [s] at d
    have pref (i j) : score a B i (allocation_bundle A j) ≤ score a B i (allocation_bundle A i) := by
      have h : a i ∈ allocation_bundle A i := mem_filter.mpr ⟨mem_univ _,aa i⟩
      simp only [score,no j,no i,false_and,if_false,if_pos h]
      split_ifs <;> norm_num
    refine ⟨A,aa,no,pref,?_,fun _ => 0,fun _ => le_rfl,fun i j => by simpa using pref i j⟩
    intro i j
    exact ⟨∅,empty_subset _,by simp,by simpa using pref i j⟩
