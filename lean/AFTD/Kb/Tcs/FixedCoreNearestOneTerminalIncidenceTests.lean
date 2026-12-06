import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TerminalNeighborPathContainedInOtherTerminalPath
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Code

/-!
# fixed_core_nearest_one_terminal_incidence_tests

Topic: graphs   Node: e8e06c5ebfcf

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

When the original nearest-neighbor two-time signed rows vanish, every nested early/late pair of terminal-subset observations has zero response weighted by the sum over the early terminals of their neighboring site weights. Singleton hulls use the forced first-edge size two.
-/

open Finset SimpleGraph Polynomial SaturatedSide TerminalCutDeck
namespace NearestOneWord
private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩

private theorem anchored_nonempty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hl : G.degree (t i)=1)
    (hx : G.Adj (t i) x) (S : Finset (Fin q)) (hi : i ∉ S) (hS : S.Nonempty) :
    TerminalCutDeck.anchoredHull G t x i S = PuncturedTerminal.span G t (insert i S) := by
  classical
  unfold TerminalCutDeck.anchoredHull PuncturedTerminal.span
  rw [rooted_hull G ht _ (t i) (mem_image_of_mem _ (mem_insert_self ..))]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_image,exists_exists_and_eq_and,
    core_interval_mem]
  constructor
  · intro h
    obtain ⟨j,hj,hz⟩ := h.elim
      (terminal_neighbor_path_contained_in_other_terminal_path G ht t i x hl hx S hi hS z) id
    exact ⟨j,mem_insert_of_mem hj,hz⟩
  · rintro ⟨j,hj,hz⟩
    rcases mem_insert.mp hj with rfl|hj
    · left
      rw [dist_self] at hz
      have h0 : G.dist (t j) z = 0 := by omega
      have he := ht.connected.dist_eq_zero_iff.mp h0
      rw [← he]; simp
    · exact Or.inr ⟨j,hj,hz⟩

private theorem anchored_empty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hx : G.Adj (t i) x) :
    TerminalCutDeck.anchoredHull G t x i ∅ = 2 := by
  classical
  have he : ((univ : Finset (Fin v)).filter fun z =>
       G.dist (t i) z + G.dist z x = G.dist (t i) x ∨
       ∃ j ∈ (∅ : Finset (Fin q)), G.dist (t i) z + G.dist z (t j) = G.dist (t i) (t j)) =
      coreMetricInterval G (t i) x := by ext z; simp [coreMetricInterval]
  unfold TerminalCutDeck.anchoredHull
  rw [he,core_interval_card G ht,dist_eq_one_iff_adj.mpr hx]


noncomputable def observed {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (U : Finset (Fin q)) :=
  if U.card=1 then 2 else PuncturedTerminal.span G t U

private theorem size_eq {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (i : Fin q) (hl : G.degree (t i)=1) {x : Fin v} (e : G.Adj (t i) x)
    (U : Finset (Fin q)) (hi : i∉U) : anchoredHull G t x i U=observed G t (insert i U) := by
  by_cases ne : U=∅
  · subst U; simp [observed,anchored_empty ht t i x e]
  · rw [anchored_nonempty ht t i x hl e U hi (nonempty_iff_ne_empty.mpr ne)]
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    simp [observed,card_insert_of_notMem hi,ne]

private theorem insert_sum {K R : Type*} [DecidableEq K] [AddCommMonoid R] (s : Finset K) (i : K)
    (hi : i∈s) (f : Finset K → R) :
    (∑ U∈(s.erase i).powerset,f (insert i U))=∑ T∈s.powerset.filter (fun T => i∈T),f T := by
  classical
  apply sum_bij (fun U _ => insert i U)
  · intro U h
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ((mem_powerset.mp h).trans (erase_subset _ _))),mem_insert_self ..⟩
  · intro U hU W hW eq
    have au : i∉U := fun hu => notMem_erase i s (mem_powerset.mp hU hu)
    have aw : i∉W := fun hw => notMem_erase i s (mem_powerset.mp hW hw)
    simpa [au,aw] using congrArg (fun T : Finset K => T.erase i) eq
  · intro T h
    obtain ⟨sub,mem⟩ := mem_filter.mp h
    exact ⟨T.erase i,mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp sub)),insert_erase mem⟩
  · simp

abbrev Key := ℕ × ℕ × ℕ × ℕ
noncomputable def key {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (T S : Finset (Fin q)) : Key :=
  (S.card-1,T.card-1,observed G t S,observed G t T)

private theorem at_neighbor {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (i : Fin q) (hl : G.degree (t i)=1) {x : Fin v} (e : G.Adj (t i) x)
    (k l u w : ℕ):
    nestedCount (univ.erase i) (anchoredHull G t x i) k l u w=
      ∑ T∈(univ : Finset (Fin q)).powerset.filter (fun T => i∈T),
        ∑ S∈T.powerset.filter (fun S => i∈S),if key G t T S=(k,l,u,w) then 1 else 0 := by
  classical
  unfold nestedCount
  rw [←insert_sum univ i (mem_univ i)]
  apply sum_congr rfl
  intro V hv
  have iv : i∉V := fun h => notMem_erase _ _ (mem_powerset.mp hv h)
  rw [←insert_sum (insert i V) i (mem_insert_self ..),erase_insert iv]
  have sv := size_eq G ht t i hl e V iv
  have switch_ (U : Finset (Fin q)) (hu : U∈V.powerset) :
      key G t (insert i V) (insert i U)=(k,l,u,w) ↔
      (V.card=l ∧ anchoredHull G t x i V=w) ∧ U.card=k ∧ anchoredHull G t x i U=u := by
    have iu : i∉U := fun h => iv (mem_powerset.mp hu h)
    simp only [key,Prod.mk.injEq,card_insert_of_notMem iv,card_insert_of_notMem iu,
      Nat.add_sub_cancel,←sv,←size_eq G ht t i hl e U iu]
    tauto
  rw [card_filter]
  by_cases vv : V.card=l ∧ anchoredHull G t x i V=w
  · rw [if_pos vv]
    exact sum_congr rfl (fun U hu => by simp only [switch_ U hu,vv,true_and])
  · rw [if_neg vv]
    symm
    exact sum_eq_zero (fun U hu => if_neg (fun h => vv ((switch_ U hu).mp h).1))

noncomputable def weight {q} (b : Fin q → ℚ) (S : Finset (Fin q)) := ∑ i∈S,b i

theorem cells {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ) (k l u w : ℕ) :
    (∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ))=
    ∑ T : Finset (Fin q),∑ S∈T.powerset,if key G t T S=(k,l,u,w) then weight (fun i => a (N i)) S else 0 := by
  classical
  have transposed : (∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ))=
      ∑ i : Fin q,a (N i)*(nestedCount (univ.erase i) (anchoredHull G t (N i) i) k l u w : ℚ) := by
    unfold TerminalCutDeck.count
    simp only [Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (N i)]
    · simp only [(hn i (N i)).mpr rfl,if_true,nestedCount]
    · intro x hx hne; simp [(hn i x).not.mpr hne]
    · simp
  rw [transposed]
  have adj (i) := (dist_eq_one_iff_adj.mp ((hn i (N i)).mpr rfl)).symm
  simp_rw [fun i => at_neighbor G ht t i (hl i) (adj i) k l u w]
  simp only [powerset_univ,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,
    sum_filter,mul_ite,mul_zero,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  have pull (i) : (if i∈T then ∑ S∈T.powerset,if i∈S then
      if key G t T S=(k,l,u,w) then a (N i) else 0 else 0 else 0)=
      ∑ S∈T.powerset,if i∈S then if key G t T S=(k,l,u,w) then a (N i) else 0 else 0 := by
    by_cases tt : i∈T
    · simp [tt]
    · rw [if_neg tt]
      symm
      exact sum_eq_zero (fun S hs => if_neg (fun h => tt (mem_powerset.mp hs h)))
  simp_rw [pull]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  by_cases eq : key G t T S=(k,l,u,w)
  · simp only [eq,if_true,weight,←sum_filter,filter_mem_eq_inter,univ_inter]
  · simp [eq]

noncomputable def liftQ (r : ℚ) : Code := Polynomial.C (Polynomial.C r)
end NearestOneWord

open Finset SimpleGraph Polynomial SaturatedSide TerminalCutDeck NearestOneWord in
theorem fixed_core_nearest_one_terminal_incidence_tests {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (hw : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0)
    (F : Key → Code) :
    ∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (weight (fun i => a (N i)) S)*F (key G t T S)=0 := by
  classical
  let K := (univ : Finset (Finset (Fin q) × Finset (Fin q))).image (fun z => key G t z.1 z.2)
  have inside T S : key G t T S∈K := mem_image.mpr ⟨(T,S),mem_univ _,rfl⟩
  let w:=weight (fun i => a (N i))
  have row (z : Key) :
      (∑ T : Finset (Fin q),∑ S∈T.powerset,if key G t T S=z then w S else 0)=0 := by
    rcases z with ⟨k,l,u,r⟩
    exact (cells G ht t hl N hn a k l u r).symm.trans (hw k l u r)
  have lift (z : Key) :
      (∑ T : Finset (Fin q),∑ S∈T.powerset,if key G t T S=z then liftQ (w S)*F z else 0)=0 := by
    have h := congrArg (fun r => liftQ r*F z) (row z)
    simpa [liftQ,map_sum,sum_mul,apply_ite,ite_mul] using h
  have recover (T S : Finset (Fin q)) :
      liftQ (w S)*F (key G t T S)=∑ z∈K,if key G t T S=z then liftQ (w S)*F z else 0 := by
    rw [sum_ite_eq,if_pos (inside T S)]
  change (∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (w S)*_)=0
  simp_rw [recover]
  simp_rw [sum_comm (t := K)]
  exact sum_eq_zero (fun z _ => lift z)
