import AFTD.Prelude
import AFTD.Kb.Tcs.SpineSymbolFromRecord
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.TerminalBlockConvexParametrization
import AFTD.Kb.Tcs.SpineBlockWidthCriterion
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# spine_count_permutation_lift

Topic: graphs   Node: ad9592f7079f

Provenance: helper lemma. Equal-group spine application of arXiv:2612.02091v1, Corollary 4.6, with the path orientation ambiguity of Theorem G.4.

On a known core identified isometrically with a path bearing equal groups of adjacent terminals, suppose a distance-preserving permutation of the path sites matches hub attachment counts, and arbitrary within-group bijections along it match the corresponding terminal counts. A graph automorphism of the core and a permutation of the leaf labels then match the two placements pointwise.
-/

open Finset SimpleGraph

abbrev SpineTerminal (n t : ℕ) := Fin n × Fin t
abbrev SpineSite (n t : ℕ) := Fin n ⊕ SpineTerminal n t

def spineSiteDistance {n t : ℕ} : SpineSite n t → SpineSite n t → ℕ
  | .inl i, .inl j => Nat.dist i.val j.val
  | .inl i, .inr v => Nat.dist i.val v.1.val + 1
  | .inr u, .inl j => Nat.dist u.1.val j.val + 1
  | .inr u, .inr v => if u=v then 0 else Nat.dist u.1.val v.1.val + 2

def spineTerminalEmbedding {n t v : ℕ} (E : SpineSite n t ≃ Fin v) : SpineTerminal n t ↪ Fin v :=
  Function.Embedding.inr.trans E.toEmbedding

def spineTerminalHubs {n t : ℕ} (U : Finset (SpineTerminal n t)) : Finset (Fin n) :=
  if 2 ≤ U.card then spine_terminal_interval U else ∅

theorem spine_two_terminals_hub_iff {n t : ℕ} (U : Finset (SpineTerminal n t)) (i : Fin n) :
    i ∈ spineTerminalHubs U ↔ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
      (u.1 ≤ i ∧ i ≤ v.1 ∨ v.1 ≤ i ∧ i ≤ u.1) := by
  classical
  constructor
  · intro h
    have hc : 2 ≤ U.card := by by_contra! hn; simpa [spineTerminalHubs,show ¬2≤ U.card by omega] using h
    have h' : i ∈ spine_terminal_interval U := by simpa [spineTerminalHubs,hc] using h
    obtain ⟨u,hu,v,hv,hui,hiv⟩ := (mem_spine_terminal_interval _ _).mp h'
    by_cases huv : u=v
    · subst v
      have he : u.1=i := le_antisymm hui hiv
      have hne : (U.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
      obtain ⟨w,hw⟩ := hne
      refine ⟨u,hu,w,(mem_erase.mp hw).2,(mem_erase.mp hw).1.symm,?_⟩
      rcases le_total i w.1 with h|h
      · exact Or.inl ⟨hui,h⟩
      · exact Or.inr ⟨h,hiv⟩
    · exact ⟨u,hu,v,hv,huv,Or.inl ⟨hui,hiv⟩⟩
  · rintro ⟨u,hu,v,hv,hne,hpos⟩
    have hc : 2 ≤ U.card := by
      have hh : ({u,v}:Finset _) ⊆ U := by
        intro z hz; simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption
      simpa [hne] using card_le_card hh
    rw [spineTerminalHubs,if_pos hc,mem_spine_terminal_interval]
    rcases hpos with h|h
    · exact ⟨u,hu,v,hv,h⟩
    · exact ⟨v,hv,u,hu,h⟩

theorem uniform_spine_metric_terminal_hull {n t v : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (E : SpineSite n t ≃ Fin v)
    (hd : ∀ u : SpineTerminal n t, G.degree (E (.inr u))=1)
    (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y) (U : Finset (SpineTerminal n t)) :
    tree_metric_hull G (U.map (spineTerminalEmbedding E)) =
      ((spineTerminalHubs U).disjSum U).map E.toEmbedding := by
  classical
  ext z
  obtain ⟨(i|u),rfl⟩ := E.surjective z
  · simp only [mem_map_equiv,Equiv.symm_apply_apply,inl_mem_disjSum,spine_two_terminals_hub_iff]
    rw [tree_metric_hull_mem]
    constructor
    · rintro ⟨_,hx,_,hy,h⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      change G.dist (E (.inr u)) (E (.inl i)) + G.dist (E (.inl i)) (E (.inr w)) =
        G.dist (E (.inr u)) (E (.inr w)) at h
      simp only [hm,spineSiteDistance] at h
      by_cases he : u=w
      · rw [if_pos he] at h; omega
      · rw [if_neg he] at h
        refine ⟨u,hu,w,hw,he,?_⟩
        change (u.1.val ≤ i.val ∧ i.val ≤ w.1.val) ∨ (w.1.val ≤ i.val ∧ i.val ≤ u.1.val)
        unfold Nat.dist at h; omega
    · rintro ⟨u,hu,w,hw,hne,hpos⟩
      refine ⟨_,mem_map_of_mem _ hu,_,mem_map_of_mem _ hw,?_⟩
      change G.dist (E (.inr u)) (E (.inl i)) + G.dist (E (.inl i)) (E (.inr w)) =
        G.dist (E (.inr u)) (E (.inr w))
      simp only [hm,spineSiteDistance,if_neg hne]
      change (u.1.val ≤ i.val ∧ i.val ≤ w.1.val) ∨ (w.1.val ≤ i.val ∧ i.val ≤ u.1.val) at hpos
      unfold Nat.dist; omega
  · rw [tree_metric_hull_terminal_iff ht _ (hd u)]
    change (spineTerminalEmbedding E) u ∈ U.map _ ↔ _
    simp [mem_map_equiv]

def spineFiberWeight {v m : ℕ} (a : Fin m → Fin v) (x : Fin v) : ℕ :=
  (univ.filter (fun i => a i=x)).card

theorem spine_fiber_mass_sum {v m : ℕ} (a : Fin m → Fin v) (S : Finset (Fin v)) :
    (univ.filter (fun i => a i ∈ S)).card = ∑ x ∈ S, spineFiberWeight a x := by
  classical
  simp only [spineFiberWeight,Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hi : a i ∈ S <;> simp [eq_comm,hi]

theorem uniform_spine_hull_mass {n t v m : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (E : SpineSite n t ≃ Fin v)
    (hd : ∀ u : SpineTerminal n t, G.degree (E (.inr u))=1)
    (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y)
    (a : Fin m → Fin v) (U : Finset (SpineTerminal n t)) :
    (univ.filter (fun l => a l ∈ tree_metric_hull G (U.map (spineTerminalEmbedding E)))).card =
      spine_subset_mass (fun i => spineFiberWeight a (E (.inl i)))
        (fun i j => spineFiberWeight a (E (.inr (i,j)))) U := by
  classical
  rw [spine_fiber_mass_sum,uniform_spine_metric_terminal_hull G ht E hd hm,sum_map,Finset.sum_disjSum]
  unfold spineTerminalHubs spine_subset_mass
  by_cases h : 2 ≤ U.card <;> simp [h,add_comm]
open Finset SimpleGraph

theorem spine_metric_exact_terminals {n k v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (E : SpineSite n (k+2) ≃ Fin v) (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y) (x : Fin v) :
    G.degree x = 1 ↔ ∃ u : SpineTerminal n (k+2), E (.inr u)=x := by
  obtain ⟨(i|u),rfl⟩ := E.surjective x
  · have neigh (j : Fin (k+2)) : G.Adj (E (.inl i)) (E (.inr (i,j))) := by
      rw [←SimpleGraph.dist_eq_one_iff_adj,hm]; simp [spineSiteDistance]
    constructor
    · intro h; obtain ⟨z,_,hz⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h
      have hh := E.injective ((hz _ (neigh 0)).trans (hz _ (neigh 1)).symm)
      have he : (0:Fin (k+2))=1 := congrArg Prod.snd (Sum.inr.inj hh)
      have hval := congrArg Fin.val he
      simp at hval
    · rintro ⟨u,h⟩; cases E.injective h
  · refine ⟨fun _ => ⟨u,rfl⟩,fun _ => SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
    refine ⟨E (.inl u.1),?_,?_⟩
    · change G.Adj (E (.inr u)) (E (.inl u.1))
      rw [←SimpleGraph.dist_eq_one_iff_adj,hm]; simp [spineSiteDistance]
    · intro y hy
      change G.Adj (E (.inr u)) y at hy
      obtain ⟨(i|w),rfl⟩ := E.surjective y
      · rw [←SimpleGraph.dist_eq_one_iff_adj,hm] at hy
        change Nat.dist u.1.val i.val + 1 = 1 at hy
        have hh : u.1.val=i.val := by unfold Nat.dist at hy; omega
        rw [Fin.ext hh]
      · rw [←SimpleGraph.dist_eq_one_iff_adj,hm] at hy
        change (if u=w then 0 else Nat.dist u.1.val w.1.val + 2) = 1 at hy
        split at hy <;> omega

theorem spine_metric_permutation {n t : ℕ} (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm (Fin t))
    (he : ∀ i j, Nat.dist (e i).val (e j).val = Nat.dist i.val j.val) :
    let H := e.sumCongr (terminal_block_permutation e s).symm
    ∀ x y : SpineSite n t, spineSiteDistance (H x) (H y) = spineSiteDistance x y := by
  intro H x y
  rcases x with i|⟨i,u⟩ <;> rcases y with j|⟨j,z⟩
  · exact he i j
  · exact congrArg (· + 1) (he i j)
  · exact congrArg (· + 1) (he i j)
  · change (if (terminal_block_permutation e s).symm (i,u) = (terminal_block_permutation e s).symm (j,z)
      then 0 else Nat.dist (e i).val (e j).val + 2) =
      if (i,u) = (j,z) then 0 else Nat.dist i.val j.val + 2
    simp only [Equiv.apply_eq_iff_eq,he]

open Finset SimpleGraph in
theorem spine_count_permutation_lift {n t v m : ℕ} (G : SimpleGraph (Fin v))
    (E : SpineSite n t ≃ Fin v) (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y)
    (a b : Fin m → Fin v) (e : Equiv.Perm (Fin n)) (s : Fin n → Equiv.Perm (Fin t))
    (he : ∀ i j, Nat.dist (e i).val (e j).val=Nat.dist i.val j.val)
    (hh : ∀ i, spineFiberWeight a (E (.inl i))=spineFiberWeight b (E (.inl (e i))))
    (hl : ∀ i j, spineFiberWeight a (E (.inr (i,j)))=spineFiberWeight b (E (.inr (e i,s i j)))) :
    ∃ (f : G ≃g G) (p : Equiv.Perm (Fin m)), ∀ i, b (p i)=f (a i) := by
  classical
  let H := e.sumCongr (terminal_block_permutation e s).symm
  let B := (E.symm.trans H).trans E
  have hB (x) : B (E x) = E (H x) := by simp [B]
  have hAdj (i j) : G.Adj (B i) (B j) ↔ G.Adj i j := by
    obtain ⟨x,rfl⟩ := E.surjective i
    obtain ⟨y,rfl⟩ := E.surjective j
    rw [←SimpleGraph.dist_eq_one_iff_adj,←SimpleGraph.dist_eq_one_iff_adj,hB,hB,hm,hm,
      spine_metric_permutation e s he x y]
  let f : G ≃g G := {toEquiv := B,map_rel_iff' := hAdj _ _}
  have hw (z) : spineFiberWeight a z = spineFiberWeight b (f z) := by
    obtain ⟨(i|⟨i,j⟩),rfl⟩ := E.surjective z
    · change _ = spineFiberWeight b (B _); rw [hB]; exact hh i
    · change _ = spineFiberWeight b (B _); rw [hB]; exact hl i j
  obtain ⟨p,hp⟩ := terminal_flag_histogram_relabel (fun i => f (a i)) b (by
    intro z
    have hh' : univ.filter (fun i => f (a i)=z) = univ.filter (fun i => a i=B.symm z) := by
      ext i; simp only [mem_filter,mem_univ,true_and]
      exact B.apply_eq_iff_eq_symm_apply
    rw [hh']
    have h := hw (B.symm z)
    change _ = spineFiberWeight b (B (B.symm z)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h)
  exact ⟨f,p,hp⟩
