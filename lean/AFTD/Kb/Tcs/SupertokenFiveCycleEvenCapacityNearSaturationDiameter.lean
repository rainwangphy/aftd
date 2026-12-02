import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleFiveCapacityTwoOneVacancyWalk
import AFTD.Kb.Tcs.SupertokenFiveCycleTwoFullLayersFromOneVacancy
import AFTD.Kb.Tcs.SupertokenGraphEvenCapacityNearSaturationFromRootedDouble
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraphWalkCoordinateLowerBound
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_five_cycle_even_capacity_near_saturation_diameter

Topic: graphs   Node: cb933ed490ea

Provenance: original. Related work: Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

For natural t,h,k with 0<h≤t and k+h=10t, the diameter of the labelled supertoken graph on the five-cycle, with k labels and capacity 2t at every site, is exactly 2k.
-/

open SimpleGraph Finset TokenCycleBalanced Fin.CommRing

theorem supertoken_five_cycle_even_capacity_near_saturation_diameter (t h k : ℕ)
    (hh : 0<h) (ht : h ≤ t) (total : k+h=5*(2*t)) :
    (supertoken_graph (cycleGraph 5) k (2*t)).diam=k*2 := by
  classical
  let G := cycleGraph 5
  let H := supertoken_graph G k (2*t)
  have base := supertoken_cycle_five_capacity_two_one_vacancy_walk
  have rooted := supertoken_five_cycle_two_full_layers_from_one_vacancy base
  have upper := supertoken_graph_even_capacity_near_saturation_from_rooted_double G 2 rooted
    (fun j sz => by
      have eq : j=9 := by omega
      subst j
      exact base) t h k hh ht total
  have ed : H.ediam ≤ ((k*2:ℕ):ℕ∞) := by
    apply ediam_le_of_edist_le; intro x y
    obtain ⟨p,hp⟩ := upper x y
    exact (edist_le p).trans (by exact_mod_cast hp)
  have fin : H.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) ed
  change H.diam=_
  apply le_antisymm
  · exact ENat.toNat_le_toNat ed (ENat.natCast_ne_top _)
  let f (i : Fin k) : Fin 5 := (i.val : Fin 5)
  have cap (v : Fin 5) : (univ.filter fun i => f i=v).card ≤ 2*t := by
    let S := univ.filter fun i => f i=v
    let g (i : Fin k) : Fin (2*t) := ⟨i.val/5,by have := i.isLt; omega⟩
    have inj : Set.InjOn g S := by
      intro i hi j hj e
      have fi := (mem_filter.mp hi).2
      have fj := (mem_filter.mp hj).2
      have ij : i.val%5=j.val%5 := congrArg Fin.val (fi.trans fj.symm)
      have quo : i.val/5=j.val/5 := congrArg Fin.val e
      exact Fin.ext (by omega)
    have ub := card_le_univ (S.image g)
    simpa [card_image_of_injOn inj] using ub
  let x : C 5 k (2*t) := ⟨f,cap⟩
  let y : C 5 k (2*t) := ⟨fun i => f i+2,fun v => by
    have eq : (univ.filter fun i => f i+2=v)=univ.filter (fun i => f i=v-2) := by
      ext i; simp [eq_sub_iff_add_eq]
    rw [eq]; exact cap _⟩
  have far (i : Fin k) : G.dist (x.val i) (y.val i)=2 :=
    (odd_cycle_farthest_vertices_and_adjacency 2 (by decide) (x.val i) (y.val i)).2.2.mpr (Or.inl rfl)
  obtain ⟨q,_⟩ := upper x y
  obtain ⟨p,hp⟩ := q.reachable.exists_walk_length_eq_dist
  have low := supertoken_graph_walk_coordinate_lower_bound G (cycleGraph_connected (n:=4)) p
  simp only [far,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  rw [hp] at low
  exact (show k*2 ≤ H.dist x y by exact low).trans (dist_le_diam fin)
