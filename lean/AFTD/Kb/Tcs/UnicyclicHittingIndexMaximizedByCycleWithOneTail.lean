import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPathUnicyclicGirth
import AFTD.Kb.Tcs.UnicyclicPendantArmNormalFormOrCommonBranch
import AFTD.Kb.Tcs.CycleWithPendantPathsSingleIso
import AFTD.Kb.Tcs.CyclePendantPathsStrictlyDominatedBySingleTail
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceSharpDensityDichotomy
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndexIso
import AFTD.Kb.Tcs.CycleCommonRootCompressWithinTwoGroups
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.C

/-!
# unicyclic_hitting_index_maximized_by_cycle_with_one_tail

Topic: graphs   Node: e0526da81da4

Provenance: original. Related work: AFTD original question. Palacios et al., arXiv:2611.34295 §3, consider the all-graphs maximization. Discrete Applied Mathematics 378 (2026), doi:10.1016/j.dam.2025.08.018, treats the maximum over a single ordered pair on unicyclic graphs.

For every pair of natural numbers n,g with 3≤g≤n and every unicyclic simple graph G on Fin n of girth g, let L be the cycle graph on Fin g with a path on n−g new vertices attached at cycle vertex zero. Here is_unicyclic means connected with as many edges as vertices. The rational simple-random-walk hitting-time index of G is at most that of L, and the indices are equal if and only if G and L are isomorphic as simple graphs.
-/

open Finset SimpleGraph
namespace UnicyclicMax
noncomputable abbrev val {V : Type} [Fintype V] (G : SimpleGraph V) := simple_walk_hitting_time_index G
def best {n : ℕ} (g : ℕ) (G : SimpleGraph (Fin n)) :=
  ∀ K : SimpleGraph (Fin n), is_unicyclic K → K.girth=g → val K ≤ val G

theorem compare {n g : ℕ} {J : SimpleGraph (Fin n)} (h : best g J)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hc : Fintype.card V=n) (hg : is_unicyclic G)
    (hcycle : G.girth=g) : val G ≤ val J := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hc)
  let K := G.map e
  let f : G ≃g K := SimpleGraph.Iso.map e G
  exact (simple_walk_hitting_time_index_iso G K f).le.trans
    (h K (UnicyclicLeaf.uniIso f hg) (f.girth_eq.symm.trans hcycle))

theorem no_fork {n g : ℕ} {G : SimpleGraph (Fin n)} (h : best g G)
    (p a b : ℕ) (C : SimpleGraph (Fin p)) (r : Fin p) (hp : 2≤p) (ha : 1≤a)
    (hab : a≤b) (hu : is_unicyclic C) (hc : C.girth=g)
    (e : G ≃g tree_attach_pendant_path a (tree_attach_pendant_path b C r) (.inr r)) : False := by
  classical
  let A := tree_attach_pendant_path (a+b) C r
  have c : Fintype.card (Fin (a+b) ⊕ Fin p)=n := by
    have d := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum,Fintype.card_fin] at d ⊢;omega
  have ag := tree_attach_pendant_path_unicyclic_girth (a+b) C hu r
  have upper := compare h A c ag.1 (ag.2.trans hc)
  have he : C.edgeFinset.card=p := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card,CycleCompress.count C hu,Fintype.card_fin]
  have gain := (simple_walk_rooted_splice_sharp_density_dichotomy p hp C hu.1 r).1 (by omega) a b ha hab
  have eqv := simple_walk_hitting_time_index_iso _ _ e
  change 0 < val A - val (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (.inr r)) at gain
  exact (not_lt_of_ge upper) (eqv.trans_lt (sub_pos.mp gain))

theorem classify {n g : ℕ} (hg : 3≤g) (G : SimpleGraph (Fin n)) (hu : is_unicyclic G)
    (hc : G.girth=g) (h : best g G) (o : Fin g) :
    val G < val (tree_attach_pendant_path (n-g) (cycleGraph g) o) ∨
      Nonempty (G ≃g tree_attach_pendant_path (n-g) (cycleGraph g) o) := by
  rcases unicyclic_pendant_arm_normal_form_or_common_branch n g hg G hu hc with
    ⟨k,L,r,hL,_,⟨e⟩⟩|⟨p,a,b,C,r,hp,ha,hab,hC,hgC,⟨e⟩⟩
  · have card := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_sigma] at card
    have ht : n-g=∑ i,L i := by omega
    rw [ht]
    by_cases two : 2≤k
    · exact Or.inl ((simple_walk_hitting_time_index_iso _ _ e).trans_lt
        (cycle_pendant_paths_strictly_dominated_by_single_tail g k hg two L r hL o))
    · obtain ⟨f⟩ := UnicyclicForest.zero_one g k (by omega) (by omega) L r o
      exact Or.inr ⟨e.trans f⟩
  · exact (no_fork h p a b C r hp ha hab hC hgC e).elim

end UnicyclicMax

open UnicyclicMax

theorem unicyclic_hitting_index_maximized_by_cycle_with_one_tail (n g : ℕ) (hg : 3 ≤ g) (hgn : g ≤ n) (G : SimpleGraph (Fin n)) (hG : is_unicyclic G) (hcycle : G.girth = g) :
    let L := tree_attach_pendant_path (n-g) (SimpleGraph.cycleGraph g) (⟨0, by omega⟩ : Fin g)
    simple_walk_hitting_time_index G ≤ simple_walk_hitting_time_index L ∧
    (simple_walk_hitting_time_index G = simple_walk_hitting_time_index L ↔ Nonempty (G ≃g L)) := by
  classical
  let o : Fin g := ⟨0,by omega⟩
  let L := tree_attach_pendant_path (n-g) (cycleGraph g) o
  change val G ≤ val L ∧ (val G=val L ↔ Nonempty (G ≃g L))
  let S := univ.filter fun J : SimpleGraph (Fin n) => is_unicyclic J ∧ J.girth=g
  have mem (J : SimpleGraph (Fin n)) : J∈S ↔ is_unicyclic J ∧ J.girth=g := by simp [S]
  obtain ⟨J,hJ,hm⟩ := exists_max_image S (fun K => val K) ⟨G,(mem _).2 ⟨hG,hcycle⟩⟩
  have hbest : best g J := fun K hu hc => hm K ((mem _).2 ⟨hu,hc⟩)
  have Jdata := (mem _).1 hJ
  have hJL : val J≤val L := by
    rcases UnicyclicMax.classify hg J Jdata.1 Jdata.2 hbest o with lt | hi
    · exact lt.le
    · obtain ⟨e⟩ := hi
      exact (simple_walk_hitting_time_index_iso _ _ e).le
  refine ⟨(hbest G hG hcycle).trans hJL,?_,?_⟩
  · intro h
    have hGbest : best g G := fun K hu hc => ((hbest K hu hc).trans hJL).trans_eq h.symm
    rcases classify hg G hG hcycle hGbest o with lt|e
    · exact (lt.ne h).elim
    · exact e
  · rintro ⟨e⟩;exact simple_walk_hitting_time_index_iso _ _ e
