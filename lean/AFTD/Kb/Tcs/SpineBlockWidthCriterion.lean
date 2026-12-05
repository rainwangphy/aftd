import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalBlockConvexParametrization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spine_block_width_criterion

Topic: graphs   Node: 973545018656

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

An arbitrary permutation of equal nonempty terminal groups removes full intervals of sites at every block boundary if and only if the cardinality of the remaining site interval is exactly the number of blocks still to be removed at every boundary.
-/

open Finset

theorem terminal_group_interval_saturation {V T : Type*} [DecidableEq V] [Fintype T]
    [DecidableEq T] (H : Finset V) (A : Finset (V × T))
    (h : ∀ x ∈ A, x.1 ∈ H) (hc : A.card = H.card * Fintype.card T) :
    A = H ×ˢ (univ : Finset T) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_product.mpr ⟨h x hx,mem_univ _⟩
  · simp [hc]

def spine_terminal_interval {n : ℕ} {T : Type*} (U : Finset (Fin n × T)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∃ u ∈ U, ∃ v ∈ U, u.1 ≤ i ∧ i ≤ v.1

theorem mem_spine_terminal_interval {n : ℕ} {T : Type*} (U : Finset (Fin n × T)) (i : Fin n) :
    i ∈ spine_terminal_interval U ↔ ∃ u ∈ U, ∃ v ∈ U, u.1 ≤ i ∧ i ≤ v.1 := by
  classical
  simp [spine_terminal_interval]

theorem spine_interval_contains {n : ℕ} {T : Type*} (U : Finset (Fin n × T)) {u} (hu : u∈U) :
    u.1 ∈ spine_terminal_interval U := (mem_spine_terminal_interval _ _).mpr ⟨u,hu,u,hu,le_rfl,le_rfl⟩

def spine_block_suffix {n : ℕ} {T : Type*} [Fintype T] (p : Equiv.Perm (Fin n × T))
    (k : Fin n) : Finset (Fin n × T) := univ.filter fun z => k ≤ (p z).1

theorem spine_block_suffix_card {n : ℕ} {T : Type*} [Fintype T]
    (p : Equiv.Perm (Fin n × T)) (k : Fin n) :
    (spine_block_suffix p k).card = (n-k.val)*Fintype.card T := by
  have he : spine_block_suffix p k = ((Ici k) ×ˢ (univ : Finset T)).map p.symm.toEmbedding := by
    ext z
    simp [spine_block_suffix,Finset.mem_map_equiv]
  rw [he,card_map,card_product,card_univ,Fin.card_Ici]

open Finset in
theorem spine_block_width_criterion {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (p : Equiv.Perm (Fin n × T)) : terminal_block_convex p ↔
      ∀ k : Fin n, (spine_terminal_interval (spine_block_suffix p k)).card = n-k.val := by
  classical
  constructor
  · intro h k
    let U := spine_block_suffix p k
    let H := spine_terminal_interval U
    have he : U = H ×ˢ univ := by
      ext z
      simp only [mem_product,mem_univ,and_true]
      constructor
      · exact spine_interval_contains U
      · intro hh
        obtain ⟨u,hu,v,hv,hl,hr⟩ := (mem_spine_terminal_interval _ _).mp hh
        exact mem_filter.mpr ⟨mem_univ _,h k u v z (mem_filter.mp hu).2 (mem_filter.mp hv).2 hl hr⟩
    have hcard := congrArg Finset.card he
    simp only [card_product,card_univ,U,spine_block_suffix_card] at hcard
    exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hcard).symm
  · intro h k u v x hu hv hux hxv
    let U := spine_block_suffix p k
    have hU : U.card = (spine_terminal_interval U).card * Fintype.card T := by
      rw [h k,spine_block_suffix_card]
    have he := terminal_group_interval_saturation (spine_terminal_interval U) U
      (fun z hz => spine_interval_contains U hz) hU
    have inU : x ∈ U := by
      rw [he]
      exact mem_product.mpr ⟨(mem_spine_terminal_interval _ _).mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,v,mem_filter.mpr ⟨mem_univ _,hv⟩,hux,hxv⟩,mem_univ _⟩
    exact (mem_filter.mp inU).2
