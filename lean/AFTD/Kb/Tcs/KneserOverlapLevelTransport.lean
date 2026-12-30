import AFTD.Prelude

/-!
# kneser_overlap_level_transport

Topic: combinatorics   Node: 35c6eb4a2315

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Necessary condition on an optimal normalized response to a fixed color. The two costs pair an unmarked trace with the marked complementary trace. See experiments 93989, 94034 and 94038.

Let u be a natural-valued antitone function on subsets of a d-set, with u(Z)+u(Z complement) ≥ m+1. Give each trace Z and rank j<m two natural costs A(Z,j), B(Z,j). Charge A when j is below the cutoff and B otherwise. Suppose u minimizes the sum over all traces and ranks even among antitone natural cutoffs whose complementary sums are only required to be at least m. For i<m with 2i+1 different from m, the copies numbered 0 to A(Z,i)−1 at traces with u(Z)=i+1 inject into the copies numbered 0 to B(U,i)−1 at traces with u(U)=i+1, each copy moving to a superset of its original trace.
-/

open Finset in
theorem kneser_overlap_level_transport {d m : ℕ}
    (u : Finset (Fin d) → ℕ) (hu : Antitone u)
    (dual : ∀ Z, m+1 ≤ u Z + u Zᶜ)
    (A B : Finset (Fin d) → ℕ → ℕ)
    (opt : ∀ v : Finset (Fin d) → ℕ, Antitone v → (∀ Z, m ≤ v Z + v Zᶜ) →
      (∑ Z, ∑ j ∈ range m, if j < u Z then A Z j else B Z j) ≤
        ∑ Z, ∑ j ∈ range m, if j < v Z then A Z j else B Z j)
    (i : ℕ) (hi : i < m) (off : 2*i+1 ≠ m) :
    ∃ f : {p : Finset (Fin d) × ℕ // u p.1 = i+1 ∧ p.2 < A p.1 i} →
          {p : Finset (Fin d) × ℕ // u p.1 = i+1 ∧ p.2 < B p.1 i},
      Function.Injective f ∧ ∀ p, p.val.1 ⊆ (f p).val.1 := by
  classical
  let X := {p : Finset (Fin d) × ℕ // u p.1 = i+1 ∧ p.2 < A p.1 i}
  let Y := {p : Finset (Fin d) × ℕ // u p.1 = i+1 ∧ p.2 < B p.1 i}
  let L := (univ : Finset (Finset (Fin d))).filter (fun Z => u Z = i+1)
  let V (C : Finset (Fin d) → ℕ → ℕ) (W : Finset (Finset (Fin d))) :=
    W.biUnion (fun Z => (range (C Z i)).image (fun n => (Z,n)))
  have memV (C W) (p : Finset (Fin d) × ℕ) :
      p ∈ V C W ↔ p.1 ∈ W ∧ p.2 < C p.1 i := by
    obtain ⟨Z,n⟩ := p
    simp [V]
  have size (C W) : (V C W).card = ∑ Z ∈ W, C Z i := by
    unfold V
    rw [card_biUnion]
    · refine sum_congr rfl fun Z _ => ?_
      rw [card_image_of_injective _ (fun a b e => congrArg Prod.snd e),card_range]
    · intro Z _ T _ ne
      rw [Function.onFun,disjoint_left]
      intro y hy hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      obtain ⟨k,_,e⟩ := mem_image.mp hz
      exact ne (congrArg Prod.fst e).symm
  let _ : Fintype Y := Fintype.ofFinset (V B L) (fun p => by
    rw [memV]
    simp [L]
    exact Iff.rfl)
  let R (x : X) (y : Y) := x.val.1 ⊆ y.val.1
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro S
  let W := L.filter (fun Z => ∃ x ∈ S, x.val.1 ⊆ Z)
  have level (Z) (hz : Z ∈ W) : u Z = i+1 := (mem_filter.mp (mem_filter.mp hz).1).2
  have up (Z T) (hz : Z ∈ W) (ht : u T = i+1) (le : Z ⊆ T) : T ∈ W := by
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,x,hx,h.trans le⟩
  let v (Z) := if Z ∈ W then i else u Z
  have hv : Antitone v := by
    intro Z T zt
    have e := hu zt
    unfold v
    split_ifs with a b c
    · exact le_rfl
    · have := level _ a
      omega
    · have := level _ c
      have nt : u T ≠ i+1 := fun eq => a (up _ _ c eq zt)
      omega
    exact e
  have dv (Z) : m ≤ v Z + v Zᶜ := by
    have dz := dual Z
    unfold v
    split_ifs with a b c
    · have h := level _ a
      have h' := level _ b
      omega
    · have h := level _ a
      omega
    · have h := level _ c
      omega
    omega
  let cost (r : Finset (Fin d) → ℕ) (Z : Finset (Fin d)) :=
    ∑ j ∈ range m, if j < r Z then A Z j else B Z j
  have point (Z) :
      cost u Z + (if Z ∈ W then B Z i else 0) =
      cost v Z + (if Z ∈ W then A Z i else 0) := by
    by_cases hz : Z ∈ W
    · have h := level Z hz
      simp only [cost,v,if_pos hz,h]
      rw [← add_sum_erase _ _ (mem_range.mpr hi), ← add_sum_erase _
        (fun j => if j < i then A Z j else B Z j) (mem_range.mpr hi)]
      have eq :
          (∑ j ∈ (range m).erase i, if j < i+1 then A Z j else B Z j) =
          ∑ j ∈ (range m).erase i, if j < i then A Z j else B Z j := by
        apply sum_congr rfl
        intro j hj
        have n := (mem_erase.mp hj).1
        split_ifs <;> first | rfl | omega
      rw [eq,if_pos (Nat.lt_succ_self i),if_neg (lt_irrefl i)]
      omega
    · simp [cost,v,hz]
  have hcost : (∑ Z ∈ W, A Z i) ≤ ∑ Z ∈ W, B Z i := by
    have c := sum_congr (s₁ := univ) rfl (fun Z _ => point Z)
    rw [sum_add_distrib, sum_add_distrib, ←sum_filter, ←sum_filter,
      filter_mem_eq_inter, univ_inter] at c
    have o : (∑ Z, cost u Z) ≤ ∑ Z, cost v Z := opt v hv dv
    omega
  have left : S.card ≤ (V A W).card := by
    refine card_le_card_of_injOn (fun x : X => x.val) ?_ ?_
    · intro x hx
      exact (memV _ _ _).mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,x.property.1⟩,x,hx,Subset.rfl⟩,x.property.2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  have right : (V B W).card ≤ (univ.filter (fun y : Y => ∃ x ∈ S, R x y)).card := by
    have sub : V B W ⊆ (univ.filter (fun y : Y => ∃ x ∈ S, R x y)).image Subtype.val := by
      intro p hp
      obtain ⟨hw,hi⟩ := (memV _ _ _).mp hp
      exact mem_image.mpr ⟨⟨p,level _ hw,hi⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  rw [size] at left right
  exact left.trans (hcost.trans right)
