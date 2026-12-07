import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.MaxDegreeLeTwoExistsRichNeighborFiveColoring
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_support_bound_well_covered_projection

Topic: combinatorics   Node: 33e3e253a844

Provenance: formalization of a published result. Source: OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. This formalizes the direction of Lemma 5.10 obtained by lifting unequal maximal codes. The fixed coordinate order also works for unsorted alphabets by using its first supported coordinate.

Let a contain n+1 finite alphabets and r be a nonnegative integer. If the last alphabet strictly exceeds the sum over zero-based i<n of binomial(n-1-i,r) times the i-th alphabet deficit, well-coveredness at power r+1 implies well-coveredness at power r on the first n factors.
-/

private theorem next_distance_degree {n k r : ℕ} (a : Fin n → ℕ)
    (C : Fin k → (i : Fin n) → Fin (a i))
    (sep : ∀ u v, u ≠ v → r < hammingDist (C u) (C v)) (u : Fin k) :
    (Finset.univ.filter (fun v => u≠v ∧ hammingDist (C u) (C v)=r+1)).card ≤
      ∑ i : Fin n, (n-1-i.val).choose r*(a i-1) := by
  classical
  let N := Finset.univ.filter (fun v => u≠v ∧ hammingDist (C u) (C v)=r+1)
  let D (v : N) := Finset.univ.filter (fun i => C u i ≠ C v.val i)
  have dc (v : N) : (D v).card=r+1 := (Finset.mem_filter.mp v.property).2.2
  have existsD (v : N) : (D v).Nonempty := Finset.card_pos.mp (by rw [dc]; omega)
  let m (v : N) := (D v).min' (existsD v)
  have mem (v : N) : m v∈D v := Finset.min'_mem _ _
  let A (i : Fin n) := (Finset.Ioi i).powersetCard r
  let B (i : Fin n) := (Finset.univ : Finset (Fin (a i))).erase (C u i)
  let Z := (Σ i : Fin n, (A i) × (B i))
  have sm (v : N) : (D v).erase (m v)∈A (m v) := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
      exact Finset.mem_Ioi.mpr (lt_of_le_of_ne (Finset.min'_le _ _ h) ne.symm)
    · have := Finset.card_erase_add_one (mem v); rw [dc] at this; omega
  have bv (v : N) : C v.val (m v)∈B (m v) :=
    Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_filter.mp (mem v)).2,Finset.mem_univ _⟩
  let f (v : N) : Z := ⟨m v,⟨(D v).erase (m v),sm v⟩,⟨C v.val (m v),bv v⟩⟩
  let read (z : Z) : Fin n × Finset (Fin n) × ℕ := (z.1,z.2.1.val,z.2.2.val.val)
  have inj : Function.Injective f := by
    intro v w eq
    have e := congrArg read eq
    have em : m v=m w := congrArg Prod.fst e
    have er : (D v).erase (m v)=(D w).erase (m w) := congrArg (fun z => z.2.1) e
    have ev : (C v.val (m v)).val=(C w.val (m w)).val := congrArg (fun z => z.2.2) e
    have ed : D v=D w := by
      calc D v = insert (m v) ((D v).erase (m v)) := (Finset.insert_erase (mem v)).symm
           _ = insert (m w) ((D w).erase (m w)) := by rw [er,em]
           _ = D w := Finset.insert_erase (mem w)
    apply Subtype.ext
    by_contra ne
    have small : Finset.univ.filter (fun i => C v.val i≠C w.val i) ⊆ (D v).erase (m v) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      apply Finset.mem_erase.mpr
      constructor
      · intro eq; subst i; rw [←em] at ev; exact h (Fin.ext ev)
      · by_contra out
        have out' : i∉D w := ed ▸ out
        have vEq : C u i=C v.val i := by by_contra d; exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
        have wEq : C u i=C w.val i := by by_contra d; exact out' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
        exact h (vEq.symm.trans wEq)
    have low := Finset.card_le_card small
    have ce := (Finset.mem_powersetCard.mp (sm v)).2
    exact (not_lt_of_ge (low.trans ce.le)) (sep _ _ ne)
  have K := Fintype.card_le_of_injective f inj
  change N.card ≤ _
  change Fintype.card N ≤ Fintype.card (Σ i : Fin n, (A i) × (B i)) at K
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_prod,A,B,Finset.card_powersetCard,
    Fin.card_Ioi,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] using K

private theorem last_distance {n : ℕ} {a : Fin (n+1) → ℕ} (x y : (i : Fin (n+1)) → Fin (a i)) :
    hammingDist x y = hammingDist (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) +
      (if x (Fin.last n)=y (Fin.last n) then 0 else 1) := by
  classical
  simp only [hammingDist,Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  split_ifs <;> omega

theorem op1056_support_bound_well_covered_projection (n r : ℕ) (a : Fin (n+1) → ℕ)
    (budget : (∑ i : Fin n,(n-1-i.val).choose r*(a i.castSucc-1)) < a (Fin.last n))
    (wc : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (r+1))) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs
      (fun i : Fin n => a i.castSucc)) r) := by
  classical
  let b (i : Fin n) := a i.castSucc
  let val := ∑ i : Fin n,(n-1-i.val).choose r*(b i-1)
  intro S T hS hT
  have lift (X : Finset ((i : Fin n) → Fin (b i))) (hX : Maximal (fun U : Finset _ =>
      (simple_graph_power (cartesian_product_complete_graphs b) r).IsIndepSet (U : Set _)) X) :
      ∃ Y : Finset ((i : Fin (n+1)) → Fin (a i)), Y.card=X.card ∧ Maximal (fun U : Finset _ =>
      (simple_graph_power (cartesian_product_complete_graphs a) (r+1)).IsIndepSet (U : Set _)) Y := by
    obtain ⟨C,sep,cov⟩ := (op1056_indexed_code_iff_maximal_size _ X.card r b).mpr ⟨X,rfl,hX⟩
    let G : SimpleGraph (Fin X.card) := {
      Adj := fun u v => u≠v ∧ hammingDist (C u) (C v)=r+1
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,(hammingDist_comm _ _).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    have degree (u : Fin X.card) : ∃ s : Finset (Fin X.card),G.neighborSet u ⊆ s ∧ s.card ≤ val := by
      refine ⟨Finset.univ.filter (fun v => u≠v ∧ hammingDist (C u) (C v)=r+1),?_,next_distance_degree b C sep u⟩
      exact fun v h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    obtain ⟨color⟩ := maxDegree_le_two_exists_rich_neighbor_five_coloring_greedy G val degree
    let tag (u : Fin X.card) := (color u).castLE (show val+1 ≤ a (Fin.last n) from budget)
    let F (u : Fin X.card) (i : Fin (n+1)) : Fin (a i) := Fin.lastCases (tag u) (C u) i
    have pre (u : Fin X.card) : (fun i : Fin n => F u i.castSucc)=C u := by funext i; simp [F]
    have fin (u : Fin X.card) : F u (Fin.last n)=tag u := by simp [F]
    apply (op1056_indexed_code_iff_maximal_size _ X.card _ a).mp
    refine ⟨F,?_,?_⟩
    · intro u v ne
      rw [last_distance,pre,pre,fin,fin]
      have h := sep _ _ ne
      by_cases near : hammingDist (C u) (C v)=r+1
      · have diff := color.valid (show G.Adj u v from ⟨ne,near⟩)
        have z : tag u≠tag v := fun e => diff (Fin.ext (congrArg (fun z : Fin (a (Fin.last n)) => z.val) e))
        rw [if_neg z]; omega
      · split_ifs <;> omega
    · intro x
      obtain ⟨u,hu⟩ := cov (fun i : Fin n => x i.castSucc)
      refine ⟨u,?_⟩; rw [last_distance,pre]; split_ifs <;> omega
  obtain ⟨U,eU,mU⟩ := lift S hS
  obtain ⟨V,eV,mV⟩ := lift T hT
  exact eU.symm.trans ((wc U V mU mV).trans eV)
