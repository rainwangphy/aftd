import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_large_suffix_wcp_prefix

Topic: combinatorics   Node: 1d640923d596

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Section 5.2, Lemma 5.10. Distinct suffix labels lift both maximal codes of a prefix.

For a length-t sequence of alphabet sizes a and n at most t, suppose every alphabet at index n or later has size at least the product of the first n alphabet sizes. If all positive graph powers of the Cartesian product of the t complete graphs are well-covered, then the product of its first n complete graphs also has every positive power well-covered.
-/

private theorem prefix_distance_split {t n : ℕ} (hn : n ≤ t) {a : Fin t → ℕ}
    (x y : (i : Fin t) → Fin (a i)) :
    hammingDist x y =
      hammingDist (fun i : Fin n => x (i.castLE hn)) (fun i : Fin n => y (i.castLE hn)) +
      ((Finset.univ.filter (fun i : Fin t => n ≤ i.val)).filter (fun i => x i ≠ y i)).card := by
  classical
  let E : Fin n ↪ Fin t := ⟨Fin.castLE hn,fun _ _ e => Fin.ext (congrArg (fun z : Fin t => z.val) e)⟩
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  let S := Finset.univ.filter (fun i : Fin t => n ≤ i.val)
  let T := Finset.univ.filter (fun i : Fin n => x (i.castLE hn) ≠ y (i.castLE hn))
  have split : D\S=T.map E := by
    ext i
    constructor
    · intro hi
      obtain ⟨hd,hs⟩ := Finset.mem_sdiff.mp hi
      have lt : i.val < n := by simpa [S] using hs
      exact Finset.mem_map.mpr ⟨⟨i.val,lt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩,rfl⟩
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩,
        fun h => k.isLt.not_ge (Finset.mem_filter.mp h).2⟩
  have inter : D∩S=S.filter (fun i => x i ≠ y i) := by ext; simp [D,S]; tauto
  have H := Finset.card_inter_add_card_sdiff D S
  rw [inter,split,Finset.card_map] at H
  change D.card=T.card+(S.filter (fun i => x i ≠ y i)).card
  omega

private theorem prefix_tail_card (n t : ℕ) (hn : n ≤ t) :
    (Finset.univ.filter (fun i : Fin t => n ≤ i.val)).card=t-n := by
  classical
  let E : Fin (t-n) ↪ Fin t := ⟨fun k => ⟨n+k.val,by have := k.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have eq : Finset.univ.filter (fun i : Fin t => n ≤ i.val)=Finset.univ.map E := by
    ext i; constructor
    · intro hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val-n,by have := i.isLt; omega⟩,Finset.mem_univ _,
        Fin.ext (by change n+(i.val-n)=i.val; omega)⟩
    · intro hi; obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right _ _⟩
  simp [eq]

theorem op1056_large_suffix_wcp_prefix (t n : ℕ) (hn : n ≤ t) (a : Fin t → ℕ)
    (large : ∀ i : Fin t, n ≤ i.val → (∏ k : Fin n, a (k.castLE hn)) ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    simple_graph_has_well_covered_powers (cartesian_product_complete_graphs
      (fun k : Fin n => a (k.castLE hn))) := by
  classical
  let b (k : Fin n) := a (k.castLE hn)
  let P := (k : Fin n) → Fin (b k)
  intro r hr S T hS hT
  have lift (X : Finset P) (hX : Maximal (fun U : Finset P =>
      (simple_graph_power (cartesian_product_complete_graphs b) r).IsIndepSet (U : Set P)) X) :
      ∃ Z : Finset ((i : Fin t) → Fin (a i)), Z.card=X.card ∧ Maximal (fun U : Finset _ =>
      (simple_graph_power (cartesian_product_complete_graphs a) (r+(t-n))).IsIndepSet (U : Set _)) Z := by
    obtain ⟨C,sep,cover⟩ := (op1056_indexed_code_iff_maximal_size n X.card r b).mpr ⟨X,rfl,hX⟩
    have size : X.card ≤ ∏ k : Fin n,a (k.castLE hn) := by simpa [P,b,Fintype.card_pi] using Finset.card_le_univ X
    let F (u : Fin X.card) (i : Fin t) : Fin (a i) :=
      if h : i.val < n then C u ⟨i.val,h⟩ else ⟨u.val,u.isLt.trans_le (size.trans (large i (by omega)))⟩
    have pre (u : Fin X.card) : (fun i : Fin n => F u (i.castLE hn))=C u := by
      funext k; simp [F,Fin.val_castLE,k.isLt]
    let A := Finset.univ.filter (fun i : Fin t => n ≤ i.val)
    have cardA : A.card=t-n := prefix_tail_card _ _ hn
    apply (op1056_indexed_code_iff_maximal_size t X.card (r+(t-n)) a).mp
    refine ⟨F,?_,?_⟩
    · intro u v ne
      have eq : A.filter (fun i => F u i ≠ F v i)=A := by
        apply Finset.filter_true_of_mem
        intro i hi h
        have le : n ≤ i.val := (Finset.mem_filter.mp hi).2
        apply ne; apply Fin.ext
        simpa [F,Nat.not_lt_of_ge le] using congrArg Fin.val h
      have d := prefix_distance_split hn (F u) (F v)
      rw [pre,pre] at d
      change hammingDist (F u) (F v) = _ + (A.filter _).card at d
      rw [eq,cardA] at d
      have := sep u v ne; omega
    · intro x
      obtain ⟨u,hu⟩ := cover (fun i : Fin n => x (i.castLE hn))
      refine ⟨u,?_⟩
      have d := prefix_distance_split hn x (F u)
      rw [pre] at d
      have sub := Finset.card_le_card (Finset.filter_subset (fun i => x i ≠ F u i) A)
      rw [cardA] at sub
      change hammingDist x (F u)=_+(A.filter _).card at d
      omega
  obtain ⟨U,hU,mU⟩ := lift S hS
  obtain ⟨V,hV,mV⟩ := lift T hT
  exact hU.symm.trans ((wc _ (by omega) U V mU mV).trans hV)
