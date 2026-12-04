import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# cut_chain_one_bead_gluing_iso

Topic: graphs   Node: 0bf240c3c508

Provenance: helper lemma. Indexed one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

The indexed one-antipodal-bead graph is isomorphic to the one-root gluing of an endpoint gadget, a path, an antipodal cycle, another path, and the other endpoint gadget, including the bridge and zero-length paths.
-/

private abbrev cbiso_bead_left_type (a p : ℕ) :=
  Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}

private abbrev cbiso_bead_middle_type (a p k : ℕ) (hk : 2≤k) :=
  cbiso_bead_left_type a p ⊕ {j : Fin k // j ≠ ⟨0,by omega⟩}

private abbrev cbiso_bead_right_type (a p k c : ℕ) (hk : 2≤k) :=
  cbiso_bead_middle_type a p k hk ⊕ {v : Fin (c-2-p+1) // v ≠ ⟨0,by omega⟩}

private abbrev cbiso_bead_full_type (a p k c b : ℕ) (hk : 2≤k) (hb : 2≤b) :=
  cbiso_bead_right_type a p k c hk ⊕ {v : Fin b // v ≠ ⟨0,by omega⟩}

/-- The canonical index of a vertex in the nested bead gluing. -/
private def cbiso_bead_gluing_index (a p k c b : ℕ) (hk : 2≤k) (hb : 2≤b)
    (v : cbiso_bead_full_type a p k c b hk hb) : ℕ :=
  match v with
  | .inr w => c+a+w.val.val-2
  | .inl (.inr w) => p+1+w.val.val
  | .inl (.inl (.inr j)) =>
      if j.val.val=k/2 then p+1 else
        c+a+b-2+(j.val.val-1)-(if k/2<j.val.val then 1 else 0)
  | .inl (.inl (.inl (.inr u))) => u.val.val
  | .inl (.inl (.inl (.inl t))) =>
      if t.val=0 then 0 else c+t.val-1

/-- Every nested-gluing vertex maps to a valid indexed vertex. -/
private theorem cbiso_bead_gluing_index_lt (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (v : cbiso_bead_full_type a p k c b hk hb) :
    cbiso_bead_gluing_index a p k c b hk hb v < n := by
  cases v with
  | inr w =>
    have hw := w.val.isLt
    have hw0 : w.val.val ≠ 0 := by
      intro h
      apply w.property
      apply Fin.ext
      exact h
    simp only [cbiso_bead_gluing_index]
    omega
  | inl v =>
    cases v with
    | inr w =>
      have hw := w.val.isLt
      have hw0 : w.val.val ≠ 0 := by
        intro h
        apply w.property
        apply Fin.ext
        exact h
      simp only [cbiso_bead_gluing_index]
      omega
    | inl v =>
      cases v with
      | inr j =>
        have hj := j.val.isLt
        have hj0 : j.val.val ≠ 0 := by
          intro h
          apply j.property
          apply Fin.ext
          exact h
        simp only [cbiso_bead_gluing_index]
        split
        · omega
        · split <;> omega
      | inl v =>
        cases v with
        | inr u =>
          have hu := u.val.isLt
          simp only [cbiso_bead_gluing_index]
          omega
        | inl t =>
          have ht := t.isLt
          simp only [cbiso_bead_gluing_index]
          split <;> omega

/-- The canonical index map is injective. -/
private theorem cbiso_bead_gluing_index_injective (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Function.Injective (cbiso_bead_gluing_index a p k c b hk hb) := by
  intro v w h
  rcases v with (((t | u) | j) | q) | d
  all_goals rcases w with (((t' | u') | j') | q') | d'
  all_goals try (rcases t with ⟨t,ht⟩)
  all_goals try (rcases t' with ⟨t',ht'⟩)
  all_goals try (rcases u with ⟨⟨u,hu⟩,hu0⟩)
  all_goals try (rcases u' with ⟨⟨u',hu'⟩,hu0'⟩)
  all_goals try (rcases j with ⟨⟨j,hj⟩,hj0⟩)
  all_goals try (rcases j' with ⟨⟨j',hj'⟩,hj0'⟩)
  all_goals try (rcases q with ⟨⟨q,hq⟩,hq0⟩)
  all_goals try (rcases q' with ⟨⟨q',hq'⟩,hq0'⟩)
  all_goals try (rcases d with ⟨⟨d,hd⟩,hd0⟩)
  all_goals try (rcases d' with ⟨⟨d',hd'⟩,hd0'⟩)
  all_goals try (have hu_ne : u ≠ 0 := by intro hz; apply hu0; apply Fin.ext; exact hz)
  all_goals try (have hu_prime_ne : u' ≠ 0 := by intro hz; apply hu0'; apply Fin.ext; exact hz)
  all_goals try (have hj_ne : j ≠ 0 := by intro hz; apply hj0; apply Fin.ext; exact hz)
  all_goals try (have hj_prime_ne : j' ≠ 0 := by intro hz; apply hj0'; apply Fin.ext; exact hz)
  all_goals try (have hq_ne : q ≠ 0 := by intro hz; apply hq0; apply Fin.ext; exact hz)
  all_goals try (have hq_prime_ne : q' ≠ 0 := by intro hz; apply hq0'; apply Fin.ext; exact hz)
  all_goals try (have hd_ne : d ≠ 0 := by intro hz; apply hd0; apply Fin.ext; exact hz)
  all_goals try (have hd_prime_ne : d' ≠ 0 := by intro hz; apply hd0'; apply Fin.ext; exact hz)
  all_goals simp only [cbiso_bead_gluing_index, Subtype.coe_mk, Fin.val_mk, Fin.val_zero, ne_eq, Fin.ext_iff] at *
  all_goals repeat' first | split at h
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Subtype.mk.injEq,Fin.mk.injEq]
  all_goals omega

private theorem cbiso_beadindex_glue_vertex_card_add_one
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (r : W) :
    Fintype.card (V ⊕ {w : W // w ≠ r}) + 1 = Fintype.card V + Fintype.card W := by
  classical
  have hone : Fintype.card {w : W // w=r} = 1 := Fintype.card_ofSubsingleton ⟨r,rfl⟩
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc := Fintype.card_subtype_compl (fun w : W => w=r)
  simp only [Fintype.card_sum]
  rw [hc,hone]
  omega

/-- The iterated gadget-path-cycle-path-gadget gluing has the claimed
number of vertices. -/
private theorem cbiso_beadindex_gluing_vertex_card
    (n c a b k p : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hk : 2≤k) (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
    let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
    let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
    let F := R ⊕ {u : Fin b // u ≠ ⟨0,by omega⟩}
    Fintype.card F = n := by
  dsimp only
  have h1 := cbiso_beadindex_glue_vertex_card_add_one (V:=Fin a) (W:=Fin (p+1)) ⟨0,by omega⟩
  let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
  have h2 := cbiso_beadindex_glue_vertex_card_add_one (V:=L) (W:=Fin k) ⟨0,by omega⟩
  let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
  have h3 := cbiso_beadindex_glue_vertex_card_add_one (V:=M) (W:=Fin (c-2-p+1)) ⟨0,by omega⟩
  let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
  have h4 := cbiso_beadindex_glue_vertex_card_add_one (V:=R) (W:=Fin b) ⟨0,by omega⟩
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  dsimp only [L,M,R] at h1 h2 h3 h4
  omega

/-- The canonical index map regarded as a function to Fin n. -/
private def cbiso_bead_gluing_fin_map (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (v : cbiso_bead_full_type a p k c b hk hb) : Fin n :=
  ⟨cbiso_bead_gluing_index a p k c b hk hb v,cbiso_bead_gluing_index_lt n c a b k p hc ha hb hk hp hn v⟩

/-- The canonical index map is a bijection onto the indexed vertex type. -/
private theorem cbiso_bead_gluing_fin_map_bijective (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Function.Bijective (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) := by
  classical
  have hinj : Function.Injective (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) := by
    intro v w h
    apply cbiso_bead_gluing_index_injective n c a b k p hc ha hb hk hp hn
    exact congrArg Fin.val h
  constructor
  · exact hinj
  · by_contra hnotsurj
    have hlt := Fintype.card_lt_of_injective_not_surjective (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) hinj hnotsurj
    have hcard := cbiso_beadindex_gluing_vertex_card n c a b k p hc ha hb hk hp hn
    dsimp only at hcard
    simp only [cbiso_bead_full_type,cbiso_bead_right_type,cbiso_bead_middle_type,cbiso_bead_left_type,
      Fintype.card_fin] at hlt
    omega

/-- The explicit iterated gluing for a single internal bead. -/
private def cbiso_bead_gluing_graph (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b) :
    SimpleGraph (cbiso_bead_full_type a p k c b hk hb) := by
  let Ea : SimpleGraph (Fin a) := if a=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph a
  let Eb : SimpleGraph (Fin b) := if b=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph b
  let L : SimpleGraph (cbiso_bead_left_type a p) := graph_glue_at_root Ea (SimpleGraph.pathGraph (p+1))
    ⟨0,by omega⟩ ⟨0,by omega⟩
  let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
  let M : SimpleGraph (cbiso_bead_middle_type a p k hk) := graph_glue_at_root L (SimpleGraph.cycleGraph k) lroot ⟨0,by omega⟩
  let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
  let R : SimpleGraph (cbiso_bead_right_type a p k c hk) := graph_glue_at_root M (SimpleGraph.pathGraph (c-2-p+1)) mroot ⟨0,by omega⟩
  let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
    (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
  exact graph_glue_at_root R Eb rroot ⟨0,by omega⟩

/-- The graph isomorphism follows once the canonical bijection preserves
adjacency. -/
private theorem cbiso_bead_gluing_iso_of_index_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (hadj : ∀ v w : cbiso_bead_full_type a p k c b hk hb,
      (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj v w ↔
      (cut_chain_one_antipodal_bead n c a b k p).Adj
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v)
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn w)) :
    Nonempty (cut_chain_one_antipodal_bead n c a b k p ≃g cbiso_bead_gluing_graph a p k c b ha hk hb) := by
  classical
  let e := Equiv.ofBijective (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn)
    (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn)
  let iso : cbiso_bead_gluing_graph a p k c b ha hk hb ≃g cut_chain_one_antipodal_bead n c a b k p :=
    { toEquiv := e
      map_rel_iff' := by intro v w; exact (hadj v w).symm }
  exact ⟨iso.symm⟩

private theorem cbiso_beadindex_glue_inl_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : V) :
    (graph_glue_at_root H K x r).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := by
  simp [graph_glue_at_root,SimpleGraph.fromRel_adj,H.adj_comm]
  intro h
  exact H.ne_of_adj h

/-- The initial endpoint block retains exactly its own adjacencies inside
the iterated gluing. -/
private theorem cbiso_bead_gluing_left_block_adj (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b)
    (u v : Fin a) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl u))))
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))) ↔
    (if a=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph a).Adj u v := by
  simp only [cbiso_bead_gluing_graph]
  rw [cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj]

/-- The index used for a vertex of the internal bead. -/
private def cbiso_bead_cycle_vertex_index (c a b k p j : ℕ) : ℕ :=
  if j=0 then p else if j=k/2 then p+1 else
    c+a+b-2+(j-1)-(if k/2<j then 1 else 0)

/-- An internal-bead vertex can meet the first endpoint gadget only at its
root. -/
private theorem cbiso_bead_cycle_meets_left_gadget_only_at_root
    (c a b k p j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hmem : cbiso_bead_cycle_vertex_index c a b k p j=0 ∨
      (c≤cbiso_bead_cycle_vertex_index c a b k p j ∧ cbiso_bead_cycle_vertex_index c a b k p j<c+a-1)) :
    cbiso_bead_cycle_vertex_index c a b k p j=0 := by
  have hkhalf : k/2 ≠ 0 := by omega
  have hknot : ¬k≤1 := by omega
  by_cases hj : j=0
  · simp [cbiso_bead_cycle_vertex_index,hj,hkhalf,hknot] at *
    omega
  · by_cases hm : j=k/2
    · simp [cbiso_bead_cycle_vertex_index,hj,hm,hkhalf,hknot] at *
      omega
    · by_cases hlt : k/2<j
      · simp [cbiso_bead_cycle_vertex_index,hj,hm,hlt] at *
        omega
      · simp [cbiso_bead_cycle_vertex_index,hj,hm,hlt] at *
        omega

/-- An internal-bead vertex can meet the second endpoint gadget only at its
root. -/
private theorem cbiso_bead_cycle_meets_right_gadget_only_at_root
    (c a b k p j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hmem : cbiso_bead_cycle_vertex_index c a b k p j=c-1 ∨
      (c+a-1≤cbiso_bead_cycle_vertex_index c a b k p j ∧ cbiso_bead_cycle_vertex_index c a b k p j<c+a+b-2)) :
    cbiso_bead_cycle_vertex_index c a b k p j=c-1 := by
  have hkhalf : k/2 ≠ 0 := by omega
  have hknot : ¬k≤1 := by omega
  by_cases hj : j=0
  · simp [cbiso_bead_cycle_vertex_index,hj,hkhalf,hknot] at *
    omega
  · by_cases hm : j=k/2
    · simp [cbiso_bead_cycle_vertex_index,hj,hm,hkhalf,hknot] at *
      omega
    · by_cases hlt : k/2<j
      · have hj2 : 2≤j := by omega
        simp only [cbiso_bead_cycle_vertex_index,if_neg hj,if_neg hm,if_pos hlt] at hmem ⊢
        omega
      · simp only [cbiso_bead_cycle_vertex_index,if_neg hj,if_neg hm,if_neg hlt] at hmem ⊢
        omega

/-- A bead edge cannot join two distinct vertices of the first endpoint
gadget. -/
private theorem cbiso_bead_cycle_no_distinct_left_gadget_edge
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = 0 ∨ (c ≤ i ∧ i < c+a-1)) (hj : j = 0 ∨ (c ≤ j ∧ j < c+a-1))
    (hne : i ≠ j) :
    ¬ ∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k) := by
  rintro ⟨t,hiEq,hjEq⟩
  have hi0 : cbiso_bead_cycle_vertex_index c a b k p t.val=0 := by
    apply cbiso_bead_cycle_meets_left_gadget_only_at_root c a b k p t.val hc ha hb hk hp
    simpa [←hiEq] using hi
  have hj0 : cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)=0 := by
    apply cbiso_bead_cycle_meets_left_gadget_only_at_root c a b k p ((t.val+1)%k) hc ha hb hk hp
    simpa [←hjEq] using hj
  apply hne
  omega

/-- A bead edge cannot join two distinct vertices of the second endpoint
gadget. -/
private theorem cbiso_bead_cycle_no_distinct_right_gadget_edge
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = c-1 ∨ (c+a-1 ≤ i ∧ i < c+a+b-2))
    (hj : j = c-1 ∨ (c+a-1 ≤ j ∧ j < c+a+b-2))
    (hne : i ≠ j) :
    ¬ ∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k) := by
  rintro ⟨t,hiEq,hjEq⟩
  have hi0 : cbiso_bead_cycle_vertex_index c a b k p t.val=c-1 := by
    apply cbiso_bead_cycle_meets_right_gadget_only_at_root c a b k p t.val hc ha hb hk hp
    simpa [←hiEq] using hi
  have hj0 : cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)=c-1 := by
    apply cbiso_bead_cycle_meets_right_gadget_only_at_root c a b k p ((t.val+1)%k) hc ha hb hk hp
    simpa [←hjEq] using hj
  apply hne
  omega

private def cbiso_bead_endpoint_ordered_relation (r start size u v : ℕ) : Prop :=
  start ≤ v ∧ v + 1 < start + size ∧
    ((u = r ∧ (size ≤ 3 ∨ v = start ∨ v + 2 = start + size)) ∨
      (4 ≤ size ∧ start ≤ u ∧ u + 1 = v))

private def cbiso_bead_left_endpoint_index (c t : ℕ) : ℕ := if t=0 then 0 else c+t-1

/-- The indexed left endpoint relation has the same edges as the fork or
cycle endpoint gadget. -/
private theorem cbiso_bead_left_endpoint_relation_iff (c a u v : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hu : u<a) (hv : v<a) :
    (cbiso_bead_endpoint_ordered_relation 0 c a (cbiso_bead_left_endpoint_index c u) (cbiso_bead_left_endpoint_index c v) ∨
      cbiso_bead_endpoint_ordered_relation 0 c a (cbiso_bead_left_endpoint_index c v) (cbiso_bead_left_endpoint_index c u)) ↔
    (u ≠ v ∧ if a=3 then (u=0 ∨ v=0) else
      (u+1=v ∨ v+1=u ∨ (u=0 ∧ v+1=a) ∨ (v=0 ∧ u+1=a))) := by
  by_cases h3 : a=3
  · subst a
    have hu2 : u ≤ 2 := by omega
    have hv2 : v ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;> norm_num [cbiso_bead_endpoint_ordered_relation,cbiso_bead_left_endpoint_index] at * <;> omega
  · by_cases h2 : a=2
    · subst a
      have hu1 : u ≤ 1 := by omega
      have hv1 : v ≤ 1 := by omega
      interval_cases u <;> interval_cases v <;> norm_num [cbiso_bead_endpoint_ordered_relation,cbiso_bead_left_endpoint_index] at * <;> omega
    · have h4 : 4≤a := by omega
      have hnot : ¬a≤3 := by omega
      by_cases hu0 : u=0 <;> by_cases hv0 : v=0 <;>
        simp [cbiso_bead_endpoint_ordered_relation,cbiso_bead_left_endpoint_index,h3,h4,hnot,hu0,hv0] <;> omega

/-- Edges of a finite cycle are the two directed cyclic-successor pairs. -/
private theorem cbiso_cycle_graph_adj_iff_succ_mod (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (u.val+1)%n=v.val ∨ (v.val+1)%n=u.val := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      rw [SimpleGraph.cycleGraph_adj]
      simp [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt, Nat.add_comm, eq_comm, or_comm]

/-- The successor of a bounded index wraps exactly at the last vertex. -/
private theorem cbiso_nat_succ_mod_wrap (a t : ℕ) (ha : 1≤a) (ht : t<a) :
    (t+1)%a = if t+1=a then 0 else t+1 := by
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · rename_i h
    rw [Nat.mod_eq_of_lt (by omega)]

/-- On a cycle of order at least two, adjacency is consecutive in the linear
order except for the wrap edge between the two endpoints. -/
private theorem cbiso_cycle_graph_adj_iff_linear_or_wrap (a : ℕ) (ha : 2≤a) (u v : Fin a) :
    (SimpleGraph.cycleGraph a).Adj u v ↔
      u.val+1=v.val ∨ v.val+1=u.val ∨
      (u.val=0 ∧ v.val+1=a) ∨ (v.val=0 ∧ u.val+1=a) := by
  rw [cbiso_cycle_graph_adj_iff_succ_mod a ha u v]
  rw [cbiso_nat_succ_mod_wrap a u.val (by omega) u.isLt,
      cbiso_nat_succ_mod_wrap a v.val (by omega) v.isLt]
  split <;> split <;> omega

/-- The indexed left side relation is exactly the adjacency of its endpoint
gadget. -/
private theorem cbiso_bead_left_endpoint_relation_matches_graph (c a : ℕ)
    (hc : 2≤c) (ha : 2≤a) (u v : Fin a) :
    (cbiso_bead_endpoint_ordered_relation 0 c a (cbiso_bead_left_endpoint_index c u.val) (cbiso_bead_left_endpoint_index c v.val) ∨
      cbiso_bead_endpoint_ordered_relation 0 c a (cbiso_bead_left_endpoint_index c v.val) (cbiso_bead_left_endpoint_index c u.val)) ↔
    (if a=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph a).Adj u v := by
  have h := cbiso_bead_left_endpoint_relation_iff c a u.val v.val hc ha u.isLt v.isLt
  by_cases h3 : a=3
  · simp only [if_pos h3] at h ⊢
    rw [SimpleGraph.starGraph_adj]
    simpa [Fin.ext_iff] using h
  · simp only [if_neg h3] at h ⊢
    rw [cbiso_cycle_graph_adj_iff_linear_or_wrap a ha u v]
    have hne : u.val+1=v.val ∨ v.val+1=u.val ∨
        (u.val=0 ∧ v.val+1=a) ∨ (v.val=0 ∧ u.val+1=a) → u.val ≠ v.val := by
      intro hh heq
      rcases hh with h1 | h2 | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    tauto


private theorem cbiso_bead_other_edges_excluded_from_left_gadget
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = 0 ∨ (c ≤ i ∧ i < c+a-1))
    (hj : j = 0 ∨ (c ≤ j ∧ j < c+a-1)) (hne : i ≠ j) :
    ¬ (i+1=j ∧ j<c ∧ i≠p) ∧
    ¬ cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b i j ∧
    ¬ (∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)) := by
  constructor
  · omega
  constructor
  · unfold cbiso_bead_endpoint_ordered_relation
    omega
  · exact cbiso_bead_cycle_no_distinct_left_gadget_edge c a b k p i j hc ha hb hk hp hi hj hne

/-- The directed edge relation of the indexed bead construction. -/
private def cbiso_bead_indexed_ordered_relation (c a b k p i j : ℕ) : Prop :=
    (i+1=j ∧ j<c ∧ i≠p) ∨
    cbiso_bead_endpoint_ordered_relation 0 c a i j ∨
    cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b i j ∨
    (∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k))

/-- On distinct left-gadget indices, the full indexed edge relation reduces
to the endpoint side relation. -/
private theorem cbiso_bead_indexed_relation_on_left_gadget
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = 0 ∨ (c ≤ i ∧ i < c+a-1))
    (hj : j = 0 ∨ (c ≤ j ∧ j < c+a-1)) (hne : i ≠ j) :
    (cbiso_bead_indexed_ordered_relation c a b k p i j ∨
      cbiso_bead_indexed_ordered_relation c a b k p j i) ↔
    (cbiso_bead_endpoint_ordered_relation 0 c a i j ∨ cbiso_bead_endpoint_ordered_relation 0 c a j i) := by
  have h1 := cbiso_bead_other_edges_excluded_from_left_gadget c a b k p i j hc ha hb hk hp hi hj hne
  have h2 := cbiso_bead_other_edges_excluded_from_left_gadget c a b k p j i hc ha hb hk hp hj hi hne.symm
  unfold cbiso_bead_indexed_ordered_relation
  constructor
  · rintro (h | h)
    · rcases h with h | h | h | h
      · exact (h1.1 h).elim
      · exact Or.inl h
      · exact (h1.2.1 h).elim
      · exact (h1.2.2 h).elim
    · rcases h with h | h | h | h
      · exact (h2.1 h).elim
      · exact Or.inr h
      · exact (h2.2.1 h).elim
      · exact (h2.2.2 h).elim
  · rintro (h | h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))

private theorem cbiso_bead_indexed_graph_adj_iff (n c a b k p : ℕ) (u v : Fin n) :
    (cut_chain_one_antipodal_bead n c a b k p).Adj u v ↔
      u≠v ∧ (cbiso_bead_indexed_ordered_relation c a b k p u.val v.val ∨
        cbiso_bead_indexed_ordered_relation c a b k p v.val u.val) := by
  rfl

/-- The canonical index map preserves adjacency within the first endpoint
gadget. -/
private theorem cbiso_bead_indexed_left_block_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin a) :
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (Sum.inl (Sum.inl (Sum.inl (Sum.inl u)))))
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (Sum.inl (Sum.inl (Sum.inl (Sum.inl v))))) ↔
    (if a=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph a).Adj u v := by
  by_cases huv : u=v
  · subst v
    simp
  · let U : cbiso_bead_full_type a p k c b hk hb := Sum.inl (Sum.inl (Sum.inl (Sum.inl u)))
    let V : cbiso_bead_full_type a p k c b hk hb := Sum.inl (Sum.inl (Sum.inl (Sum.inl v)))
    let f := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    let i := (f U).val
    let j := (f V).val
    have hiidx : i=cbiso_bead_left_endpoint_index c u.val := by
      rfl
    have hjidx : j=cbiso_bead_left_endpoint_index c v.val := by
      rfl
    have hi : i = 0 ∨ (c ≤ i ∧ i < c+a-1) := by
      rw [hiidx]
      unfold cbiso_bead_left_endpoint_index
      split <;> have := u.isLt <;> omega
    have hj : j = 0 ∨ (c ≤ j ∧ j < c+a-1) := by
      rw [hjidx]
      unfold cbiso_bead_left_endpoint_index
      split <;> have := v.isLt <;> omega
    have hfin : f U ≠ f V := by
      intro h
      have hh := (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn).1 h
      apply huv
      change Sum.inl (Sum.inl (Sum.inl (Sum.inl u))) = Sum.inl (Sum.inl (Sum.inl (Sum.inl v))) at hh
      exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hh)))
    have hne : i ≠ j := by
      intro h
      apply hfin
      exact Fin.ext h
    have hrel := cbiso_bead_indexed_relation_on_left_gadget c a b k p i j hc ha hb hk hp hi hj hne
    have hside := cbiso_bead_left_endpoint_relation_matches_graph c a hc ha u v
    change (cut_chain_one_antipodal_bead n c a b k p).Adj (f U) (f V) ↔ _
    rw [cbiso_bead_indexed_graph_adj_iff]
    change (f U ≠ f V ∧ (cbiso_bead_indexed_ordered_relation c a b k p i j ∨
      cbiso_bead_indexed_ordered_relation c a b k p j i)) ↔ _
    rw [hrel]
    constructor
    · intro h
      apply hside.mp
      simpa only [hiidx,hjidx] using h.2
    · intro h
      refine ⟨hfin,?_⟩
      simpa only [hiidx,hjidx] using hside.mpr h

/-- The ordered endpoint relation commutes with translating all labels. -/
private theorem cbiso_bead_endpoint_relation_translate (d start size u v : ℕ) :
    cbiso_bead_endpoint_ordered_relation d (d+start) size (d+u) (d+v) ↔
      cbiso_bead_endpoint_ordered_relation 0 start size u v := by
  unfold cbiso_bead_endpoint_ordered_relation
  omega

private def cbiso_bead_right_endpoint_index (c a t : ℕ) : ℕ :=
  if t=0 then c-1 else c+a+t-2

private theorem cbiso_bead_right_endpoint_index_translate (c a t : ℕ) (hc : 2≤c) :
    cbiso_bead_right_endpoint_index c a t = (c-1)+cbiso_bead_left_endpoint_index a t := by
  by_cases ht : t=0 <;> simp [cbiso_bead_right_endpoint_index,cbiso_bead_left_endpoint_index,ht] <;> omega

/-- The indexed right endpoint relation has the same edges as the endpoint
gadget. -/
private theorem cbiso_bead_right_endpoint_relation_matches_graph (c a b : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (u v : Fin b) :
    (cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b (cbiso_bead_right_endpoint_index c a u.val) (cbiso_bead_right_endpoint_index c a v.val) ∨
      cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b (cbiso_bead_right_endpoint_index c a v.val) (cbiso_bead_right_endpoint_index c a u.val)) ↔
    (if b=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph b).Adj u v := by
  have hstart : c+a-1=(c-1)+a := by omega
  rw [cbiso_bead_right_endpoint_index_translate c a u.val hc,
      cbiso_bead_right_endpoint_index_translate c a v.val hc,hstart,
      cbiso_bead_endpoint_relation_translate,cbiso_bead_endpoint_relation_translate]
  exact cbiso_bead_left_endpoint_relation_matches_graph a b ha hb u v

/-- The right endpoint attachment maps to the last spine vertex. -/
private theorem cbiso_bead_gluing_right_root_index (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
      (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (Sum.inl rroot)).val = c-1 := by
  dsimp only
  have hmid : k/2 ≠ 0 := by omega
  by_cases hq : c-2-p=0
  · simp [cbiso_bead_gluing_fin_map,graph_glue_right_vertex,Fin.ext_iff,hq,hmid,cbiso_bead_gluing_index]
    omega
  · simp [cbiso_bead_gluing_fin_map,graph_glue_right_vertex,Fin.ext_iff,hq,hmid,cbiso_bead_gluing_index]
    omega


/-- No spine, opposite endpoint, or bead edge joins two distinct indices of
the second endpoint gadget. -/
private theorem cbiso_bead_other_edges_excluded_from_right_gadget
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = c-1 ∨ (c+a-1 ≤ i ∧ i < c+a+b-2))
    (hj : j = c-1 ∨ (c+a-1 ≤ j ∧ j < c+a+b-2)) (hne : i ≠ j) :
    ¬ (i+1=j ∧ j<c ∧ i≠p) ∧
    ¬ cbiso_bead_endpoint_ordered_relation 0 c a i j ∧
    ¬ (∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)) := by
  constructor
  · omega
  constructor
  · unfold cbiso_bead_endpoint_ordered_relation
    omega
  · exact cbiso_bead_cycle_no_distinct_right_gadget_edge c a b k p i j hc ha hb hk hp hi hj hne

private theorem cbiso_bead_indexed_relation_on_right_gadget
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = c-1 ∨ (c+a-1 ≤ i ∧ i < c+a+b-2))
    (hj : j = c-1 ∨ (c+a-1 ≤ j ∧ j < c+a+b-2)) (hne : i ≠ j) :
    (cbiso_bead_indexed_ordered_relation c a b k p i j ∨
      cbiso_bead_indexed_ordered_relation c a b k p j i) ↔
    (cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b i j ∨
      cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b j i) := by
  have h1 := cbiso_bead_other_edges_excluded_from_right_gadget c a b k p i j hc ha hb hk hp hi hj hne
  have h2 := cbiso_bead_other_edges_excluded_from_right_gadget c a b k p j i hc ha hb hk hp hj hi hne.symm
  unfold cbiso_bead_indexed_ordered_relation
  constructor
  · rintro (h | h)
    · rcases h with h | h | h | h
      · exact (h1.1 h).elim
      · exact (h1.2.1 h).elim
      · exact Or.inl h
      · exact (h1.2.2 h).elim
    · rcases h with h | h | h | h
      · exact (h2.1 h).elim
      · exact (h2.2.1 h).elim
      · exact Or.inr h
      · exact (h2.2.2 h).elim
  · rintro (h | h)
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem cbiso_beadindex_glue_right_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : W) :
    (graph_glue_at_root H K x r).Adj (graph_glue_right_vertex x r u)
      (graph_glue_right_vertex x r v) ↔ K.Adj u v := by
  by_cases hu : u=r <;> by_cases hv : v=r
  · subst u; subst v
    simp [graph_glue_right_vertex]
  · subst u
    simp [graph_glue_right_vertex,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · subst v
    simp [graph_glue_right_vertex,hu,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · simp [graph_glue_right_vertex,hu,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
    intro h
    exact K.ne_of_adj h

/-- The canonical index of every right endpoint vertex has the expected
shifted-gadget formula. -/
private theorem cbiso_bead_gluing_right_endpoint_index (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u : Fin b) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
      (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
      (graph_glue_right_vertex rroot (⟨0,by omega⟩ : Fin b) u)).val =
        cbiso_bead_right_endpoint_index c a u.val := by
  dsimp only
  by_cases hu : u.val=0
  · have hu' : u=(⟨0,by omega⟩ : Fin b) := Fin.ext hu
    rw [hu']
    have hh := cbiso_bead_gluing_right_root_index n c a b k p hc ha hb hk hp hn
    dsimp only at hh
    simpa [graph_glue_right_vertex,cbiso_bead_right_endpoint_index] using hh
  · have hu' : u ≠ (⟨0,by omega⟩ : Fin b) := by
      intro heq
      exact hu (congrArg Fin.val heq)
    simp [graph_glue_right_vertex,hu',cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,
      cbiso_bead_right_endpoint_index,hu]

/-- The last endpoint block retains exactly its own adjacencies inside the
iterated gluing. -/
private theorem cbiso_bead_gluing_right_block_adj (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b)
    (u v : Fin b) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
      (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj
      (graph_glue_right_vertex rroot (⟨0,by omega⟩ : Fin b) u)
      (graph_glue_right_vertex rroot (⟨0,by omega⟩ : Fin b) v) ↔
    (if b=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph b).Adj u v := by
  dsimp only [cbiso_bead_gluing_graph]
  exact cbiso_beadindex_glue_right_adj _ _ _ _ _ _

private theorem cbiso_beadindex_right_vertex_injective {V W : Type*} [DecidableEq W]
    (x : V) (r : W) : Function.Injective (graph_glue_right_vertex x r) := by
  intro a b eq
  by_cases ha : a=r <;> by_cases hb : b=r
  · exact ha.trans hb.symm
  · simp [graph_glue_right_vertex,ha,hb] at eq
  · simp [graph_glue_right_vertex,ha,hb] at eq
  · simpa [graph_glue_right_vertex,ha,hb] using eq

/-- The canonical index map preserves adjacency within the second endpoint
gadget. -/
private theorem cbiso_bead_indexed_right_block_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin b) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
      (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (graph_glue_right_vertex rroot ⟨0,by omega⟩ u))
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (graph_glue_right_vertex rroot ⟨0,by omega⟩ v)) ↔
    (if b=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph b).Adj u v := by
  dsimp only
  by_cases huv : u=v
  · subst v
    simp
  · let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
      (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    let U : cbiso_bead_full_type a p k c b hk hb := graph_glue_right_vertex rroot (⟨0,by omega⟩ : Fin b) u
    let V : cbiso_bead_full_type a p k c b hk hb := graph_glue_right_vertex rroot (⟨0,by omega⟩ : Fin b) v
    let f := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    let i := (f U).val
    let j := (f V).val
    have hiidx : i=cbiso_bead_right_endpoint_index c a u.val := by
      exact cbiso_bead_gluing_right_endpoint_index n c a b k p hc ha hb hk hp hn u
    have hjidx : j=cbiso_bead_right_endpoint_index c a v.val := by
      exact cbiso_bead_gluing_right_endpoint_index n c a b k p hc ha hb hk hp hn v
    have hi : i = c-1 ∨ (c+a-1 ≤ i ∧ i < c+a+b-2) := by
      rw [hiidx]
      unfold cbiso_bead_right_endpoint_index
      split <;> have := u.isLt <;> omega
    have hj : j = c-1 ∨ (c+a-1 ≤ j ∧ j < c+a+b-2) := by
      rw [hjidx]
      unfold cbiso_bead_right_endpoint_index
      split <;> have := v.isLt <;> omega
    have hfin : f U ≠ f V := by
      intro h
      have hh := (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn).1 h
      apply huv
      exact cbiso_beadindex_right_vertex_injective rroot (⟨0,by omega⟩ : Fin b) hh
    have hne : i ≠ j := by
      intro h
      apply hfin
      exact Fin.ext h
    have hrel := cbiso_bead_indexed_relation_on_right_gadget c a b k p i j hc ha hb hk hp hi hj hne
    have hside := cbiso_bead_right_endpoint_relation_matches_graph c a b hc ha hb u v
    change (cut_chain_one_antipodal_bead n c a b k p).Adj (f U) (f V) ↔ _
    rw [cbiso_bead_indexed_graph_adj_iff]
    change (f U ≠ f V ∧ (cbiso_bead_indexed_ordered_relation c a b k p i j ∨
      cbiso_bead_indexed_ordered_relation c a b k p j i)) ↔ _
    rw [hrel]
    constructor
    · intro h
      apply hside.mp
      simpa only [hiidx,hjidx] using h.2
    · intro h
      refine ⟨hfin,?_⟩
      simpa only [hiidx,hjidx] using hside.mpr h

/-- The cycle vertices in the nested gluing receive their intended indexed
labels, including both glued roots. -/
private theorem cbiso_bead_gluing_cycle_index (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (j : Fin k) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
      (Sum.inl (Sum.inl (graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) j)))).val =
        cbiso_bead_cycle_vertex_index c a b k p j.val := by
  dsimp only
  by_cases hj : j.val=0
  · have hj' : j=(⟨0,by omega⟩ : Fin k) := Fin.ext hj
    rw [hj']
    by_cases hp0 : p=0
    · subst p
      simp [cbiso_bead_cycle_vertex_index,graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index]
    · simp [cbiso_bead_cycle_vertex_index,graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,Fin.ext_iff,hp0]
  · have hj' : j ≠ (⟨0,by omega⟩ : Fin k) := by
      intro h
      exact hj (congrArg Fin.val h)
    simp [cbiso_bead_cycle_vertex_index,graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,hj,hj']

/-- A cycle vertex is one of the two spine roots or in the cycle-only
interval beyond the endpoint gadgets. -/
private theorem cbiso_bead_cycle_index_cases (c a b k p j : ℕ) (hc : 2≤c) (ha : 2≤a)
    (hb : 2≤b) (hk : 2≤k) (hp : p+1<c) (hj : j<k) :
    cbiso_bead_cycle_vertex_index c a b k p j=p ∨
    cbiso_bead_cycle_vertex_index c a b k p j=p+1 ∨
    c+a+b-2≤cbiso_bead_cycle_vertex_index c a b k p j := by
  have hhalf : 1≤k/2 := by omega
  unfold cbiso_bead_cycle_vertex_index
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split <;> omega

/-- None of the non-cycle edges can join two distinct cycle vertices. -/
private theorem cbiso_bead_noncycle_edges_excluded_from_cycle
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c)
    (hi : i = p ∨ i = p+1 ∨ c+a+b-2 ≤ i)
    (hj : j = p ∨ j = p+1 ∨ c+a+b-2 ≤ j) (hne : i ≠ j) :
    ¬ (i+1=j ∧ j<c ∧ i≠p) ∧
    ¬ cbiso_bead_endpoint_ordered_relation 0 c a i j ∧
    ¬ cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b i j := by
  unfold cbiso_bead_endpoint_ordered_relation
  constructor
  · omega
  constructor <;> omega

/-- The indexed labels of the cycle vertices are distinct. -/
private theorem cbiso_bead_cycle_vertex_index_injective (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Function.Injective (fun j : Fin k => cbiso_bead_cycle_vertex_index c a b k p j.val) := by
  intro u v h
  let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
  let U : cbiso_bead_full_type a p k c b hk hb :=
    Sum.inl (Sum.inl (graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) u))
  let V : cbiso_bead_full_type a p k c b hk hb :=
    Sum.inl (Sum.inl (graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) v))
  let f := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
  have hU : (f U).val = cbiso_bead_cycle_vertex_index c a b k p u.val :=
    cbiso_bead_gluing_cycle_index n c a b k p hc ha hb hk hp hn u
  have hV : (f V).val = cbiso_bead_cycle_vertex_index c a b k p v.val :=
    cbiso_bead_gluing_cycle_index n c a b k p hc ha hb hk hp hn v
  have heq : f U=f V := Fin.ext (hU.trans (h.trans hV.symm))
  have heq' := (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn).1 heq
  have heq'' := Sum.inl.inj (Sum.inl.inj heq')
  exact cbiso_beadindex_right_vertex_injective lroot (⟨0,by omega⟩ : Fin k) heq''

/-- The indexed directed cycle edges are precisely successor pairs. -/
private theorem cbiso_bead_indexed_cycle_directed_edge (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin k) :
    (∃ t : Fin k, cbiso_bead_cycle_vertex_index c a b k p u.val=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      cbiso_bead_cycle_vertex_index c a b k p v.val=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)) ↔
    (u.val+1)%k=v.val := by
  have hinj := cbiso_bead_cycle_vertex_index_injective n c a b k p hc ha hb hk hp hn
  constructor
  · rintro ⟨t, h1, h2⟩
    have hut : u=t := hinj h1
    subst t
    let next : Fin k := ⟨(u.val+1)%k, Nat.mod_lt _ (by omega)⟩
    have hv : v=next := hinj h2
    exact (congrArg Fin.val hv).symm
  · intro h
    refine ⟨u,rfl,?_⟩
    rw [h]

/-- The cycle block keeps its adjacencies inside the iterated gluing. -/
private theorem cbiso_bead_gluing_cycle_block_adj (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b)
    (u v : Fin k) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj
      (Sum.inl (Sum.inl (graph_glue_right_vertex lroot ⟨0,by omega⟩ u)))
      (Sum.inl (Sum.inl (graph_glue_right_vertex lroot ⟨0,by omega⟩ v))) ↔
    (SimpleGraph.cycleGraph k).Adj u v := by
  dsimp only [cbiso_bead_gluing_graph]
  rw [cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj]
  exact cbiso_beadindex_glue_right_adj _ _ _ _ _ _

/-- The canonical map preserves the cycle-block adjacency. -/
private theorem cbiso_bead_indexed_cycle_block_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin k) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (Sum.inl (graph_glue_right_vertex lroot ⟨0,by omega⟩ u))))
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (Sum.inl (graph_glue_right_vertex lroot ⟨0,by omega⟩ v)))) ↔
    (SimpleGraph.cycleGraph k).Adj u v := by
  dsimp only
  by_cases huv : u=v
  · subst v
    simp
  · let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let U : cbiso_bead_full_type a p k c b hk hb :=
      Sum.inl (Sum.inl (graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) u))
    let V : cbiso_bead_full_type a p k c b hk hb :=
      Sum.inl (Sum.inl (graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) v))
    let f := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    let i := (f U).val
    let j := (f V).val
    have hiidx : i=cbiso_bead_cycle_vertex_index c a b k p u.val :=
      cbiso_bead_gluing_cycle_index n c a b k p hc ha hb hk hp hn u
    have hjidx : j=cbiso_bead_cycle_vertex_index c a b k p v.val :=
      cbiso_bead_gluing_cycle_index n c a b k p hc ha hb hk hp hn v
    have hi : i=p ∨ i=p+1 ∨ c+a+b-2 ≤ i := by
      rw [hiidx]
      exact cbiso_bead_cycle_index_cases c a b k p u.val hc ha hb hk hp u.isLt
    have hj : j=p ∨ j=p+1 ∨ c+a+b-2 ≤ j := by
      rw [hjidx]
      exact cbiso_bead_cycle_index_cases c a b k p v.val hc ha hb hk hp v.isLt
    have hfin : f U ≠ f V := by
      intro h
      have hh := (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn).1 h
      apply huv
      exact cbiso_beadindex_right_vertex_injective lroot (⟨0,by omega⟩ : Fin k)
        (Sum.inl.inj (Sum.inl.inj hh))
    have hne : i ≠ j := by
      intro h
      apply hfin
      exact Fin.ext h
    have hnon := cbiso_bead_noncycle_edges_excluded_from_cycle c a b k p i j hc ha hb hk hp hi hj hne
    have hnon' := cbiso_bead_noncycle_edges_excluded_from_cycle c a b k p j i hc ha hb hk hp hj hi hne.symm
    have huvdir := cbiso_bead_indexed_cycle_directed_edge n c a b k p hc ha hb hk hp hn u v
    have hvudir := cbiso_bead_indexed_cycle_directed_edge n c a b k p hc ha hb hk hp hn v u
    change (cut_chain_one_antipodal_bead n c a b k p).Adj (f U) (f V) ↔ _
    rw [cbiso_bead_indexed_graph_adj_iff, cbiso_cycle_graph_adj_iff_succ_mod k hk u v]
    change (f U ≠ f V ∧ (cbiso_bead_indexed_ordered_relation c a b k p i j ∨
      cbiso_bead_indexed_ordered_relation c a b k p j i)) ↔ _
    unfold cbiso_bead_indexed_ordered_relation
    rw [← hiidx, ← hjidx] at huvdir hvudir
    constructor
    · rintro ⟨_, h | h⟩
      · rcases h with h | h | h | h
        · exact (hnon.1 h).elim
        · exact (hnon.2.1 h).elim
        · exact (hnon.2.2 h).elim
        · exact Or.inl (huvdir.mp h)
      · rcases h with h | h | h | h
        · exact (hnon'.1 h).elim
        · exact (hnon'.2.1 h).elim
        · exact (hnon'.2.2 h).elim
        · exact Or.inr (hvudir.mp h)
    · rintro (h | h)
      · exact ⟨hfin, Or.inl (Or.inr (Or.inr (Or.inr (huvdir.mpr h))))⟩
      · exact ⟨hfin, Or.inr (Or.inr (Or.inr (Or.inr (hvudir.mpr h))))⟩

/-- Within either of the two spine intervals, the only possible edges are
ordinary spine edges. -/
private theorem cbiso_bead_nonspine_edges_excluded_from_path
    (c a b k p i j : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hi : i<c) (hj : j<c)
    (hsame : (i ≤ p ∧ j ≤ p) ∨ (p+1 ≤ i ∧ p+1 ≤ j)) (hne : i≠j) :
    ¬ cbiso_bead_endpoint_ordered_relation 0 c a i j ∧
    ¬ cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b i j ∧
    ¬ (∃ t : Fin k, i=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      j=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)) := by
  constructor
  · unfold cbiso_bead_endpoint_ordered_relation
    omega
  constructor
  · unfold cbiso_bead_endpoint_ordered_relation
    omega
  · rintro ⟨t, h1, h2⟩
    have hti := cbiso_bead_cycle_index_cases c a b k p t.val hc ha hb hk hp t.isLt
    have htj := cbiso_bead_cycle_index_cases c a b k p ((t.val+1)%k) hc ha hb hk hp
      (Nat.mod_lt _ (by omega))
    rw [← h1] at hti
    rw [← h2] at htj
    omega

/-- The first path's vertex in the nested gluing has the same spine index. -/
private theorem cbiso_bead_gluing_left_path_index (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u : Fin (p+1)) :
    (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
      (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex
        (⟨0,by omega⟩ : Fin a) (⟨0,by omega⟩ : Fin (p+1)) u))))).val = u.val := by
  by_cases hu : u.val=0
  · have hu' : u=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext hu
    rw [hu']
    simp [graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index]
  · have hu' : u ≠ (⟨0,by omega⟩ : Fin (p+1)) := by
      intro h
      exact hu (congrArg Fin.val h)
    simp [graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,Fin.ext_iff,hu]

/-- The second path's vertex gets its translated spine index. -/
private theorem cbiso_bead_gluing_right_path_index (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u : Fin (c-2-p+1)) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
      (Sum.inl (graph_glue_right_vertex mroot (⟨0,by omega⟩ : Fin (c-2-p+1)) u))).val = p+1+u.val := by
  dsimp only
  by_cases hu : u.val=0
  · have hu' : u=(⟨0,by omega⟩ : Fin (c-2-p+1)) := Fin.ext hu
    rw [hu']
    have hmid : k/2 ≠ 0 := by omega
    simp [graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,Fin.ext_iff,hmid]
  · have hu' : u ≠ (⟨0,by omega⟩ : Fin (c-2-p+1)) := by
      intro h
      exact hu (congrArg Fin.val h)
    simp [graph_glue_right_vertex,cbiso_bead_gluing_fin_map,cbiso_bead_gluing_index,Fin.ext_iff,hu]

/-- On either spine interval the indexed graph is an ordinary path. -/
private theorem cbiso_bead_indexed_spine_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k) (hp : p+1<c)
    (u v : Fin n) (hu : u.val<c) (hv : v.val<c)
    (hsame : (u.val≤p ∧ v.val≤p) ∨ (p+1≤u.val ∧ p+1≤v.val)) :
    (cut_chain_one_antipodal_bead n c a b k p).Adj u v ↔
      u.val+1=v.val ∨ v.val+1=u.val := by
  by_cases huv : u=v
  · subst v
    simp
  · have hne : u.val ≠ v.val := by
      intro h
      apply huv
      exact Fin.ext h
    have hnon := cbiso_bead_nonspine_edges_excluded_from_path c a b k p u.val v.val hc ha hb hk hp hu hv hsame hne
    have hsame' : (v.val≤p ∧ u.val≤p) ∨ (p+1≤v.val ∧ p+1≤u.val) := by omega
    have hnon' := cbiso_bead_nonspine_edges_excluded_from_path c a b k p v.val u.val hc ha hb hk hp hv hu hsame' hne.symm
    rw [cbiso_bead_indexed_graph_adj_iff]
    unfold cbiso_bead_indexed_ordered_relation
    simp only [hnon.1,hnon.2.1,hnon.2.2,hnon'.1,hnon'.2.1,hnon'.2.2,or_false]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl h.1
      · exact Or.inr h.1
    · intro h
      refine ⟨huv,?_⟩
      rcases h with h | h
      · left
        refine ⟨h,hv,?_⟩
        omega
      · right
        refine ⟨h,hu,?_⟩
        omega

/-- The first path keeps its adjacencies inside the iterated gluing. -/
private theorem cbiso_bead_gluing_left_path_adj (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b)
    (u v : Fin (p+1)) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj
      (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ u))))
      (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ v)))) ↔
    (SimpleGraph.pathGraph (p+1)).Adj u v := by
  dsimp only [cbiso_bead_gluing_graph]
  rw [cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj,cbiso_beadindex_glue_inl_adj]
  exact cbiso_beadindex_glue_right_adj _ _ _ _ _ _

/-- The canonical map preserves first-path adjacency. -/
private theorem cbiso_bead_indexed_left_path_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin (p+1)) :
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ u)))))
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ v))))) ↔
    (SimpleGraph.pathGraph (p+1)).Adj u v := by
  let U : Fin n := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ u))))
  let V : Fin n := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    (Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ v))))
  have hU : U.val=u.val := cbiso_bead_gluing_left_path_index n c a b k p hc ha hb hk hp hn u
  have hV : V.val=v.val := cbiso_bead_gluing_left_path_index n c a b k p hc ha hb hk hp hn v
  have hu := u.isLt
  have hv := v.isLt
  have hspine := cbiso_bead_indexed_spine_adj n c a b k p hc ha hb hk hp U V
    (by rw [hU]; omega) (by rw [hV]; omega) (by left; rw [hU,hV]; omega)
  change (cut_chain_one_antipodal_bead n c a b k p).Adj U V ↔ _
  rw [hspine,SimpleGraph.pathGraph_adj,hU,hV]

/-- The second path keeps its adjacencies inside the iterated gluing. -/
private theorem cbiso_bead_gluing_right_path_adj (a p k c b : ℕ) (ha : 2≤a) (hk : 2≤k) (hb : 2≤b)
    (u v : Fin (c-2-p+1)) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj
      (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ u))
      (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ v)) ↔
    (SimpleGraph.pathGraph (c-2-p+1)).Adj u v := by
  dsimp only [cbiso_bead_gluing_graph]
  rw [cbiso_beadindex_glue_inl_adj]
  exact cbiso_beadindex_glue_right_adj _ _ _ _ _ _

/-- The canonical map preserves second-path adjacency. -/
private theorem cbiso_bead_indexed_right_path_adj (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) (u v : Fin (c-2-p+1)) :
    let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ u)))
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
        (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ v))) ↔
    (SimpleGraph.pathGraph (c-2-p+1)).Adj u v := by
  dsimp only
  let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
  let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
    (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
  let U : Fin n := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ u))
  let V : Fin n := cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn
    (Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ v))
  have hU : U.val=p+1+u.val := cbiso_bead_gluing_right_path_index n c a b k p hc ha hb hk hp hn u
  have hV : V.val=p+1+v.val := cbiso_bead_gluing_right_path_index n c a b k p hc ha hb hk hp hn v
  have hu := u.isLt
  have hv := v.isLt
  have hspine := cbiso_bead_indexed_spine_adj n c a b k p hc ha hb hk hp U V
    (by rw [hU]; omega) (by rw [hV]; omega) (by right; rw [hU,hV]; omega)
  change (cut_chain_one_antipodal_bead n c a b k p).Adj U V ↔ _
  rw [hspine,SimpleGraph.pathGraph_adj,hU,hV]
  omega
private theorem cbiso_glue_left_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : V) :
    (graph_glue_at_root H K x r).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := by
  simp [graph_glue_at_root,SimpleGraph.fromRel_adj,H.adj_comm]
  intro h
  exact H.ne_of_adj h

private theorem cbiso_glue_right_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : W) :
    (graph_glue_at_root H K x r).Adj (graph_glue_right_vertex x r u)
      (graph_glue_right_vertex x r v) ↔ K.Adj u v := by
  by_cases hu : u=r <;> by_cases hv : v=r
  · subst u; subst v
    simp [graph_glue_right_vertex]
  · subst u
    simp [graph_glue_right_vertex,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · subst v
    simp [graph_glue_right_vertex,hu,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · simp [graph_glue_right_vertex,hu,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
    intro h
    exact K.ne_of_adj h

/-- Every edge of a one-root graph gluing comes from one of its factors. -/
private theorem cbiso_graph_glue_edge_decomposition {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (u v : V ⊕ {w : W // w ≠ r}) :
    (graph_glue_at_root H K x r).Adj u v ↔
      (∃ a b : V, u=Sum.inl a ∧ v=Sum.inl b ∧ H.Adj a b) ∨
      (∃ a b : W, u=graph_glue_right_vertex x r a ∧
        v=graph_glue_right_vertex x r b ∧ K.Adj a b) := by
  classical
  constructor
  · intro h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        exact Or.inl ⟨u,v,rfl,rfl,(cbiso_glue_left_adj H K x r u v).mp h⟩
      | inr v =>
        have h' : u=x ∧ K.Adj r v.val := by
          simpa [graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm] using h
        rcases h' with ⟨rfl,h'⟩
        exact Or.inr ⟨r,v.val,by simp [graph_glue_right_vertex],
          by simp [graph_glue_right_vertex,v.property],h'⟩
    | inr u =>
      cases v with
      | inl v =>
        have h' : v=x ∧ K.Adj u.val r := by
          simpa [graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm] using h
        rcases h' with ⟨rfl,h'⟩
        exact Or.inr ⟨u.val,r,by simp [graph_glue_right_vertex,u.property],
          by simp [graph_glue_right_vertex],h'⟩
      | inr v =>
        have hu : graph_glue_right_vertex x r u.val=Sum.inr u := by
          simp [graph_glue_right_vertex,u.property]
        have hv : graph_glue_right_vertex x r v.val=Sum.inr v := by
          simp [graph_glue_right_vertex,v.property]
        exact Or.inr ⟨u.val,v.val,hu.symm,hv.symm,
          (cbiso_glue_right_adj H K x r u.val v.val).mp (by simpa [hu,hv] using h)⟩
  · rintro (⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩)
    · exact (cbiso_glue_left_adj H K x r a b).mpr h
    · exact (cbiso_glue_right_adj H K x r a b).mpr h

/-- Every edge of the glued graph maps to an edge of the indexed graph. -/
private theorem cbiso_bead_gluing_edge_forward (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (h : (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v) :
    (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v) := by
  dsimp only [cbiso_bead_gluing_graph] at h
  rw [cbiso_graph_glue_edge_decomposition] at h
  rcases h with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
  · rw [cbiso_graph_glue_edge_decomposition] at h
    rcases h with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
    · rw [cbiso_graph_glue_edge_decomposition] at h
      rcases h with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
      · rw [cbiso_graph_glue_edge_decomposition] at h
        rcases h with ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩
        · exact (cbiso_bead_indexed_left_block_adj n c a b k p hc ha hb hk hp hn u v).mpr h
        · exact (cbiso_bead_indexed_left_path_adj n c a b k p hc ha hb hk hp hn u v).mpr h
      · exact (cbiso_bead_indexed_cycle_block_adj n c a b k p hc ha hb hk hp hn u v).mpr h
    · exact (cbiso_bead_indexed_right_path_adj n c a b k p hc ha hb hk hp hn u v).mpr h
  · exact (cbiso_bead_indexed_right_block_adj n c a b k p hc ha hb hk hp hn u v).mpr h

/-- Every index in the first endpoint block has a vertex representative. -/
private theorem cbiso_bead_left_index_surjective (c a i : ℕ) (hc : 2≤c) (ha : 2≤a)
    (hi : i=0 ∨ (c ≤ i ∧ i < c+a-1)) :
    ∃ u : Fin a, cbiso_bead_left_endpoint_index c u.val=i := by
  rcases hi with hi | hi
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp [cbiso_bead_left_endpoint_index,hi]
  · let u : Fin a := ⟨i-c+1,by omega⟩
    refine ⟨u,?_⟩
    simp only [cbiso_bead_left_endpoint_index]
    have hu : u.val ≠ 0 := by dsimp [u]; omega
    rw [if_neg hu]
    dsimp [u]
    omega

/-- Every index in the second endpoint block has a vertex representative. -/
private theorem cbiso_bead_right_index_surjective (c a b i : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hi : i=c-1 ∨ (c+a-1 ≤ i ∧ i < c+a+b-2)) :
    ∃ u : Fin b, cbiso_bead_right_endpoint_index c a u.val=i := by
  rcases hi with hi | hi
  · refine ⟨⟨0,by omega⟩,?_⟩
    simp [cbiso_bead_right_endpoint_index,hi]
  · let u : Fin b := ⟨i-(c+a-1)+1,by omega⟩
    refine ⟨u,?_⟩
    simp only [cbiso_bead_right_endpoint_index]
    have hu : u.val ≠ 0 := by dsimp [u]; omega
    rw [if_neg hu]
    dsimp [u]
    omega

/-- An endpoint side edge has both endpoints inside that side's block. -/
private theorem cbiso_bead_side_edge_membership (c a r s i j : ℕ) (hc : 2≤c) (ha : 2≤a)
    (hr : r<c) (hs : c ≤ s)
    (h : cbiso_bead_endpoint_ordered_relation r s a i j) :
    (i = r ∨ (s ≤ i ∧ i < s+a-1)) ∧ (j = r ∨ (s ≤ j ∧ j < s+a-1)) := by
  unfold cbiso_bead_endpoint_ordered_relation at h
  omega

/-- If both indexed vertices are represented in a block whose adjacency is
preserved, an indexed edge is an edge in the glued graph. -/
private theorem cbiso_bead_reflect_edge_from_block {T : Type*} (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (e : T → cbiso_bead_full_type a p k c b hk hb)
    (hblock : ∀ s t : T,
      (cut_chain_one_antipodal_bead n c a b k p).Adj
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
      (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t))
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hu : ∃ s : T, (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s)).val =
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val)
    (hv : ∃ t : T, (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)).val =
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v)) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  have hinj := (cbiso_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn).1
  have hs' : e s=u := hinj (Fin.ext hs)
  have ht' : e t=v := hinj (Fin.ext ht)
  rw [← hs',← ht'] at hadj ⊢
  exact (hblock s t).mp hadj

/-- An indexed left-gadget edge is present in the gluing. -/
private theorem cbiso_bead_reverse_left_edge (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v))
    (hside : cbiso_bead_endpoint_ordered_relation 0 c a
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  let e : Fin a → cbiso_bead_full_type a p k c b hk hb := fun s => Sum.inl (Sum.inl (Sum.inl (Sum.inl s)))
  have hblock : ∀ s t : Fin a,
      (cut_chain_one_antipodal_bead n c a b k p).Adj
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
      (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t) := by
    intro s t
    exact (cbiso_bead_indexed_left_block_adj n c a b k p hc ha hb hk hp hn s t).trans
      (cbiso_bead_gluing_left_block_adj a p k c b ha hk hb s t).symm
  have hmem := cbiso_bead_side_edge_membership c a 0 c _ _ hc ha (by omega) (by omega) hside
  have hu := cbiso_bead_left_index_surjective c a _ hc ha hmem.1
  have hv := cbiso_bead_left_index_surjective c a _ hc ha hmem.2
  apply cbiso_bead_reflect_edge_from_block n c a b k p hc ha hb hk hp hn e hblock u v _ _ hadj
  · obtain ⟨s,hs⟩ := hu
    exact ⟨s,hs⟩
  · obtain ⟨t,ht⟩ := hv
    exact ⟨t,ht⟩

/-- An indexed right-gadget edge is present in the gluing. -/
private theorem cbiso_bead_reverse_right_edge (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v))
    (hside : cbiso_bead_endpoint_ordered_relation (c-1) (c+a-1) b
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
  let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
    (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
  let rroot : cbiso_bead_right_type a p k c hk := graph_glue_right_vertex mroot
    (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
  let e : Fin b → cbiso_bead_full_type a p k c b hk hb := fun s => graph_glue_right_vertex rroot ⟨0,by omega⟩ s
  have hblock : ∀ s t : Fin b,
      (cut_chain_one_antipodal_bead n c a b k p).Adj
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
      (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t) := by
    intro s t
    exact (cbiso_bead_indexed_right_block_adj n c a b k p hc ha hb hk hp hn s t).trans
      (cbiso_bead_gluing_right_block_adj a p k c b ha hk hb s t).symm
  have hmem := cbiso_bead_side_edge_membership c b (c-1) (c+a-1) _ _ hc hb (by omega) (by omega) hside
  have hboundary : c+a-1+b-1 = c+a+b-2 := by omega
  rw [hboundary] at hmem
  have hu := cbiso_bead_right_index_surjective c a b _ hc ha hb hmem.1
  have hv := cbiso_bead_right_index_surjective c a b _ hc ha hb hmem.2
  apply cbiso_bead_reflect_edge_from_block n c a b k p hc ha hb hk hp hn e hblock u v _ _ hadj
  · obtain ⟨s,hs⟩ := hu
    refine ⟨s,?_⟩
    rw [cbiso_bead_gluing_right_endpoint_index]
    exact hs
  · obtain ⟨t,ht⟩ := hv
    refine ⟨t,?_⟩
    rw [cbiso_bead_gluing_right_endpoint_index]
    exact ht

/-- An indexed cycle edge is present in the gluing. -/
private theorem cbiso_bead_reverse_cycle_edge (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v))
    (hcycle : ∃ t : Fin k,
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val=cbiso_bead_cycle_vertex_index c a b k p t.val ∧
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val=cbiso_bead_cycle_vertex_index c a b k p ((t.val+1)%k)) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
  let e : Fin k → cbiso_bead_full_type a p k c b hk hb := fun s =>
    Sum.inl (Sum.inl (graph_glue_right_vertex lroot ⟨0,by omega⟩ s))
  have hblock : ∀ s t : Fin k,
      (cut_chain_one_antipodal_bead n c a b k p).Adj
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
        (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
      (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t) := by
    intro s t
    exact (cbiso_bead_indexed_cycle_block_adj n c a b k p hc ha hb hk hp hn s t).trans
      (cbiso_bead_gluing_cycle_block_adj a p k c b ha hk hb s t).symm
  obtain ⟨t,ht1,ht2⟩ := hcycle
  let next : Fin k := ⟨(t.val+1)%k, Nat.mod_lt _ (by omega)⟩
  apply cbiso_bead_reflect_edge_from_block n c a b k p hc ha hb hk hp hn e hblock u v _ _ hadj
  · refine ⟨t,?_⟩
    rw [cbiso_bead_gluing_cycle_index]
    exact ht1.symm
  · refine ⟨next,?_⟩
    rw [cbiso_bead_gluing_cycle_index]
    exact ht2.symm

/-- An indexed spine edge belongs to one of the two path blocks. -/
private theorem cbiso_bead_reverse_spine_edge (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v))
    (hsp : (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val+1 =
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val ∧
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val<c ∧
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val≠p) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  let i := (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val
  let j := (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val
  change i+1=j ∧ j<c ∧ i≠p at hsp
  by_cases hleft : i<p
  · let e : Fin (p+1) → cbiso_bead_full_type a p k c b hk hb := fun s =>
      Sum.inl (Sum.inl (Sum.inl (graph_glue_right_vertex (⟨0,by omega⟩ : Fin a) ⟨0,by omega⟩ s)))
    have hblock : ∀ s t : Fin (p+1),
        (cut_chain_one_antipodal_bead n c a b k p).Adj
          (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
          (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
        (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t) := by
      intro s t
      exact (cbiso_bead_indexed_left_path_adj n c a b k p hc ha hb hk hp hn s t).trans
        (cbiso_bead_gluing_left_path_adj a p k c b ha hk hb s t).symm
    apply cbiso_bead_reflect_edge_from_block n c a b k p hc ha hb hk hp hn e hblock u v _ _ hadj
    · let s : Fin (p+1) := ⟨i,by omega⟩
      refine ⟨s,?_⟩
      rw [cbiso_bead_gluing_left_path_index]
    · let t : Fin (p+1) := ⟨j,by omega⟩
      refine ⟨t,?_⟩
      rw [cbiso_bead_gluing_left_path_index]
  · let lroot : cbiso_bead_left_type a p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let mroot : cbiso_bead_middle_type a p k hk := graph_glue_right_vertex lroot
      (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let e : Fin (c-2-p+1) → cbiso_bead_full_type a p k c b hk hb := fun s =>
      Sum.inl (graph_glue_right_vertex mroot ⟨0,by omega⟩ s)
    have hblock : ∀ s t : Fin (c-2-p+1),
        (cut_chain_one_antipodal_bead n c a b k p).Adj
          (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e s))
          (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn (e t)) ↔
        (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj (e s) (e t) := by
      intro s t
      exact (cbiso_bead_indexed_right_path_adj n c a b k p hc ha hb hk hp hn s t).trans
        (cbiso_bead_gluing_right_path_adj a p k c b ha hk hb s t).symm
    apply cbiso_bead_reflect_edge_from_block n c a b k p hc ha hb hk hp hn e hblock u v _ _ hadj
    · let s : Fin (c-2-p+1) := ⟨i-(p+1),by omega⟩
      refine ⟨s,?_⟩
      rw [cbiso_bead_gluing_right_path_index]
      dsimp [s]
      omega
    · let t : Fin (c-2-p+1) := ⟨j-(p+1),by omega⟩
      refine ⟨t,?_⟩
      rw [cbiso_bead_gluing_right_path_index]
      dsimp [t]
      omega

/-- Every indexed directed edge comes from one of the five glued blocks. -/
private theorem cbiso_bead_gluing_directed_edge_reverse (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (u v : cbiso_bead_full_type a p k c b hk hb)
    (hadj : (cut_chain_one_antipodal_bead n c a b k p).Adj
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u)
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v))
    (hdir : cbiso_bead_indexed_ordered_relation c a b k p
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn u).val
      (cbiso_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn v).val) :
    (cbiso_bead_gluing_graph a p k c b ha hk hb).Adj u v := by
  unfold cbiso_bead_indexed_ordered_relation at hdir
  rcases hdir with h | h | h | h
  · exact cbiso_bead_reverse_spine_edge n c a b k p hc ha hb hk hp hn u v hadj h
  · exact cbiso_bead_reverse_left_edge n c a b k p hc ha hb hk hp hn u v hadj h
  · exact cbiso_bead_reverse_right_edge n c a b k p hc ha hb hk hp hn u v hadj h
  · exact cbiso_bead_reverse_cycle_edge n c a b k p hc ha hb hk hp hn u v hadj h

/-- The explicit vertex index is a graph isomorphism. -/
private theorem cbiso_bead_gluing_index_isomorphism (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Nonempty (cut_chain_one_antipodal_bead n c a b k p ≃g cbiso_bead_gluing_graph a p k c b ha hk hb) := by
  apply cbiso_bead_gluing_iso_of_index_adj n c a b k p hc ha hb hk hp hn
  intro u v
  constructor
  · exact cbiso_bead_gluing_edge_forward n c a b k p hc ha hb hk hp hn u v
  · intro hadj
    have hdir := (cbiso_bead_indexed_graph_adj_iff n c a b k p _ _).mp hadj
    rcases hdir.2 with h | h
    · exact cbiso_bead_gluing_directed_edge_reverse n c a b k p hc ha hb hk hp hn u v hadj h
    · exact (cbiso_bead_gluing_directed_edge_reverse n c a b k p hc ha hb hk hp hn v u hadj.symm h).symm

theorem cut_chain_one_bead_gluing_iso (n c a b k p : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hk : 2≤k) (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let Ea : SimpleGraph (Fin a) := if a=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph a
    let Eb : SimpleGraph (Fin b) := if b=3 then SimpleGraph.starGraph ⟨0,by omega⟩ else SimpleGraph.cycleGraph b
    let L := graph_glue_at_root Ea (SimpleGraph.pathGraph (p+1))
      ⟨0,by omega⟩ ⟨0,by omega⟩
    let lroot := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
      (⟨0,by omega⟩ : Fin (p+1)) ⟨p,by omega⟩
    let M := graph_glue_at_root L (SimpleGraph.cycleGraph k) lroot ⟨0,by omega⟩
    let mroot := graph_glue_right_vertex lroot (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
    let R := graph_glue_at_root M (SimpleGraph.pathGraph (c-2-p+1)) mroot ⟨0,by omega⟩
    let rroot := graph_glue_right_vertex mroot (⟨0,by omega⟩ : Fin (c-2-p+1)) ⟨c-2-p,by omega⟩
    let F := graph_glue_at_root R Eb rroot ⟨0,by omega⟩
    Nonempty (cut_chain_one_antipodal_bead n c a b k p ≃g F) := by
  dsimp only
  exact cbiso_bead_gluing_index_isomorphism n c a b k p hc ha hb hk hp hn
