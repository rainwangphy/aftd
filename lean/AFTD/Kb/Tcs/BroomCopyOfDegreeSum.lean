import AFTD.Prelude

/-!
# broom_copy_of_degree_sum

Topic: combinatorics   Node: 29b38fec438c

Provenance: formalization of a published result. Source: The all-spiders extremal theorem, https://arxiv.org/abs/1804.06567, specialized to brooms as Lemma 20 of https://arxiv.org/abs/2611.19632.

Let G be any simple graph with decidable adjacency on a vertex type with decidable equality, let t≥1 and m≥2 be integers, and let B be a finite set of vertices. If the sum over b∈B of the numbers of its neighbors in B exceeds |B|(m+t−2), then B contains a simple path of exactly t vertices from some z to some x, and there is a set M of at least m vertices in B outside the path, every one adjacent to z.
-/

set_option maxHeartbeats 750000
open SimpleGraph Classical
open scoped BigOperators
private def ds1321_broominput_cw (N a b : ℕ) : ℕ :=
  if a ≤ b then b-a else N-a+b

private def ds1321_broominput_gap {V : Type*} (r : V → ℕ) (N : ℕ) (s : Bool) (u v : V) : ℕ :=
  if s then ds1321_broominput_cw N (r u) (r v) else ds1321_broominput_cw N (r v) (r u)

private theorem ds1321_broominput_gap_inj {V : Type*} {r : V → ℕ} {B : Finset V} {N : ℕ}
    (bound : ∀ x∈B, r x < N) (inj : Set.InjOn r (B : Set V))
    (s : Bool) {u v w : V} (hu : u∈B) (hv : v∈B) (hw : w∈B)
    (e : ds1321_broominput_gap r N s u v = ds1321_broominput_gap r N s u w) : v=w := by
  apply inj hv hw
  have bu := bound u hu
  have bv := bound v hv
  have bw := bound w hw
  cases s <;> simp only [ds1321_broominput_gap, Bool.false_eq_true, if_false, if_true, ds1321_broominput_cw] at e <;>
    split_ifs at e <;> omega

private theorem ds1321_broominput_gap_nest {V : Type*} {r : V → ℕ} {B : Finset V} {N : ℕ}
    (bound : ∀ x∈B, r x < N) (s : Bool) {u x w : V} (hu : u∈B) (hx : x∈B) (hw : w∈B)
    (lt : ds1321_broominput_gap r N s u x < ds1321_broominput_gap r N s u w) :
    ds1321_broominput_gap r N (!s) x u ≤ ds1321_broominput_gap r N (!s) x w := by
  have bu := bound u hu
  have bx := bound x hx
  have bw := bound w hw
  cases s <;> simp [ds1321_broominput_gap, ds1321_broominput_cw] at lt ⊢ <;> split_ifs at * <;> omega

private def ds1321_broominput_good {V : Type*} (G : SimpleGraph V) (B : Finset V) (r : V → ℕ)
    (c : ℕ) (s : Bool) (u v : V) : Prop :=
  ∃ L : List V, L.length=c ∧ (u::v::L).Nodup ∧ (u::v::L).IsChain G.Adj ∧
    (∀ w∈u::v::L, w∈B) ∧
    ∀ w∈v::L, ds1321_broominput_gap r B.card s u v ≤ ds1321_broominput_gap r B.card s u w

private theorem ds1321_broominput_good_adj {V : Type*} {G : SimpleGraph V} {B : Finset V} {r : V → ℕ}
    {c s u v} (h : ds1321_broominput_good G B r c s u v) : G.Adj u v := by
  obtain ⟨L, _, _, ch, _, _⟩ := h
  exact (List.isChain_cons_cons.mp ch).1

private theorem ds1321_broominput_good_step {V : Type*} {G : SimpleGraph V} {B : Finset V} {r : V → ℕ}
    (bound : ∀ w∈B, r w < B.card) {c s u v x}
    (old : ds1321_broominput_good G B r c s u v) (hx : x∈B) (edge : G.Adj u x)
    (lt : ds1321_broominput_gap r B.card s u x < ds1321_broominput_gap r B.card s u v) :
    ds1321_broominput_good G B r (c+1) (!s) x u := by
  obtain ⟨L,len,nd,ch,inside,gap⟩ := old
  have hu := inside u (by simp)
  have fresh : x ∉ u::v::L := by
    intro h
    rcases List.mem_cons.mp h with e|h
    · exact edge.ne e.symm
    · exact (not_lt_of_ge (gap x h)) lt
  refine ⟨v::L, by simp [len], List.nodup_cons.mpr ⟨fresh,nd⟩,
    List.isChain_cons_cons.mpr ⟨edge.symm,ch⟩, ?_, ?_⟩
  · intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact hx
    · exact inside _ h
  · intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    · exact ds1321_broominput_gap_nest bound s hu hx (inside w (List.mem_cons_of_mem _ h)) (lt_of_lt_of_le lt (gap w h))

private theorem ds1321_broominput_many_good {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (r : V → ℕ) (bound : ∀ w∈B, r w < B.card) (inj : Set.InjOn r (B : Set V)) (c : ℕ) :
    ∃ s : Bool, (∑ u∈B, (B.filter (G.Adj u)).card) ≤
      c * B.card + ∑ u∈B, (B.filter (ds1321_broominput_good G B r c s u)).card := by
  classical
  induction c with
  | zero =>
    refine ⟨true, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv,edge⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hv, [], rfl, ?_, ?_, ?_, ?_⟩
    · simpa using edge.ne
    · simpa using edge
    · simpa using And.intro hu hv
    · simp
  | succ c ih =>
    obtain ⟨s,hs⟩ := ih
    let Q := ds1321_broominput_good G B r c s
    let T := ds1321_broominput_good G B r (c+1) (!s)
    have row (u : V) (hu : u∈B) :
        (B.filter (Q u)).card ≤ 1 + (B.filter (fun x => T x u)).card := by
      let A := B.filter (Q u)
      change A.card ≤ _
      by_cases ne : A.Nonempty
      · obtain ⟨v,hv,mx⟩ := A.exists_max_image (ds1321_broominput_gap r B.card s u) ne
        obtain ⟨hvB,ov⟩ := Finset.mem_filter.mp hv
        have sub : A.erase v ⊆ B.filter (fun x => T x u) := by
          intro x hx
          obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxB,ox⟩ := Finset.mem_filter.mp hx
          have lt := lt_of_le_of_ne (mx x hx) (fun eq => nx (ds1321_broominput_gap_inj bound inj s hu hxB hvB eq))
          exact Finset.mem_filter.mpr ⟨hxB,ds1321_broominput_good_step bound ov hxB (ds1321_broominput_good_adj ox) lt⟩
        have card := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem hv] at card
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
    have sum := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib] at sum
    have swap : (∑ u∈B, (B.filter (fun x => T x u)).card) = ∑ u∈B, (B.filter (T u)).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow T (s:=B) (t:=B)).symm
    rw [swap] at sum
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at sum
    refine ⟨!s, ?_⟩
    change _ ≤ (c+1)*B.card + ∑ u∈B, (B.filter (T u)).card
    change _ ≤ c*B.card + ∑ u∈B, (B.filter (Q u)).card at hs
    rw [Nat.add_mul, one_mul]; omega

private theorem ds1321_broominput_heavy_row {V : Type*} (B : Finset V) (f : V → ℕ) (j : ℕ)
    (h : B.card*j < ∑ u∈B, f u) : ∃ u∈B, j < f u := by
  by_contra! none
  have le := Finset.sum_le_sum none
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at le
  omega

theorem broom_copy_of_degree_sum {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t m : ℕ) (ht : 1 ≤ t) (hm : 2 ≤ m) (B : Finset V)
    (dense : B.card*(m+t-2) < ∑ b ∈ B, (B.filter (G.Adj b)).card) :
    ∃ z x : V, ∃ P : List V, ∃ M : Finset V, P.length=t ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      P.head?=some z ∧ P.getLast?=some x ∧ (∀ v∈P, v∈B) ∧ m≤M.card ∧ M⊆B ∧
      ∀ v∈M, v∉P ∧ G.Adj z v := by
  classical
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨u,hu,degree⟩ := ds1321_broominput_heavy_row B _ _ dense
      refine ⟨u,u,[u],B.filter (G.Adj u), rfl, by simp, by simp, rfl, rfl, ?_, by omega,
        Finset.filter_subset _ _, ?_⟩
      · simpa using hu
      · intro v hv
        have edge := (Finset.mem_filter.mp hv).2
        exact ⟨by simpa using edge.ne.symm,edge⟩
    | succ c =>
      let r (v : V) := if hv : v∈B then ((Fintype.equivFin ↥B) ⟨v,hv⟩).val else 0
      have bound (w : V) (hw : w∈B) : r w < B.card := by
        simpa [r,hw] using ((Fintype.equivFin ↥B) ⟨w,hw⟩).isLt
      have inj : Set.InjOn r (B : Set V) := by
        intro x hx y hy e
        change x∈B at hx
        change y∈B at hy
        have ee : (Fintype.equivFin ↥B) ⟨x,hx⟩ = (Fintype.equivFin ↥B) ⟨y,hy⟩ := Fin.ext (by simpa [r,hx,hy] using e)
        exact congrArg Subtype.val ((Fintype.equivFin ↥B).injective ee)
      obtain ⟨s,hs⟩ := ds1321_broominput_many_good G B r bound inj c
      let Q := ds1321_broominput_good G B r c s
      have hi : B.card*m < ∑ u∈B, (B.filter (Q u)).card := by
        change _ ≤ _ + ∑ u∈B, (B.filter (Q u)).card at hs
        rw [show m+(c+1+1)-2=m+c by omega,Nat.mul_add,Nat.mul_comm B.card c] at dense
        omega
      obtain ⟨u,hu,du⟩ := ds1321_broominput_heavy_row B _ _ hi
      let A := B.filter (Q u)
      change m < A.card at du
      have ne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v,hv,mx⟩ := A.exists_max_image (ds1321_broominput_gap r B.card s u) ne
      obtain ⟨hvB,ov⟩ := Finset.mem_filter.mp hv
      obtain ⟨L,len,nd,ch,inside,gap⟩ := ov
      let P := u::v::L
      refine ⟨u,P.getLast (by simp [P]),P,A.erase v,by simp [P,len],nd,ch,rfl,
        List.getLast?_eq_getLast_of_ne_nil _,inside,?_,(Finset.erase_subset _ _).trans (Finset.filter_subset _ _),?_⟩
      · rw [Finset.card_erase_of_mem hv]; omega
      · intro x hx
        obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxB,ox⟩ := Finset.mem_filter.mp hx
        have lt := lt_of_le_of_ne (mx x hx) (fun eq => nx (ds1321_broominput_gap_inj bound inj s hu hxB hvB eq))
        have edge := ds1321_broominput_good_adj ox
        refine ⟨?_,edge⟩
        intro h
        rcases List.mem_cons.mp h with e|h
        · exact edge.ne e.symm
        · exact (not_lt_of_ge (gap x h)) lt
