import AFTD.Prelude
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# bead_gluing_canonical_vertex_equiv

Topic: graphs   Node: 768e77409010

Provenance: helper lemma. Canonical vertex indexing for the one-bead gluing reduction toward arXiv:2612.00029, Conjecture 1.

The nested endpoint-path-cycle-path-endpoint gluing has a canonical equivalence with Fin n, with the displayed index formula for every vertex.
-/

private abbrev bgcanon_bead_left_type (a p : ℕ) :=
  Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}

private abbrev bgcanon_bead_middle_type (a p k : ℕ) (hk : 2≤k) :=
  bgcanon_bead_left_type a p ⊕ {j : Fin k // j ≠ ⟨0,by omega⟩}

private abbrev bgcanon_bead_right_type (a p k c : ℕ) (hk : 2≤k) :=
  bgcanon_bead_middle_type a p k hk ⊕ {v : Fin (c-2-p+1) // v ≠ ⟨0,by omega⟩}

private abbrev bgcanon_bead_full_type (a p k c b : ℕ) (hk : 2≤k) (hb : 2≤b) :=
  bgcanon_bead_right_type a p k c hk ⊕ {v : Fin b // v ≠ ⟨0,by omega⟩}

private def bgcanon_bead_gluing_index (a p k c b : ℕ) (hk : 2≤k) (hb : 2≤b)
    (v : bgcanon_bead_full_type a p k c b hk hb) : ℕ :=
  match v with
  | .inr w => c+a+w.val.val-2
  | .inl (.inr w) => p+1+w.val.val
  | .inl (.inl (.inr j)) =>
      if j.val.val=k/2 then p+1 else
        c+a+b-2+(j.val.val-1)-(if k/2<j.val.val then 1 else 0)
  | .inl (.inl (.inl (.inr u))) => u.val.val
  | .inl (.inl (.inl (.inl t))) =>
      if t.val=0 then 0 else c+t.val-1

private theorem bgcanon_bead_gluing_index_lt (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (v : bgcanon_bead_full_type a p k c b hk hb) :
    bgcanon_bead_gluing_index a p k c b hk hb v < n := by
  cases v with
  | inr w =>
    have hw := w.val.isLt
    have hw0 : w.val.val ≠ 0 := by
      intro h
      apply w.property
      apply Fin.ext
      exact h
    simp only [bgcanon_bead_gluing_index]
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
      simp only [bgcanon_bead_gluing_index]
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
        simp only [bgcanon_bead_gluing_index]
        split
        · omega
        · split <;> omega
      | inl v =>
        cases v with
        | inr u =>
          have hu := u.val.isLt
          simp only [bgcanon_bead_gluing_index]
          omega
        | inl t =>
          have ht := t.isLt
          simp only [bgcanon_bead_gluing_index]
          split <;> omega

private theorem bgcanon_bead_gluing_index_injective (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Function.Injective (bgcanon_bead_gluing_index a p k c b hk hb) := by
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
  all_goals simp only [bgcanon_bead_gluing_index, Subtype.coe_mk, Fin.val_mk, Fin.val_zero, ne_eq, Fin.ext_iff] at *
  all_goals repeat' first | split at h
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Subtype.mk.injEq,Fin.mk.injEq]
  all_goals omega

private theorem bgcanon_beadindex_glue_vertex_card_add_one
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (r : W) :
    Fintype.card (V ⊕ {w : W // w ≠ r}) + 1 = Fintype.card V + Fintype.card W := by
  classical
  have hone : Fintype.card {w : W // w=r} = 1 := Fintype.card_ofSubsingleton ⟨r,rfl⟩
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc := Fintype.card_subtype_compl (fun w : W => w=r)
  simp only [Fintype.card_sum]
  rw [hc,hone]
  omega

private theorem bgcanon_beadindex_gluing_vertex_card
    (n c a b k p : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hk : 2≤k) (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
    let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
    let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
    let F := R ⊕ {u : Fin b // u ≠ ⟨0,by omega⟩}
    Fintype.card F = n := by
  dsimp only
  have h1 := bgcanon_beadindex_glue_vertex_card_add_one (V:=Fin a) (W:=Fin (p+1)) ⟨0,by omega⟩
  let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
  have h2 := bgcanon_beadindex_glue_vertex_card_add_one (V:=L) (W:=Fin k) ⟨0,by omega⟩
  let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
  have h3 := bgcanon_beadindex_glue_vertex_card_add_one (V:=M) (W:=Fin (c-2-p+1)) ⟨0,by omega⟩
  let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
  have h4 := bgcanon_beadindex_glue_vertex_card_add_one (V:=R) (W:=Fin b) ⟨0,by omega⟩
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  dsimp only [L,M,R] at h1 h2 h3 h4
  omega

private def bgcanon_bead_gluing_fin_map (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4)
    (v : bgcanon_bead_full_type a p k c b hk hb) : Fin n :=
  ⟨bgcanon_bead_gluing_index a p k c b hk hb v,bgcanon_bead_gluing_index_lt n c a b k p hc ha hb hk hp hn v⟩

private theorem bgcanon_bead_gluing_fin_map_bijective (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    Function.Bijective (bgcanon_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) := by
  classical
  have hinj : Function.Injective (bgcanon_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) := by
    intro v w h
    apply bgcanon_bead_gluing_index_injective n c a b k p hc ha hb hk hp hn
    exact congrArg Fin.val h
  constructor
  · exact hinj
  · by_contra hnotsurj
    have hlt := Fintype.card_lt_of_injective_not_surjective (bgcanon_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn) hinj hnotsurj
    have hcard := bgcanon_beadindex_gluing_vertex_card n c a b k p hc ha hb hk hp hn
    dsimp only at hcard
    simp only [bgcanon_bead_full_type,bgcanon_bead_right_type,bgcanon_bead_middle_type,bgcanon_bead_left_type,
      Fintype.card_fin] at hlt
    omega

theorem bead_gluing_canonical_vertex_equiv (n c a b k p : ℕ)
    (hc : 2≤c) (ha : 2≤a) (hb : 2≤b) (hk : 2≤k)
    (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
    let M := L ⊕ {j : Fin k // j ≠ ⟨0,by omega⟩}
    let R := M ⊕ {v : Fin (c-2-p+1) // v ≠ ⟨0,by omega⟩}
    let F := R ⊕ {v : Fin b // v ≠ ⟨0,by omega⟩}
    ∃ e : F ≃ Fin n, ∀ v : F, (e v).val =
      match v with
      | .inr w => c+a+w.val.val-2
      | .inl (.inr w) => p+1+w.val.val
      | .inl (.inl (.inr j)) =>
          if j.val.val=k/2 then p+1 else
            c+a+b-2+(j.val.val-1)-(if k/2<j.val.val then 1 else 0)
      | .inl (.inl (.inl (.inr u))) => u.val.val
      | .inl (.inl (.inl (.inl t))) => if t.val=0 then 0 else c+t.val-1 := by
  dsimp only
  let e := Equiv.ofBijective (bgcanon_bead_gluing_fin_map n c a b k p hc ha hb hk hp hn)
    (bgcanon_bead_gluing_fin_map_bijective n c a b k p hc ha hb hk hp hn)
  refine ⟨e,?_⟩
  intro v
  rcases v with (((t | u) | j) | q) | d <;> rfl
