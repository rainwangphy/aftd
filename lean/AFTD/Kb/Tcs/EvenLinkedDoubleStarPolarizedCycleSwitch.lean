import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarOrderedAlternatingCycle
import AFTD.Kb.Tcs.F

/-!
# even_linked_double_star_polarized_cycle_switch

Topic: combinatorics   Node: a3fc56df9401

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Suppose a center has at least n+1 neighbors in a set A disjoint from an exterior W. In disjoint S,D within W, take k≥2 rows S and at least k+2m−1 columns D, m≥1. Every row misses at most m−1 of D and all but a designated set of at most half the rows have a neighbor in A. If the graph avoids the linked double star with path order 2(k+1) and arms n,m, there is an alternating cycle on S and k vertices of D. Each selected column has no neighbor in A and has fewer than m neighbors in W outside this cycle.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_polarized_cycle_switch_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
    (path : Fin (2*p) → V) (left : Fin n → V) (right : Fin m → V)
    (hinj : Function.Injective (Sum.elim path (Sum.elim left right)))
    (hp : ∀ i j : Fin (2*p), i.val+1=j.val → G.Adj (path i) (path j))
    (hl : ∀ i : Fin (2*p), i.val=0 → ∀ l, G.Adj (path i) (left l))
    (hr : ∀ i : Fin (2*p), i.val+1=2*p → ∀ l, G.Adj (path i) (right l)) :
    (even_linked_double_star p n m).IsContained G := by
  let f := Sum.elim path (Sum.elim left right)
  refine ⟨⟨⟨f,?_⟩,hinj⟩⟩
  intro x y h
  rcases h.2 with h | h <;>
    rcases h with ⟨i,j,rfl,rfl,h|h⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals dsimp [f]
  all_goals first
    | exact hp _ _ (by assumption)
    | exact (hp _ _ (by assumption)).symm
    | exact hl _ (by assumption) _
    | exact (hl _ (by assumption) _).symm
    | exact hr _ (by assumption) _
    | exact (hr _ (by assumption) _).symm

private theorem ds1310_polarized_cycle_switch_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1310_polarized_cycle_switch_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_polarized_cycle_switch_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1310_polarized_cycle_switch_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1310_polarized_cycle_switch_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
  let F (i : Fin (2*(k+1))) := if h : i.val < 2 then (if i.val=0 then r else a) else P ⟨i.val-2,by omega⟩
  have hAW' (x y) (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hR' (i) : R i ∈ D := (Finset.mem_filter.mp (hR i)).1
  have hL' (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hrn (v) (h : v ∈ W) : r ≠ v := fun he => hrW (he ▸ h)
  have hra : r ≠ a := fun he => hrA (he ▸ ha)
  have hDis (i j) : P i ≠ R j := fun he => hD i (he ▸ hR' j)
  have hF0 (i : Fin (2*(k+1))) (h : i.val=0) : F i=r := by simp only [F,dif_pos (show i.val < 2 by omega),if_pos h]
  have hF1 (i : Fin (2*(k+1))) (h : i.val=1) : F i=a := by simp only [F,dif_pos (show i.val < 2 by omega),if_neg (show i.val ≠ 0 by omega)]
  have hF2 (i : Fin (2*(k+1))) (h : 2 ≤ i.val) : F i=P ⟨i.val-2,by omega⟩ := by
    simp only [F,dif_neg (show ¬i.val < 2 by omega)]
  apply ds1310_polarized_cycle_switch_copy_of_arrays F L R
  · apply ds1310_polarized_cycle_switch_sum_inj
    · intro i j he
      rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h <;>
        rcases (show j.val=0 ∨ j.val=1 ∨ 2 ≤ j.val by omega) with h'|h'|h'
      all_goals first | rw [hF0 i h] at he | rw [hF1 i h] at he | rw [hF2 i h] at he
      all_goals first | rw [hF0 j h'] at he | rw [hF1 j h'] at he | rw [hF2 j h'] at he
      all_goals first
        | exact (hra he).elim | exact (hra he.symm).elim
        | exact (hrn _ (hP _) he).elim | exact (hrn _ (hP _) he.symm).elim
        | exact (hAW' _ _ ha (hP _) he).elim | exact (hAW' _ _ ha (hP _) he.symm).elim
        | have hh := congrArg Fin.val (P.injective he); apply Fin.ext; dsimp at hh; omega
        | apply Fin.ext; omega
    · exact ds1310_polarized_cycle_switch_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
    · rintro i (j|j) he
      · change F i=L j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrA (he ▸ hL' j)
          · exact (Finset.mem_erase.mp (hL j)).1 he.symm
        · exact hAW' _ _ (hL' j) (hP _) he.symm
      · change F i=R j at he
        dsimp [F] at he; split at he
        · split at he
          · exact hrn _ (hDW (hR' j)) he
          · exact hAW' _ _ ha (hDW (hR' j)) he
        · exact hDis _ _ he
  · intro i j hij
    rcases (show i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val by omega) with h|h|h
    · rw [hF0 i h,hF1 j (by omega)]; exact hr _ ha
    · rw [hF1 i h,hF2 j (by omega)]
      have hj : j.val-2=0 := by omega
      simpa only [hj] using haP
    · rw [hF2 i h,hF2 j (by omega)]
      apply hpath; dsimp; omega
  · intro i hi j; rw [hF0 i hi]; exact hr _ (hL' j)
  · intro i hi j
    have hidx : i.val-2=2*k-1 := by omega
    rw [hF2 i (by omega)]; simpa only [hidx] using (Finset.mem_filter.mp (hR j)).2

private theorem ds1310_polarized_cycle_switch_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private def ds1310_polarized_cycle_switch_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1310_polarized_cycle_switch_alt_order {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hadj : ∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i)) :
    ∃ Z : Fin (2*k) ↪ V, (∀ i, G.Adj (Z i) (Z (finRotate (2*k) i))) ∧
      (∀ i : Fin k, Z ⟨2*i.val,by omega⟩ = X i ∧ Z ⟨2*i.val+1,by omega⟩=Y i) ∧
      ∀ i, (∃ j, Z i=X j) ∨ ∃ j, Z i=Y j := by
  let Z : Fin (2*k) ↪ V := ⟨ds1310_polarized_cycle_switch_alt_map X Y,by
    intro i j h; dsimp [ds1310_polarized_cycle_switch_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hdis _ _ h).elim
    · exact (hdis _ _ h.symm).elim
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨Z,?_,?_,?_⟩
  · intro i
    let j : Fin k := ⟨i.val/2,by omega⟩
    have hi := ds1310_polarized_cycle_switch_rot_val (by omega : 1 < 2*k) i
    have hj := ds1310_polarized_cycle_switch_rot_val (by omega : 1 < k) j
    change (finRotate k j).val = if i.val/2+1 < k then i.val/2+1 else 0 at hj
    change G.Adj (ds1310_polarized_cycle_switch_alt_map X Y i) (ds1310_polarized_cycle_switch_alt_map X Y (finRotate (2*k) i))
    unfold ds1310_polarized_cycle_switch_alt_map; split <;> split
    · split at hi <;> omega
    · have he : ⟨(finRotate (2*k) i).val / 2,by omega⟩ = j := Fin.ext (by dsimp [j]; split at hi <;> omega)
      rw [he]; exact (hadj j).1
    · have he : ⟨(finRotate (2*k) i).val / 2,by omega⟩ = finRotate k j := Fin.ext (by dsimp; split at hi <;> split at hj <;> omega)
      rw [he]; exact (hadj j).2.symm
    · split at hi <;> omega
  · intro i; change ds1310_polarized_cycle_switch_alt_map X Y _ = X i ∧ ds1310_polarized_cycle_switch_alt_map X Y _ = Y i; simp [ds1310_polarized_cycle_switch_alt_map,Nat.mul_comm]; apply Fin.ext; dsimp; omega
  · intro i; change (∃ j, ds1310_polarized_cycle_switch_alt_map X Y i=X j) ∨ ∃ j, ds1310_polarized_cycle_switch_alt_map X Y i=Y j; unfold ds1310_polarized_cycle_switch_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩

private theorem ds1310_polarized_cycle_switch_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
    (Z : Fin N ↪ V) (hZ : ∀ i, G.Adj (Z i) (Z (finRotate N i))) (q : Fin N) :
    ∃ P : Fin N ↪ V, (∀ i, ∃ j, P i=Z j) ∧ (∀ i j, i.val+1=j.val → G.Adj (P i) (P j)) ∧
      P ⟨0,by omega⟩ = Z (finRotate N q) ∧ P ⟨N-1,by omega⟩ = Z q := by
  letI : NeZero N := ⟨by omega⟩
  let u := finRotate N q
  let f : Fin N ↪ V := ⟨fun i => Z (u+i),fun _ _ he => add_left_cancel (Z.injective he)⟩
  have hv (i j : Fin N) (hij : i.val+1=j.val) : finRotate N (u+i)=u+j := by
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    rw [finRotate_apply,←he,add_assoc]
  refine ⟨f,fun i => ⟨_,rfl⟩,fun i j hij => ?_,?_,?_⟩
  · change G.Adj (Z (u+i)) (Z (u+j)); rw [←hv i j hij]; exact hZ _
  · change Z (u+0)=_; simp [u]
  · let l : Fin N := ⟨N-1,by omega⟩
    have hl : l+1=0 := by
      apply Fin.ext; rw [←finRotate_apply,ds1310_polarized_cycle_switch_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1310_polarized_cycle_switch_edge_arcs {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hadj : ∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i))
    (i j : Fin k) (he : j=i ∨ j=finRotate k i) :
    ∃ P : Fin (2*k) ↪ V, (∀ z, (∃ a, P z=X a) ∨ ∃ a, P z=Y a) ∧
      (∀ a b, a.val+1=b.val → G.Adj (P a) (P b)) ∧
      P ⟨0,by omega⟩=Y i ∧ P ⟨2*k-1,by omega⟩=X j := by
  obtain ⟨Z,hZ,hXY,hrange⟩ := ds1310_polarized_cycle_switch_alt_order G k hk X Y hdis hadj
  let u : Fin (2*k) := ⟨2*i.val,by omega⟩
  let v : Fin (2*k) := ⟨2*i.val+1,by omega⟩
  have hv : finRotate (2*k) u=v := Fin.ext (by rw [ds1310_polarized_cycle_switch_rot_val (by omega)]; dsimp [u,v]; split <;> omega)
  rcases he with he|he <;> subst j
  · obtain ⟨P,hP,hpath,h1,h2⟩ := ds1310_polarized_cycle_switch_long_arc G (2*k) (by omega) Z hZ u
    refine ⟨P,fun z => ?_,hpath,?_,h2.trans (hXY i).1⟩
    · obtain ⟨a,ha⟩ := hP z; exact ha ▸ hrange a
    · rw [h1,hv]; exact (hXY i).2
  · have hn : finRotate (2*k) v=⟨2*(finRotate k i).val,by omega⟩ := by
      apply Fin.ext; rw [ds1310_polarized_cycle_switch_rot_val (by omega : 1 < 2*k)]; dsimp [v]
      rw [ds1310_polarized_cycle_switch_rot_val (by omega : 1 < k)]; split <;> split <;> omega
    obtain ⟨P,hP,hpath,h1,h2⟩ := ds1310_polarized_cycle_switch_long_arc G (2*k) (by omega) Z hZ v
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ h => Fin.rev_injective (P.injective h)⟩
    refine ⟨Q,fun z => ?_,?_,?_,?_⟩
    · obtain ⟨a,ha⟩ := hP z.rev; exact ha ▸ hrange a
    · intro a b hab; exact (hpath b.rev a.rev (by simp only [Fin.val_rev]; omega)).symm
    · have hrev : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      change P _=_; rw [hrev,h2]; exact (hXY i).2
    · have hrev : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      change P _=_; rw [hrev,h1,hn]; exact (hXY _).1

theorem even_linked_double_star_polarized_cycle_switch {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (r : V) (A W S D B : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (hS : S ⊆ W) (hD : D ⊆ W) (hdis : Disjoint S D) (hsize : S.card=k)
    (hd : k+2*m-1 ≤ D.card) (hbad : B ⊆ S) (hb : 2*B.card ≤ k)
    (hgood : ∀ x ∈ S, x ∉ B → ∃ a ∈ A, G.Adj x a)
    (hmiss : ∀ x ∈ S, (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (havoid : ¬(even_linked_double_star (k+1) n m).IsContained G) :
    ∃ X Y : Fin k ↪ V, Finset.univ.map X=S ∧ Finset.univ.map Y ⊆ D ∧
      (∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i)) ∧
      ∀ i, (∀ a ∈ A, ¬G.Adj (Y i) a) ∧
        ((W \ (S ∪ Finset.univ.map Y)).filter (G.Adj (Y i))).card < m := by
  classical
  obtain ⟨X,Y,hX,hY,hedge,hord,hspare⟩ :=
    even_linked_double_star_ordered_alternating_cycle G S B D k m hk hm hsize hdis hbad hb hd hmiss
  let T := Finset.univ.map Y
  have hXm (i) : X i ∈ S := hX ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hYm (i) : Y i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hxy (i j) : X i ≠ Y j := fun he => Finset.disjoint_left.mp hdis (hXm i) (he ▸ hY (hYm j))
  have paths (i j : Fin k) (hij : j=i ∨ j=finRotate k i) :
      ∃ P : Fin (2*k) ↪ V, (∀ z, (P z ∈ S ∨ P z ∈ T)) ∧
      (∀ a b, a.val+1=b.val → G.Adj (P a) (P b)) ∧ P ⟨0,by omega⟩=Y i ∧
      P ⟨2*k-1,by omega⟩=X j := by
    obtain ⟨P,hP,hp,hf,hl⟩ := ds1310_polarized_cycle_switch_edge_arcs G k hk X Y hxy hedge i j hij
    refine ⟨P,fun z => ?_,hp,hf,hl⟩
    rcases hP z with ⟨b,hh⟩|⟨b,hh⟩
    · exact Or.inl (hh ▸ hXm b)
    · exact Or.inr (hh ▸ hYm b)
  have hw {v : V} (h : v ∈ S ∨ v ∈ T) : v ∈ W := h.elim (fun h => hS h) (fun h => hD (hY h))
  refine ⟨X,Y,hX,hY,hedge,fun i => ⟨?_,?_⟩⟩
  · intro a ha hya
    obtain ⟨P,hP,hp,hf,hl⟩ := paths i i (Or.inl rfl)
    apply havoid
    apply ds1310_polarized_cycle_switch_attach G k n m hk A W r a hrA hrW ha hAW hA hr P (fun z => hw (hP z)) hp
      (by rw [hf]; exact hya.symm) (D \ T) (Finset.sdiff_subset.trans hD)
    · intro j hj; rcases hP j with hs|ht
      · exact Finset.disjoint_left.mp hdis hs (Finset.mem_sdiff.mp hj).1
      · exact (Finset.mem_sdiff.mp hj).2 ht
    · rw [hl]; exact hspare i
  · by_contra! hd'
    have hi : ∃ j, (j=i ∨ j=finRotate k i) ∧ X j ∉ B := by
      rcases hord i with h|h
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
    obtain ⟨j,hj,hb'⟩ := hi
    obtain ⟨a,ha,hxa⟩ := hgood (X j) (hXm j) hb'
    obtain ⟨P,hP,hp,hf,hl⟩ := paths i j hj
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ he => Fin.rev_injective (P.injective he)⟩
    have h1 : Q ⟨0,by omega⟩=X j := by
      change P _=_
      have he : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      rw [he,hl]
    have h2 : Q ⟨2*k-1,by omega⟩=Y i := by
      change P _=_
      have he : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      rw [he,hf]
    apply havoid
    apply ds1310_polarized_cycle_switch_attach G k n m hk A W r a hrA hrW ha hAW hA hr Q (fun z => hw (hP z.rev))
      (fun u v huv => (hp v.rev u.rev (by simp only [Fin.val_rev]; omega)).symm)
      (by rw [h1]; exact hxa.symm) (W \ (S ∪ T)) Finset.sdiff_subset
    · exact fun z h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (hP z.rev))
    · rw [h2]; exact hd'
