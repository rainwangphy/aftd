import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarOrderedAlternatingCycle
import AFTD.Kb.Tcs.F

/-!
# even_linked_double_star_dense_neighbors_pure

Topic: combinatorics   Node: 1dc0240df817

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

If a red center is complete to an anchor set A of at least n+1 vertices outside an exterior W, and k≥2 rows in W miss at most m−1 red neighbors each across a disjoint set D of size at least k+2m−1, then in a graph avoiding the linked double star of path order 2(k+1), arms n,m, no red neighbor of a row in D has a red edge to A. Here m≥1 and the center is outside W and A.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_dense_neighbors_pure_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1310_dense_neighbors_pure_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1310_dense_neighbors_pure_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_dense_neighbors_pure_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1310_dense_neighbors_pure_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1310_dense_neighbors_pure_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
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
  apply ds1310_dense_neighbors_pure_copy_of_arrays F L R
  · apply ds1310_dense_neighbors_pure_sum_inj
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
    · exact ds1310_dense_neighbors_pure_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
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

private theorem ds1310_dense_neighbors_pure_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private def ds1310_dense_neighbors_pure_alt_map {V : Type*} {k : ℕ} (X Y : Fin k ↪ V) (i : Fin (2*k)) : V :=
  if i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩

private theorem ds1310_dense_neighbors_pure_alt_order {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hadj : ∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i)) :
    ∃ Z : Fin (2*k) ↪ V, (∀ i, G.Adj (Z i) (Z (finRotate (2*k) i))) ∧
      (∀ i : Fin k, Z ⟨2*i.val,by omega⟩ = X i ∧ Z ⟨2*i.val+1,by omega⟩=Y i) ∧
      ∀ i, (∃ j, Z i=X j) ∨ ∃ j, Z i=Y j := by
  let Z : Fin (2*k) ↪ V := ⟨ds1310_dense_neighbors_pure_alt_map X Y,by
    intro i j h; dsimp [ds1310_dense_neighbors_pure_alt_map] at h; split at h <;> split at h
    · have hh := congrArg Fin.val (X.injective h); apply Fin.ext; dsimp at hh; omega
    · exact (hdis _ _ h).elim
    · exact (hdis _ _ h.symm).elim
    · have hh := congrArg Fin.val (Y.injective h); apply Fin.ext; dsimp at hh; omega⟩
  refine ⟨Z,?_,?_,?_⟩
  · intro i
    let j : Fin k := ⟨i.val/2,by omega⟩
    have hi := ds1310_dense_neighbors_pure_rot_val (by omega : 1 < 2*k) i
    have hj := ds1310_dense_neighbors_pure_rot_val (by omega : 1 < k) j
    change (finRotate k j).val = if i.val/2+1 < k then i.val/2+1 else 0 at hj
    change G.Adj (ds1310_dense_neighbors_pure_alt_map X Y i) (ds1310_dense_neighbors_pure_alt_map X Y (finRotate (2*k) i))
    unfold ds1310_dense_neighbors_pure_alt_map; split <;> split
    · split at hi <;> omega
    · have he : ⟨(finRotate (2*k) i).val / 2,by omega⟩ = j := Fin.ext (by dsimp [j]; split at hi <;> omega)
      rw [he]; exact (hadj j).1
    · have he : ⟨(finRotate (2*k) i).val / 2,by omega⟩ = finRotate k j := Fin.ext (by dsimp; split at hi <;> split at hj <;> omega)
      rw [he]; exact (hadj j).2.symm
    · split at hi <;> omega
  · intro i; change ds1310_dense_neighbors_pure_alt_map X Y _ = X i ∧ ds1310_dense_neighbors_pure_alt_map X Y _ = Y i; simp [ds1310_dense_neighbors_pure_alt_map,Nat.mul_comm]; apply Fin.ext; dsimp; omega
  · intro i; change (∃ j, ds1310_dense_neighbors_pure_alt_map X Y i=X j) ∨ ∃ j, ds1310_dense_neighbors_pure_alt_map X Y i=Y j; unfold ds1310_dense_neighbors_pure_alt_map; split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩

private theorem ds1310_dense_neighbors_pure_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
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
      apply Fin.ext; rw [←finRotate_apply,ds1310_dense_neighbors_pure_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1310_dense_neighbors_pure_edge_arcs {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hadj : ∀ i, G.Adj (X i) (Y i) ∧ G.Adj (X (finRotate k i)) (Y i))
    (i j : Fin k) (he : j=i ∨ j=finRotate k i) :
    ∃ P : Fin (2*k) ↪ V, (∀ z, (∃ a, P z=X a) ∨ ∃ a, P z=Y a) ∧
      (∀ a b, a.val+1=b.val → G.Adj (P a) (P b)) ∧
      P ⟨0,by omega⟩=Y i ∧ P ⟨2*k-1,by omega⟩=X j := by
  obtain ⟨Z,hZ,hXY,hrange⟩ := ds1310_dense_neighbors_pure_alt_order G k hk X Y hdis hadj
  let u : Fin (2*k) := ⟨2*i.val,by omega⟩
  let v : Fin (2*k) := ⟨2*i.val+1,by omega⟩
  have hv : finRotate (2*k) u=v := Fin.ext (by rw [ds1310_dense_neighbors_pure_rot_val (by omega)]; dsimp [u,v]; split <;> omega)
  rcases he with he|he <;> subst j
  · obtain ⟨P,hP,hpath,h1,h2⟩ := ds1310_dense_neighbors_pure_long_arc G (2*k) (by omega) Z hZ u
    refine ⟨P,fun z => ?_,hpath,?_,h2.trans (hXY i).1⟩
    · obtain ⟨a,ha⟩ := hP z; exact ha ▸ hrange a
    · rw [h1,hv]; exact (hXY i).2
  · have hn : finRotate (2*k) v=⟨2*(finRotate k i).val,by omega⟩ := by
      apply Fin.ext; rw [ds1310_dense_neighbors_pure_rot_val (by omega : 1 < 2*k)]; dsimp [v]
      rw [ds1310_dense_neighbors_pure_rot_val (by omega : 1 < k)]; split <;> split <;> omega
    obtain ⟨P,hP,hpath,h1,h2⟩ := ds1310_dense_neighbors_pure_long_arc G (2*k) (by omega) Z hZ v
    let Q : Fin (2*k) ↪ V := ⟨fun z => P z.rev,fun _ _ h => Fin.rev_injective (P.injective h)⟩
    refine ⟨Q,fun z => ?_,?_,?_,?_⟩
    · obtain ⟨a,ha⟩ := hP z.rev; exact ha ▸ hrange a
    · intro a b hab; exact (hpath b.rev a.rev (by simp only [Fin.val_rev]; omega)).symm
    · have hrev : (⟨0,by omega⟩ : Fin (2*k)).rev=⟨2*k-1,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      change P _=_; rw [hrev,h2]; exact (hXY i).2
    · have hrev : (⟨2*k-1,by omega⟩ : Fin (2*k)).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev,Fin.val_mk] <;> omega)
      change P _=_; rw [hrev,h1,hn]; exact (hXY _).1

private theorem ds1310_dense_neighbors_pure_pivot_cap {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (r : V) (A W : Finset V) (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcycle : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (t : Fin (2*k)) (w : V) (hw : w ∈ W) (hwZ : w ∉ Finset.univ.map Z)
    (ha : ∃ a ∈ A, G.Adj w a) (hwt : G.Adj w (Z t))
    (havoid : ¬(even_linked_double_star (k+1) n m).IsContained G) :
    ((W \ Finset.univ.map Z).filter (G.Adj (Z (finRotate _ (finRotate _ t))))).card < m := by
  classical
  letI : NeZero (2*k) := ⟨by omega⟩
  let o := finRotate (2*k) t
  let s := finRotate (2*k) o
  have hZm (i) : Z i ∈ Finset.univ.map Z := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hZn (i) : Z i ≠ w := fun he => hwZ (he ▸ hZm i)
  let F (i : Fin (2*k)) := if i=0 then w else Z (o-i)
  let P : Fin (2*k) ↪ V := ⟨F,by
    intro i j he
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact (hZn _ (by simpa [F,hi,hj] using he.symm)).elim
    · exact (hZn _ (by simpa [F,hi,hj] using he)).elim
    · apply sub_right_inj.mp
      exact Z.injective (by simpa only [F,if_neg hi,if_neg hj] using he)⟩
  have hP (i) : P i ∈ W := by
    change F i ∈ W
    by_cases hi : i=0
    · simpa only [F,if_pos hi] using hw
    · simp only [F,if_neg hi]; exact hZ (hZm _)
  have hpath (i j : Fin (2*k)) (hij : i.val+1=j.val) : G.Adj (P i) (P j) := by
    have hj : j ≠ 0 := by intro h; subst j; simp at hij
    have he : i+1=j := Fin.ext (by rw [Fin.val_add_one_of_lt' (by omega)]; exact hij)
    change G.Adj (F i) (F j)
    by_cases hi : i=0
    · have hj1 : j=1 := by rw [←he,hi,zero_add]
      have ht : o-j=t := by rw [hj1]; dsimp [o]; rw [finRotate_apply,add_sub_cancel_right]
      simpa only [F,if_pos hi,if_neg hj,ht] using hwt
    · have ht : finRotate (2*k) (o-j)=o-i := by rw [finRotate_apply,←he]; abel
      simp only [F,if_neg hi,if_neg hj]; exact (ht ▸ hcycle (o-j)).symm
  let l : Fin (2*k) := ⟨2*k-1,by omega⟩
  have hl : l ≠ 0 := by intro he; have hh := congrArg Fin.val he; dsimp [l] at hh; omega
  have hl1 : l+1=0 := by
    apply Fin.ext; rw [←finRotate_apply,ds1310_dense_neighbors_pure_rot_val (by omega : 1 < 2*k)]; dsimp [l]; split <;> omega
  have hlast : P l=Z s := by
    change F l=Z s
    rw [show F l=Z (o-l) by simp only [F,if_neg hl]]
    congr 1; dsimp [s]; rw [finRotate_apply,sub_eq_iff_eq_add]
    calc
      o = o+(l+1) := by rw [hl1,add_zero]
      _ = o+1+l := by abel
  by_contra! hd
  obtain ⟨a,ha,hwa⟩ := ha
  let D := (W \ Finset.univ.map Z).filter (G.Adj (Z s))
  let E := D.erase w
  have hED : E ⊆ D := Finset.erase_subset _ _
  have hEC : ∀ v ∈ E, v ∉ Finset.univ.map Z := fun _ hv => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).2
  have ho : Z o ∉ E := fun h => hEC _ h (hZm _)
  have hleaf (v) (hv : v ∈ insert (Z o) E) : G.Adj (Z s) v := by
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact (hcycle o).symm
    · exact (Finset.mem_filter.mp (hED hv)).2
  apply havoid
  apply ds1310_dense_neighbors_pure_attach G k n m hk A W r a hrA hrW ha hAW hA hr P hP hpath
    (by change G.Adj a (F 0); simpa [F] using hwa.symm) (insert (Z o) E)
  · intro v hv; rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hZ (hZm _)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hED hv)).1).1
  · intro i hi
    by_cases h : i=0
    · have hh : P i=w := by change F i=w; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · exact hZn _ hh.symm
      · exact (Finset.mem_erase.mp hh).1 rfl
    · have hh : P i=Z (o-i) := by change F i=_; simp [F,h]
      rw [hh] at hi
      rcases Finset.mem_insert.mp hi with hh|hh
      · have he := Z.injective hh
        have hi' : o-i=o-0 := by simpa using he
        exact h (sub_right_inj.mp hi')
      · exact hEC _ hh (hZm _)
  · change m ≤ ((insert (Z o) E).filter (G.Adj (P l))).card
    rw [hlast,Finset.filter_true_of_mem hleaf,Finset.card_insert_of_notMem ho]
    have hD : m ≤ D.card := hd
    by_cases hw' : w ∈ D
    · dsimp [E]; rw [Finset.card_erase_of_mem hw']; omega
    · simpa [E,Finset.erase_eq_of_notMem hw'] using (by omega : m ≤ D.card+1)

private theorem ds1310_dense_neighbors_pure_alt_succ2 (k : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    finRotate (2*k) (finRotate _ ⟨2*i.val,by omega⟩) = ⟨2*(finRotate k i).val,by omega⟩ := by
  have h : finRotate (2*k) ⟨2*i.val,by omega⟩=⟨2*i.val+1,by omega⟩ := by
    apply Fin.ext; rw [ds1310_dense_neighbors_pure_rot_val (by omega)]; dsimp; split <;> omega
  rw [h]; apply Fin.ext; rw [ds1310_dense_neighbors_pure_rot_val (by omega)]; dsimp
  rw [ds1310_dense_neighbors_pure_rot_val (by omega : 1 < k)]; split <;> split <;> omega

theorem even_linked_double_star_dense_neighbors_pure {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k n m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (r : V) (A W S D : Finset V)
    (hrA : r ∉ A) (hrW : r ∉ W) (hAW : Disjoint A W) (hA : n+1 ≤ A.card)
    (hr : ∀ a ∈ A, G.Adj r a) (hS : S ⊆ W) (hD : D ⊆ W)
    (hdis : Disjoint S D) (hSc : S.card=k) (hDc : k+2*m-1 ≤ D.card)
    (hMiss : ∀ x ∈ S, (D.filter (fun v => ¬G.Adj x v)).card ≤ m-1)
    (havo : ¬(even_linked_double_star (k+1) n m).IsContained G) :
    ∀ x ∈ S, ∀ w ∈ D, G.Adj x w → ∀ a ∈ A, ¬G.Adj w a := by
  classical
  obtain ⟨X,Y,hX,hY,hedge,_,hspare⟩ := even_linked_double_star_ordered_alternating_cycle
    G S ∅ D k m hk hm hSc hdis (Finset.empty_subset _) (by simp) hDc hMiss
  let T := Finset.univ.map Y
  have hx (i) : X i ∈ S := hX ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hy (i) : Y i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hST : Disjoint S T := hdis.mono_right hY
  have hXY (i j) : X i ≠ Y j := fun h => Finset.disjoint_left.mp hST (hx i) (h ▸ hy j)
  have hTw : T ⊆ W := hY.trans hD
  intro x hxs w hwd hxa a ha hwa
  rw [←hX] at hxs
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hxs
  by_cases hwt : w ∈ T
  · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hwt
    obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1310_dense_neighbors_pure_edge_arcs G k hk X Y hXY hedge t t (Or.inl rfl)
    have hPS (z) : P z ∈ S ∨ P z ∈ T := by
      rcases hP z with ⟨v,hv⟩|⟨v,hv⟩
      · exact Or.inl (hv ▸ hx v)
      · exact Or.inr (hv ▸ hy v)
    apply havo
    apply ds1310_dense_neighbors_pure_attach G k n m hk A W r a hrA hrW ha hAW hA hr P
      (fun z => (hPS z).elim (fun h => hS h) (fun h => hTw h)) hpath
      (by rw [hfirst]; exact hwa.symm) (D \ T) (Finset.sdiff_subset.trans hD)
    · exact fun z hz => (hPS z).elim (fun h => Finset.disjoint_left.mp hdis h (Finset.mem_sdiff.mp hz).1) (Finset.mem_sdiff.mp hz).2
    · rw [hlast]; exact hspare t
  · obtain ⟨Z,hcyc,hXY',hZ⟩ := ds1310_dense_neighbors_pure_alt_order G k hk X Y hXY hedge
    have hZS : Finset.univ.map Z ⊆ S∪T := by
      intro v hv; obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hv
      rcases hZ t with ⟨g,he⟩|⟨g,he⟩
      · exact Finset.mem_union_left _ (he ▸ hx g)
      · exact Finset.mem_union_right _ (he ▸ hy g)
    have hwS : w ∉ S := fun h => Finset.disjoint_left.mp hdis h hwd
    have hwZ : w ∉ Finset.univ.map Z := fun h => (Finset.mem_union.mp (hZS h)).elim hwS hwt
    have hh := ds1310_dense_neighbors_pure_pivot_cap G k n m hk r A W hrA hrW hAW hA hr Z (hZS.trans (Finset.union_subset hS hTw))
      hcyc ⟨2*q.val,by omega⟩ w (hD hwd) hwZ ⟨a,ha,hwa⟩ (by rw [(hXY' q).1]; exact hxa.symm) havo
    rw [ds1310_dense_neighbors_pure_alt_succ2 k hk q,(hXY' _).1] at hh
    have hdsub : D \ T ⊆ W \ Finset.univ.map Z := by
      intro v hv; obtain ⟨hd,ht⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hD hd,fun hz => (Finset.mem_union.mp (hZS hz)).elim
        (fun hs => Finset.disjoint_left.mp hdis hs hd) ht⟩
    have hh' := Finset.card_le_card (Finset.filter_subset_filter (G.Adj (X (finRotate _ q))) hdsub)
    have hh'' : m ≤ ((D \ T).filter (G.Adj (X (finRotate _ q)))).card := hspare _
    omega
