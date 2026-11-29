import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseNeighborsPure

/-!
# even_linked_double_star_padded_red_cycle_upper

Topic: combinatorics   Node: 3a01a826abc2

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Let k≥4 and m≥1. Opposite-color centers outside disjoint A,W are complete in their respective colors to A, with |A|≥n+1 and |W|≥3k+2m−1. The subset U of W red-complete to A has size at least m+k+2. A red cycle of length 2k in W uses at most k−2 vertices outside U, and at least k vertices in W lie outside U and the cycle. Then one color contains the linked double star with path order 2(k+1) and arms n,m.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_padded_red_cycle_upper_copy_of_arrays {V : Type*} {G : SimpleGraph V} {p n m : ℕ}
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

private theorem ds1310_padded_red_cycle_upper_sum_inj {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

private theorem ds1310_padded_red_cycle_upper_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_padded_red_cycle_upper_attach {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 2 ≤ k)
    (A W : Finset V) (r a : V) (hrA : r ∉ A) (hrW : r ∉ W) (ha : a ∈ A) (hAW : Disjoint A W)
    (hcard : n+1 ≤ A.card) (hr : ∀ z ∈ A, G.Adj r z)
    (P : Fin (2*k) ↪ V) (hP : ∀ i, P i ∈ W)
    (hpath : ∀ i j : Fin (2*k), i.val+1=j.val → G.Adj (P i) (P j))
    (haP : G.Adj a (P ⟨0,by omega⟩)) (D : Finset V) (hDW : D ⊆ W)
    (hD : ∀ i, P i ∉ D) (hd : m ≤ (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))).card) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨L,hL⟩ := ds1310_padded_red_cycle_upper_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1310_padded_red_cycle_upper_embed_fin (D.filter (G.Adj (P ⟨2*k-1,by omega⟩))) m hd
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
  apply ds1310_padded_red_cycle_upper_copy_of_arrays F L R
  · apply ds1310_padded_red_cycle_upper_sum_inj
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
    · exact ds1310_padded_red_cycle_upper_sum_inj L.injective R.injective (fun i j => hAW' _ _ (hL' i) (hDW (hR' j)))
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

private theorem ds1310_padded_red_cycle_upper_rot_val {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = if i.val+1 < N then i.val+1 else 0 := by
  cases N with
  | zero => exact i.elim0
  | succ q =>
    rw [coe_finRotate]; split <;> rename_i h
    · subst i; simp
    · have hi := Fin.val_lt_last h
      rw [if_pos (by omega)]

private theorem ds1310_padded_red_cycle_upper_long_arc {V : Type*} (G : SimpleGraph V) (N : ℕ) (hN : 1 < N)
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
      apply Fin.ext; rw [←finRotate_apply,ds1310_padded_red_cycle_upper_rot_val hN]; dsimp [l]; split <;> omega
    change Z (u+l)=Z q
    congr 1
    calc
      u+l = q+(l+1) := by dsimp [u]; rw [finRotate_apply]; abel
      _ = q := by rw [hl,add_zero]

private theorem ds1310_padded_red_cycle_upper_sparse_flip {V : Type*} [DecidableEq V] (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj] (x : V)
    (D : Finset V) (hx : x ∉ D) (flip : ∀ z, x ≠ z → (¬J.Adj x z ↔ H.Adj x z)) (m : ℕ)
    (h : (D.filter (H.Adj x)).card < m) : (D.filter (fun v => ¬J.Adj x v)).card ≤ m-1 := by
  classical
  have he : D.filter (fun v => ¬J.Adj x v) = D.filter (H.Adj x) := by
    ext z
    by_cases hz : z ∈ D
    · have hn : x ≠ z := fun he => hx (he ▸ hz)
      simp [hz,flip z hn]
    · simp [hz]
  rw [he]; omega

private theorem ds1310_padded_red_cycle_upper_initial_order {V : Type*} [Fintype V] {N : ℕ} (hN : Fintype.card V=N)
    (a b : Fin N) (hab : a ≠ b) (x y : V) (hxy : x ≠ y) :
    ∃ P : Fin N ≃ V, P a=x ∧ P b=y := by
  classical
  let e := (Fintype.equivFinOfCardEq hN).symm
  let Q := e.trans (Equiv.swap (e a) x)
  have ha : Q a=x := by simp [Q]
  have hne : x ≠ Q b := fun h => hab (Q.injective (ha.trans h))
  refine ⟨Q.trans (Equiv.swap (Q b) y),?_,by simp⟩
  simpa only [Equiv.trans_apply,ha] using Equiv.swap_apply_of_ne_of_ne hne hxy

private def ds1310_padded_red_cycle_upper_path_map {V : Type*} {p n m : ℕ} (X : Fin (n+p) → V) (Y : Fin (p+m) → V)
    (i : Fin (2*p)) : V :=
  if i.val % 2 = 0 then Y ⟨i.val/2,by omega⟩ else X ⟨n+i.val/2,by omega⟩

private theorem ds1310_padded_red_cycle_upper_cross_copy {V : Type*} {G : SimpleGraph V} {p n m : ℕ} (hp : 0 < p)
    (X : Fin (n+p) ↪ V) (Y : Fin (p+m) ↪ V) (hdis : ∀ i j, X i ≠ Y j)
    (hfirst : ∀ i : Fin (n+p), i.val ≤ n → G.Adj (Y ⟨0,by omega⟩) (X i))
    (hbridge : ∀ (j : Fin (p+m)) (i : Fin (n+p)),
      0 < j.val → j.val < p → (i.val = n+j.val-1 ∨ i.val = n+j.val) → G.Adj (Y j) (X i))
    (hlast : ∀ j : Fin (p+m), p ≤ j.val → G.Adj (X ⟨n+p-1,by omega⟩) (Y j)) :
    (even_linked_double_star p n m).IsContained G := by
  let L (i : Fin n) := X ⟨i.val,by omega⟩
  let R (j : Fin m) := Y ⟨p+j.val,by omega⟩
  apply ds1310_padded_red_cycle_upper_copy_of_arrays (ds1310_padded_red_cycle_upper_path_map X Y) L R
  · apply ds1310_padded_red_cycle_upper_sum_inj
    · intro i j he
      unfold ds1310_padded_red_cycle_upper_path_map at he
      split at he <;> split at he
      · have hh := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at hh; omega
      · exact (hdis _ _ he.symm).elim
      · exact (hdis _ _ he).elim
      · have hh := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at hh; omega
    · apply ds1310_padded_red_cycle_upper_sum_inj (f := L) (g := R)
      · intro i j he; exact Fin.ext (congrArg (fun a : Fin (n+p) => a.val) (X.injective he))
      · intro i j he
        have hh := congrArg Fin.val (Y.injective he)
        apply Fin.ext; dsimp [R] at hh; omega
      · exact fun i j => hdis _ _
    · rintro i (j|j) he
      · change ds1310_padded_red_cycle_upper_path_map X Y i = X _ at he
        unfold ds1310_padded_red_cycle_upper_path_map at he
        split at he
        · exact hdis _ _ he.symm
        · have hh := congrArg Fin.val (X.injective he); dsimp [L] at hh; omega
      · change ds1310_padded_red_cycle_upper_path_map X Y i = Y _ at he
        unfold ds1310_padded_red_cycle_upper_path_map at he
        split at he
        · have hh := congrArg Fin.val (Y.injective he); dsimp [R] at hh; omega
        · exact hdis _ _ he
  · intro i j hij
    unfold ds1310_padded_red_cycle_upper_path_map
    split <;> split
    · omega
    · by_cases hzero : i.val/2=0
      · have hj : j.val/2=0 := by omega
        simpa [hzero,hj] using hfirst ⟨n,by omega⟩ (by simp)
      · apply hbridge <;> dsimp <;> omega
    · apply SimpleGraph.Adj.symm
      apply hbridge <;> dsimp <;> omega
    · omega
  · intro i hi l
    simpa [ds1310_padded_red_cycle_upper_path_map,hi,L] using hfirst ⟨l.val,by omega⟩ (by dsimp; omega)
  · intro i hi l
    have ho : i.val % 2 ≠ 0 := by omega
    have hj : n+i.val/2=n+p-1 := by omega
    simpa [ds1310_padded_red_cycle_upper_path_map,ho,hj,R] using hlast ⟨p+l.val,by omega⟩ (by dsimp; omega)

private theorem ds1310_padded_red_cycle_upper_pure_run {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (J : Fin k ↪ V) (K : Fin (k-1) ↪ V) (u v : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hJ : ∀ i, J i ∈ W) (hK : ∀ i, K i ∈ W) (hJK : ∀ i j, J i ≠ K j)
    (hJu : ∀ i, J i ≠ u ∧ J i ≠ v) (hKu : ∀ i, K i ≠ u ∧ K i ≠ v)
    (hmid : ∀ i j, G.Adj (J i) (K j))
    (hfirst : G.Adj u (J ⟨0,by omega⟩)) (hlast : G.Adj (J ⟨k-1,by omega⟩) v)
    (F : Finset V) (hF : F ⊆ U) (hc : m ≤ F.card) (huF : u ∉ F) (hvF : v ∉ F)
    (hjF : ∀ i, J i ∉ F) (hkF : ∀ i, K i ∉ F) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨L,hL⟩ := ds1310_padded_red_cycle_upper_embed_fin (A.erase a) n (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨R,hR⟩ := ds1310_padded_red_cycle_upper_embed_fin F m hc
  let Xf (i : Fin (n+(k+1))) := if h : i.val < n then L ⟨i.val,h⟩ else if h : i.val < n+k then J ⟨i.val-n,by omega⟩ else a
  let Yf (i : Fin (k+1+m)) := if h0 : i.val=0 then u else if h : i.val < k then K ⟨i.val-1,by omega⟩ else if he : i.val=k then v else R ⟨i.val-(k+1),by omega⟩
  have hne {x y} (hx : x ∈ A) (hy : y ∈ W) : x ≠ y := fun he => Finset.disjoint_left.mp hAW hx (he ▸ hy)
  have hLA (i) : L i ∈ A := (Finset.mem_erase.mp (hL i)).2
  have hX0 (i : Fin (n+(k+1))) (hi : i.val < n) : Xf i=L ⟨i.val,hi⟩ := by simp [Xf,hi]
  have hX1 (i : Fin (n+(k+1))) (hi : n ≤ i.val) (hj : i.val < n+k) : Xf i=J ⟨i.val-n,by omega⟩ := by simp [Xf,show ¬i.val < n by omega,hj]
  have hX2 (i : Fin (n+(k+1))) (hi : n+k ≤ i.val) : Xf i=a := by simp [Xf,show ¬i.val < n by omega,show ¬i.val < n+k by omega]
  have hY0 (i : Fin (k+1+m)) (hi : i.val=0) : Yf i=u := by simp only [Yf,dif_pos hi]
  have hY1 (i : Fin (k+1+m)) (hi : 0 < i.val) (hj : i.val < k) : Yf i=K ⟨i.val-1,by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_pos hj]
  have hY2 (i : Fin (k+1+m)) (hi : i.val=k) : Yf i=v := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_pos hi]
  have hY3 (i : Fin (k+1+m)) (hi : k < i.val) : Yf i=R ⟨i.val-(k+1),by omega⟩ := by simp only [Yf,dif_neg (show i.val ≠ 0 by omega),dif_neg (show ¬i.val < k by omega),dif_neg (show i.val ≠ k by omega)]
  let X : Fin (n+(k+1)) ↪ V := ⟨Xf,by
    intro i j he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h <;>
      rcases (show j.val < n ∨ (n ≤ j.val ∧ j.val < n+k) ∨ n+k ≤ j.val by omega) with h'|⟨h',g'⟩|h'
    all_goals first | rw [hX0 i h] at he | rw [hX1 i h g] at he | rw [hX2 i h] at he
    all_goals first | rw [hX0 j h'] at he | rw [hX1 j h' g'] at he | rw [hX2 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (L.injective he); exact Fin.ext hh
      | have hh := congrArg Fin.val (J.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (hne (hLA _) (hJ _) he).elim
      | exact (hne (hLA _) (hJ _) he.symm).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he).elim
      | exact ((Finset.mem_erase.mp (hL _)).1 he.symm).elim
      | exact (hne ha (hJ _) he).elim
      | exact (hne ha (hJ _) he.symm).elim
      | apply Fin.ext; omega⟩
  let Y : Fin (k+1+m) ↪ V := ⟨Yf,by
    intro i j he
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h <;>
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
    all_goals first | rw [hY0 i h] at he | rw [hY1 i h g] at he | rw [hY2 i h] at he | rw [hY3 i h] at he
    all_goals first | rw [hY0 j h'] at he | rw [hY1 j h' g'] at he | rw [hY2 j h'] at he | rw [hY3 j h'] at he
    all_goals first
      | have hh := congrArg Fin.val (K.injective he); apply Fin.ext; dsimp at hh; omega
      | have hh := congrArg Fin.val (R.injective he); apply Fin.ext; dsimp at hh; omega
      | exact (huv he).elim | exact (huv he.symm).elim
      | exact ((hKu _).1 he).elim | exact ((hKu _).1 he.symm).elim
      | exact ((hKu _).2 he).elim | exact ((hKu _).2 he.symm).elim
      | exact (huF (he ▸ hR _)).elim | exact (huF (he.symm ▸ hR _)).elim
      | exact (hvF (he ▸ hR _)).elim | exact (hvF (he.symm ▸ hR _)).elim
      | exact (hkF _ (he ▸ hR _)).elim | exact (hkF _ (he.symm ▸ hR _)).elim
      | apply Fin.ext; omega⟩
  have hYW (i) : Y i ∈ W := by
    change Yf i ∈ W
    rcases (show i.val=0 ∨ (0 < i.val ∧ i.val < k) ∨ i.val=k ∨ k < i.val by omega) with h|⟨h,g⟩|h|h
    · rw [hY0 i h]; exact hU hu
    · rw [hY1 i h g]; exact hK _
    · rw [hY2 i h]; exact hU hv
    · rw [hY3 i h]; exact hU (hF (hR _))
  apply ds1310_padded_red_cycle_upper_cross_copy (by omega : 0 < k+1) X Y
  · intro i j he; change Xf i=Yf j at he
    rcases (show i.val < n ∨ (n ≤ i.val ∧ i.val < n+k) ∨ n+k ≤ i.val by omega) with h|⟨h,g⟩|h
    · rw [hX0 i h] at he; exact hne (hLA _) (hYW j) he
    · rw [hX1 i h g] at he
      rcases (show j.val=0 ∨ (0 < j.val ∧ j.val < k) ∨ j.val=k ∨ k < j.val by omega) with h'|⟨h',g'⟩|h'|h'
      · rw [hY0 j h'] at he; exact (hJu _).1 he
      · rw [hY1 j h' g'] at he; exact hJK _ _ he
      · rw [hY2 j h'] at he; exact (hJu _).2 he
      · rw [hY3 j h'] at he; exact hjF _ (he ▸ hR _)
    · rw [hX2 i h] at he; exact hne ha (hYW j) he
  · intro i hi; change G.Adj (Yf ⟨0,by omega⟩) (Xf i)
    rw [hY0 _ rfl]
    by_cases h : i.val < n
    · rw [hX0 i h]; exact hUA _ hu _ (hLA _)
    · rw [hX1 i (by omega) (by omega)]
      have he : i.val-n=0 := by omega
      simpa only [he] using hfirst
  · intro j i hj hj' he
    change G.Adj (Yf j) (Xf i)
    by_cases h : j.val < k
    · rw [hY1 j hj h,hX1 i (by omega) (by omega)]; exact (hmid _ _).symm
    · have hjk : j.val=k := by omega
      rw [hY2 j hjk]; rcases he with hi|hi
      · rw [hX1 i (by omega) (by omega)]
        have id : i.val-n=k-1 := by omega
        simpa only [id] using hlast.symm
      · rw [hX2 i (by omega)]; exact hUA _ hv _ ha
  · intro j hj; change G.Adj (Xf ⟨n+(k+1)-1,by omega⟩) (Yf j)
    rw [hX2 _ (by dsimp; omega),hY3 j (by omega)]
    exact (hUA _ (hF (hR _)) _ ha).symm

private theorem ds1310_padded_red_cycle_upper_corridor {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k n m : ℕ) (hk : 2 ≤ k)
    (A W U S D : Finset V) (hAW : Disjoint A W) (hA : n+1 ≤ A.card) (hU : U ⊆ W)
    (hUc : m+k+2 ≤ U.card) (hUA : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hS : S ⊆ W) (hD : D ⊆ W) (hSc : S.card=k) (hDc : k-1 ≤ D.card)
    (hdis : Disjoint S D) (hpure : Disjoint S U ∨ Disjoint D U)
    (u v x y : V) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hus : u ∉ S) (hvs : v ∉ S) (hud : u ∉ D) (hvd : v ∉ D)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hux : G.Adj u x) (hyv : G.Adj y v)
    (hcut : ∀ s ∈ S, ∀ z ∈ D, G.Adj s z) :
    (even_linked_double_star (k+1) n m).IsContained G := by
  classical
  have hty : Fintype.card ↥S=k := by simpa using hSc
  obtain ⟨e,he0,he1⟩ := ds1310_padded_red_cycle_upper_initial_order hty (⟨0,by omega⟩ : Fin k) ⟨k-1,by omega⟩
    (fun h => by have hh := congrArg Fin.val h; dsimp at hh; omega)
    (⟨x,hx⟩ : ↥S) ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h))
  let J := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hJ (i) : J i ∈ S := (e i).property
  obtain ⟨K,hK⟩ := ds1310_padded_red_cycle_upper_embed_fin D (k-1) hDc
  let T := Finset.univ.map K
  have hT (i) : K i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hTD : T ⊆ D := by intro z hz; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz; exact hK i
  let F := ((U \ S) \ T) \ {u,v}
  have hF : F ⊆ U := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hc : m ≤ F.card := by
    have h1 := Finset.le_card_sdiff S U
    have h2 := Finset.le_card_sdiff T (U \ S)
    have h3 := Finset.le_card_sdiff ({u,v} : Finset V) ((U \ S) \ T)
    have hpair : ({u,v} : Finset V).card ≤ 2 := Finset.card_le_two
    have hcnt : T.card=k-1 := by simp [T]
    change m ≤ ((((U \ S) \ T) \ {u,v}) : Finset V).card
    rcases hpure with hh|hh
    · have eq1 : U \ S=U := Finset.sdiff_eq_self_of_disjoint hh.symm
      rw [eq1] at h2 h3 ⊢; omega
    · have dis : Disjoint (U \ S) T := hh.symm.mono Finset.sdiff_subset hTD
      have eq2 := Finset.sdiff_eq_self_of_disjoint dis
      rw [eq2] at h3 ⊢; omega
  apply ds1310_padded_red_cycle_upper_pure_run G k n m hk A W U hAW hA hU hUA J K u v hu hv huv
    (fun i => hS (hJ i)) (fun i => hD (hK i))
    (fun i j h => Finset.disjoint_left.mp hdis (hJ i) (h ▸ hK j))
    (fun i => ⟨fun he => hus (he ▸ hJ i),fun he => hvs (he ▸ hJ i)⟩)
    (fun i => ⟨fun he => hud (he ▸ hK i),fun he => hvd (he ▸ hK i)⟩)
    (fun i j => hcut _ (hJ i) _ (hK j))
    (by change G.Adj u (e _).val; rw [he0]; exact hux)
    (by change G.Adj (e _).val v; rw [he1]; exact hyv) F hF hc
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (by simp)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2 (hJ i)
  · exact fun i h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (hT i)

private theorem ds1310_padded_red_cycle_upper_select_red {V : Type*} [DecidableEq V] (k : ℕ) (hk : 4 ≤ k) (U : Finset V)
    (Z : Fin (2*k) ↪ V) (hexc : (Finset.univ.map Z \ U).card ≤ k-2) :
    ∃ T : Finset (Fin (2*k)), T.card=k ∧ (∀ i ∈ T, Z (finRotate _ i) ∈ U) ∧
      ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ finRotate _ i ∉ T ∧ finRotate _ j ∉ T := by
  classical
  let R := finRotate (2*k)
  let J := Finset.univ.filter (fun i : Fin (2*k) => Z (R i) ∈ U)
  let K := (Finset.univ : Finset (Fin (2*k))) \ J
  have hc : K.card ≤ k-2 := by
    let f := R.toEmbedding.trans Z
    have hsub : K.map f ⊆ (Finset.univ.map Z \ U) := by
      intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨R i,Finset.mem_univ _,rfl⟩,?_⟩
      exact fun hh => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_map] at hh; omega
  have hcJ : k+2 ≤ J.card := by
    have hh := Finset.le_card_sdiff J (Finset.univ : Finset (Fin (2*k)))
    simp only [Finset.card_univ,Fintype.card_fin] at hh; dsimp [K] at hc; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  let D := ({i,R i,R.symm i} : Finset _)
  have hD : D.card ≤ 3 := by
    have hh := Finset.card_insert_le i ({R i,R.symm i} : Finset _)
    have hp : ({R i,R.symm i} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [D]; omega
  obtain ⟨j,hj,hjd⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < J.card by omega)
  have hij : i ≠ j := fun he => hjd (by simp [D,he])
  have hjr : j ≠ R i := fun he => hjd (by simp [D,he])
  have hir : i ≠ R j := by
    intro he; apply hjd
    have hh : j=R.symm i := R.eq_symm_apply.mpr he.symm
    simp [D,hh]
  have hfix (q : Fin (2*k)) : q ≠ R q := by
    intro he
    have hh := congrArg Fin.val he
    change q.val=(finRotate _ q).val at hh
    rw [ds1310_padded_red_cycle_upper_rot_val (by omega)] at hh; split at hh <;> omega
  let L := J \ {R i,R j}
  have hL : k ≤ L.card := by
    have hh := Finset.le_card_sdiff ({R i,R j} : Finset _) J
    have hp : ({R i,R j} : Finset _).card ≤ 2 := Finset.card_le_two
    dsimp [L]; omega
  have hSL : ({i,j} : Finset _) ⊆ L := by
    intro q hq; rcases Finset.mem_insert.mp hq with hqi|hq
    · subst q; exact Finset.mem_sdiff.mpr ⟨hi,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hfix i,hir⟩⟩
    · have hqj := Finset.mem_singleton.mp hq; subst q
      exact Finset.mem_sdiff.mpr ⟨hj,by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hjr,hfix j⟩⟩
  obtain ⟨T,hST,hTL,hTc⟩ := Finset.exists_subsuperset_card_eq hSL (le_trans Finset.card_le_two (by omega : 2 ≤ k)) hL
  exact ⟨T,hTc,fun q hq => (Finset.mem_filter.mp (Finset.sdiff_subset (hTL hq))).2,
    i,hST (by simp),j,hST (by simp),hij,fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_self _ _),
    fun h => (Finset.mem_sdiff.mp (hTL h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem even_linked_double_star_padded_red_cycle_upper {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k n m : ℕ) (hk : 4 ≤ k) (hm : 1 ≤ m)
    (r b : V) (A W U : Finset V) (hAW : Disjoint A W)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hA : n+1 ≤ A.card) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 3*k+2*m-1 ≤ W.card) (hU : U ⊆ W) (hUc : m+k+2 ≤ U.card)
    (hUr : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hUb : ∀ z ∈ W, z ∉ U → ∃ a ∈ A, Gᶜ.Adj z a)
    (Z : Fin (2*k) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcyc : ∀ i, G.Adj (Z i) (Z (finRotate _ i)))
    (hexc : (Finset.univ.map Z \ U).card ≤ k-2)
    (hrest : k ≤ ((W \ U) \ Finset.univ.map Z).card) :
    (even_linked_double_star (k+1) n m).IsContained G ∨ (even_linked_double_star (k+1) n m).IsContained Gᶜ := by
  classical
  by_contra hneg
  have hav := not_or.mp hneg
  let C := Finset.univ.map Z
  let B := (W \ U) \ C
  let D := W \ C
  have hC : C.card=2*k := by simp [C]
  have hBW : B ⊆ W := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hBU : Disjoint B U := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 h'
  have hZm (i) : Z i ∈ C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨I,hIc,hpure,i,hi,j,hj,hij,hi',hj'⟩ := ds1310_padded_red_cycle_upper_select_red k hk U Z hexc
  let S := I.map Z
  have hSC : S ⊆ C := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hSc : S.card=k := by simp [S,hIc]
  have hSD : Disjoint S D := Finset.disjoint_sdiff.mono_left hSC
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hcap (x) (hx : x ∈ S) : (D.filter (fun v => ¬Gᶜ.Adj x v)).card ≤ m-1 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
    apply ds1310_padded_red_cycle_upper_sparse_flip G Gᶜ (Z t) D (fun h => (Finset.mem_sdiff.mp h).2 (hZm t))
      (fun z hn => by simp [SimpleGraph.compl_adj,hn])
    by_contra! hlarge
    obtain ⟨P,hP,hpath,hfirst,hlast⟩ := ds1310_padded_red_cycle_upper_long_arc G (2*k) (by omega) Z hcyc t
    have hPC (z) : P z ∈ C := by obtain ⟨j,hj⟩ := hP z; exact hj ▸ hZm j
    apply hav.1
    apply ds1310_padded_red_cycle_upper_attach G k n m (by omega) A W r a hrA hrW ha hAW hA hr P (fun z => hZ (hPC z)) hpath
      (by rw [hfirst]; exact (hUr _ (hpure t ht) a ha).symm) D Finset.sdiff_subset
      (fun z h => (Finset.mem_sdiff.mp h).2 (hPC z))
    rw [hlast]; exact hlarge
  have hDc : k+2*m-1 ≤ D.card := by
    have hh := Finset.le_card_sdiff C W; dsimp [D]; omega
  have hno := even_linked_double_star_dense_neighbors_pure Gᶜ k n m (by omega) hm b A W S D
    hbA hbW hAW hA hb (hSC.trans hZ) Finset.sdiff_subset hSD hSc hDc hcap hav.2
  have hcut (v) (hv : v ∈ S) (w) (hw : w ∈ B) : G.Adj v w := by
    have hwd : w ∈ D := Finset.mem_sdiff.mpr ⟨hBW hw,(Finset.mem_sdiff.mp hw).2⟩
    obtain ⟨a,ha,hwa⟩ := hUb w (hBW hw) ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2)
    by_contra hh
    exact hno v hv w hwd ⟨fun he => Finset.disjoint_left.mp hSD hv (he ▸ hwd),hh⟩ a ha hwa
  let u := Z (finRotate (2*k) i)
  let v := Z (finRotate (2*k) j)
  have hu := hpure i hi
  have hv := hpure j hj
  have hus : u ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hi' (Z.injective he ▸ hq)
  have hvs : v ∉ S := by
    intro h; obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    exact hj' (Z.injective he ▸ hq)
  apply hav.1
  exact ds1310_padded_red_cycle_upper_corridor G k n m (by omega) A W U S B hAW hA hU hUc hUr (hSC.trans hZ) hBW hSc
    (Nat.le_trans (Nat.sub_le k 1) hrest) (Finset.disjoint_sdiff.mono_left hSC) (Or.inr hBU)
    u v (Z i) (Z j) hu hv (fun h => hij ((finRotate _).injective (Z.injective h)))
    hus hvs (fun h => Finset.disjoint_left.mp hBU h hu) (fun h => Finset.disjoint_left.mp hBU h hv)
    (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    (fun h => hij (Z.injective h)) (hcyc i).symm (hcyc j) hcut
