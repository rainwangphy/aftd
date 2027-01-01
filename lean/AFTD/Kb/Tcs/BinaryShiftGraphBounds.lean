import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# binary_shift_graph_bounds

Topic: graphs   Node: 777ccb158e08

Provenance: helper lemma. OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Standard shift graphs used for the construction. Routing background at https://fanchung.ucsd.edu/mypaps/fanpap/78index.pdf.

For every positive integer d, the simple undirected graph on length d binary words joining distinct words when one is obtained from the other by dropping the first bit and appending one bit has order 2 to the d, is connected, has maximum degree at most four and at most twice as many edges as vertices.
-/

namespace BinaryShift

abbrev Word (d : ℕ) := Fin d → Fin 2

variable {d : ℕ}

def step (x : Word d) (b : Fin 2) : Word d :=
  fun i => if h : i.val + 1 < d then x ⟨i.val + 1, h⟩ else b

def prestep (x : Word d) (b : Fin 2) : Word d :=
  fun i => if i.val = 0 then b else x ⟨i.val - 1, by omega⟩

def firstBit (x : Word d) : Fin 2 :=
  if hd : 0 < d then x ⟨0,hd⟩ else 0

theorem prestep_step (x : Word d) (b : Fin 2) :
    prestep (step x b) (firstBit x) = x := by
  funext i
  by_cases hi : i.val = 0
  · rw [prestep, if_pos hi, firstBit, dif_pos (show 0<d by omega)]
    exact congrArg x (Fin.ext hi.symm)
  have hs : i.val - 1 + 1 < d := by omega
  simp only [prestep, if_neg hi, step, dif_pos hs]
  exact congrArg x (Fin.ext (Nat.sub_add_cancel (show 1 ≤ i.val by omega)))

def graph (d : ℕ) : SimpleGraph (Word d) where
  Adj x y := x ≠ y ∧ ((∃ b, step x b = y) ∨ (∃ b, step y b = x))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableAdj (d : ℕ) : DecidableRel (graph d).Adj :=
  fun x y => inferInstanceAs
    (Decidable (x ≠ y ∧ ((∃ b, step x b = y) ∨ (∃ b, step y b = x))))

theorem card_word (d : ℕ) : Fintype.card (Word d) = 2^d := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin]

theorem step_adj (x : Word d) (b : Fin 2) :
    x = step x b ∨ (graph d).Adj x (step x b) := by
  by_cases h : x = step x b
  · exact .inl h
  exact .inr ⟨h, .inl ⟨b,rfl⟩⟩

theorem reachable_step (x : Word d) (b : Fin 2) :
    (graph d).Reachable x (step x b) := by
  rcases step_adj x b with eq | adj
  · rw [← eq]
  exact adj.reachable

theorem degree_le (x : Word d) : (graph d).degree x ≤ 4 := by
  let A := Finset.univ.image (step x)
  let B := Finset.univ.image (prestep x)
  have sub : (graph d).neighborFinset x ⊆ A ∪ B := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    apply Finset.mem_union.mpr
    rcases hy with ⟨_, ⟨b,h⟩ | ⟨b,h⟩⟩
    · exact .inl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
    · have e : prestep x (firstBit y) = y := by rw [← h, prestep_step]
      exact .inr (Finset.mem_image.mpr ⟨firstBit y, Finset.mem_univ _, e⟩)
  have size (f : Fin 2 → Word d) : (Finset.univ.image f).card ≤ 2 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le A B).trans
    (Nat.add_le_add (size (step x)) (size (prestep x))))

theorem edges_le (d : ℕ) : (graph d).edgeFinset.card ≤ 2 * 2^d := by
  have bound : 2 * (graph d).edgeFinset.card ≤ 2 * (2 * 2^d) := by
    calc
      _ = ∑ x : Word d, (graph d).degree x := (graph d).sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _x : Word d, 4 := Finset.sum_le_sum (fun x _ => degree_le x)
      _ = 2 * (2 * 2^d) := by
        rw [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
        ring
  omega

theorem cover (S : Finset (Word d)) :
    ∃ D : Finset (Word d), D.card ≤ 5 * S.card ∧
      ∀ v ∈ S, ∀ z, v=z ∨ (graph d).Adj v z → z∈D := by
  let B (v : Word d) := insert v ((graph d).neighborFinset v)
  refine ⟨S.biUnion B, ?_, ?_⟩
  · rw [Nat.mul_comm 5]
    apply Finset.card_biUnion_le_card_mul
    intro v _
    refine (Finset.card_insert_le v ((graph d).neighborFinset v)).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (degree_le v) 1
  intro v hv z hz
  refine Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_insert.mpr ?_⟩
  rcases hz with eq | adj
  · exact .inl eq.symm
  exact .inr ((SimpleGraph.mem_neighborFinset _ _ _).mpr adj)

end BinaryShift

namespace BinaryShift

variable {d : ℕ}
set_option maxHeartbeats 1000000

/-- After r shifts the suffix of x is followed by the first r letters of y. -/
def mix (x y : Word d) (r : ℕ) : Word d := fun i =>
  if hr : r ≤ d then
    if h : i.val + r < d then x ⟨i.val + r,h⟩ else y ⟨i.val + r - d,by omega⟩
  else y i

theorem mix_at (x y : Word d) {r : ℕ} (hr : r ≤ d) (i : Fin d) :
    mix x y r i =
      if h : i.val + r < d then x ⟨i.val + r,h⟩ else y ⟨i.val + r - d,by omega⟩ := by
  rw [mix, dif_pos hr]

theorem mix_zero (x y : Word d) : mix x y 0 = x := by
  funext i
  rw [mix_at x y (Nat.zero_le d) i, dif_pos (show i.val + 0 < d from i.isLt)]
  rfl

theorem mix_last (x y : Word d) : mix x y d = y := by
  funext i
  rw [mix_at x y le_rfl i, dif_neg (show ¬i.val + d < d by omega)]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel i.val d))

theorem mix_succ (x y : Word d) {r : ℕ} (hr : r < d) :
    mix x y (r+1) = step (mix x y r) (y ⟨r,hr⟩) := by
  funext i
  have hr' : r+1 ≤ d := hr
  by_cases h : i.val + 1 < d
  · rw [step, dif_pos h]
    let j : Fin d := ⟨i.val + 1,h⟩
    change mix x y (r+1) i = mix x y r j
    have e : i.val + (r+1) = j.val + r := by dsimp [j]; omega
    rw [mix_at x y hr' i, mix_at x y hr.le j]
    by_cases s : i.val + (r+1) < d
    · rw [dif_pos s, dif_pos (show j.val + r < d by omega)]
      exact congrArg x (Fin.ext e)
    rw [dif_neg s, dif_neg (show ¬j.val + r < d by omega)]
    exact congrArg y (Fin.ext (congrArg (fun n => n - d) e))
  rw [step, dif_neg h, mix_at x y hr' i, dif_neg (show ¬i.val + (r+1) < d by omega)]
  exact congrArg y (Fin.ext (show i.val + (r+1) - d = r by omega))

theorem connected (_hd : 0 < d) : (graph d).Connected := by
  let _ : Nonempty (Word d) := ⟨fun _ => 0⟩
  refine ⟨?_⟩
  intro x y
  have reach (r : ℕ) (hr : r ≤ d) : (graph d).Reachable x (mix x y r) := by
    induction r with
    | zero => rw [mix_zero]
    | succ r ih =>
      have lt : r < d := hr
      rw [mix_succ x y lt]
      exact (ih lt.le).trans (reachable_step _ _)
  simpa only [mix_last] using reach d le_rfl

/-- The route with endpoints exchanged keeps precisely the letters lost by the first route. -/
theorem recover (x y : Word d) {r : ℕ} (hr : r ≤ d) :
    mix (mix y x r) (mix x y r) (d-r) = x := by
  funext i
  rw [mix_at _ _ (Nat.sub_le d r) i]
  by_cases h : i.val + (d-r) < d
  · rw [dif_pos h]
    let j : Fin d := ⟨i.val + (d-r),h⟩
    have e : j.val + r = i.val + d := by dsimp [j]; omega
    change mix y x r j = x i
    rw [mix_at y x hr j, dif_neg (show ¬j.val + r < d by omega)]
    exact congrArg x (Fin.ext (show j.val + r - d = i.val by omega))
  rw [dif_neg h]
  let j : Fin d := ⟨i.val + (d-r) - d,by omega⟩
  have e : j.val + r = i.val := by dsimp [j]; omega
  change mix x y r j = x i
  rw [mix_at x y hr j, dif_pos (show j.val + r < d by omega)]
  exact congrArg x (Fin.ext e)

theorem crossing {A B : Finset (Word d)} (hd : Disjoint A B)
    (he : ∀ x∈A, ∀ y∈B, ¬(graph d).Adj x y)
    {x y : Word d} (hx : x∈A) (hy : y∈B) :
    ∃ r, 0 < r ∧ r < d ∧ mix x y r ∉ A ∪ B := by
  by_contra miss
  have stay (r : ℕ) (hr : r ≤ d) : mix x y r ∈ A := by
    induction r with
    | zero => rwa [mix_zero]
    | succ r ih =>
      have lt : r < d := hr
      have ha := ih lt.le
      have inside : mix x y (r+1) ∈ A ∪ B := by
        rcases lt_or_eq_of_le hr with small|eq
        · exact Classical.byContradiction fun out => miss ⟨r+1,by omega,small,out⟩
        rw [show r+1 = d from eq,mix_last]
        exact Finset.mem_union.mpr (.inr hy)
      refine (Finset.mem_union.mp inside).resolve_right ?_
      rw [mix_succ x y lt]
      intro hb
      rcases step_adj (mix x y r) (y ⟨r,lt⟩) with eq|adj
      · exact Finset.disjoint_left.mp hd ha (eq.symm ▸ hb)
      exact he _ ha _ hb adj
  have h := stay d le_rfl
  rw [mix_last] at h
  exact Finset.disjoint_left.mp hd h hy

theorem cut_both (d : ℕ) (A B : Finset (Word d)) (hd : Disjoint A B)
    (he : ∀ x∈A, ∀ y∈B, ¬(graph d).Adj x y) :
    2 * (A.card * B.card) ≤ (d-1) * 2^d * (2^d - (A.card + B.card)) := by
  let C := Finset.univ \ (A ∪ B)
  let D := Finset.range (d-1) ×ˢ ((Finset.univ : Finset (Word d)) ×ˢ C)
  let decode : ℕ × Word d × Word d → Word d × Word d := fun t =>
    (mix t.2.1 t.2.2 (d-(t.1+1)), mix t.2.2 t.2.1 (d-(t.1+1)))
  have cover (X Y : Finset (Word d)) (eq : X ∪ Y = A ∪ B)
      (dis : Disjoint X Y) (sep : ∀ x∈X, ∀ y∈Y, ¬(graph d).Adj x y) :
      X ×ˢ Y ⊆ D.image decode := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨r,lo,hi,out⟩ := crossing dis sep hx hy
    rw [eq] at out
    have hc : mix x y r ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩
    have hrange : r-1 ∈ Finset.range (d-1) := Finset.mem_range.mpr (by omega)
    refine Finset.mem_image.mpr ⟨(r-1,mix y x r,mix x y r),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨hrange,Finset.mem_product.mpr ⟨Finset.mem_univ _,hc⟩⟩
    change (mix (mix y x r) (mix x y r) (d-(r-1+1)),
      mix (mix x y r) (mix y x r) (d-(r-1+1))) = (x,y)
    rw [show r-1+1=r by omega,recover x y hi.le,recover y x hi.le]
  have sub : (A ×ˢ B) ∪ (B ×ˢ A) ⊆ D.image decode := by
    apply Finset.union_subset
    · exact cover A B rfl hd he
    exact cover B A (Finset.union_comm _ _) hd.symm
      (fun x hx y hy adj => he y hy x hx adj.symm)
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    exact Finset.disjoint_left.mpr fun _ hp hq =>
      Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
  calc
    2 * (A.card * B.card) = ((A ×ˢ B) ∪ (B ×ˢ A)).card := by
      rw [Finset.card_union_of_disjoint dis,Finset.card_product,Finset.card_product,
        Nat.mul_comm B.card A.card,two_mul]
    _ ≤ D.card := (Finset.card_le_card sub).trans Finset.card_image_le
    _ = (d-1) * 2^d * (2^d - (A.card + B.card)) := by
      dsimp only [D,C]
      rw [Finset.card_product,Finset.card_product,Finset.card_range,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hd,
        Finset.card_univ,card_word,Nat.mul_assoc]

end BinaryShift

theorem binary_shift_graph_bounds (d : ℕ) (hd : 0 < d) :
    Fintype.card (BinaryShift.Word d) = 2^d ∧
    (BinaryShift.graph d).Connected ∧ (∀ x, (BinaryShift.graph d).degree x ≤ 4) ∧
    (BinaryShift.graph d).edgeFinset.card ≤ 2 * 2^d := by
  exact ⟨BinaryShift.card_word d,BinaryShift.connected hd,BinaryShift.degree_le,BinaryShift.edges_le d⟩
