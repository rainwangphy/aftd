import AFTD.Prelude

/-!
# half_bundle_price_quarter_pair_rounding

Topic: fair_division   Node: 020a0df40ce5

Provenance: helper lemma. OP-4146. Helper for the lower range in the two-exception price problem. The search in 85809 and 85817 led to the finite table of 85836.

Consider any nonnegative integer matrix on finite row and column sets with row sums four and column sums three. Suppose each nonempty subset of its positive positions has a position unique in its row or column within that subset. There exist six nonnegative integer matrices with sums over the six matrices equal to nine times the original entries, each with row sums six, exactly two positive positions per row, and column sums at most five.
-/

noncomputable section
namespace HalfQuarter
open Finset
set_option maxHeartbeats 1600000

variable {I G Z : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def ExtendsOn {J Z : Type} (x : J → ℕ) (R C : ℕ → Set (Set Z))
    (P : (J → Z) → Prop) : Prop :=
  (∀ (u : J → Set Z), (∀ j, 0 < x j → u j ∈ C (x j)) →
    ∃ z, P z ∧ ∀ j, 0 < x j → z j ∈ u j) ∧
  ∀ a, 0 < x a → ∀ (u : J → Set Z), (∀ j, j ≠ a → 0 < x j → u j ∈ C (x j)) →
    ∃ v ∈ R (x a), ∀ w ∈ v, ∃ z, P z ∧ z a = w ∧ ∀ j, j ≠ a → 0 < x j → z j ∈ u j

lemma combine (x : I → G → ℕ)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e))
    (R C : ℕ → Set (Set Z)) (P : I → (G → Z) → Prop) (Q : G → (I → Z) → Prop)
    (hr : ∀ i, ExtendsOn (x i) R C (P i)) (hc : ∀ j, ExtendsOn (fun i => x i j) C R (Q j))
    [Nonempty Z] :
    ∃ (U : I → G → Z) (V : G → I → Z), (∀ i, P i (U i)) ∧ (∀ j, Q j (V j)) ∧
      ∀ i j, 0 < x i j → U i j = V j i := by
  classical
  -- The two arrays carry messages only across the cut between the active
  -- vertices A, B and the vertices already removed. The latter stay free
  -- until their deletion is undone.
  have solve : ∀ m : ℕ, ∀ (A : Finset I) (B : Finset G), A.card + B.card = m →
      ∀ (r c : I → G → Set Z),
      (∀ i, i ∉ A → ∀ j ∈ B, 0 < x i j → r i j ∈ R (x i j)) →
      (∀ i ∈ A, ∀ j, j ∉ B → 0 < x i j → c i j ∈ C (x i j)) →
      ∃ (U : I → G → Z) (V : G → I → Z),
        (∀ i ∈ A, P i (U i)) ∧ (∀ j ∈ B, Q j (V j)) ∧
        (∀ i ∈ A, ∀ j ∈ B, 0 < x i j → U i j = V j i) ∧
        (∀ i, i ∉ A → ∀ j ∈ B, 0 < x i j → V j i ∈ r i j) ∧
        (∀ i ∈ A, ∀ j, j ∉ B → 0 < x i j → U i j ∈ c i j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A B size r c row col
      let E := (A ×ˢ B).filter fun z => 0 < x z.1 z.2
      have edge {i : I} {j : G} (hi : i ∈ A) (hj : j ∈ B) (h : 0 < x i j) :
          (i,j) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h⟩
      by_cases active : E.Nonempty
      · obtain ⟨⟨i,j⟩,he,leaf⟩ := peel E active (fun _ h => (mem_filter.mp h).2)
        obtain ⟨hm,hx⟩ := mem_filter.mp he
        obtain ⟨hi,hj⟩ := mem_product.mp hm
        change 0 < x i j at hx
        rcases leaf with line|line
        · have unique (b : G) (hb : b ∈ B) (h : 0 < x i b) : b = j :=
            congrArg Prod.snd (line (i,b) (edge hi hb h) rfl)
          obtain ⟨v,hv,liftRow⟩ := (hr i).2 j hx (c i) (by
            intro b ne h
            exact col i hi b (fun hb => ne (unique b hb h)) h)
          let r' (a : I) (b : G) := if a = i then v else r a b
          have row' : ∀ a, a ∉ A.erase i → ∀ b ∈ B, 0 < x a b → r' a b ∈ R (x a b) := by
            intro a ha b hb h
            by_cases ai : a = i
            · subst a
              have bj := unique b hb h
              subst b
              simpa only [r',if_pos rfl] using hv
            have out : a ∉ A := fun ha' => ha (mem_erase.mpr ⟨ai,ha'⟩)
            simpa only [r',if_neg ai] using row a out b hb h
          have lt : (A.erase i).card + B.card < m := by
            rw [card_erase_of_mem hi]
            have ca : 0 < A.card := card_pos.mpr ⟨i,hi⟩
            omega
          obtain ⟨U,V,pu,qv,eq,rv,cu⟩ :=
            ih _ lt (A.erase i) B rfl r' c row' (fun a ha => col a (mem_of_mem_erase ha))
          have inside : V j i ∈ v := by
            simpa only [r',if_pos rfl] using rv i (notMem_erase _ _) j hj hx
          obtain ⟨z,hz,ze,zc⟩ := liftRow (V j i) inside
          refine ⟨Function.update U i z,V,?_,qv,?_,?_,?_⟩
          · intro a ha
            by_cases ai : a = i
            · subst a
              simpa only [Function.update_self] using hz
            rw [Function.update_of_ne ai]
            exact pu a (mem_erase.mpr ⟨ai,ha⟩)
          · intro a ha b hb h
            by_cases ai : a = i
            · subst a
              have bj := unique b hb h
              subst b
              simpa only [Function.update_self] using ze
            rw [Function.update_of_ne ai]
            exact eq a (mem_erase.mpr ⟨ai,ha⟩) b hb h
          · intro a ha b hb h
            have ai : a ≠ i := by rintro rfl; exact ha hi
            have out : a ∉ A.erase i := fun ha' => ha (mem_of_mem_erase ha')
            simpa only [r',if_neg ai] using rv a out b hb h
          · intro a ha b hb h
            by_cases ai : a = i
            · subst a
              have bj : b ≠ j := by rintro rfl; exact hb hj
              simpa only [Function.update_self] using zc b bj h
            rw [Function.update_of_ne ai]
            exact cu a (mem_erase.mpr ⟨ai,ha⟩) b hb h
        · have unique (a : I) (ha : a ∈ A) (h : 0 < x a j) : a = i :=
            congrArg Prod.fst (line (a,j) (edge ha hj h) rfl)
          obtain ⟨v,hv,liftCol⟩ := (hc j).2 i hx (fun a => r a j) (by
            intro a ne h
            exact row a (fun ha => ne (unique a ha h)) j hj h)
          let c' (a : I) (b : G) := if b = j then v else c a b
          have col' : ∀ a ∈ A, ∀ b, b ∉ B.erase j → 0 < x a b → c' a b ∈ C (x a b) := by
            intro a ha b hb h
            by_cases bj : b = j
            · subst b
              have ai := unique a ha h
              subst a
              simpa only [c',if_pos rfl] using hv
            have out : b ∉ B := fun hb' => hb (mem_erase.mpr ⟨bj,hb'⟩)
            simpa only [c',if_neg bj] using col a ha b out h
          have lt : A.card + (B.erase j).card < m := by
            rw [card_erase_of_mem hj]
            have cb : 0 < B.card := card_pos.mpr ⟨j,hj⟩
            omega
          obtain ⟨U,V,pu,qv,eq,rv,cu⟩ :=
            ih _ lt A (B.erase j) rfl r c'
              (fun a ha b hb => row a ha b (mem_of_mem_erase hb)) col'
          have inside : U i j ∈ v := by
            simpa only [c',if_pos rfl] using cu i hi j (notMem_erase _ _) hx
          obtain ⟨z,hz,ze,zr⟩ := liftCol (U i j) inside
          refine ⟨U,Function.update V j z,pu,?_,?_,?_,?_⟩
          · intro b hb
            by_cases bj : b = j
            · subst b
              simpa only [Function.update_self] using hz
            rw [Function.update_of_ne bj]
            exact qv b (mem_erase.mpr ⟨bj,hb⟩)
          · intro a ha b hb h
            by_cases bj : b = j
            · subst b
              have ai := unique a ha h
              subst a
              simpa only [Function.update_self] using ze.symm
            rw [Function.update_of_ne bj]
            exact eq a ha b (mem_erase.mpr ⟨bj,hb⟩) h
          · intro a ha b hb h
            by_cases bj : b = j
            · subst b
              have ai : a ≠ i := by rintro rfl; exact ha hi
              simpa only [Function.update_self] using zr a ai h
            rw [Function.update_of_ne bj]
            exact rv a ha b (mem_erase.mpr ⟨bj,hb⟩) h
          · intro a ha b hb h
            have bj : b ≠ j := by rintro rfl; exact hb hj
            have out : b ∉ B.erase j := fun hb' => hb (mem_of_mem_erase hb')
            simpa only [c',if_neg bj] using cu a ha b out h
      · -- With no active edges all remaining choices are independent.
        have rows (i : I) : ∃ z, i ∈ A →
            P i z ∧ ∀ j, 0 < x i j → z j ∈ c i j := by
          by_cases hi : i ∈ A
          · obtain ⟨z,hz⟩ := (hr i).1 (c i) (fun j h =>
              col i hi j (fun hj => active ⟨_,edge hi hj h⟩) h)
            exact ⟨z,fun _ => hz⟩
          exact ⟨fun _ => Classical.arbitrary Z,fun h => (hi h).elim⟩
        have cols (j : G) : ∃ z, j ∈ B →
            Q j z ∧ ∀ i, 0 < x i j → z i ∈ r i j := by
          by_cases hj : j ∈ B
          · obtain ⟨z,hz⟩ := (hc j).1 (fun i => r i j) (fun i h =>
              row i (fun hi => active ⟨_,edge hi hj h⟩) j hj h)
            exact ⟨z,fun _ => hz⟩
          exact ⟨fun _ => Classical.arbitrary Z,fun h => (hj h).elim⟩
        choose U hu using rows
        choose V hv using cols
        exact ⟨U,V,fun i hi => (hu i hi).1,fun j hj => (hv j hj).1,
          fun _ hi _ hj h => (active ⟨_,edge hi hj h⟩).elim,
          fun i _ j hj h => (hv j hj).2 i h,
          fun i hi j _ h => (hu i hi).2 j h⟩
  obtain ⟨U,V,pu,qv,eq,_,_⟩ := solve _ univ univ rfl
    (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ h => (h (mem_univ _)).elim)
    (fun _ _ _ h => (h (mem_univ _)).elim)
  exact ⟨U,V,fun i => pu i (mem_univ i),fun j => qv j (mem_univ j),
    fun i j => eq i (mem_univ i) j (mem_univ j)⟩
end HalfQuarter
end
namespace HalfQuarter
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def Fits {J : Type} [Fintype J] (row : Bool) (x : J → ℕ) (z : J → List ℕ) : Prop :=
  ∃ Y : J → Fin 6 → ℕ,
    (∀ j, (∑ t, Y j t) = 9 * x j) ∧
    (∀ j, 0 < x j → (List.ofFn (Y j)).Perm (z j)) ∧
    ∀ t, if row then (∑ j, Y j t) = 6 ∧ (∑ j, if 0 < Y j t then 1 else 0 : ℕ) = 2
      else (∑ j, Y j t) ≤ 5

abbrev Tag := ℕ × List (List ℕ)

def r10 : Tag := (1, [[1, 1, 1, 2, 2, 2]])
def r11 : Tag := (1, [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]])
def r12 : Tag := (1, [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]])
def r13 : Tag := (1, [[0, 0, 0, 3, 3, 3], [0, 0, 2, 2, 2, 3]])
def r20 : Tag := (2, [[0, 0, 4, 4, 5, 5], [0, 1, 2, 5, 5, 5], [1, 2, 3, 4, 4, 4]])
def r21 : Tag := (2, [[0, 0, 4, 4, 5, 5], [0, 3, 3, 4, 4, 4], [1, 2, 3, 3, 4, 5]])
def r22 : Tag := (2, [[0, 0, 4, 4, 5, 5], [0, 3, 3, 3, 4, 5], [3, 3, 3, 3, 3, 3]])
def r23 : Tag := (2, [[2, 2, 2, 4, 4, 4]])
def r30 : Tag := (3, [[4, 4, 4, 5, 5, 5]])
def c10 : Tag := (1, [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]])
def c11 : Tag := (1, [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]])
def c20 : Tag := (2, [[0, 3, 3, 4, 4, 4], [1, 2, 3, 4, 4, 4], [2, 2, 2, 4, 4, 4], [3, 3, 3, 3, 3, 3]])
def c21 : Tag := (2, [[0, 0, 4, 4, 5, 5], [0, 1, 2, 5, 5, 5], [2, 2, 2, 4, 4, 4]])
def c22 : Tag := (2, [[0, 1, 2, 5, 5, 5], [0, 3, 3, 3, 4, 5], [1, 2, 3, 3, 4, 5], [2, 2, 2, 4, 4, 4]])
def c30 : Tag := (3, [[4, 4, 4, 5, 5, 5]])
def pool (r : Bool) : List Tag :=
  if r then [r10, r11, r12, r13, r20, r21, r22, r23, r30] else [c10, c11, c20, c21, c22, c30]

def msg (r : Bool) (k : ℕ) : Set (Set (List ℕ)) :=
  {u | ∃ v : Tag, v ∈ pool r ∧ v.1 = k ∧ u = {w | w ∈ v.2}}
def picks (s : List ℕ) (t : Fin 6) := s[t.val]?.getD 0
def serves (a : Tag) (z y : List ℕ) :=
  z ∈ a.2 ∧ (List.ofFn (picks y)).Perm z ∧ (∑ t, picks y t) = 9 * a.1
def loads (r : Bool) (y : List ℕ) (f : Fin 6 → ℕ) (g : Fin 6 → ℕ) :=
  ∀ t, if r then picks y t + f t = 6 ∧ (if 0 < picks y t then 1 else 0) + g t = 2
    else picks y t + f t ≤ 5

lemma overlap (r : Bool) {k : ℕ} {u v : Set (List ℕ)} (hu : u ∈ msg r k)
    (hv : v ∈ msg (!r) k) : ∃ z, z ∈ u ∧ z ∈ v := by
  have aux : ∀ a ∈ pool true, ∀ b ∈ pool false, a.1 = b.1 → ∃ z ∈ a.2, z ∈ b.2 := by
    decide +kernel
  obtain ⟨a,ha,ea,rfl⟩ := hu
  obtain ⟨b,hb,eb,rfl⟩ := hv
  cases r
  · obtain ⟨z,u,v⟩ := aux b hb a ha (eb.trans ea.symm)
    exact ⟨z,v,u⟩
  · exact aux a ha b hb (ea.trans eb.symm)

def menus (r : Bool) : ℕ → ℕ → List (List Tag)
  | 0, s => if s = 0 then [[]] else []
  | n+1, s => if s = 0 then [[]] else (pool (!r)).flatMap fun v =>
      if v.1 ≤ s then (menus r n (s-v.1)).map (v :: ·) else []

lemma mem_menus (r : Bool) (L : List Tag) (n s : ℕ) (hs : s ≤ n)
    (hL : ∀ a ∈ L, a ∈ pool (!r)) (h : (L.map Prod.fst).sum = s) : L ∈ menus r n s := by
  induction L generalizing n s with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at h
    subst s
    cases n <;> simp [menus]
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have pos : ∀ v ∈ pool (!r), 0 < v.1 := by cases r <;> decide
    have hp := pos a ha
    simp only [List.map_cons,List.sum_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [menus, if_neg (show s ≠ 0 by omega), List.mem_flatMap]
      refine ⟨a,ha,?_⟩
      rw [if_pos (show a.1 ≤ s by omega), List.mem_map]
      exact ⟨L,ih n (s-a.1) (by omega) (fun b hb => hL b (List.mem_cons_of_mem _ hb))
        (by omega),rfl⟩

def ready (r : Bool) (k : ℕ) (L : List Tag) : Prop :=
  ∃ v ∈ pool r, v.1 = k ∧ ∀ w ∈ v.2, ∃ (y : List ℕ) (Z Y : Fin L.length → List ℕ),
    serves v w y ∧ (∀ b, serves (L.get b) (Z b) (Y b)) ∧
    loads r y (fun t => ∑ b, picks (Y b) t)
      (fun t => ∑ b, if 0 < picks (Y b) t then 1 else 0)

lemma tick0 : ready true 1 [c10, c10, c10] := by
  refine ⟨r10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[0, 0, 5, 0, 0, 4], [0, 5, 0, 0, 4, 0], [5, 0, 0, 4, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick1 : ready true 1 [c10, c10, c11] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5], [1, 1, 1, 2, 2, 2]], ![[0, 0, 4, 5, 0, 0], [4, 5, 0, 0, 0, 0], [2, 1, 2, 1, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[0, 0, 5, 4, 0, 0], [4, 5, 0, 0, 0, 0], [2, 1, 0, 0, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick2 : ready true 1 [c10, c11, c10] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [1, 1, 1, 2, 2, 2], [0, 0, 0, 0, 4, 5]], ![[0, 0, 4, 5, 0, 0], [1, 2, 2, 1, 2, 1], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 5, 4, 0, 0], [1, 2, 0, 0, 3, 3], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick3 : ready true 1 [c10, c11, c11] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 0, 4, 5, 0, 0], [3, 3, 0, 0, 2, 1], [3, 3, 2, 1, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 4, 5, 0, 0, 0], [3, 0, 0, 0, 3, 3], [3, 2, 1, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick4 : ready true 1 [c10, c20] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 2, 2, 2, 3], [1, 2, 3, 4, 4, 4]], ![[2, 2, 2, 3, 0, 0], [4, 4, 4, 3, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 3, 3, 4, 4, 4]], ![[2, 2, 2, 0, 0, 3], [4, 4, 4, 3, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick5 : ready true 1 [c10, c21] := by
  refine ⟨r10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 0, 4, 5], [0, 0, 4, 4, 5, 5]], ![[0, 0, 5, 0, 0, 4], [5, 5, 0, 4, 4, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick6 : ready true 1 [c10, c22] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 1, 1, 1, 2, 4], [0, 1, 2, 5, 5, 5]], ![[1, 1, 1, 4, 2, 0], [5, 5, 5, 2, 0, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 0, 4, 5], [1, 2, 3, 3, 4, 5]], ![[4, 5, 0, 0, 0, 0], [2, 1, 5, 4, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick7 : ready true 1 [c11, c10, c10] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[1, 1, 2, 2, 2, 1], [0, 5, 0, 4, 0, 0], [5, 0, 4, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[1, 2, 0, 0, 3, 3], [0, 0, 5, 4, 0, 0], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick8 : ready true 1 [c11, c10, c11] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[0, 0, 3, 3, 2, 1], [4, 5, 0, 0, 0, 0], [2, 1, 3, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[0, 0, 3, 0, 3, 3], [4, 5, 0, 0, 0, 0], [2, 1, 3, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick9 : ready true 1 [c11, c11, c10] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 1, 2, 3, 3], [0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 3, 3, 2, 1], [1, 2, 3, 3, 0, 0], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 3, 0, 3, 3], [1, 2, 3, 3, 0, 0], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick10 : ready true 1 [c11, c11, c11] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 3, 3, 3, 0, 0], [3, 0, 3, 3, 0, 0], [3, 3, 0, 0, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick11 : ready true 1 [c11, c20] := by
  refine ⟨r13, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 2, 2, 2, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 3, 3, 3]], ![[3, 3, 3, 0, 0, 0], [3, 3, 3, 3, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 0, 0, 3, 3, 3], [0, 3, 3, 4, 4, 4]], ![[3, 3, 0, 0, 0, 3], [3, 3, 4, 4, 4, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick12 : ready true 1 [c11, c21] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[1, 1, 1, 2, 2, 2], [0, 0, 4, 4, 5, 5]], ![[1, 1, 2, 2, 2, 1], [5, 5, 4, 4, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 1, 2, 3, 3], [0, 0, 4, 4, 5, 5]], ![[1, 2, 0, 0, 3, 3], [5, 4, 5, 4, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick13 : ready true 1 [c11, c22] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 1, 2, 3, 3], [1, 2, 3, 3, 4, 5]], ![[1, 2, 3, 3, 0, 0], [5, 4, 3, 3, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 1, 2, 3, 3], [0, 3, 3, 3, 4, 5]], ![[1, 2, 3, 0, 0, 3], [5, 4, 3, 3, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick14 : ready true 1 [c20, c10] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[1, 2, 3, 4, 4, 4], [0, 0, 2, 2, 2, 3]], ![[3, 4, 4, 4, 2, 1], [3, 2, 2, 2, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 3, 3, 4, 4, 4], [0, 0, 2, 2, 2, 3]], ![[4, 4, 4, 0, 3, 3], [2, 2, 2, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick15 : ready true 1 [c20, c11] := by
  refine ⟨r13, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 2, 2, 2, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[3, 3, 3, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[3, 3, 3, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 3, 3, 4, 4, 4], [0, 0, 0, 3, 3, 3]], ![[3, 3, 4, 4, 4, 0], [3, 3, 0, 0, 0, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick16 : ready true 1 [c21, c10] := by
  refine ⟨r10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 4, 4, 5, 5], [0, 0, 0, 0, 4, 5]], ![[0, 5, 5, 0, 4, 4], [5, 0, 0, 4, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick17 : ready true 1 [c21, c11] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 4, 4, 5, 5], [1, 1, 1, 2, 2, 2]], ![[4, 4, 5, 5, 0, 0], [2, 2, 1, 1, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 4, 4, 5, 5], [0, 0, 1, 2, 3, 3]], ![[4, 5, 5, 4, 0, 0], [2, 1, 0, 0, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick18 : ready true 1 [c22, c10] := by
  refine ⟨r12, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 1, 2, 5, 5, 5], [0, 1, 1, 1, 2, 4]], ![[2, 5, 5, 5, 0, 1], [4, 1, 1, 1, 2, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 2, 3, 3, 4, 5], [0, 0, 0, 0, 4, 5]], ![[1, 2, 5, 4, 3, 3], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick19 : ready true 1 [c22, c11] := by
  refine ⟨r11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[1, 2, 3, 3, 4, 5], [0, 0, 1, 2, 3, 3]], ![[3, 3, 4, 5, 2, 1], [3, 3, 2, 1, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 3, 3, 3, 4, 5], [0, 0, 1, 2, 3, 3]], ![[3, 4, 5, 0, 3, 3], [3, 2, 1, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick20 : ready true 1 [c30] := by
  refine ⟨r10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[4, 4, 4, 5, 5, 5]], ![[5, 5, 5, 4, 4, 4]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick21 : ready true 2 [c10, c10] := by
  refine ⟨r20, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 1, 2, 5, 5, 5], [1, 2, 3, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[0, 0, 0, 0, 4, 5], [1, 1, 1, 2, 2, 2]], ![[4, 5, 0, 0, 0, 0], [2, 1, 2, 2, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 2, 5, 5, 5], ![[0, 0, 0, 0, 4, 5], [0, 1, 1, 1, 2, 4]], ![[4, 5, 0, 0, 0, 0], [2, 0, 4, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 2, 3, 4, 4, 4], ![[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3]], ![[5, 4, 0, 0, 0, 0], [0, 0, 3, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick22 : ready true 2 [c10, c11] := by
  refine ⟨r21, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 3, 3, 4, 4, 4], [1, 2, 3, 3, 4, 5]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[0, 0, 0, 0, 4, 5], [1, 1, 1, 2, 2, 2]], ![[4, 5, 0, 0, 0, 0], [2, 1, 2, 2, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 3, 3, 4, 4, 4], ![[0, 0, 2, 2, 2, 3], [0, 0, 0, 3, 3, 3]], ![[3, 0, 0, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 2, 3, 3, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[5, 4, 0, 0, 0, 0], [0, 0, 3, 3, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick23 : ready true 2 [c11, c10] := by
  refine ⟨r21, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 3, 3, 4, 4, 4], [1, 2, 3, 3, 4, 5]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 0, 4, 5]], ![[1, 2, 2, 2, 1, 1], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 3, 3, 4, 4, 4], ![[0, 0, 0, 3, 3, 3], [0, 0, 2, 2, 2, 3]], ![[3, 3, 3, 0, 0, 0], [3, 0, 0, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 2, 3, 3, 4, 5], ![[0, 0, 1, 2, 3, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 3, 3, 2, 1], [5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick24 : ready true 2 [c11, c11] := by
  refine ⟨r22, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 3, 3, 3, 4, 5], [3, 3, 3, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[0, 0, 1, 2, 3, 3], [0, 0, 1, 2, 3, 3]], ![[3, 3, 0, 2, 0, 1], [3, 3, 2, 0, 1, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 3, 3, 3, 4, 5], ![[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3]], ![[3, 0, 3, 3, 0, 0], [3, 3, 0, 0, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[3, 3, 3, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick25 : ready true 2 [c20] := by
  refine ⟨r23, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick26 : ready true 2 [c21] := by
  refine ⟨r23, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick27 : ready true 2 [c22] := by
  refine ⟨r23, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick28 : ready true 3 [c10] := by
  refine ⟨r30, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[4, 4, 4, 5, 5, 5]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[4, 4, 4, 5, 5, 5], ![[1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick29 : ready true 3 [c11] := by
  refine ⟨r30, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[4, 4, 4, 5, 5, 5]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[4, 4, 4, 5, 5, 5], ![[1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick30 : ready false 1 [r10, r10] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1], [2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2]], ![[1, 2, 2, 2, 1, 1], [2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2]], ![[1, 1, 2, 1, 2, 2], [1, 2, 2, 2, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick31 : ready false 1 [r10, r11] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick32 : ready false 1 [r10, r12] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 1, 2, 3, 3]], ![[1, 1, 2, 1, 2, 2], [2, 3, 3, 1, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 1, 2, 3, 3]], ![[1, 2, 1, 1, 2, 2], [1, 3, 3, 2, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[1, 1, 1, 2, 2, 2], [0, 0, 1, 2, 3, 3]], ![[1, 1, 1, 2, 2, 2], [2, 3, 3, 0, 0, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick33 : ready false 1 [r10, r13] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[1, 1, 1, 2, 2, 2], [0, 0, 0, 3, 3, 3]], ![[1, 1, 1, 2, 2, 2], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick34 : ready false 1 [r11, r10] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick35 : ready false 1 [r11, r11] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[0, 0, 4, 5, 0, 0], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]], ![[4, 5, 0, 0, 0, 0], [0, 0, 3, 3, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]], ![[5, 0, 0, 4, 0, 0], [0, 3, 3, 0, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick36 : ready false 1 [r11, r12] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[0, 0, 4, 5, 0, 0], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[4, 5, 0, 0, 0, 0], [0, 0, 1, 3, 3, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[5, 0, 0, 4, 0, 0], [0, 2, 3, 0, 3, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 0, 3, 0, 3, 3], [2, 3, 1, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick37 : ready false 1 [r11, r13] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3]], ![[0, 4, 5, 0, 0, 0], [3, 0, 0, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3]], ![[0, 5, 4, 0, 0, 0], [2, 0, 0, 3, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick38 : ready false 1 [r12, r10] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]], ![[2, 3, 3, 0, 0, 1], [1, 1, 2, 2, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]], ![[0, 3, 3, 2, 0, 1], [2, 2, 1, 1, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]], ![[0, 3, 3, 0, 1, 2], [2, 1, 1, 2, 2, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick39 : ready false 1 [r12, r11] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[0, 0, 4, 5, 0, 0], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]], ![[4, 5, 0, 0, 0, 0], [0, 0, 3, 3, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 3, 3, 3]], ![[5, 0, 0, 4, 0, 0], [0, 3, 3, 0, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 1, 2, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 1, 2, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick40 : ready false 1 [r12, r12] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 0, 0, 4, 5], [0, 0, 0, 0, 4, 5]], ![[0, 0, 4, 5, 0, 0], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[4, 5, 0, 0, 0, 0], [0, 0, 1, 3, 3, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 0, 0, 0, 4, 5], [0, 0, 1, 2, 3, 3]], ![[5, 0, 0, 4, 0, 0], [0, 2, 3, 0, 3, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 1, 2, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 1, 2, 0, 3, 3], [1, 3, 2, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick41 : ready false 1 [r12, r13] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3]], ![[0, 4, 5, 0, 0, 0], [3, 0, 0, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3]], ![[0, 5, 4, 0, 0, 0], [2, 0, 0, 3, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 1, 2, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 1, 2, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick42 : ready false 1 [r13, r10] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [1, 1, 1, 2, 2, 2]], ![[3, 3, 3, 0, 0, 0], [1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick43 : ready false 1 [r13, r11] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 3, 2, 2, 2], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 2, 3, 2, 2], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick44 : ready false 1 [r13, r12] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 3, 2, 2, 2], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 0, 0, 0, 4, 5]], ![[0, 0, 2, 3, 2, 2], [4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3]], ![[0, 0, 3, 0, 3, 3], [2, 3, 1, 3, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick45 : ready false 1 [r13, r13] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 0, 2, 2, 2, 3], [0, 0, 2, 2, 2, 3]], ![[0, 2, 3, 0, 2, 2], [2, 3, 2, 2, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[0, 0, 0, 3, 3, 3], [0, 0, 2, 2, 2, 3]], ![[0, 3, 3, 3, 0, 0], [3, 2, 0, 0, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 0, 0, 3, 3, 3], [0, 0, 0, 3, 3, 3]], ![[0, 0, 0, 3, 3, 3], [3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick46 : ready false 1 [r20] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[0, 1, 2, 5, 5, 5]], ![[5, 5, 5, 0, 1, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[1, 2, 3, 4, 4, 4]], ![[4, 4, 4, 3, 1, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[1, 2, 3, 4, 4, 4]], ![[4, 4, 4, 1, 2, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick47 : ready false 1 [r21] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 4, 4, 5, 5]], ![[4, 4, 5, 5, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[1, 2, 3, 3, 4, 5]], ![[4, 5, 1, 3, 3, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 3, 3, 4, 4, 4]], ![[3, 4, 4, 4, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[0, 3, 3, 4, 4, 4]], ![[4, 4, 4, 0, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick48 : ready false 1 [r22] := by
  refine ⟨c10, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 0, 4, 5], [0, 0, 2, 2, 2, 3], [0, 1, 1, 1, 2, 4], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 0, 4, 5], ![[0, 0, 4, 4, 5, 5]], ![[4, 4, 5, 5, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 2, 2, 2, 3], ![[0, 3, 3, 3, 4, 5]], ![[4, 5, 3, 3, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 1, 1, 2, 4], ![[0, 3, 3, 3, 4, 5]], ![[5, 3, 3, 4, 3, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[3, 3, 3, 3, 3, 3]], ![[3, 3, 3, 3, 3, 3]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick49 : ready false 1 [r23] := by
  refine ⟨c11, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 0, 3, 3, 3], [0, 0, 1, 2, 3, 3], [1, 1, 1, 2, 2, 2]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 0, 3, 3, 3], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 0, 1, 2, 3, 3], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 1, 1, 2, 2, 2], ![[2, 2, 2, 4, 4, 4]], ![[4, 4, 4, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick50 : ready false 2 [r10] := by
  refine ⟨c20, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 3, 3, 4, 4, 4], [1, 2, 3, 4, 4, 4], [2, 2, 2, 4, 4, 4], [3, 3, 3, 3, 3, 3]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 3, 3, 4, 4, 4], ![[1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 2, 3, 4, 4, 4], ![[1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[1, 1, 1, 2, 2, 2]], ![[2, 2, 2, 1, 1, 1]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[3, 3, 3, 3, 3, 3], ![[1, 1, 1, 2, 2, 2]], ![[1, 1, 1, 2, 2, 2]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick51 : ready false 2 [r11] := by
  refine ⟨c21, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 1, 2, 5, 5, 5], [2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[0, 0, 0, 0, 4, 5]], ![[4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 2, 5, 5, 5], ![[0, 0, 0, 0, 4, 5]], ![[5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[0, 0, 0, 3, 3, 3]], ![[3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick52 : ready false 2 [r12] := by
  refine ⟨c21, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 0, 4, 4, 5, 5], [0, 1, 2, 5, 5, 5], [2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · refine ⟨[0, 0, 4, 4, 5, 5], ![[0, 0, 0, 0, 4, 5]], ![[4, 5, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 1, 2, 5, 5, 5], ![[0, 0, 0, 0, 4, 5]], ![[5, 4, 0, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[0, 0, 1, 2, 3, 3]], ![[2, 3, 3, 0, 0, 1]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick53 : ready false 2 [r13] := by
  refine ⟨c22, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[0, 1, 2, 5, 5, 5], [0, 3, 3, 3, 4, 5], [1, 2, 3, 3, 4, 5], [2, 2, 2, 4, 4, 4]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨[0, 1, 2, 5, 5, 5], ![[0, 0, 0, 3, 3, 3]], ![[3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[0, 3, 3, 3, 4, 5], ![[0, 0, 2, 2, 2, 3]], ![[3, 2, 2, 2, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[1, 2, 3, 3, 4, 5], ![[0, 0, 2, 2, 2, 3]], ![[2, 3, 2, 2, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel
  · refine ⟨[2, 2, 2, 4, 4, 4], ![[0, 0, 0, 3, 3, 3]], ![[3, 3, 3, 0, 0, 0]], ?_⟩
    unfold serves loads
    decide +kernel

lemma tick54 : ready false 3 [] := by
  refine ⟨c30, by decide, rfl, ?_⟩
  intro w h
  change w ∈ [[4, 4, 4, 5, 5, 5]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · refine ⟨[4, 4, 4, 5, 5, 5], ![], ![], ?_⟩
    unfold serves loads
    decide +kernel

lemma allr1 (L : List Tag) (h : L ∈ menus true 3 3) : ready true 1 L := by
  have he : menus true 3 3 = [[c10, c10, c10], [c10, c10, c11], [c10, c11, c10], [c10, c11, c11], [c10, c20], [c10, c21], [c10, c22], [c11, c10, c10], [c11, c10, c11], [c11, c11, c10], [c11, c11, c11], [c11, c20], [c11, c21], [c11, c22], [c20, c10], [c20, c11], [c21, c10], [c21, c11], [c22, c10], [c22, c11], [c30]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tick0
  · exact tick1
  · exact tick2
  · exact tick3
  · exact tick4
  · exact tick5
  · exact tick6
  · exact tick7
  · exact tick8
  · exact tick9
  · exact tick10
  · exact tick11
  · exact tick12
  · exact tick13
  · exact tick14
  · exact tick15
  · exact tick16
  · exact tick17
  · exact tick18
  · exact tick19
  · exact tick20

lemma allr2 (L : List Tag) (h : L ∈ menus true 3 2) : ready true 2 L := by
  have he : menus true 3 2 = [[c10, c10], [c10, c11], [c11, c10], [c11, c11], [c20], [c21], [c22]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tick21
  · exact tick22
  · exact tick23
  · exact tick24
  · exact tick25
  · exact tick26
  · exact tick27

lemma allr3 (L : List Tag) (h : L ∈ menus true 3 1) : ready true 3 L := by
  have he : menus true 3 1 = [[c10], [c11]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact tick28
  · exact tick29

lemma allc1 (L : List Tag) (h : L ∈ menus false 3 2) : ready false 1 L := by
  have he : menus false 3 2 = [[r10, r10], [r10, r11], [r10, r12], [r10, r13], [r11, r10], [r11, r11], [r11, r12], [r11, r13], [r12, r10], [r12, r11], [r12, r12], [r12, r13], [r13, r10], [r13, r11], [r13, r12], [r13, r13], [r20], [r21], [r22], [r23]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tick30
  · exact tick31
  · exact tick32
  · exact tick33
  · exact tick34
  · exact tick35
  · exact tick36
  · exact tick37
  · exact tick38
  · exact tick39
  · exact tick40
  · exact tick41
  · exact tick42
  · exact tick43
  · exact tick44
  · exact tick45
  · exact tick46
  · exact tick47
  · exact tick48
  · exact tick49

lemma allc2 (L : List Tag) (h : L ∈ menus false 3 1) : ready false 2 L := by
  have he : menus false 3 1 = [[r10], [r11], [r12], [r13]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact tick50
  · exact tick51
  · exact tick52
  · exact tick53

lemma allc3 (L : List Tag) (h : L ∈ menus false 3 0) : ready false 3 L := by
  have he : menus false 3 0 = [[]] := by decide +kernel
  rw [he] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact tick54

lemma ticket (r : Bool) (k : ℕ) (L : List Tag) (hk : 0 < k) (hk' : k ≤ 3)
    (hL : ∀ a ∈ L, a ∈ pool (!r)) (h : k + (L.map Prod.fst).sum = if r then 4 else 3) :
    ready r k L := by
  cases r <;> interval_cases k
  · exact allc1 L (mem_menus false L 3 2 (by decide) hL (by simp at h; omega))
  · exact allc2 L (mem_menus false L 3 1 (by decide) hL (by simp at h; omega))
  · exact allc3 L (mem_menus false L 3 0 (by decide) hL (by simp at h; omega))
  · exact allr1 L (mem_menus true L 3 3 (by decide) hL (by simp at h; omega))
  · exact allr2 L (mem_menus true L 3 2 (by decide) hL (by simp at h; omega))
  · exact allr3 L (mem_menus true L 3 1 (by decide) hL (by simp at h; omega))

end HalfQuarter

namespace HalfQuarter
open Finset
set_option maxHeartbeats 1600000

lemma local_extend {J : Type} [Fintype J] [DecidableEq J] (r : Bool) (x : J → ℕ)
    (hx : ∑ j, x j = if r then 4 else 3) (hb : ∀ j, x j ≤ 3) :
    ExtendsOn x (msg r) (msg (!r)) (Fits r x) := by
  classical
  have second (a : J) (ha : 0 < x a) (u : J → Set (List ℕ))
      (hu : ∀ j, j ≠ a → 0 < x j → u j ∈ msg (!r) (x j)) :
      ∃ v ∈ msg r (x a), ∀ w ∈ v, ∃ z, Fits r x z ∧ z a = w ∧
        ∀ j, j ≠ a → 0 < x j → z j ∈ u j := by
    let P (j : J) := j ≠ a ∧ 0 < x j
    let J' := {j : J // P j}
    have cut (f : J → ℕ) (hf : ∀ j, x j = 0 → f j = 0) :
        (∑ j, f j) = f a + ∑ j : J', f j.val := by
      let S := (univ.erase a).filter fun j => 0 < x j
      have hs (j) : j ∈ S ↔ P j := by simp [S,P]
      rw [← add_sum_erase univ f (mem_univ a)]
      refine congrArg (f a + ·) (Eq.trans ?_ (Finset.sum_subtype (p:=P) S hs f))
      symm
      refine sum_subset (filter_subset _ _) fun j hj hn => hf j ?_
      exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hj,h⟩)
    have child (j : J') : ∃ v : Tag, v ∈ pool (!r) ∧ v.1 = x j.val ∧
        u j.val = {w | w ∈ v.2} :=
      hu j.val j.property.1 j.property.2
    choose V hV hVx hVu using child
    let e : Fin (Fintype.card J') ≃ J' := (Fintype.equivFin J').symm
    let L := List.ofFn fun i => V (e i)
    let E : Fin L.length ≃ J' := (finCongr (show L.length = Fintype.card J' by simp [L])).trans e
    have getV (b : Fin L.length) : L.get b = V (E b) :=
      List.get_ofFn (fun i => V (e i)) b
    have inpool (v : Tag) (hv : v ∈ L) : v ∈ pool (!r) := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact hV _
    have amount : x a + (L.map Prod.fst).sum = if r then 4 else 3 := by
      have eq : (L.map Prod.fst).sum = ∑ j : J', x j.val := by
        simp only [L,List.map_ofFn,List.sum_ofFn,Function.comp_apply,hVx]
        exact Equiv.sum_comp e (fun j : J' => x j.val)
      rw [eq, ← cut x (fun _ h => h)]
      exact hx
    obtain ⟨v,hv,hvx,ok⟩ := ticket r (x a) L ha (hb a) inpool amount
    refine ⟨{w | w ∈ v.2},⟨v,hv,hvx,rfl⟩,?_⟩
    intro w hw
    obtain ⟨y,Z,Y,top,kids,load⟩ := ok w hw
    have served (j : J') : serves (V j) (Z (E.symm j)) (Y (E.symm j)) := by
      have h := kids (E.symm j)
      rw [getV, E.apply_symm_apply] at h
      exact h
    let z (j : J) := if h : P j then Z (E.symm ⟨j,h⟩) else if j = a then w else []
    let F (j : J) : Fin 6 → ℕ :=
      if h : P j then picks (Y (E.symm ⟨j,h⟩)) else if j = a then picks y else fun _ => 0
    have zchild (j : J') : z j.val = Z (E.symm j) := by
      simp only [z, dif_pos j.property]
      rfl
    have Fchild (j : J') : F j.val = picks (Y (E.symm j)) := by
      simp only [F, dif_pos j.property]
      rfl
    have ztop : z a = w := by simp [z,P]
    have Ftop : F a = picks y := by simp [F,P]
    have Fzero (j) (hj : x j = 0) : F j = fun _ => 0 := by
      have ne : j ≠ a := fun h => ha.ne' (h ▸ hj)
      simp [F,P,ne,hj]
    have tally (t : Fin 6) (g : ℕ → ℕ) (g0 : g 0 = 0) :
        (∑ j, g (F j t)) = g (picks y t) + ∑ b, g (picks (Y b) t) := by
      rw [cut (fun j => g (F j t)) (fun j hj => by rw [Fzero j hj]; exact g0), Ftop]
      refine congrArg (g (picks y t) + ·) ?_
      simp only [Fchild]
      exact Equiv.sum_comp E.symm (fun b => g (picks (Y b) t))
    refine ⟨z,⟨F,?_,?_,?_⟩,ztop,?_⟩
    · intro j
      by_cases h : j = a
      · subst j
        rw [Ftop, top.2.2, hvx]
      rcases Nat.eq_zero_or_pos (x j) with hj|hj
      · simp [Fzero j hj,hj]
      let i : J' := ⟨j,h,hj⟩
      change (∑ t, F i.val t) = 9 * x i.val
      rw [Fchild i, (served i).2.2, hVx i]
    · intro j hj
      by_cases h : j = a
      · subst j
        rw [Ftop,ztop]
        exact top.2.1
      let i : J' := ⟨j,h,hj⟩
      change (List.ofFn (F i.val)).Perm (z i.val)
      rw [Fchild i,zchild i]
      exact (served i).2.1
    · intro t
      rw [tally t (fun n => n) rfl, tally t (fun n => if 0 < n then 1 else 0) (by simp)]
      exact load t
    · intro j h hj
      let i : J' := ⟨j,h,hj⟩
      change z i.val ∈ u i.val
      rw [zchild i,hVu i]
      exact (served i).1
  refine ⟨?_,second⟩
  intro u hu
  obtain ⟨a,ha⟩ : ∃ a, 0 < x a := by
    by_contra! bad
    have zero (j) : x j = 0 := Nat.eq_zero_of_le_zero (bad j)
    simp only [zero,sum_const_zero] at hx
    split at hx <;> omega
  obtain ⟨v,hv,witness⟩ := second a ha u (fun j _ hj => hu j hj)
  obtain ⟨w,hw,hwu⟩ := overlap r hv (hu a ha)
  obtain ⟨z,hz,za,rest⟩ := witness w hw
  refine ⟨z,hz,fun j hj => ?_⟩
  by_cases h : j = a
  · subst j
    rw [za]
    exact hwu
  exact rest j h hj

end HalfQuarter
namespace HalfQuarter
open Finset

lemma align {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (x : I → G → ℕ)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e))
    (U V : I → G → Fin 6 → ℕ)
    (h : ∀ i j, ∃ σ : Equiv.Perm (Fin 6), ∀ t, U i j t = V i j (σ t)) :
    ∃ (a : I → Equiv.Perm (Fin 6)) (b : G → Equiv.Perm (Fin 6)),
      ∀ i j, 0 < x i j → ∀ t, U i j (a i t) = V i j (b j t) := by
  have go (E : Finset (I × G)) (pos : ∀ z ∈ E, 0 < x z.1 z.2) :
      ∃ (a : I → Equiv.Perm (Fin 6)) (b : G → Equiv.Perm (Fin 6)),
        ∀ z ∈ E, ∀ t, U z.1 z.2 (a z.1 t) = V z.1 z.2 (b z.2 t) := by
    induction E using Finset.strongInductionOn with
    | _ E ih =>
      by_cases ne : E.Nonempty
      · obtain ⟨e, he, leaf⟩ := peel E ne pos
        obtain ⟨a, b, old⟩ := ih (E.erase e) (erase_ssubset he)
          (fun z hz => pos z (mem_erase.mp hz).2)
        obtain ⟨σ, hσ⟩ := h e.1 e.2
        rcases leaf with row | col
        · let τ : Equiv.Perm (Fin 6) := (b e.2).trans σ.symm
          refine ⟨Function.update a e.1 τ, b, ?_⟩
          intro z hz t
          by_cases ze : z = e
          · subst z
            rw [Function.update_self, hσ]
            change V e.1 e.2 (σ (σ.symm (b e.2 t))) = _
            rw [Equiv.apply_symm_apply]
          have diff : z.1 ≠ e.1 := fun eq => ze (row z hz eq)
          rw [Function.update_of_ne diff]
          exact old z (mem_erase.mpr ⟨ze, hz⟩) t
        · let τ : Equiv.Perm (Fin 6) := (a e.1).trans σ
          refine ⟨a, Function.update b e.2 τ, ?_⟩
          intro z hz t
          by_cases ze : z = e
          · subst z
            rw [Function.update_self]
            exact hσ (a e.1 t)
          have diff : z.2 ≠ e.2 := fun eq => ze (col z hz eq)
          rw [Function.update_of_ne diff]
          exact old z (mem_erase.mpr ⟨ze, hz⟩) t
      · refine ⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _, ?_⟩
        exact fun z hz => (ne ⟨z, hz⟩).elim
  let E := univ.filter (fun e : I × G => 0 < x e.1 e.2)
  obtain ⟨a, b, hE⟩ := go E (fun e he => (mem_filter.mp he).2)
  exact ⟨a, b, fun i j hij => hE (i, j) (mem_filter.mpr ⟨mem_univ _, hij⟩)⟩

end HalfQuarter
open Finset HalfQuarter

set_option maxHeartbeats 1600000 in

theorem half_bundle_price_quarter_pair_rounding
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (x : I → G → ℕ)
    (hr : ∀ i, ∑ j, x i j = 4)
    (hc : ∀ j, ∑ i, x i j = 3)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) :
    ∃ y : Fin 6 → I → G → ℕ, (∀ i j, (∑ t, y t i j) = 9 * x i j) ∧
      (∀ t i, ∑ j, y t i j = 6) ∧
      (∀ t i, (univ.filter fun j => 0 < y t i j).card = 2) ∧
      (∀ t j, ∑ i, y t i j ≤ 5) := by
  have hb (i : I) (j : G) : x i j ≤ 3 := by
    rw [← hc j]
    exact single_le_sum (f := fun k => x k j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨W, Z, hW, hZ, agree⟩ := combine x peel (msg true) (msg false)
    (fun i => Fits true (x i)) (fun j => Fits false (fun i => x i j))
    (fun i => local_extend true (x i) (hr i) (hb i))
    (fun j => local_extend false (fun i => x i j) (hc j) (fun i => hb i j))
  unfold Fits at hW hZ
  choose U hu using hW
  choose V hv using hZ
  have row (i : I) (t : Fin 6) :
      (∑ j, U i j t) = 6 ∧ (∑ j, if 0 < U i j t then 1 else 0 : ℕ) = 2 :=
    (hu i).2.2 t
  have col (j : G) (t : Fin 6) : (∑ i, V j i t) ≤ 5 := (hv j).2.2 t
  have zero (i : I) (j : G) (hn : ¬ 0 < x i j) (t u : Fin 6) : U i j t = V j i u := by
    have hx : x i j = 0 := Nat.eq_zero_of_not_pos hn
    have hzU : (∑ s, U i j s) = 0 := by rw [(hu i).1 j, hx, Nat.mul_zero]
    have hzV : (∑ s, V j i s) = 0 := by simp only [(hv j).1 i, hx, Nat.mul_zero]
    exact (Finset.sum_eq_zero_iff.mp hzU t (mem_univ _)).trans
      (Finset.sum_eq_zero_iff.mp hzV u (mem_univ _)).symm
  have countList (c : ℕ) (l : List ℕ) :
      (l.map (fun k => if k = c then (1 : ℕ) else 0)).sum = l.count c := by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, Nat.add_comm]
  have countFiber (f : Fin 6 → ℕ) (c : ℕ) :
      Fintype.card {t // f t = c} = (List.ofFn f).count c := by
    rw [Fintype.card_subtype, Finset.card_filter, ← countList c,
      ← List.ofFn_comp', Fin.sum_ofFn]
  have perms (i : I) (j : G) :
      ∃ σ : Equiv.Perm (Fin 6), ∀ t, U i j t = V j i (σ t) := by
    by_cases hp : 0 < x i j
    · have perm : (List.ofFn (U i j)).Perm (List.ofFn (V j i)) := by
        have hw := (hu i).2.1 j hp
        rw [agree i j hp] at hw
        exact hw.trans ((hv j).2.1 i hp).symm
      have eqcard (c : ℕ) :
          Fintype.card {t // U i j t = c} = Fintype.card {t // V j i t = c} := by
        rw [countFiber, countFiber]
        exact List.perm_iff_count.mp perm c
      let e : ∀ c, {t // U i j t = c} ≃ {t // V j i t = c} :=
        fun c => Fintype.equivOfCardEq (eqcard c)
      exact ⟨Equiv.ofFiberEquiv e, fun t => (Equiv.ofFiberEquiv_map e t).symm⟩
    · exact ⟨Equiv.refl _, fun t => zero i j hp t t⟩
  obtain ⟨a, b, matchPos⟩ := align x peel U (fun i j => V j i) perms
  refine ⟨fun t i j => U i j (a i t), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (Equiv.sum_comp (a i) (U i j)).trans ((hu i).1 j)
  · exact fun t i => (row i (a i t)).1
  · intro t i
    rw [Finset.card_filter]
    exact (row i (a i t)).2
  · intro t j
    refine le_trans (le_of_eq ?_) (col j (b j t))
    refine sum_congr rfl ?_
    intro i _
    by_cases hp : 0 < x i j
    · exact matchPos i j hp t
    · exact zero i j hp (a i t) (b j t)
