import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitScoreSlackHeights
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphOutCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_of_binary_cut

Topic: social_choice   Node: b450310621cb

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. A reduction to a single initial set in one ballot on smaller instances. See https://arxiv.org/pdf/2612.15764#page=17. AFTD experiments 101245 and 101261.

Given m≥2 and a nondecreasing natural list d of length m realized by tournament outdegrees, suppose that UnitStar.Binary n r holds for every n<m and 0<r with 2r≤n. This says that for every nondecreasing tournament score list of length n in which every entry is at least r−1 and all first r entries are strictly less than all remaining entries, there are three permutation ballots splitting every comparison, with Borda totals n−1 plus the respective scores, and with exactly the first r candidates in the top r positions of the first ballot. Then there are three permutation ballots on the original m candidates splitting every comparison and giving each candidate i Borda total m−1+d(i).
-/

open Finset
open scoped Classical

namespace UnitStar

def reverseEdge {n : ℕ} (D : Digraph (Fin n)) (a b : Fin n) : Digraph (Fin n) :=
  ⟨fun x y => if x = a ∧ y = b ∨ x = b ∧ y = a then ¬ D.Adj x y else D.Adj x y⟩

lemma reverseEdge_spec {n : ℕ} {D : Digraph (Fin n)} (t : digraph_is_tournament D)
    {a b : Fin n} (e : D.Adj a b) :
    digraph_is_tournament (reverseEdge D a b) ∧
    ∀ i, digraph_out_count (reverseEdge D a b) i + (if i = a then 1 else 0) =
      digraph_out_count D i + (if i = b then 1 else 0) := by
  have ne : a ≠ b := by rintro rfl; exact t.1 _ e
  have no : ¬ D.Adj b a := (t.2 a b ne).mp e
  constructor
  · constructor
    · intro i
      have nh : ¬ (i = a ∧ i = b ∨ i = b ∧ i = a) := by grind
      simpa only [reverseEdge, if_neg nh] using t.1 i
    · intro i j hij
      have eq : (i = a ∧ j = b ∨ i = b ∧ j = a) ↔ (j = a ∧ i = b ∨ j = b ∧ i = a) :=
        by grind
      simp only [reverseEdge, ← eq]
      split <;> simp only [t.2 i j hij]
  · intro i
    have form (G : Digraph (Fin n)) :
        digraph_out_count G i = ∑ j : Fin n, if G.Adj i j then 1 else 0 := by
      simp [digraph_out_count]
    rw [form, form]
    calc
      _ = ∑ j : Fin n, ((if (reverseEdge D a b).Adj i j then 1 else 0) +
          if j = b then (if i = a then 1 else 0) else 0) := by simp [sum_add_distrib]
      _ = ∑ j : Fin n, ((if D.Adj i j then 1 else 0) +
          if j = a then (if i = b then 1 else 0) else 0) := by
        refine sum_congr rfl ?_
        intro j _
        by_cases ia : i = a
        · subst i
          by_cases jb : j = b
          · subst j; simp [reverseEdge, e, ne]
          · simp [reverseEdge, ne, jb]
        by_cases ib : i = b
        · subst i
          by_cases ja : j = a
          · subst j; simp [reverseEdge, no, ne.symm]
          · simp [reverseEdge, ne.symm, ja]
        simp [reverseEdge, ia, ib]
      _ = _ := by simp [sum_add_distrib]

lemma give {n : ℕ} {D : Digraph (Fin n)} (t : digraph_is_tournament D)
    {x y : Fin n} (lt : digraph_out_count D y < digraph_out_count D x) :
    ∃ G : Digraph (Fin n), digraph_is_tournament G ∧
      ∀ i, digraph_out_count G i + (if i = x then 1 else 0) =
        digraph_out_count D i + (if i = y then 1 else 0) := by
  have ne : x ≠ y := by rintro rfl; omega
  have ex : ∃ z, D.Adj x z ∧ ¬ D.Adj y z := by
    by_contra! no
    apply (not_le_of_gt lt)
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, no z (mem_filter.mp hz).2⟩
  obtain ⟨z, xz, yz⟩ := ex
  by_cases e : z = y
  · subst z
    exact ⟨_, reverseEdge_spec t xz⟩
  have zy : D.Adj z y := (t.2 z y e).mpr yz
  have zx : z ≠ x := by rintro rfl; exact t.1 _ xz
  obtain ⟨u, h⟩ := reverseEdge_spec t xz
  have same : (reverseEdge D x z).Adj z y := by simp [reverseEdge, zx, ne.symm, zy]
  obtain ⟨v, g⟩ := reverseEdge_spec u same
  refine ⟨_, v, fun i => ?_⟩
  have := h i
  have := g i
  omega

lemma identity_scores {n : ℕ} {d : Fin n → ℕ} (he : ∀ i, d i = i.val) :
    tournament_degree_vector_realizable n d := by
  let D : Digraph (Fin n) := ⟨fun i j => j < i⟩
  refine ⟨D, ⟨fun i => lt_irrefl _, fun i j ne => ?_⟩, fun i => ?_⟩
  · change j < i ↔ ¬ i < j
    omega
  · unfold digraph_out_count
    rw [he, ← Fin.card_Iio]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    rfl

lemma excursion {n : ℕ} (H : ℕ → ℕ) (hs : H 0 = 0) (hf : H n = 0)
    (pos : ∃ a, a < n ∧ 0 < H (a+1)) :
    ∃ i j : Fin n, i < j ∧ H i.val = 0 ∧ H (j.val+1) = 0 ∧
      ∀ k, i.val < k → k ≤ j.val → 0 < H k := by
  let a := Nat.find pos
  obtain ⟨an, ap⟩ : a < n ∧ 0 < H (a+1) := Nat.find_spec pos
  have az : H a = 0 := by
    by_cases e : a = 0
    · simpa only [e] using hs
    have no : ¬ (a-1 < n ∧ 0 < H (a-1+1)) := Nat.find_min pos (show a-1 < a by omega)
    rw [show a-1+1 = a by omega] at no
    omega
  have ex : ∃ b, a < b ∧ b ≤ n ∧ H b = 0 := ⟨n, an, le_rfl, hf⟩
  let b := Nat.find ex
  obtain ⟨ab, bn, bz⟩ : a < b ∧ b ≤ n ∧ H b = 0 := Nat.find_spec ex
  have w : a+1 < b := by
    have ne : a+1 ≠ b := by intro e; rw [e, bz] at ap; omega
    omega
  refine ⟨⟨a, an⟩, ⟨b-1, by omega⟩, ?_, az, ?_, ?_⟩
  · change a < b-1
    omega
  · change H (b-1+1) = 0
    rwa [show b-1+1 = b by omega]
  · intro k ka kb
    change k ≤ b-1 at kb
    have no : ¬ (a < k ∧ k ≤ n ∧ H k = 0) := Nat.find_min ex (show k < b by omega)
    change a < k at ka
    omega

/-- Subtract one from the heights on a positive excursion. The altered
    scores are still sorted and a transfer restores the original scores. -/
lemma descend {n : ℕ} {d : Fin n → ℕ} {H : ℕ → ℕ} (ord : Monotone d)
    (hs : H 0 = 0) (hf : H n = 0)
    (step : ∀ i : Fin n, d i + H i.val = i.val + H (i.val+1))
    (pos : ∃ a, a < n ∧ 0 < H (a+1)) :
    ∃ (e : Fin n → ℕ) (G : ℕ → ℕ), Monotone e ∧ G 0 = 0 ∧ G n = 0 ∧
      (∀ i : Fin n, e i + G i.val = i.val + G (i.val+1)) ∧
      (∑ a ∈ range (n+1), G a) < (∑ a ∈ range (n+1), H a) ∧
      (tournament_degree_vector_realizable n e → tournament_degree_vector_realizable n d) := by
  obtain ⟨i,j,ij,zi,zj,between⟩ := excursion H hs hf pos
  have lo : i.val < d i := by
    have := between (i.val+1) (by omega) (by omega)
    have := step i
    omega
  have hi : d j < j.val := by
    have := between j.val (by omega) le_rfl
    have := step j
    omega
  have left (x : Fin n) (hx : x < i) : d x < i.val := by
    let y : Fin n := ⟨i.val-1, by omega⟩
    have e : y.val+1 = i.val := by dsimp only [y]; omega
    have st := step y
    rw [e, zi] at st
    have le := ord (show x ≤ y by omega)
    omega
  have right (x : Fin n) (hx : j < x) : j.val < d x := by
    let y : Fin n := ⟨j.val+1, by omega⟩
    have e : y.val = j.val+1 := rfl
    have st := step y
    rw [e, zj] at st
    have le := ord (show y ≤ x by omega)
    omega
  let e (x : Fin n) := d x + (if x = j then 1 else 0) - (if x = i then 1 else 0)
  let G (a : ℕ) := H a - (if i.val < a ∧ a ≤ j.val then 1 else 0)
  have de (x : Fin n) : e x + (if x = i then 1 else 0) =
      d x + (if x = j then 1 else 0) := by
    by_cases h : x = i
    · subst x
      simp only [e, if_true, if_neg ij.ne]
      omega
    · simp [e,h]
  have dg (a : ℕ) : G a + (if i.val < a ∧ a ≤ j.val then 1 else 0) = H a := by
    dsimp only [G]
    split
    · rename_i h
      have := between a h.1 h.2
      omega
    · omega
  refine ⟨e,G,?_,?_,?_,?_,?_,?_⟩
  · intro x y le
    rcases lt_or_eq_of_le le with xy|rfl
    · by_cases a : y = i
      · subst y
        have := left x xy
        simp only [e, if_neg xy.ne, if_true, if_neg ij.ne, if_neg (xy.trans ij).ne]
        omega
      by_cases b : x = j
      · subst x
        have := right y xy
        simp only [e, if_neg a, if_true, if_neg ij.ne', if_neg xy.ne']
        omega
      have := ord xy.le
      simp only [e, if_neg a, if_neg b]
      omega
    · exact le_rfl
  · simp [G,hs]
  · simp [G,hf]
  · intro x
    have inc : (if i.val < x.val ∧ x.val ≤ j.val then 1 else 0) +
        (if x = i then 1 else 0) =
        (if i.val < x.val+1 ∧ x.val+1 ≤ j.val then 1 else 0) +
        (if x = j then 1 else 0) := by split_ifs <;> omega
    have := step x
    have := de x
    have := dg x.val
    have := dg (x.val+1)
    omega
  · refine sum_lt_sum (fun a _ => Nat.sub_le _ _) ⟨i.val+1,mem_range.mpr (by omega),?_⟩
    have s := dg (i.val+1)
    rw [if_pos (show i.val < i.val+1 ∧ i.val+1 ≤ j.val by omega)] at s
    omega
  · rintro ⟨D,t,deg⟩
    have lt : digraph_out_count D i < digraph_out_count D j := by
      rw [deg,deg]
      have := ord ij.le
      simp only [e, if_neg ij.ne, if_neg ij.ne', if_true]
      omega
    obtain ⟨D',u,out⟩ := give t lt
    refine ⟨D',u,fun x => ?_⟩
    have h := out x
    rw [deg] at h
    have := de x
    omega

/-- The converse of the prefix-height criterion for sorted scores. -/
lemma realize (n : ℕ) (d : Fin n → ℕ) (H : ℕ → ℕ) (ord : Monotone d)
    (hs : H 0 = 0) (hf : H n = 0)
    (step : ∀ i : Fin n, d i + H i.val = i.val + H (i.val+1)) :
    tournament_degree_vector_realizable n d := by
  suffices aux : ∀ k : ℕ, ∀ (u : Fin n → ℕ) (G : ℕ → ℕ), Monotone u →
      G 0 = 0 → G n = 0 → (∀ i : Fin n, u i + G i.val = i.val + G (i.val+1)) →
      (∑ a ∈ range (n+1), G a) < k → tournament_degree_vector_realizable n u from
    aux _ d H ord hs hf step (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ lt; omega
  | succ k ih =>
    intro u G o s f g lt
    by_cases pos : ∃ a, a < n ∧ 0 < G (a+1)
    · obtain ⟨v,F,o',s',f',g',lt',back⟩ := descend o s f g pos
      exact back (ih v F o' s' f' g' (by omega))
    push Not at pos
    apply identity_scores
    intro i
    have z : G i.val = 0 := by
      by_cases e : i.val = 0
      · rwa [e]
      have h := pos (i.val-1) (by omega)
      rw [show i.val-1+1 = i.val by omega] at h
      omega
    have := pos i.val i.isLt
    have := g i
    omega


/-- The first ballot places the first r candidates in its first r positions. -/
def Cut {m : ℕ} (d : Fin m → ℕ) (r : ℕ) : Prop :=
  ∃ P : Fin 3 → Equiv.Perm (Fin m),
    (∀ x y, x ≠ y → ∃ v, P v x < P v y) ∧
    (∀ x, borda_score 3 m P x = m - 1 + d x) ∧
    (∀ x, (P 0 x).val < r ↔ x.val < r)

/-- The auxiliary assertion for a cut r with 0 < r and 2*r ≤ m. -/
def Binary (m r : ℕ) : Prop :=
  ∀ d : Fin m → ℕ, Monotone d → tournament_degree_vector_realizable m d →
    (∀ i, r ≤ d i + 1) →
    (∀ i j : Fin m, i.val < r → r ≤ j.val → d i < d j) → Cut d r

lemma bordaSum {m : ℕ} (P : Fin 3 → Equiv.Perm (Fin m)) (x : Fin m) :
    borda_score 3 m P x + (P 0 x).val + (P 1 x).val + (P 2 x).val = 3 * (m-1) := by
  have eq (v : Fin 3) : (univ.filter fun y => P v x < P v y).card =
      m - 1 - (P v x).val := by
    let R := (P v).trans Fin.revPerm
    have e : (univ.filter fun y => P v x < P v y) =
        univ.filter (fun y => (R y).val < (R x).val) := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact Fin.rev_lt_rev.symm
    rw [e, perm_card_val_lt]
    change (P v x).rev.val = _
    rw [Fin.val_rev]
    omega
  unfold borda_score
  rw [Fin.sum_univ_three,eq,eq,eq]
  omega

lemma single {m : ℕ} (hm : m = 1) (e : Fin m → ℕ)
    (real : tournament_degree_vector_realizable m e) (r : ℕ) : Cut e r := by
  subst m
  let P : Fin 3 → Equiv.Perm (Fin 1) := fun _ => Equiv.refl _
  refine ⟨P,fun i j ne => False.elim (ne (Subsingleton.elim i j)),?_,fun i => Iff.rfl⟩
  intro i
  obtain ⟨H,s,f,st⟩ := unit_score_slack_heights 1 e real
  have a := st i
  rw [show i.val = 0 by omega, s, f] at a
  have := bordaSum P i
  omega

def left {p : ℕ} (q : ℕ) (i : Fin p) : Fin (p+q) := Fin.castAdd q i
def right {q : ℕ} (p : ℕ) (j : Fin q) : Fin (p+q) := Fin.natAdd p j.rev

lemma left_val {p q : ℕ} (i : Fin p) : (left q i).val = i.val := rfl

lemma right_val {p q : ℕ} (j : Fin q) :
    (right p j).val = p + (q - (j.val + 1)) := by
  change p + j.rev.val = _
  rw [Fin.val_rev]

def emb (p q : ℕ) : Fin p ⊕ Fin q ≃ Fin (p+q) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

lemma either {p q : ℕ} (x : Fin (p+q)) :
    (∃ i, x = left q i) ∨ (∃ j, x = right p j) := by
  obtain ⟨a,rfl⟩ := (emb p q).surjective x
  cases a with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

lemma merge {p q : ℕ} (l : Fin p → ℕ) (r : Fin q → ℕ)
    (lb : ∀ i, l i < p+q) (rb : ∀ j, r j < p+q)
    (li : Function.Injective l) (ri : Function.Injective r)
    (cross : ∀ i j, l i ≠ r j) :
    ∃ A : Equiv.Perm (Fin (p+q)), (∀ i, (A (left q i)).val = l i) ∧
      ∀ j, (A (right p j)).val = r j := by
  let f : Fin p ⊕ Fin q → Fin (p+q) :=
    Sum.elim (fun i => ⟨l i, lb i⟩) (fun j => ⟨r j, rb j⟩)
  have inj : Function.Injective f := by
    intro u v h
    have e := congrArg Fin.val h
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (@li i j e)
      | inr j => exact False.elim (cross i j e)
    | inr i =>
      cases v with
      | inl j => exact False.elim (cross j i e.symm)
      | inr j => exact congrArg Sum.inr (@ri i j e)
  let U := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩)
  refine ⟨(emb p q).symm.trans U,?_,?_⟩
  · intro i
    change (U ((emb p q).symm ((emb p q) (Sum.inl i)))).val = l i
    rw [Equiv.symm_apply_apply]
    rfl
  · intro j
    change (U ((emb p q).symm ((emb p q) (Sum.inr j)))).val = r j
    rw [Equiv.symm_apply_apply]
    rfl

/-- Interleave two designated ballots, reversing the right one. The four
    blocks, in preference order, are unmarked right, marked left, marked
    right and unmarked left. Each side retains its internal order. -/
lemma weave {p q x y : ℕ} (P : Equiv.Perm (Fin p)) (Q : Equiv.Perm (Fin q))
    (xp : x ≤ p) (yq : y ≤ q)
    (pc : ∀ i, (P i).val < x ↔ i.val < x)
    (qc : ∀ j, (Q j).val < y ↔ j.val < y) :
    ∃ A : Equiv.Perm (Fin (p+q)),
      (∀ i, (A (left q i)).val = (P i).val + (if i.val < x then q-y else q)) ∧
      (∀ j, (A (right p j)).val = (q-1-(Q j).val) + (if j.val < y then x else 0)) ∧
      (∀ i k, P i < P k → A (left q i) < A (left q k)) ∧
      (∀ j k, Q j < Q k → A (right p k) < A (right p j)) := by
  let l (i : Fin p) := (P i).val + (if i.val < x then q-y else q)
  let r (j : Fin q) := (q-1-(Q j).val) + (if j.val < y then x else 0)
  have llt (i k : Fin p) (h : P i < P k) : l i < l k := by
    have := pc i
    have := pc k
    dsimp only [l]
    split_ifs <;> omega
  have rlt (j k : Fin q) (h : Q j < Q k) : r k < r j := by
    have := qc j
    have := qc k
    dsimp only [r]
    split_ifs <;> omega
  have lb (i : Fin p) : l i < p+q := by dsimp only [l]; split <;> omega
  have rb (j : Fin q) : r j < p+q := by dsimp only [r]; split <;> omega
  have li : Function.Injective l := by
    intro i k h
    rcases lt_trichotomy (P i) (P k) with a|a|a
    · exact False.elim ((llt i k a).ne h)
    · exact P.injective a
    · exact False.elim ((llt k i a).ne h.symm)
  have ri : Function.Injective r := by
    intro j k h
    rcases lt_trichotomy (Q j) (Q k) with a|a|a
    · exact False.elim ((rlt j k a).ne h.symm)
    · exact Q.injective a
    · exact False.elim ((rlt k j a).ne h)
  have cross (i : Fin p) (j : Fin q) : l i ≠ r j := by
    have := pc i
    have := qc j
    dsimp only [l,r]
    split_ifs <;> omega
  obtain ⟨A,al,ar⟩ := merge l r lb rb li ri cross
  refine ⟨A,al,ar,fun i k h => ?_,fun j k h => ?_⟩
  · change (A _).val < (A _).val
    rw [al,al]
    exact llt i k h
  · change (A _).val < (A _).val
    rw [ar,ar]
    exact rlt j k h

lemma exchange {m : ℕ} {d : Fin m → ℕ} {P : Fin 3 → Equiv.Perm (Fin m)}
    (ps : ∀ i j : Fin m, i ≠ j → ∃ v, P v i < P v j)
    (pb : ∀ i, borda_score 3 m P i = m - 1 + d i) :
    ∃ Q : Fin 3 → Equiv.Perm (Fin m),
      (∀ i j : Fin m, i ≠ j → ∃ v, Q v i < Q v j) ∧
      (∀ i, borda_score 3 m Q i = m - 1 + d i) ∧
      Q 0 = P 1 ∧ Q 1 = P 0 := by
  let Q : Fin 3 → Equiv.Perm (Fin m) := ![P 1,P 0,P 2]
  refine ⟨Q,?_,?_,rfl,rfl⟩
  · intro i j ne
    obtain ⟨v,h⟩ := ps i j ne
    fin_cases v
    · exact ⟨1,h⟩
    · exact ⟨0,h⟩
    · exact ⟨2,h⟩
  · intro i
    have e := bordaSum Q i
    change borda_score _ _ _ _ + (P 1 i).val + (P 0 i).val + (P 2 i).val = _ at e
    have := bordaSum P i
    have := pb i
    omega

/-- A second cut in the left profile survives composition. This cut may be
    trivial, in which case the first ballot is the only one constrained. -/
lemma composeAt {p q x y r : ℕ} {d : Fin (p+q) → ℕ} {E : Fin p → ℕ} {F : Fin q → ℕ}
    (hp : 0 < p) (hq : 0 < q) (xp : x ≤ p) (yq : y ≤ q) (rp : r ≤ p)
    (P : Fin 3 → Equiv.Perm (Fin p))
    (ps : ∀ i j : Fin p, i ≠ j → ∃ v, P v i < P v j)
    (pb : ∀ i, borda_score 3 p P i = p - 1 + E i)
    (pc : ∀ i, (P 0 i).val < x ↔ i.val < x)
    (mark : ∀ i, (P 1 i).val < r ↔ i.val < r)
    (qf : Cut F y)
    (dl : ∀ i, d (left q i) = E i + (if i.val < x then y else 0))
    (dr : ∀ j, d (right p j) + (F j + (if j.val < y then x else 0)) = p+q-1) :
    Cut d r := by
  obtain ⟨Q,qs,qb,qc⟩ := qf
  let X : Fin 3 → ℕ := ![x,p,0]
  let Y : Fin 3 → ℕ := ![y,q,0]
  have xl (v : Fin 3) : X v ≤ p := by fin_cases v <;> simp [X,xp]
  have yl (v : Fin 3) : Y v ≤ q := by fin_cases v <;> simp [Y,yq]
  have px (v : Fin 3) (i : Fin p) : (P v i).val < X v ↔ i.val < X v := by
    fin_cases v
    · exact pc i
    · exact iff_of_true (P 1 i).isLt i.isLt
    · exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)
  have qy (v : Fin 3) (j : Fin q) : (Q v j).val < Y v ↔ j.val < Y v := by
    fin_cases v
    · exact qc j
    · exact iff_of_true (Q 1 j).isLt j.isLt
    · exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)
  choose A al ar ll rr using
    fun v => weave (P v) (Q v) (xl v) (yl v) (px v) (qy v)
  have l1 (i : Fin p) : (A 1 (left q i)).val = (P 1 i).val := by
    rw [al]
    simp [X,Y,i.isLt]
  have r1 (j : Fin q) : (A 1 (right p j)).val = (q-1-(Q 1 j).val) + p := by
    rw [ar]
    simp [X,Y,j.isLt]
  have l2 (i : Fin p) : (A 2 (left q i)).val = (P 2 i).val + q := by
    rw [al]
    simp [X]
  have r2 (j : Fin q) : (A 2 (right p j)).val = q-1-(Q 2 j).val := by
    rw [ar]
    simp [X,Y]
  have split : ∀ i j : Fin (p+q), i ≠ j → ∃ v, A v i < A v j := by
    intro i j ne
    rcases either i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases either j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨v,h⟩ := ps i j (fun e => ne (congrArg (left q) e))
      exact ⟨v,ll v i j h⟩
    · refine ⟨1,?_⟩
      change (A 1 _).val < (A 1 _).val
      rw [l1,r1]
      omega
    · refine ⟨2,?_⟩
      change (A 2 _).val < (A 2 _).val
      rw [r2,l2]
      omega
    · obtain ⟨v,h⟩ := qs j i (fun e => ne (congrArg (right p) e.symm))
      exact ⟨v,rr v j i h⟩
  have scores : ∀ i, borda_score 3 (p+q) A i = p+q-1 + d i := by
    intro i
    have w := bordaSum A i
    rcases either i with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · have z := bordaSum P i
      rw [pb] at z
      rw [l1,l2,al] at w
      change borda_score _ _ _ _ + ((P 0 i).val + (if i.val < x then q-y else q)) +
        (P 1 i).val + ((P 2 i).val + q) = _ at w
      rw [dl]
      split_ifs at w ⊢ <;> omega
    · have z := bordaSum Q j
      rw [qb] at z
      rw [r1,r2,ar] at w
      change borda_score _ _ _ _ + (q-1-(Q 0 j).val + (if j.val < y then x else 0)) +
        (q-1-(Q 1 j).val + p) + (q-1-(Q 2 j).val) = _ at w
      have v := dr j
      omega
  obtain ⟨U,us,ub,u0,_⟩ := exchange split scores
  refine ⟨U,us,ub,fun i => ?_⟩
  rw [u0]
  rcases either i with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [l1,left_val]
    exact mark i
  · rw [r1,right_val]
    omega

/-- Arbitrary split profiles can be composed across a rectangular set of
    upsets given a single designated cut on each side. -/
lemma compose {p q x y : ℕ} {d : Fin (p+q) → ℕ} {E : Fin p → ℕ} {F : Fin q → ℕ}
    (hp : 0 < p) (hq : 0 < q) (xp : x ≤ p) (yq : y ≤ q)
    (pe : Cut E x) (qf : Cut F y)
    (dl : ∀ i, d (left q i) = E i + (if i.val < x then y else 0))
    (dr : ∀ j, d (right p j) + (F j + (if j.val < y then x else 0)) = p+q-1) :
    Cut d 0 := by
  obtain ⟨P,ps,pb,pc⟩ := pe
  exact composeAt hp hq xp yq (Nat.zero_le _) P ps pb pc (by simp) qf dl dr

lemma tightCompose {p q r : ℕ} {d : Fin (p+q) → ℕ} {E : Fin p → ℕ} {F : Fin q → ℕ}
    (hp : 0 < p) (hq : 0 < q) (rp : r ≤ p)
    (pe : Cut E r) (qf : Cut F 0)
    (dl : ∀ i, d (left q i) = E i)
    (dr : ∀ j, d (right p j) + F j = p+q-1) :
    Cut d r := by
  obtain ⟨P,ps,pb,pc⟩ := pe
  obtain ⟨U,us,ub,_,u1⟩ := exchange ps pb
  refine composeAt hp hq (Nat.zero_le _) (Nat.zero_le _) rp U us ub (by simp)
    (by rw [u1]; exact pc) qf ?_ ?_
  · simpa using dl
  · simpa using dr

/-- One side of a minimum cut, read from the outside in. -/
structure Segment {m : ℕ} (d : Fin m → ℕ) (H : ℕ → ℕ) (h : ℕ) : Prop where
  pos : 0 < m
  ord : Monotone d
  start : H 0 = 0
  stop : H m = h
  low : ∀ a : ℕ, 0 < a → a ≤ m → h ≤ H a
  step : ∀ i : Fin m, d i + H i.val = i.val + H (i.val+1)

lemma Segment.floor {m h : ℕ} {d : Fin m → ℕ} {H : ℕ → ℕ}
    (seg : Segment d H h) (i : Fin m) : h ≤ d i := by
  let j : Fin m := ⟨0,seg.pos⟩
  have st := seg.step j
  change d j + H 0 = 0 + H 1 at st
  rw [seg.start] at st
  have := seg.low 1 (by omega) seg.pos
  have := seg.ord (show j ≤ i from Nat.zero_le _)
  omega

lemma Segment.small {m h : ℕ} {d : Fin m → ℕ} {H : ℕ → ℕ}
    (seg : Segment d H h) : m = 1 ∨ 2*h ≤ m := by
  have estimate (a : ℕ) (am : a ≤ m) : 2*a*h + a ≤ a*a + 2*H a := by
    induction a with
    | zero => simp
    | succ k ih =>
      let i : Fin m := ⟨k,am⟩
      have step := seg.step i
      change d i + H k = k + H (k+1) at step
      nlinarith only [ih (by omega),step,seg.floor i]
  have e := estimate m le_rfl
  rw [seg.stop] at e
  have := seg.pos
  by_contra! bad
  have a : 1 < m := by omega
  nlinarith only [a,bad.2,e]

lemma rectangle {p q h : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ph : p = 1 ∨ 2*h ≤ p) (qh : q = 1 ∨ 2*h ≤ q)
    (singlePair : p = 1 → q = 1 → h ≤ 1) :
    ∃ x y : ℕ, x*y = h ∧ (x = 0 ↔ y = 0) ∧ x ≤ p ∧ y ≤ q ∧
      (p = 1 ∨ 2*x ≤ p) ∧ (q = 1 ∨ 2*y ≤ q) := by
  by_cases z : h = 0
  · exact ⟨0,0,by simp [z],Iff.rfl,by omega,by omega,by omega,by omega⟩
  by_cases e : q = 1
  · by_cases f : p = 1
    · exact ⟨h,1,by simp,by omega,by have := singlePair f e; omega,by omega,
        Or.inl f,Or.inl e⟩
    exact ⟨h,1,by simp,by omega,by omega,by omega,ph,Or.inl e⟩
  exact ⟨1,h,by simp,by omega,hp,by omega,by omega,qh⟩

lemma segments {p q : ℕ} {d : Fin (p+q) → ℕ} {H : ℕ → ℕ}
    (hp : 0 < p) (hq : 0 < q) (ord : Monotone d)
    (s : H 0 = 0) (f : H (p+q) = 0)
    (step : ∀ i : Fin (p+q), d i + H i.val = i.val + H (i.val+1))
    (least : ∀ a, 0 < a → a < p+q → H p ≤ H a) :
    Segment (fun i : Fin p => d (left q i)) H (H p) ∧
    Segment (fun j : Fin q => p+q-1-d (right p j)) (fun k => H (p+q-k)) (H p) ∧
    ∀ i, d i ≤ p+q-1 := by
  have high (i : Fin (p+q)) : d i ≤ p+q-1 := by
    let k : Fin (p+q) := ⟨p+q-1,by omega⟩
    have st := step k
    have ke : k.val = p+q-1 := rfl
    rw [show k.val + 1 = p+q by omega, f] at st
    have := ord (show i ≤ k by omega)
    omega
  refine ⟨⟨hp,?_,s,rfl,?_,?_⟩,⟨hq,?_,?_,?_,?_,?_⟩,high⟩
  · exact fun _ _ h => ord h
  · exact fun a ha am => least a ha (by omega)
  · exact fun i => step (left q i)
  · intro i j ij
    have le : right p j ≤ right p i := by
      change (right p j).val ≤ (right p i).val
      rw [right_val,right_val]
      omega
    exact Nat.sub_le_sub_left (ord le) _
  · simpa using f
  · simp
  · intro a ha aq
    exact least (p+q-a) (by omega) (by omega)
  · intro i
    have st := step (right p i)
    have := high (right p i)
    have ri := right_val (p := p) i
    rw [show (right p i).val+1 = p+q-i.val by omega,
        show (right p i).val = p+q-(i.val+1) by omega] at st
    omega

/-- On one side of a minimum cut, charge t points to each of the first
    r entries. The remaining scores form a tournament with a gap at r. -/
lemma Segment.pay {m h r t : ℕ} {d : Fin m → ℕ} {H : ℕ → ℕ}
    (seg : Segment d H h) (area : r*t = h) (both : r = 0 ↔ t = 0) (rm : r ≤ m) :
    ∃ e : Fin m → ℕ, Monotone e ∧ tournament_degree_vector_realizable m e ∧
      (∀ i, r ≤ e i + 1) ∧
      (∀ i j : Fin m, i.val < r → r ≤ j.val → e i < e j) ∧
      (∀ i, d i = e i + (if i.val < r then t else 0)) := by
  have budget : r + t ≤ h + 1 := by
    by_cases z : r = 0
    · have := both.mp z
      omega
    have rt : 1 ≤ r := by omega
    have tt : 1 ≤ t := by omega
    nlinarith only [rt,tt,area]
  have th : t ≤ h := by omega
  let e (i : Fin m) := d i - (if i.val < r then t else 0)
  have residual (i : Fin m) : d i = e i + (if i.val < r then t else 0) := by
    have := seg.floor i
    dsimp only [e]
    split <;> omega
  have oe : Monotone e := by
    intro i j ij
    have := seg.ord ij
    dsimp only [e]
    split_ifs <;> omega
  let pay (a : ℕ) := min a r * t
  let G (a : ℕ) := H a - pay a
  have cost (a : ℕ) (am : a ≤ m) : G a + pay a = H a := by
    apply Nat.sub_add_cancel
    by_cases z : a = 0
    · simp [pay,z]
    have le := Nat.mul_le_mul_right t (min_le_right a r)
    exact le.trans (area.le.trans (seg.low a (by omega) am))
  have delta (i : Fin m) :
      pay (i.val+1) = pay i.val + (if i.val < r then t else 0) := by
    by_cases lt : i.val < r
    · simp only [pay, min_eq_left (show i.val+1 ≤ r from lt), min_eq_left lt.le, if_pos lt, Nat.add_mul, one_mul]
    · simp only [pay, min_eq_right (show r ≤ i.val+1 by omega),
        min_eq_right (show r ≤ i.val by omega), if_neg lt, add_zero]
  refine ⟨e,oe,?_,?_,?_,residual⟩
  · refine realize m e G oe ?_ ?_ ?_
    · simp [G,seg.start]
    · simp [G,seg.stop,pay,min_eq_right rm,area]
    · intro i
      have := seg.step i
      have := cost i.val i.isLt.le
      have := cost (i.val+1) i.isLt
      have := delta i
      have := residual i
      omega
  · intro i
    have w := residual i
    have := seg.floor i
    split at w <;> omega
  · intro i j ir rj
    have := seg.ord (show i ≤ j by omega)
    have hi := residual i
    have hj := residual j
    rw [if_pos ir] at hi
    rw [if_neg (not_lt_of_ge rj)] at hj
    omega

lemma Segment.cut {m h r t : ℕ} {d : Fin m → ℕ} {H : ℕ → ℕ}
    (seg : Segment d H h) (area : r*t = h) (both : r = 0 ↔ t = 0) (rm : r ≤ m)
    (size : m = 1 ∨ 2*r ≤ m)
    (back : ∀ u : Fin m → ℕ, Monotone u → tournament_degree_vector_realizable m u → Cut u 0)
    (cut : ∀ a, 0 < a → 2*a ≤ m → Binary m a) :
    ∃ e : Fin m → ℕ, Cut e r ∧ ∀ i, d i = e i + (if i.val < r then t else 0) := by
  obtain ⟨e,oe,te,floor,gap,de⟩ := seg.pay area both rm
  refine ⟨e,?_,de⟩
  by_cases z : r = 0
  · rw [z]
    exact back e oe te
  rcases size with small|large
  · exact single small e te r
  exact cut r (by omega) large e oe te floor gap

lemma atMinimum {p q : ℕ} {d : Fin (p+q) → ℕ} {H : ℕ → ℕ}
    (hp : 0 < p) (hq : 0 < q) (ord : Monotone d)
    (s : H 0 = 0) (f : H (p+q) = 0)
    (step : ∀ i : Fin (p+q), d i + H i.val = i.val + H (i.val+1))
    (least : ∀ a, 0 < a → a < p+q → H p ≤ H a)
    (back : ∀ m, m < p+q → 0 < m → ∀ e : Fin m → ℕ,
      Monotone e → tournament_degree_vector_realizable m e → Cut e 0)
    (cut : ∀ m, m < p+q → ∀ r, 0 < r → 2*r ≤ m → Binary m r) :
    Cut d 0 := by
  obtain ⟨l,r,high⟩ := segments hp hq ord s f step least
  have singlePair (ep : p = 1) (eq : q = 1) : H p ≤ 1 := by
    let i : Fin p := ⟨0,hp⟩
    have := l.floor i
    have := high (left q i)
    omega
  obtain ⟨x,y,area,both,xp,yq,xs,ys⟩ := rectangle hp hq l.small r.small singlePair
  obtain ⟨E,ce,el⟩ := l.cut area both xp xs
    (back p (by omega) hp) (cut p (by omega))
  have area' : y*x = H p := (Nat.mul_comm y x).trans area
  obtain ⟨F,cf,fr⟩ := r.cut area' both.symm yq ys
    (back q (by omega) hq) (cut q (by omega))
  refine compose hp hq xp yq ce cf el ?_
  intro j
  have := fr j
  have := high (right p j)
  omega

lemma finish (n : ℕ) : 0 < n →
    (∀ m, m < n → ∀ r, 0 < r → 2*r ≤ m → Binary m r) →
    ∀ d : Fin n → ℕ, Monotone d → tournament_degree_vector_realizable n d → Cut d 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn cut d ord real
    by_cases small : n = 1
    · exact single small d real 0
    obtain ⟨H,s,f,step⟩ := unit_score_slack_heights n d real
    obtain ⟨p,mem,least⟩ := exists_min_image (Ico 1 n) H
      ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    obtain ⟨hp,pn⟩ := mem_Ico.mp mem
    obtain ⟨q,eq⟩ : ∃ q, n = p+q := ⟨n-p,by omega⟩
    subst n
    refine atMinimum hp (by omega) ord s f step ?_ ?_ cut
    · exact fun a ha an => least a (mem_Ico.mpr ⟨ha,an⟩)
    · exact fun m mn hm => ih m mn hm (fun k km => cut k (lt_trans km mn))

end UnitStar

theorem tournament_scores_unit_ballots_of_binary_cut (m : ℕ) (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hs : Monotone d) (h : tournament_degree_vector_realizable m d)
    (hyp : ∀ n, n < m → ∀ r, 0 < r → 2*r ≤ n → UnitStar.Binary n r) :
    ∃ P : Fin 3 → Equiv.Perm (Fin m),
      (∀ x y : Fin m, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin m, borda_score 3 m P x = m - 1 + d x := by
  obtain ⟨P,split,scores,_⟩ := UnitStar.finish m (by omega) hyp d hs h
  exact ⟨P,split,scores⟩
