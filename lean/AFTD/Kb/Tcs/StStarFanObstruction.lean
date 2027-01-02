import AFTD.Prelude

/-!
# st_star_fan_obstruction

Topic: graphs   Node: 00286d4785ee

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. Experiments 103919, 103922, 103924.

For arbitrarily many middle indices i, offer the cuts (3+i,0) in increasing order, then (0,3+i) in increasing order, then one of (1,3+i) or (3+i,2) in decreasing order. There is no nonempty choice using each selected label twice with a connected cyclic graph joining the second entry of each chosen cut to the first entry of the next. The four finite sets are the choices in those four roles. This is a test for omitting two donor contacts per triple.
-/

namespace STStarFan

open Finset

-- The chosen middle indices are in the sets A,B,L,R for the four kinds
-- of cut. A and B run in increasing order. The final block runs backwards.
def word (A B L R : Finset ℕ) : List (ℕ × ℕ) :=
  ((A.sort (· ≤ ·)).map fun i => (3+i,0)) ++
  ((B.sort (· ≤ ·)).map fun i => (0,3+i)) ++
  (((L ∪ R).sort (· ≥ ·)).map fun i => if i ∈ L then (1,3+i) else (3+i,2))

def marking (D : Finset ℕ) (i : ℕ) : ℕ := if i ∈ D then 1 else 0

-- Exactly two ports per used label. L and R are at the same block.
structure Ok (A B L R : Finset ℕ) : Prop where
  some : (A ∪ B ∪ L ∪ R).Nonempty
  separate : Disjoint L R
  central : A.card+B.card = 0 ∨ A.card+B.card = 2
  left : L.card = 0 ∨ L.card = 2
  right : R.card = 0 ∨ R.card = 2
  labels : ∀ i ∈ A ∪ B ∪ L ∪ R, marking A i + marking B i + marking L i + marking R i = 2

def Connected (w : List (ℕ × ℕ)) : Prop :=
  ∀ c : ℕ → Bool, (w.map fun e => c e.2) = (w.map fun e => c e.1).rotate 1 →
    ∀ e ∈ w, c e.1 = c e.2

private theorem all_used {A B L R : Finset ℕ} (h : Ok A B L R) :
    A.card+B.card = 2 ∧ L ∪ R = (A ∪ B) \ (A ∩ B) := by
  have spec (i : ℕ) : i ∈ L ∪ R ↔ i ∈ (A ∪ B) \ (A ∩ B) := by
    have dis : i ∈ L → i ∉ R := fun hi => Finset.disjoint_left.mp h.separate hi
    have eq := h.labels i
    simp only [mem_union,mem_inter,mem_sdiff,marking] at *
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
      by_cases l : i ∈ L <;> by_cases r : i ∈ R <;> simp_all
  have e := Finset.ext spec
  refine ⟨h.central.resolve_left ?_,e⟩
  intro z
  have ha : A = ∅ := card_eq_zero.mp (by omega)
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨i,hi⟩ := h.some
  have he := spec i
  simp [ha,hb] at hi he
  tauto

private lemma sorted_pair {s : Finset ℕ} (h : s.card = 2) :
    ∃ i j : ℕ, i < j ∧ s = {i,j} := by
  obtain ⟨i,j,hij,e⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with a|a
  · exact ⟨i,j,a,e⟩
  · exact ⟨j,i,a,by rw [e,pair_comm]⟩

private lemma both {L R : Finset ℕ} (hl : L.card = 0 ∨ L.card = 2)
    (hr : R.card = 0 ∨ R.card = 2) {i j : ℕ} (ij : i < j)
    (e : L ∪ R = {i,j}) :
    (L = {i,j} ∧ R = ∅) ∨ (L = ∅ ∧ R = {i,j}) ∨ (L = {i,j} ∧ R = {i,j}) := by
  have eq {S : Finset ℕ} (h : S.card = 0 ∨ S.card = 2) (sub : S ⊆ {i,j}) :
      S = ∅ ∨ S = {i,j} :=
    h.imp card_eq_zero.mp fun d => eq_of_subset_of_card_le sub (by simp [ij.ne,d])
  rcases eq hl (by rw [←e]; exact subset_union_left) with rfl|rfl <;>
    rcases eq hr (by rw [←e]; exact subset_union_right) with rfl|rfl <;> simp_all

private lemma up (i j : ℕ) (h : i < j) :
    ({i,j} : Finset ℕ).sort (· ≤ ·) = [i,j] := by
  rw [sort_insert _ (by simpa using h.le) (by simp [h.ne]),sort_singleton]

private lemma down (i j : ℕ) (h : i < j) :
    ({i,j} : Finset ℕ).sort (· ≥ ·) = [j,i] := by
  rw [pair_comm,sort_insert _ (by simpa using h.le) (by simp [h.ne']),sort_singleton]

private lemma mixed {i j : ℕ} {L R : Finset ℕ} (_ok : Ok {i} {j} L R) :
    ¬Connected (word {i} {j} L R) := by
  let c := fun u : ℕ => u == 0
  have isZero : ∀ u : ℕ, (3+u == 0) = false := by intro u; simp
  let T := (((L ∪ R).sort (· ≥ ·)).map (fun u => if u ∈ L then (1,3+u) else (3+u,2)))
  have same : (T.map fun a => c a.2) = (T.map fun a => c a.1) := by
    unfold T
    rw [List.map_map,List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    split <;> simp [c,isZero]
  intro h
  have ho : word {i} {j} L R = (3+i,0)::(0,3+j)::T := by simp [word,T]
  rw [ho] at h
  have m : (T.map fun a => c a.2) = List.replicate T.length false := by
    unfold T
    generalize ((L ∪ R).sort (· ≥ ·)) = l
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons,List.map_cons,List.length_cons,List.replicate_succ]
      rw [ih]
      split <;> simp [c,isZero]
  have q := h c (by
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.rotate_cons_succ]
    simp only [same.symm,m,List.rotate_zero]
    simp [c,isZero]
    rw [← List.replicate_succ, List.replicate_succ'])
  have bad := q (3+i,0) (by simp)
  simp [c,isZero] at bad

end STStarFan

open STStarFan Finset

set_option maxHeartbeats 1500000

theorem st_star_fan_obstruction (A B L R : Finset ℕ) (h : Ok A B L R) :
    ¬Connected (word A B L R) := by
  obtain ⟨sum,members⟩ := all_used h
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with a|a|a
  · have ea := card_eq_zero.mp a
    subst A
    obtain ⟨i,j,hij,rfl⟩ := sorted_pair (show B.card = 2 by omega)
    simp only [empty_union,empty_inter,sdiff_empty] at members
    rcases both h.left h.right hij members with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · intro hc
      have hn := hc (fun t => if t = 1 ∨ t = 3+j then true else false)
      simp (disch := omega) [word,up i j hij,down i j hij,List.rotate_cons_succ,hij.ne,hij.ne',show 3+i ≠ 1 by omega] at hn
      omega
    · intro hc
      have hn := hc (fun t => t == 3+j)
      simp (disch := omega) [word,up i j hij,down i j hij,List.rotate_cons_succ,hij.ne] at hn
      omega
    · simpa using h.separate
  · obtain ⟨i,rfl⟩ := card_eq_one.mp a
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    exact mixed h
  · have eb := card_eq_zero.mp (show B.card = 0 by omega)
    subst B
    obtain ⟨i,j,hij,rfl⟩ := sorted_pair a
    simp only [union_empty,inter_empty,sdiff_empty] at members
    rcases both h.left h.right hij members with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · intro hc
      have hn := hc (fun t => t == 3+i)
      simp (disch := omega) [word,up i j hij,down i j hij,List.rotate_cons_succ,hij.ne,hij.ne'] at hn
      omega
    · intro hc
      have hn := hc (fun t => if t = 0 ∨ t = 3+j then true else false)
      simp (disch := omega) [word,up i j hij,down i j hij,List.rotate_cons_succ,hij.ne] at hn
      omega
    · simpa using h.separate
