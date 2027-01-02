import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ulam_reversal_cut

Topic: combinatorics   Node: 2d751773d8b0

Provenance: original. Related work: OP-4544, IN-4040. Auxiliary obstructions for common length three in arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/rank-routes.md and first-witness.md. The papers do not assert the auxiliary conjectures.

Let d,n be natural numbers with 0<d and n≤2d+1. Take a finite list L of paths, with repetitions allowed, such that for every p in L, UCutRoute.route n (List.range n) p holds. Each path transforms the increasing order of n letters to its reverse by moving one letter per step. Then for some natural t<d, L.length times n(n−1) is at most 2d times UCutRoute.total (UCutRoute.cut d t) L plus L.length times 2(n−d)(n−d−1), with natural subtraction throughout. The total counts all steps across all paths with exactly one of the two positions in (t,t+d].
-/

namespace UCutRoute
open Finset

def cut (d t : ℕ) : ℕ → Bool := fun i => decide (t < i ∧ i ≤ t+d)

def hit (c : ℕ → Bool) (p : ℕ × ℕ) : ℕ :=
  if c p.1 = c p.2 then 0 else 1

private lemma cut_interval (d a b : ℕ) (hb : b ≤ d) :
    (∑ t ∈ range d, if a ≤ t ∧ t < b then 1 else 0 : ℕ) = b - a := by
  have h : (range d).filter (fun t => a ≤ t ∧ t < b) = Ico a b := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [sum_boole, h, Nat.card_Ico, Nat.cast_id]

private lemma cut_dist_le (d i j : ℕ) (ij : i ≤ j) (hj : j ≤ 2*d) :
    (∑ t ∈ range d, hit (cut d t) (i,j)) =
      min (Nat.dist i j) (2*d - Nat.dist i j) := by
  -- The two sets of cut indices are intervals with ordered endpoints.
  -- Count each of the two pieces of their symmetric difference separately.
  have parts (t : ℕ) (ht : t ∈ range d) :
      hit (cut d t) (i,j) =
      (if i-d ≤ t ∧ t < min i (j-d) then 1 else 0) +
      (if max i (j-d) ≤ t ∧ t < min j d then 1 else 0) := by
    have td := mem_range.mp ht
    by_cases a : t < i ∧ i ≤ t+d <;> by_cases b : t < j ∧ j ≤ t+d <;>
      simp [hit, cut, a, b] <;> split_ifs <;> omega
  rw [sum_congr rfl parts, sum_add_distrib, cut_interval d _ _ (by omega),
    cut_interval d _ _ (by omega), Nat.dist_eq_sub_of_le ij]
  by_cases h : j ≤ i+d <;> omega

lemma cut_dist (d i j : ℕ) (hi : i ≤ 2*d) (hj : j ≤ 2*d) :
    (∑ t ∈ range d, hit (cut d t) (i,j)) =
      min (Nat.dist i j) (2*d - Nat.dist i j) := by
  rcases le_total i j with h | h
  · exact cut_dist_le d i j h hj
  rw [Nat.dist_comm, ← cut_dist_le d j i h hi]
  apply sum_congr rfl
  intro t _
  simp only [hit, eq_comm]

end UCutRoute


namespace UCutRoute
open Finset

def arrow (d x y : ℕ) : Prop := (x < y ∧ y ≤ x + d) ∨ y + d < x

instance (d x y : ℕ) : Decidable (arrow d x y) := by
  unfold arrow
  infer_instance

def wins (d x : ℕ) (l : List ℕ) := (l.filter fun y => decide (arrow d x y)).length
def losses (d x : ℕ) (l : List ℕ) := (l.filter fun y => decide (arrow d y x)).length

def score (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => wins d x l + score d l

lemma balance {d x : ℕ} {B : List ℕ} (h : x ∉ B) :
    wins d x B + losses d x B = B.length := by
  induction B with
  | nil => rfl
  | cons y B ih =>
    simp only [List.mem_cons, not_or] at h
    specialize ih h.2
    unfold wins losses at ih ⊢
    have comp : arrow d x y ↔ ¬ arrow d y x := by unfold arrow; omega
    by_cases a : arrow d y x
    · simp [comp, a] <;> omega
    · simp [comp, a] <;> omega

lemma out_cap {n d x : ℕ} {B : List ℕ} (lim : n ≤ 2*d+1)
    (hx : x < n) (nod : B.Nodup) (sub : B ⊆ List.range n) : wins d x B ≤ d := by
  let F := B.filter fun y => decide (arrow d x y)
  have eq : F.toFinset.card = wins d x B :=
    List.toFinset_card_of_nodup (nod.filter _)
  have incl : F.toFinset ⊆ Ico (x+1) (min (x+d+1) n) ∪ range (x-d) := by
    intro y hy
    have h := List.mem_filter.mp (List.mem_toFinset.mp hy)
    have b := List.mem_range.mp (sub h.1)
    have a : arrow d x y := of_decide_eq_true h.2
    simp only [mem_union,mem_Ico,mem_range]
    unfold arrow at a
    omega
  have z := (card_le_card incl).trans (card_union_le _ _)
  rw [eq,Nat.card_Ico,card_range] at z
  omega

lemma in_cap {n d x : ℕ} {B : List ℕ} (lim : n ≤ 2*d+1)
    (nod : B.Nodup) (sub : B ⊆ List.range n) : losses d x B ≤ d := by
  let F := B.filter fun y => decide (arrow d y x)
  have eq : F.toFinset.card = losses d x B :=
    List.toFinset_card_of_nodup (nod.filter _)
  have incl : F.toFinset ⊆ Ico (x-d) x ∪ Ico (x+d+1) n := by
    intro y hy
    have h := List.mem_filter.mp (List.mem_toFinset.mp hy)
    have b := List.mem_range.mp (sub h.1)
    have a : arrow d y x := of_decide_eq_true h.2
    simp only [mem_union,mem_Ico]
    unfold arrow at a
    omega
  have z := (card_le_card incl).trans (card_union_le _ _)
  rw [eq,Nat.card_Ico,Nat.card_Ico] at z
  omega

lemma slide (d x : ℕ) (A B C : List ℕ) :
    score d (A ++ x :: (B ++ C)) + losses d x B =
      score d (A ++ B ++ x :: C) + wins d x B := by
  induction A with
  | cons a A ih =>
    have e : wins d a (A ++ x :: (B ++ C)) = wins d a (A ++ B ++ x :: C) := by
      simp only [wins,List.filter_append,List.length_append,List.filter_cons]
      split <;> (try simp only [List.length_cons,List.length_append]) <;> omega
    simp only [List.cons_append,score,e]
    omega
  | nil =>
    simp only [List.nil_append]
    induction B with
    | nil => simp [wins,losses]
    | cons b B ih =>
      simp only [List.cons_append,score,wins,losses,List.filter_cons,List.filter_append,
        List.length_append] at ih ⊢
      split_ifs at * <;> (try simp only [List.length_cons,List.length_append] at *) <;> omega

lemma front_range (n d : ℕ) : wins d n (List.range n).reverse = n-d := by
  let F := (List.range n).reverse.filter fun y => decide (arrow d n y)
  have eq : F.toFinset = range (n-d) := by
    ext i
    simp only [F,List.mem_toFinset,List.mem_filter,List.mem_reverse,List.mem_range,
      decide_eq_true_eq,mem_range]
    unfold arrow
    omega
  change F.length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_reverse.mpr List.nodup_range).filter _),eq,card_range]

lemma last_range (n d : ℕ) : losses d n (List.range n) = min n d := by
  let F := (List.range n).filter fun y => decide (arrow d y n)
  have eq : F.toFinset = Ico (n-d) n := by
    ext i
    simp only [F,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,
      mem_Ico]
    unfold arrow
    omega
  change F.length = _
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),eq,Nat.card_Ico]
  omega

lemma add_end (d x : ℕ) (B : List ℕ) :
    score d (B ++ [x]) = score d B + losses d x B := by
  have h := slide d x [] B []
  simp only [List.nil_append,List.append_nil,score] at h
  omega

lemma improvement (n d : ℕ) :
    2 * score d (List.range n) + 2 * ((n-d) * (n-d-1)) =
      n * (n-1) + 2 * score d (List.range n).reverse := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      add_end,score,front_range,last_range]
    have step : (n+1) * (n+1-1) = n*(n-1) + 2*n := by
      cases n <;> simp <;> ring
    have step' : (n+1-d) * (n+1-d-1) = (n-d) * (n-d-1) + 2*(n-d) := by
      by_cases b : n < d
      · rw [Nat.sub_eq_zero_of_le b,Nat.sub_eq_zero_of_le b.le]
      rw [show n+1-d = n-d+1 by omega]
      generalize n-d = k
      cases k <;> simp <;> ring
    rw [step,step']
    omega

end UCutRoute

namespace UCutRoute
open Finset

abbrev Path := List (ℕ × ℕ)

-- Each pair records the lesser and greater of the two insertion positions.
def Jump (n : ℕ) (w z : List ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ (A B C : List ℕ) (x : ℕ),
    (A ++ x :: (B ++ C)).Perm (List.range n) ∧
    p = (A.length,A.length+B.length) ∧
    ((w = A ++ x :: (B ++ C) ∧ z = A ++ B ++ x :: C) ∨
     (z = A ++ x :: (B ++ C) ∧ w = A ++ B ++ x :: C))

def route (n : ℕ) : List ℕ → Path → Prop
  | w, [] => w = (List.range n).reverse
  | w, p::ps => ∃ z, Jump n w z p ∧ route n z ps

def cost (c : ℕ → Bool) (ps : Path) := (ps.map (hit c)).sum

def total (c : ℕ → Bool) (L : List Path) := (L.map (cost c)).sum

lemma pay {d n : ℕ} (lim : n ≤ 2*d+1) {w z : List ℕ} {p : ℕ × ℕ}
    (step : Jump n w z p) :
    score d w ≤ score d z + ∑ t ∈ range d, hit (cut d t) p := by
  obtain ⟨A,B,C,x,e,rfl,cases⟩ := step
  have len := e.length_eq
  simp only [List.length_append,List.length_cons,List.length_range] at len
  have nd := e.nodup_iff.mpr List.nodup_range
  have tail := (List.nodup_append.mp nd).2.1
  obtain ⟨out,bc⟩ := List.nodup_cons.mp tail
  have good := (List.nodup_append.mp bc).1
  have sub : B ⊆ List.range n := by
    intro u hu
    exact e.subset (by simp [hu])
  have no : x ∉ B := fun h => out (List.mem_append_left _ h)
  have hx : x < n := List.mem_range.mp (e.subset (by simp))
  have wb := out_cap (x:=x) lim hx good sub
  have lb := in_cap (x:=x) lim good sub
  have full := balance (d:=d) no
  have s := slide d x A B C
  rw [cut_dist _ _ _ (by omega) (by omega),Nat.dist_eq_sub_of_le (by omega)]
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

lemma price {d n : ℕ} (lim : n ≤ 2*d+1) (p : Path) (w : List ℕ) (ok : route n w p) :
    score d w ≤ score d (List.range n).reverse + ∑ t ∈ range d, cost (cut d t) p := by
  induction p generalizing w with
  | nil =>
    rw [route] at ok
    simp [ok,cost]
  | cons x p ih =>
    rw [route] at ok
    obtain ⟨z,j,r⟩ := ok
    have h := pay lim j
    specialize ih z r
    simp only [cost,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    omega

lemma average {d n : ℕ} (lim : n ≤ 2*d+1) (L : List Path)
    (ok : ∀ p ∈ L, route n (List.range n) p) :
    L.length * (n * (n-1)) ≤ 2 * (∑ t ∈ range d, total (cut d t) L) +
      L.length * (2 * ((n-d) * (n-d-1))) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := price lim p _ (ok p (by simp))
    have s := improvement n d
    specialize ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons,add_mul,one_mul,total,List.map_cons,List.sum_cons,
      sum_add_distrib] at ih ⊢
    omega

end UCutRoute
open Finset UCutRoute

theorem ulam_reversal_cut {d n : ℕ} (dp : 0 < d) (lim : n ≤ 2*d+1)
    (L : List UCutRoute.Path) (ok : ∀ p ∈ L, route n (List.range n) p) :
    ∃ t < d, L.length * (n * (n-1)) ≤
      2*d * total (cut d t) L + L.length * (2 * ((n-d) * (n-d-1))) := by
  obtain ⟨t,ht,mx⟩ := (range d).exists_max_image (fun i => total (cut d i) L)
    (nonempty_range_iff.mpr dp.ne')
  have h : (∑ i ∈ range d, total (cut d i) L) ≤ ∑ _i ∈ range d, total (cut d t) L :=
    sum_le_sum mx
  rw [sum_const,card_range,Nat.nsmul_eq_mul] at h
  exact ⟨t,mem_range.mp ht,(average lim L ok).trans
    (Nat.add_le_add_right (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h) _)⟩
