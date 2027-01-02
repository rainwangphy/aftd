import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFourListRank
import AFTD.Kb.Tcs.UlamGapRigidity
import AFTD.Kb.Tcs.UlamSaturatedAdjacency
import AFTD.Kb.Tcs.UlamLayoutRigidity
import AFTD.Kb.Tcs.UlamThreeTwoOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_separate_endpoints

Topic: combinatorics   Node: 35597f597000

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Use the marked-gap count and rigidity criterion from IN-4026. For the four-list comparison and two endpoint tests see state/campaigns/ulam_three_anticode/rank-lists.md.

Let n≥3, x and y distinct labels in Fin n, F a family of permutations. Assume URankRoles.Separate F x y, meaning that for every pair of members their suffixes after x share an ordered pair and their prefixes before y share a possibly different ordered pair. Then all three conclusions hold. First, 2(n+1)|F| plus twice the sum of pos w x over w in F is at most (n+1) times n descending n−3 plus twice the sum of pos w y over w in F. Second, |F| is at most n descending n−3. Third, if |F| is at least n descending n−3, there exist Q : Pool n and z : Word n with both Q.card = n−3 and F = cylinder z Q.
-/

open Finset UBound UStar ULay UBnd

namespace URankRoles
open scoped List Classical

variable {n : ℕ}

def Separate (F : Fam n) (x y : Fin n) : Prop :=
  (∀ A B C D : Row n, hit F (A ++ [x] ++ B) → hit F (C ++ [x] ++ D) →
    ∃ u v, [u,v] <+ B ∧ [u,v] <+ D) ∧
  (∀ A B C D : Row n, hit F (A ++ [y] ++ B) → hit F (C ++ [y] ++ D) →
    ∃ u v, [u,v] <+ A ∧ [u,v] <+ C)

private lemma opposite_pair {L R V : Row n} {u v : Fin n} (nd : V.Nodup)
    (p : [u,v] <+ L) (q : [u,v] <+ R) (l : L <+ V) (r : R.reverse <+ V) : False := by
  have ord : V.Pairwise (fun i j => V.idxOf i < V.idxOf j) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    rw [nd.idxOf_getElem i hi,nd.idxOf_getElem j hj]
    exact ij
  have rev : [v,u] <+ V := by simpa using q.reverse.trans r
  have uv := (List.pairwise_cons.mp (ord.sublist (p.trans l))).1 v (by simp)
  have vu := (List.pairwise_cons.mp (ord.sublist rev)).1 u (by simp)
  exact lt_asymm uv vu

lemma block {x y : Fin n} {F : Fam n} (h : Separate F x y) {A B C D V : Row n}
    (nd : V.Nodup) (f : hit F (A ++ [x] ++ B)) (g : hit F (C ++ [x] ++ D))
    (l : B <+ V) (r : D.reverse <+ V) : False := by
  obtain ⟨u,v,p,q⟩ := h.1 A B C D f g
  exact opposite_pair nd p q l r

lemma block' {x y : Fin n} {F : Fam n} (h : Separate F x y) {A B C D V : Row n}
    (nd : V.Nodup) (f : hit F (A ++ [y] ++ B)) (g : hit F (C ++ [y] ++ D))
    (l : A <+ V) (r : C.reverse <+ V) : False := by
  obtain ⟨u,v,p,q⟩ := h.2 A B C D f g
  exact opposite_pair nd p q l r

private lemma suffix_order {x u v : Fin n} {A B : Row n} {w : Word n}
    (e : line w = A ++ (x :: B)) (uv : [u,v] <+ B) :
    pos w x < pos w u ∧ pos w u < pos w v := by
  have ord : (line w).Pairwise (fun i j => pos w i < pos w j) := by
    rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
    intro i j lt
    simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp lt)
  rw [e] at ord
  have p := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  have q := List.pairwise_cons.mp (p.2.sublist uv)
  exact ⟨p.1 u (uv.subset List.mem_cons_self), q.1 v (by simp)⟩

lemma anti {x y : Fin n} {F : Fam n} (h : Separate F x y) : Anti F (n-3) := by
  intro f hf g hg
  obtain ⟨A,B,ef⟩ := List.append_of_mem ((line_perm f).symm.subset (List.mem_finRange x))
  obtain ⟨C,D,eg⟩ := List.append_of_mem ((line_perm g).symm.subset (List.mem_finRange x))
  obtain ⟨u,v,ub,ud⟩ := h.1 A B C D
    ⟨f,hf,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using ef⟩
    ⟨g,hg,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eg⟩
  obtain ⟨xu,uv⟩ := suffix_order ef ub
  obtain ⟨xu',uv'⟩ := suffix_order eg ud
  have ne₁ : x ≠ u := fun eq => xu.ne (congrArg (pos f) eq)
  have ne₂ : u ≠ v := fun eq => uv.ne (congrArg (pos f) eq)
  have ne₃ : x ≠ v := fun eq => (xu.trans uv).ne (congrArg (pos f) eq)
  have same : Same f g {x,u,v} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega
  have bound : ({x,u,v} : Pool n).card ≤ ulam_lcs n f g := by
    unfold ulam_lcs
    exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,same⟩)
  have sz : ({x,u,v} : Pool n).card = 3 := by simp [ne₁,ne₂,ne₃]
  omega

end URankRoles

open Finset UBound UStar ULay UBnd URankPack
namespace URankRoles
open scoped List Classical
variable {n : ℕ}

private abbrev Letter := ℕ × Bool
private abbrev Label := List Letter

private def raw (x y : Fin n) (b : Box n) : ℕ → Row n
  | 0 => b.u
  | 1 => b.v
  | 2 => b.w
  | 3 => b.z
  | 4 => [x]
  | _ => [y]

private def entry (x y : Fin n) (b : Box n) (e : Letter) : Row n :=
  if e.2 then (raw x y b e.1).reverse else raw x y b e.1

private def turn (e : Letter) : Letter := (e.1,if e.1 < 4 then !e.2 else e.2)
private def opposite (l : Label) := l.reverse.map turn

private lemma reverse_read (x y : Fin n) (b : Box n) (l : Label) :
    (opposite l).flatMap (entry x y b) = (l.flatMap (entry x y b)).reverse := by
  induction l with
  | nil => simp [opposite]
  | cons e l ih =>
    have eq : entry x y b (turn e) = (entry x y b e).reverse := by
      rcases e with ⟨i,r⟩
      by_cases lo : i < 4
      · cases r <;> simp [turn,entry,lo]
      have s : (raw x y b i).reverse = raw x y b i := by
        match i with
        | 0 | 1 | 2 | 3 => omega
        | 4 => rfl
        | k+5 => rfl
      cases r <;> simp [turn,entry,lo,s]
    simp only [opposite,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.reverse_append,eq] at ih ⊢
    rw [ih]

private lemma nodup {x y : Fin n} {b : Box n} (hb : b ∈ boxes x y) {l : Label}
    (hp : (l.map Prod.fst).Perm [0,1,2,3,4,5]) : (l.flatMap (entry x y b)).Nodup := by
  have e : (l.flatMap (entry x y b)).Perm ((l.map Prod.fst).flatMap (raw x y b)) := by
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro i hi
    unfold entry
    split
    · exact List.reverse_perm _
    · exact List.Perm.refl _
  have h := e.trans (hp.flatMap (g:=raw x y b) (fun _ _ => List.Perm.refl _))
  have q := board_iff.mp (mem_boxes.mp hb)
  apply h.symm.nodup
  simpa [raw,List.append_assoc] using q.symm.nodup (List.nodup_finRange _)

-- Split the test before and after x (true) or y (false).
private def parts : ℕ → Bool → Label × Label
  | 0, true => ([(0,false),(2,false)],[(3,true),(5,false),(1,false)])
  | 0, false => ([(0,false),(2,false),(4,false),(3,true)],[(1,false)])
  | 1, true => ([(3,false)],[(0,true),(5,false),(1,false),(2,false)])
  | 1, false => ([(3,false),(4,false),(0,true)],[(1,false),(2,false)])
  | 2, true => ([(1,false)],[(2,true),(5,false),(0,false),(3,false)])
  | 2, false => ([(1,false),(4,false),(2,true)],[(0,false),(3,false)])
  | 3, true => ([(2,false),(3,false)],[(1,true),(5,false),(0,false)])
  | 3, false => ([(2,false),(3,false),(4,false),(1,true)],[(0,false)])
  | 4, true => ([(2,true),(0,true),(5,false),(1,false)],[(3,true)])
  | 4, false => ([(2,true),(0,true)],[(1,false),(4,false),(3,true)])
  | 5, true => ([(0,true),(5,false),(1,false),(3,false)],[(2,true)])
  | 5, false => ([(0,true)],[(1,false),(3,false),(4,false),(2,true)])
  | 6, true => ([(0,true),(5,false),(2,false),(3,false)],[(1,true)])
  | 6, false => ([(0,true)],[(2,false),(3,false),(4,false),(1,true)])
  | 7, true => ([(1,true),(5,false),(0,false)],[(3,true),(2,true)])
  | 7, false => ([(1,true)],[(0,false),(4,false),(3,true),(2,true)])
  | 8, true => ([(3,true),(5,false),(0,false),(1,false)],[(2,true)])
  | 8, false => ([(3,true)],[(0,false),(1,false),(4,false),(2,true)])
  | 9, true => ([(3,true),(5,false),(0,false),(2,false)],[(1,true)])
  | 9, false => ([(3,true)],[(0,false),(2,false),(4,false),(1,true)])
  | 10, true => ([(3,true),(1,true),(5,false),(2,false)],[(0,true)])
  | 10, false => ([(3,true),(1,true)],[(2,false),(4,false),(0,true)])
  | _, true => ([(2,true),(5,false),(3,false)],[(1,true),(0,true)])
  | _, false => ([(2,true)],[(3,false),(4,false),(1,true),(0,true)])

-- Choose an endpoint and a common supersequence of the two relevant
-- lists of blocks, after reversing the second list.
private def certificate : ℕ → ℕ → Bool × Label
  | 0, 1 => (false,[(0,false),(2,false),(4,false),(3,true),(1,false),(5,false)])
  | 0, 2 => (true,[(3,true),(0,true),(5,false),(1,false),(2,false),(4,false)])
  | 0, 3 => (true,[(3,true),(0,true),(5,false),(1,false),(2,false),(4,false)])
  | 0, 4 => (false,[(0,false),(2,false),(4,false),(3,true),(1,false),(5,false)])
  | 0, 5 => (true,[(3,true),(5,false),(1,false),(2,false),(0,false),(4,false)])
  | 0, 6 => (true,[(3,true),(5,false),(1,false),(0,false),(2,false),(4,false)])
  | 0, 7 => (false,[(0,false),(2,false),(4,false),(3,true),(1,false),(5,false)])
  | 0, 8 => (true,[(3,true),(5,false),(1,false),(2,false),(0,false),(4,false)])
  | 0, 9 => (true,[(3,true),(5,false),(1,false),(0,false),(2,false),(4,false)])
  | 0, 10 => (true,[(3,true),(5,false),(1,false),(0,false),(2,false),(4,false)])
  | 0, 11 => (true,[(3,true),(5,false),(0,false),(1,false),(2,false),(4,false)])
  | 1, 2 => (true,[(3,true),(0,true),(5,false),(1,false),(2,false),(4,false)])
  | 1, 3 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 4 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 5 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 6 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 7 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 8 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 9 => (true,[(0,true),(5,false),(1,false),(2,false),(3,false),(4,false)])
  | 1, 10 => (false,[(1,false),(3,false),(4,false),(0,true),(2,false),(5,false)])
  | 1, 11 => (false,[(3,false),(4,false),(0,true),(2,false),(1,false),(5,false)])
  | 2, 3 => (false,[(1,false),(4,false),(3,true),(2,true),(0,false),(5,false)])
  | 2, 4 => (true,[(2,true),(5,false),(0,false),(3,false),(1,false),(4,false)])
  | 2, 5 => (false,[(1,false),(4,false),(2,true),(0,false),(3,false),(5,false)])
  | 2, 6 => (true,[(2,true),(5,false),(0,false),(3,false),(1,false),(4,false)])
  | 2, 7 => (false,[(1,false),(4,false),(2,true),(0,false),(3,false),(5,false)])
  | 2, 8 => (false,[(1,false),(4,false),(2,true),(3,false),(0,false),(5,false)])
  | 2, 9 => (true,[(2,true),(5,false),(0,false),(3,false),(1,false),(4,false)])
  | 2, 10 => (true,[(2,true),(5,false),(0,false),(3,false),(1,false),(4,false)])
  | 2, 11 => (true,[(2,true),(5,false),(0,false),(3,false),(1,false),(4,false)])
  | 3, 4 => (true,[(1,true),(5,false),(0,false),(3,false),(2,false),(4,false)])
  | 3, 5 => (true,[(1,true),(5,false),(0,false),(2,false),(3,false),(4,false)])
  | 3, 6 => (false,[(2,false),(3,false),(4,false),(1,true),(0,false),(5,false)])
  | 3, 7 => (true,[(1,true),(5,false),(0,false),(2,false),(3,false),(4,false)])
  | 3, 8 => (true,[(1,true),(5,false),(0,false),(2,false),(3,false),(4,false)])
  | 3, 9 => (false,[(2,false),(3,false),(4,false),(1,true),(0,false),(5,false)])
  | 3, 10 => (true,[(1,true),(5,false),(0,false),(2,false),(3,false),(4,false)])
  | 3, 11 => (false,[(2,false),(3,false),(4,false),(1,true),(0,false),(5,false)])
  | 4, 5 => (true,[(3,true),(2,false),(0,false),(1,false),(4,false),(5,false)])
  | 4, 6 => (true,[(3,true),(1,false),(0,false),(2,false),(4,false),(5,false)])
  | 4, 7 => (false,[(2,true),(0,true),(1,false),(3,false),(4,false),(5,false)])
  | 4, 8 => (true,[(3,true),(2,false),(0,false),(1,false),(4,false),(5,false)])
  | 4, 9 => (true,[(3,true),(1,false),(0,false),(2,false),(4,false),(5,false)])
  | 4, 10 => (true,[(3,true),(0,false),(1,false),(2,false),(4,false),(5,false)])
  | 4, 11 => (true,[(3,true),(0,false),(1,false),(2,false),(4,false),(5,false)])
  | 5, 6 => (true,[(2,true),(1,false),(0,false),(3,false),(4,false),(5,false)])
  | 5, 7 => (false,[(0,true),(1,false),(2,false),(3,false),(4,false),(5,false)])
  | 5, 8 => (false,[(0,true),(3,false),(1,false),(2,false),(4,false),(5,false)])
  | 5, 9 => (true,[(2,true),(1,false),(0,false),(3,false),(4,false),(5,false)])
  | 5, 10 => (true,[(2,true),(0,false),(1,false),(3,false),(4,false),(5,false)])
  | 5, 11 => (true,[(2,true),(0,false),(1,false),(3,false),(4,false),(5,false)])
  | 6, 7 => (true,[(1,true),(2,false),(3,false),(0,false),(4,false),(5,false)])
  | 6, 8 => (true,[(1,true),(2,false),(0,false),(3,false),(4,false),(5,false)])
  | 6, 9 => (false,[(0,true),(3,false),(1,false),(2,false),(4,false),(5,false)])
  | 6, 10 => (true,[(1,true),(0,false),(2,false),(3,false),(4,false),(5,false)])
  | 6, 11 => (false,[(0,true),(2,false),(1,false),(3,false),(4,false),(5,false)])
  | 7, 8 => (false,[(1,true),(3,false),(0,false),(2,false),(4,false),(5,false)])
  | 7, 9 => (true,[(3,true),(2,true),(1,false),(0,false),(4,false),(5,false)])
  | 7, 10 => (true,[(3,true),(2,true),(0,false),(1,false),(4,false),(5,false)])
  | 7, 11 => (true,[(3,true),(2,true),(0,false),(1,false),(4,false),(5,false)])
  | 8, 9 => (true,[(2,true),(1,false),(0,false),(3,false),(4,false),(5,false)])
  | 8, 10 => (true,[(2,true),(0,false),(1,false),(3,false),(4,false),(5,false)])
  | 8, 11 => (true,[(2,true),(0,false),(1,false),(3,false),(4,false),(5,false)])
  | 9, 10 => (true,[(1,true),(0,false),(2,false),(3,false),(4,false),(5,false)])
  | 9, 11 => (false,[(3,true),(2,false),(0,false),(1,false),(4,false),(5,false)])
  | 10, 11 => (false,[(3,true),(1,true),(2,false),(0,false),(4,false),(5,false)])
  | _, _ => (false,[])

private def side (i : ℕ) (r : Bool) :=
  if r then (parts i r).2 else (parts i r).1

private def Valid (i j : ℕ) : Prop :=
  let (r,t) := certificate i j
  (t.map Prod.fst).Perm [0,1,2,3,4,5] ∧ side i r <+ t ∧ opposite (side j r) <+ t

set_option maxHeartbeats 1300000
private lemma checked {i j : ℕ} (ij : i < j) (hj : j < 12) : Valid i j := by
  have hi : i < 12 := ij.trans hj
  interval_cases i <;> interval_cases j <;> first | omega | (unfold Valid; decide)

private lemma unpack {i : ℕ} (hi : i < 12) (x y : Fin n) (b : Box n) (r : Bool) :
    (parts i r).1.flatMap (entry x y b) ++ [if r then x else y] ++
      (parts i r).2.flatMap (entry x y b) = trial x y b i := by
  interval_cases i <;> cases r <;> simp [parts,entry,raw,trial,row,List.append_assoc]

lemma good {x y : Fin n} {F : Fam n} (h : Separate F x y) : Fits F x y := by
  intro b hb i hi j hj ij f g
  obtain ⟨r,t,e⟩ : ∃ r t, certificate i j = (r,t) :=
    ⟨_,_,rfl⟩
  have v := checked ij hj
  rw [Valid,e] at v
  have nd := nodup hb v.1
  have left := v.2.1.flatMap (entry x y b)
  have right := v.2.2.flatMap (entry x y b)
  rw [reverse_read] at right
  rw [← unpack hi x y b r] at f
  rw [← unpack hj x y b r] at g
  cases r
  · exact block' h nd f g left right
  exact block h nd f g left right

end URankRoles
open URankRoles

theorem ulam_separate_endpoints {n : ℕ} (hn : 3 ≤ n) {x y : Fin n} (xy : x ≠ y)
    (F : Fam n) (h : Separate F x y) :
    (2 * (n+1) * F.card + 2 * (∑ w ∈ F, pos w x) ≤
      (n+1)*n.descFactorial (n-3) + 2 * (∑ w ∈ F, pos w y)) ∧
    F.card ≤ n.descFactorial (n-3) ∧
    (n.descFactorial (n-3) ≤ F.card →
      ∃ (Q : Pool n) (z : Word n), Q.card = n-3 ∧ F = cylinder z Q) := by
  have r := ulam_four_list_rank hn xy F (good h)
  refine ⟨r,?_⟩
  by_cases big : n.descFactorial (n-3) ≤ F.card
  · refine (ulam_gap_rigidity hn xy F (anti h) ?_).2
    have cost : (∑ w ∈ F, pos w y) ≤ (∑ w ∈ F, pos w x) + ∑ w ∈ F, (pos w y - pos w x) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun w _ => by omega
    nlinarith only [cost,r,Nat.mul_le_mul_left (n+1) big]
  exact ⟨(not_le.mp big).le,fun z => (big z).elim⟩
