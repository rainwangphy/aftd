import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_three_two_orders

Topic: combinatorics   Node: 090163d89958

Provenance: original. Related work: IN-3823, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/triples.md. A sharp bound with equality for all n under a restriction on the number of orders induced on a single triple. The common subsequence of each pair need not involve the specified labels. The result concerns actual anticodes, not just the numerical projection relaxation.

Let n be a natural number at least 3. Take six arbitrary labels x,y,z,i,j,k in Fin n with the set {i,j,k} equal to {x,y,z} as finite sets of labels (UBound.Pool n). These are two arbitrary ordered triples with the same underlying set, in any relative permutation, possibly even identical. Let F be a finite family of permutations on these n labels (UBound.Fam n). Assume UBound.Anti F (n−3), meaning that for every pair of members the longest common subsequence has length at least n−(n−3). For every a in F suppose either UBound.pos a x < UBound.pos a y < UBound.pos a z, or UBound.pos a i < UBound.pos a j < UBound.pos a k, where pos is the position of a label in a permutation. Then F.card is at most the descending factorial n.descFactorial (n−3), equal to n!/6. Moreover if n.descFactorial (n−3) is at most F.card, there exists a permutation a (UBound.Word n) such that F is exactly UBound.cylinder a Q with Q the complement of {x,y,z} in the full set of labels. This cylinder consists of all permutations inducing the same order as a on {x,y,z}.
-/

set_option maxHeartbeats 1200000
section

namespace UStar
open scoped List

abbrev Row (n : ℕ) := List (Fin n)
variable {n : ℕ}

def Starts (x y z : Fin n) (w : Row n) : Prop :=
  ∃ A B C D : Row n, w = A ++ [x] ++ B ++ [y] ++ C ++ [z] ++ D

def Flip (a b : Row n) : Prop :=
  ∃ s t : Row n, s <+ a ∧ t <+ a ∧ s.reverse <+ b ∧ t.reverse <+ b ∧
    ∀ i ∈ a, i ∈ s ∨ i ∈ t

@[reducible] def Domain (x y z : Fin n) :=
  {p : Row n × ℕ // p.1.Perm (List.finRange n) ∧ Starts x y z p.1 ∧ p.2 ≤ n}

private structure Frame (n : ℕ) where
  a : Row n
  b : Row n
  c : Row n
  d : Row n
  j : ℕ

private def build (x y z : Fin n) (w : Frame n) : Row n :=
  w.a ++ [x] ++ w.b ++ [y] ++ w.c ++ [z] ++ w.d

private def limit (w : Frame n) : ℕ :=
  w.a.length + 1 + w.b.length + 1 + w.c.length + 1 + w.d.length

private lemma build_length (x y z : Fin n) (w : Frame n) :
    (build x y z w).length = limit w := by
  simp only [build, limit, List.length_append, List.length_cons, List.length_nil]

private lemma separate (x : Fin n) {A B C D : Row n}
    (eq : A ++ (x :: B) = C ++ (x :: D)) (nd : (A ++ (x :: B)).Nodup) :
    A = C ∧ B = D := by
  have nd' : (C ++ (x :: D)).Nodup := eq ▸ nd
  have na : x ∉ A := fun h => List.disjoint_of_nodup_append nd h (by simp)
  have nc : x ∉ C := fun h => List.disjoint_of_nodup_append nd' h (by simp)
  have len := congrArg (List.idxOf x) eq
  simp only [List.idxOf_append_of_notMem na, List.idxOf_append_of_notMem nc,
    List.idxOf_cons_self, Nat.add_zero] at len
  obtain ⟨e,r⟩ := List.append_inj eq len
  exact ⟨e,(List.cons.inj r).2⟩

private lemma frame_inj (x y z : Fin n) {v w : Frame n}
    (eq : build x y z v = build x y z w) (cut : v.j = w.j)
    (nd : (build x y z v).Nodup) : v = w := by
  rcases v with ⟨a,b,c,d,i⟩
  rcases w with ⟨a',b',c',d',j⟩
  change i = j at cut
  simp only [build,List.append_assoc,List.cons_append,List.nil_append] at eq nd
  obtain ⟨ea,r⟩ := separate x eq nd
  have nd₂ := (List.nodup_cons.mp (List.Nodup.of_append_right nd)).2
  obtain ⟨eb,s⟩ := separate y r nd₂
  have nd₃ := (List.nodup_cons.mp (List.Nodup.of_append_right nd₂)).2
  obtain ⟨ec,ed⟩ := separate z s nd₃
  rw [ea,eb,ec,ed,cut]

-- Splitting the gap containing the cut gives five pieces in reading order.
private inductive Gap
  | g0 | g1 | g2 | g3

private structure Pieces (n : ℕ) where
  gap : Gap
  a : Row n
  b : Row n
  c : Row n
  d : Row n
  e : Row n

private def pack (p : Pieces n) : Frame n :=
  match p.gap with
  | .g0 => ⟨p.a ++ p.b,p.c,p.d,p.e,p.a.length⟩
  | .g1 => ⟨p.a,p.b ++ p.c,p.d,p.e,p.a.length+1+p.b.length⟩
  | .g2 => ⟨p.a,p.b,p.c ++ p.d,p.e,p.a.length+1+p.b.length+1+p.c.length⟩
  | .g3 => ⟨p.a,p.b,p.c,p.d ++ p.e,p.a.length+1+p.b.length+1+p.c.length+1+p.d.length⟩

private def unpack (w : Frame n) : Pieces n :=
  if w.j ≤ w.a.length then
    ⟨.g0,w.a.take w.j,w.a.drop w.j,w.b,w.c,w.d⟩
  else if w.j ≤ w.a.length+1+w.b.length then
    ⟨.g1,w.a,w.b.take (w.j-(w.a.length+1)),w.b.drop (w.j-(w.a.length+1)),w.c,w.d⟩
  else if w.j ≤ w.a.length+1+w.b.length+1+w.c.length then
    ⟨.g2,w.a,w.b,w.c.take (w.j-(w.a.length+1+w.b.length+1)),
      w.c.drop (w.j-(w.a.length+1+w.b.length+1)),w.d⟩
  else
    ⟨.g3,w.a,w.b,w.c,w.d.take (w.j-(w.a.length+1+w.b.length+1+w.c.length+1)),
      w.d.drop (w.j-(w.a.length+1+w.b.length+1+w.c.length+1))⟩

private lemma cut_bound (p : Pieces n) : (pack p).j ≤ limit (pack p) := by
  rcases p with ⟨k,a,b,c,d,e⟩
  cases k <;> simp only [pack,limit,List.length_append] <;> omega

private lemma pack_unpack (w : Frame n) (h : w.j ≤ limit w) : pack (unpack w) = w := by
  rcases w with ⟨a,b,c,d,j⟩
  dsimp only [limit] at h
  dsimp only [unpack]
  by_cases h0 : j ≤ a.length
  · simp only [if_pos h0, pack, List.take_append_drop, List.length_take, min_eq_left h0]
  by_cases h1 : j ≤ a.length+1+b.length
  · have lo : a.length+1 ≤ j := by omega
    have hi : j-(a.length+1) ≤ b.length := by omega
    simp only [if_neg h0, if_pos h1, pack, List.take_append_drop, List.length_take,
      min_eq_left hi, Nat.add_sub_of_le lo]
  by_cases h2 : j ≤ a.length+1+b.length+1+c.length
  · have lo : a.length+1+b.length+1 ≤ j := by omega
    have hi : j-(a.length+1+b.length+1) ≤ c.length := by omega
    simp only [if_neg h0, if_neg h1, if_pos h2, pack, List.take_append_drop, List.length_take,
      min_eq_left hi, Nat.add_sub_of_le lo]
  have lo : a.length+1+b.length+1+c.length+1 ≤ j := by omega
  have hi : j-(a.length+1+b.length+1+c.length+1) ≤ d.length := by omega
  simp only [if_neg h0, if_neg h1, if_neg h2, pack, List.take_append_drop, List.length_take,
    min_eq_left hi, Nat.add_sub_of_le lo]

private lemma unpack_pack (p : Pieces n) : unpack (pack p) = p := by
  rcases p with ⟨k,a,b,c,d,e⟩
  cases k <;> simp only [pack,unpack,List.length_append] <;>
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_cancel_left,List.take_left,List.drop_left]

-- The first trace contains x. The second contains y then z.
-- With mid true, x lies between y and z in the full row.
private def arrange (mid : Bool) (p : Pieces n) : Pieces n :=
  match mid, p.gap with
  | false, .g3 => ⟨p.gap,p.a,p.b,p.d,p.c,p.e⟩
  | false, _ => p
  | true, .g0 => ⟨p.gap,p.a,p.b,p.d,p.c,p.e⟩
  | true, .g2 => ⟨p.gap,p.b,p.a,p.c,p.d,p.e⟩
  | true, _ => ⟨p.gap,p.b,p.a,p.d,p.c,p.e⟩

private lemma arrange_twice (mid : Bool) (p : Pieces n) : arrange mid (arrange mid p) = p := by
  rcases p with ⟨k,a,b,c,d,e⟩
  cases mid <;> cases k <;> rfl

private def headOf (mid : Bool) (x y : Fin n) :=
  match mid with
  | false => x
  | true => y

private abbrev Slice (mid : Bool) (x y z : Fin n) :=
  Domain (headOf mid x y) (headOf mid y x) z

private def emit (mid : Bool) (x y z : Fin n) (p : Pieces n) : Row n × ℕ :=
  (build (headOf mid x y) (headOf mid y x) z (pack (arrange mid p)), (pack (arrange mid p)).j)

private lemma emit_inj (mid : Bool) (x y z : Fin n) {p q : Pieces n}
    (eq : emit mid x y z p = emit mid x y z q)
    (h : (emit mid x y z p).1.Perm (List.finRange n)) : p = q := by
  have he : pack (arrange mid p) = pack (arrange mid q) :=
    frame_inj (headOf mid x y) (headOf mid y x) z
      (v := pack (arrange mid p)) (w := pack (arrange mid q)) (congrArg Prod.fst eq)
      (congrArg Prod.snd eq) (h.nodup_iff.mpr (List.nodup_finRange n))
  have e := congrArg (fun w => arrange mid (unpack w)) he
  simpa only [unpack_pack,arrange_twice] using e

private lemma represent (mid : Bool) (x y z : Fin n) (r : Slice mid x y z) :
    ∃ p : Pieces n, emit mid x y z p = r.val := by
  obtain ⟨a,b,c,d,h⟩ := r.property.2.1
  let w : Frame n := ⟨a,b,c,d,r.val.2⟩
  have eq : build (headOf mid x y) (headOf mid y x) z w = r.val.1 := h.symm
  have bound : w.j ≤ limit w := by
    rw [← build_length (headOf mid x y) (headOf mid y x) z w,eq,
      r.property.1.length_eq,List.length_finRange]
    exact r.property.2.2
  refine ⟨arrange mid (unpack w),?_⟩
  unfold emit
  rw [arrange_twice,pack_unpack w bound]
  exact Prod.ext eq rfl

private def Traces (w s t : Row n) : Prop :=
  s <+ w ∧ t <+ w ∧ (s ++ t).Perm w

private lemma startL (A : Row n) : Traces A A [] :=
  ⟨List.Sublist.refl _,List.nil_sublist _,by simp⟩

private lemma startR (A : Row n) : Traces A [] A :=
  ⟨List.nil_sublist _,List.Sublist.refl _,by simp⟩

private lemma addL (A : Row n) {w s t : Row n} (h : Traces w s t) :
    Traces (w ++ A) (s ++ A) t := by
  refine ⟨h.1.append_right _, h.2.1.trans (List.sublist_append_left _ _),?_⟩
  refine List.Perm.trans ?_ (h.2.2.append_right A)
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_append]
  omega

private lemma addR (A : Row n) {w s t : Row n} (h : Traces w s t) :
    Traces (w ++ A) s (t ++ A) := by
  refine ⟨h.1.trans (List.sublist_append_left _ _), h.2.1.append_right _,?_⟩
  simpa only [List.append_assoc] using h.2.2.append_right A

private def leftTrace (x : Fin n) (p : Pieces n) := p.a ++ [x] ++ p.c
private def rightTrace (y z : Fin n) (p : Pieces n) := p.b ++ [y] ++ p.d ++ [z] ++ p.e

private lemma layout (mid : Bool) (x y z : Fin n) (p : Pieces n) :
    Traces (emit mid x y z p).1 (leftTrace x p) (rightTrace y z p) := by
  rcases p with ⟨k,a,b,c,d,e⟩
  cases mid <;> cases k <;>
    dsimp only [emit, headOf, build, pack, arrange, leftTrace, rightTrace]
  · simpa only [List.append_assoc,List.nil_append] using
      (startL a |> addR b |> addL [x] |> addL c |> addR [y] |> addR d |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startL a |> addL [x] |> addR b |> addL c |> addR [y] |> addR d |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startL a |> addL [x] |> addR b |> addR [y] |> addL c |> addR d |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startL a |> addL [x] |> addR b |> addR [y] |> addR d |> addR [z] |> addL c |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startL a |> addR b |> addR [y] |> addR d |> addL [x] |> addL c |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startR b |> addR [y] |> addL a |> addR d |> addL [x] |> addL c |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startR b |> addR [y] |> addL a |> addL [x] |> addL c |> addR d |> addR [z] |> addR e)
  · simpa only [List.append_assoc,List.nil_append] using
      (startR b |> addR [y] |> addL a |> addL [x] |> addR d |> addR [z] |> addL c |> addR e)

private def dual (p : Pieces n) : Pieces n :=
  ⟨p.gap,p.c.reverse,p.e.reverse,p.a.reverse,p.d.reverse,p.b.reverse⟩

private lemma dual_twice (p : Pieces n) : dual (dual p) = p := by
  cases p
  simp [dual]

private lemma certificate (src dst : Bool) (x y z : Fin n) (p : Pieces n) :
    (emit dst x z y (dual p)).1.Perm (emit src x y z p).1 ∧
      Flip (emit src x y z p).1 (emit dst x z y (dual p)).1 := by
  have u := layout src x y z p
  have v := layout dst x z y (dual p)
  have l : leftTrace x (dual p) = (leftTrace x p).reverse := by
    simp [leftTrace,dual,List.append_assoc]
  have r : rightTrace z y (dual p) = (rightTrace y z p).reverse := by
    simp [rightTrace,dual,List.append_assoc]
  rw [l,r] at v
  constructor
  · exact v.2.2.symm.trans (((List.reverse_perm _).append (List.reverse_perm _)).trans u.2.2)
  exact ⟨_,_,u.1,u.2.1,v.1,v.2.1,fun i hi => List.mem_append.mp (u.2.2.mem_iff.mpr hi)⟩

private noncomputable def pick (mid : Bool) (x y z : Fin n) (r : Slice mid x y z) : Pieces n :=
  Classical.choose (represent mid x y z r)

private lemma pick_spec (mid : Bool) (x y z : Fin n) (r : Slice mid x y z) :
    emit mid x y z (pick mid x y z r) = r.val :=
  Classical.choose_spec (represent mid x y z r)

private def asDomain (mid : Bool) (x y z : Fin n) (p : Pieces n)
    (h : (emit mid x y z p).1.Perm (List.finRange n)) : Slice mid x y z := by
  have bound : (emit mid x y z p).2 ≤ (emit mid x y z p).1.length := by
    simp only [emit,build_length]
    exact cut_bound _
  rw [h.length_eq,List.length_finRange] at bound
  let w := pack (arrange mid p)
  exact ⟨emit mid x y z p,h,⟨w.a,w.b,w.c,w.d,rfl⟩,bound⟩

private noncomputable def move (src dst : Bool) (x y z : Fin n) (r : Slice src x y z) :
    Slice dst x z y :=
  asDomain dst x z y (dual (pick src x y z r)) (by
    refine (certificate src dst x y z (pick src x y z r)).1.trans ?_
    rw [pick_spec]
    exact r.property.1)

private lemma move_val (src dst : Bool) (x y z : Fin n) (r : Slice src x y z) :
    (move src dst x y z r).val = emit dst x z y (dual (pick src x y z r)) := rfl

private lemma move_back (src dst : Bool) (x y z : Fin n) (r : Slice src x y z) :
    move dst src x z y (move src dst x y z r) = r := by
  have undo : pick dst x z y (move src dst x y z r) = dual (pick src x y z r) := by
    refine emit_inj dst x z y ?_ ?_
    · rw [pick_spec,move_val]
    rw [pick_spec]
    exact (move src dst x y z r).property.1
  apply Subtype.ext
  rw [move_val,undo,dual_twice,pick_spec]

private def reflectRow (x y z : Fin n) (p : Domain x y z) : Domain z y x := by
  refine ⟨(p.val.1.reverse,p.val.2),(List.reverse_perm _).trans p.property.1,?_,p.property.2.2⟩
  obtain ⟨a,b,c,d,h⟩ := p.property.2.1
  refine ⟨d.reverse,c.reverse,b.reverse,a.reverse,?_⟩
  simp [h,List.append_assoc]

private lemma reflectRow_twice (x y z : Fin n) (p : Domain x y z) :
    reflectRow z y x (reflectRow x y z p) = p := by
  apply Subtype.ext
  exact Prod.ext (List.reverse_reverse _) rfl

private def reflectEquiv (x y z : Fin n) : Domain x y z ≃ Domain z y x :=
  ⟨reflectRow x y z,reflectRow z y x,reflectRow_twice x y z,reflectRow_twice z y x⟩

private lemma reflect_flip {a b : Row n} (h : Flip a b) : Flip a.reverse b.reverse := by
  obtain ⟨s,t,sa,ta,sb,tb,cov⟩ := h
  refine ⟨s.reverse,t.reverse,sa.reverse,ta.reverse,sb.reverse,tb.reverse,?_⟩
  intro i hi
  simpa only [List.mem_reverse] using cov i (List.mem_reverse.mp hi)

end UStar

end

section

namespace UStar
open UBound Finset
variable {n : ℕ}

def line (a : Word n) : Row n := (List.finRange n).map a

lemma line_perm (a : Word n) : (line a).Perm (List.finRange n) :=
  Equiv.Perm.map_finRange_perm a

lemma line_inj : Function.Injective (@line n) := by
  intro a b h
  simp only [line, ← List.ofFn_eq_map] at h
  exact Equiv.ext (congrFun (List.ofFn_injective h))

lemma line_surj {w : Row n} (h : w.Perm (List.finRange n)) :
    ∃ a : Word n, line a = w := by
  have len : w.length = n := h.length_eq.trans List.length_finRange
  let f : Fin n → Fin n := fun i => w[i.val]'(by omega)
  have e : List.ofFn f = w := by
    apply List.ext_getElem
    · rw [List.length_ofFn, len]
    · intro i hi hj
      simp only [List.getElem_ofFn, f]
  have inj : Function.Injective f := by
    rw [← List.nodup_ofFn, e]
    exact h.symm.nodup (List.nodup_finRange _)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  change (List.finRange n).map f = w
  rwa [← List.ofFn_eq_map]

private lemma line_all (a : Word n) (x : Fin n) : x ∈ line a :=
  (line_perm a).symm.subset (List.mem_finRange x)

private lemma line_pairs (a : Word n) :
    (line a).Pairwise (fun x y => pos a x < pos a y) := by
  rw [line, ← List.ofFn_eq_map, List.pairwise_ofFn]
  intro i j h
  simpa only [pos, Equiv.symm_apply_apply] using (Fin.lt_def.mp h)

lemma starts_iff (x y z : Fin n) (a : Word n) :
    Starts x y z (line a) ↔ pos a x < pos a y ∧ pos a y < pos a z := by
  have pw := line_pairs a
  constructor
  · rintro ⟨A, B, C, D, eq⟩
    rw [eq] at pw
    simp only [List.append_assoc, List.cons_append, List.nil_append] at pw
    have hx := List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1
    have hy := List.pairwise_cons.mp (List.pairwise_append.mp hx.2).2.1
    exact ⟨hx.1 y (by simp), hy.1 z (by simp)⟩
  · rintro ⟨xy, yz⟩
    obtain ⟨L, R, e⟩ := List.append_of_mem (line_all a y)
    rw [e] at pw
    have left (u : Fin n) (hu : u ∈ L) : pos a u < pos a y :=
      (List.pairwise_append.mp pw).2.2 u hu y (by simp)
    have right (u : Fin n) (hu : u ∈ R) : pos a y < pos a u :=
      (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 u hu
    have xl : x ∈ L := by
      have h := line_all a x
      rw [e, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact h
      · exact (xy.ne (congrArg (pos a) h)).elim
      · exact (lt_asymm xy (right x h)).elim
    have zr : z ∈ R := by
      have h := line_all a z
      rw [e, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact (lt_asymm yz (left z h)).elim
      · exact (yz.ne (congrArg (pos a) h.symm)).elim
      · exact h
    obtain ⟨A, B, ab⟩ := List.append_of_mem xl
    obtain ⟨C, D, cd⟩ := List.append_of_mem zr
    refine ⟨A, B, C, D, ?_⟩
    rw [e, ab, cd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

lemma flip_bad (a b : Word n) (h : Flip (line a) (line b)) : ulam_lcs n a b ≤ 2 := by
  classical
  obtain ⟨s, t, sa, ta, sb, tb, cover⟩ := h
  unfold ulam_lcs
  apply Finset.sup_le
  intro V hV
  have same : Same a b V := (mem_filter.mp hV).2
  have one (u : Row n) (ua : List.Sublist u (line a))
      (ub : List.Sublist u.reverse (line b)) :
      (V.filter fun j => j ∈ u).card ≤ 1 := by
    have pa := (line_pairs a).sublist ua
    have pb := List.pairwise_reverse.mp ((line_pairs b).sublist ub)
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨vx, ux⟩ := mem_filter.mp hx
    obtain ⟨vy, uy⟩ := mem_filter.mp hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ux
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp uy
    rcases lt_trichotomy i j with ij | ij | ij
    · exact (lt_asymm ((same _ vx _ vy).mp (pa.rel_get_of_lt ij))
        (pb.rel_get_of_lt ij)).elim
    · exact congrArg u.get ij
    · exact (lt_asymm ((same _ vy _ vx).mp (pa.rel_get_of_lt ij))
        (pb.rel_get_of_lt ij)).elim
  have sub : V ⊆ (V.filter fun j => j ∈ s) ∪ (V.filter fun j => j ∈ t) := by
    intro x hx
    rcases cover x (line_all a x) with hs | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, ht⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (one s sa sb) (one t ta tb))

end UStar

end

section

namespace UStar
variable {n : ℕ}

lemma tail_symm (f : Row n → Prop)
    (rot : ∀ A B C : Row n, f (A ++ B ++ C) ↔ f (B ++ A ++ C))
    {s t : Row n} (p : s.Perm t) : f s ↔ f t := by
  have move (A B : Row n) : f (A ++ B) ↔ f (B ++ A) := by
    simpa only [List.append_nil] using rot A B []
  suffices h : ∀ A : Row n, f (A ++ s) ↔ f (A ++ t) by
    simpa only [List.nil_append] using h []
  induction p with
  | nil => exact fun _ => Iff.rfl
  | cons x _ ih =>
    intro A
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (A ++ [x])
  | swap x y v =>
    intro A
    rw [move A, move A]
    simpa only [List.cons_append, List.nil_append] using rot [y] [x] (v ++ A)
  | trans _ _ ih₁ ih₂ => exact fun A => (ih₁ A).trans (ih₂ A)

end UStar

end

section

namespace UStar
variable {n : ℕ}

lemma linked (src : Bool) (x y z : Fin n) (H : Row n → Prop)
    (gap : ∀ (p : Pieces n) (g : Gap),
      H (emit src x y z p).1 ↔ H (emit src x y z {p with gap := g}).1)
    {a b : Row n} (ab : a.Perm b)
    (ha : Starts (headOf src x y) (headOf src y x) z a)
    (hb : Starts (headOf src x y) (headOf src y x) z b) : H a ↔ H b := by
  let G (P Q R S : Row n) :=
    H (P ++ [headOf src x y] ++ Q ++ [headOf src y x] ++ R ++ [z] ++ S)
  have first (P Q S : Row n) : G P Q [] S ↔ G [] (P ++ Q) [] S := by
    unfold G
    cases src
    · simpa only [emit,build,pack,arrange,headOf,List.nil_append,List.append_nil,List.append_assoc]
        using gap ⟨.g0,[],P,Q,[],S⟩ .g1
    · simpa only [emit,build,pack,arrange,headOf,List.nil_append,List.append_nil,List.append_assoc]
        using gap ⟨.g0,P,[],[],Q,S⟩ .g1
  have middle (Q S : Row n) : G [] Q [] S ↔ G [] [] Q S := by
    unfold G
    cases src
    · simpa only [emit,build,pack,arrange,headOf,List.nil_append,List.append_nil,List.append_assoc]
        using gap ⟨.g1,[],[],Q,[],S⟩ .g2
    · simpa only [emit,build,pack,arrange,headOf,List.nil_append,List.append_nil,List.append_assoc]
        using gap ⟨.g1,[],[],[],Q,S⟩ .g2
  have lastGap (P Q A B C : Row n) : G P Q (A ++ B) C ↔ G P Q B (A ++ C) := by
    unfold G
    cases src
    · simpa only [emit,build,pack,arrange,headOf,List.append_assoc]
        using gap ⟨.g2,P,Q,A,B,C⟩ .g3
    · simpa only [emit,build,pack,arrange,headOf,List.append_assoc]
        using gap ⟨.g2,Q,P,A,B,C⟩ .g3
  have slide (P Q R S : Row n) : G P Q R S ↔ G P Q [] (R ++ S) := by
    simpa only [List.append_nil] using lastGap P Q R [] S
  -- Empty the gap before z first, so both layouts preserve the order of the tail.
  have collapse (P Q R S : Row n) : G P Q R S ↔ G [] [] [] (P ++ Q ++ R ++ S) := by
    calc
      _ ↔ G P Q [] (R ++ S) := slide P Q R S
      _ ↔ G [] (P ++ Q) [] (R ++ S) := first P Q (R ++ S)
      _ ↔ G [] [] (P ++ Q) (R ++ S) := middle (P ++ Q) (R ++ S)
      _ ↔ _ := by simpa only [List.append_assoc] using slide [] [] (P ++ Q) (R ++ S)
  have rot (A B C : Row n) :
      G [] [] [] (A ++ B ++ C) ↔ G [] [] [] (B ++ A ++ C) := by
    simpa only [List.append_assoc] using
      ((slide [] [] (A ++ B) C).symm.trans
        ((lastGap [] [] A B C).trans (slide [] [] B (A ++ C))))
  obtain ⟨P,Q,R,S,rfl⟩ := ha
  obtain ⟨P',Q',R',S',rfl⟩ := hb
  have tails : (P ++ Q ++ R ++ S).Perm (P' ++ Q' ++ R' ++ S') := by
    apply List.perm_iff_count.mpr
    intro i
    have h := List.perm_iff_count.mp ab i
    simp only [List.count_append] at h ⊢
    omega
  exact (collapse P Q R S).trans
    ((tail_symm (G [] [] []) rot tails).trans (collapse P' Q' R' S').symm)

end UStar

end

section
open UBound Finset
namespace UStar
variable {n : ℕ}

private lemma pureSub (x y z : Fin n) (F : Fam n)
    (pure : ∀ a ∈ F, pos a x < pos a y ∧ pos a y < pos a z) :
    ∀ a ∈ F, F ⊆ cylinder a (univ \ {x,y,z}) ∧
      (univ \ ({x,y,z} : Pool n)).card = n-3 := by
  classical
  intro a ha
  let Q := (univ : Pool n) \ {x,y,z}
  obtain ⟨hxy,hyz⟩ := pure a ha
  have xy : x ≠ y := fun e => (ne_of_lt hxy) (congrArg (pos a) e)
  have yz : y ≠ z := fun e => (ne_of_lt hyz) (congrArg (pos a) e)
  have xz : x ≠ z := fun e => (ne_of_lt (hxy.trans hyz)) (congrArg (pos a) e)
  have hq : Q.card = n-3 := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [xy,xz,yz]
  refine ⟨?_,hq⟩
  intro b hb
  obtain ⟨bxy,byz⟩ := pure b hb
  refine mem_cylinder.mpr ?_
  have eq : univ \ Q = {x,y,z} := by ext i; simp [Q]
  rw [eq]
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega

private lemma cap (x y z : Fin n) (F : Fam n)
    (pure : ∀ a ∈ F, pos a x < pos a y ∧ pos a y < pos a z) :
    F.card ≤ n.descFactorial (n-3) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  obtain ⟨sub,hq⟩ := pureSub x y z F pure a ha
  simpa only [card_cylinder,hq] using card_le_card sub

end UStar

end

section

open UBound Finset
namespace UStar
variable {n : ℕ}

private lemma countFull (hn : 3 ≤ n) (x y z i j k : Fin n) (F : Fam n) (anti : Anti F (n-3))
    (star : ∀ a ∈ F, (pos a x < pos a y ∧ pos a y < pos a z) ∨
        (pos a i < pos a j ∧ pos a j < pos a k))
    (e : Domain x y z ≃ Domain i j k) (op : ∀ p, Flip p.val.1 (e p).val.1) :
    F.card ≤ n.descFactorial (n-3) ∧
      (n.descFactorial (n-3) ≤ F.card → ∀ u : Domain x y z,
        (∃ a ∈ F, line a = u.val.1) ∨ (∃ b ∈ F, line b = (e u).val.1)) := by
  classical
  let G := (univ : Fam n).filter fun a => pos a i < pos a j ∧ pos a j < pos a k
  let R := ↥F × Fin (n+1)
  let T := ↥G × Fin (n+1)
  let rel (p : R) (q : T) :=
    if q.1.val ∈ F then
      p.1.val = q.1.val ∧ p.2 = q.2
    else
      ∃ u : Domain x y z, u.val = (line p.1.val,p.2.val) ∧
        (e u).val = (line q.1.val,q.2.val)
  have reach (p : R) : ∃ q : T, rel p q := by
    let a := p.1.val
    have af : a ∈ F := p.1.property
    rcases star a af with ⟨xy,l⟩ | ⟨xz,l⟩
    · let u : Domain x y z :=
        ⟨(line a,p.2.val),line_perm a,(starts_iff x y z a).mpr ⟨xy,l⟩,Nat.le_of_lt_succ p.2.isLt⟩
      obtain ⟨b,hb⟩ := line_surj (e u).property.1
      have ord : pos b i < pos b j ∧ pos b j < pos b k :=
        (starts_iff i j k b).mp (by rw [hb]; exact (e u).property.2.1)
      have nf : b ∉ F := by
        intro bf
        have sm := flip_bad a b (by rw [hb]; exact op u)
        have lg := anti a af b bf
        omega
      refine ⟨(⟨b,mem_filter.mpr ⟨mem_univ _,ord⟩⟩,
        ⟨(e u).val.2,Nat.lt_succ_of_le (e u).property.2.2⟩), ?_⟩
      dsimp only [rel]
      rw [if_neg nf]
      exact ⟨u,rfl,Prod.ext hb.symm rfl⟩
    · refine ⟨(⟨a,mem_filter.mpr ⟨mem_univ _,xz,l⟩⟩,p.2), ?_⟩
      dsimp only [rel]
      rw [if_pos af]
      exact ⟨rfl,rfl⟩
  choose f hf using reach
  have inj : Function.Injective f := by
    intro p q h
    have hp := hf p
    have hq := hf q
    rw [h] at hp
    unfold rel at hp hq
    by_cases b : (f q).1.val ∈ F
    · rw [if_pos b] at hp hq
      exact Prod.ext (Subtype.ext (hp.1.trans hq.1.symm)) (hp.2.trans hq.2.symm)
    rw [if_neg b] at hp hq
    obtain ⟨u,hu,h1⟩ := hp
    obtain ⟨v,hv,h2⟩ := hq
    have eq := e.injective (Subtype.ext (h1.trans h2.symm))
    rw [eq,hv,Prod.mk.injEq] at hu
    exact Prod.ext (Subtype.ext (line_inj hu.1.symm)) (Fin.ext hu.2.symm)
  have bd : F.card * (n+1) ≤ G.card * (n+1) := by
    simpa only [R,T,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective f inj
  have fg : F.card ≤ G.card := Nat.le_of_mul_le_mul_right bd (by omega)
  have gc := cap i j k G fun _ h => (mem_filter.mp h).2
  refine ⟨fg.trans gc, ?_⟩
  intro size u
  have eq : F.card = G.card := le_antisymm fg (gc.trans size)
  have card : Fintype.card R = Fintype.card T := by
    simp only [R, T, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, eq]
  have surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩).2
  obtain ⟨b, hb⟩ := line_surj (e u).property.1
  by_cases bf : b ∈ F
  · exact Or.inr ⟨b, bf, hb⟩
  -- The tagged copy of b has a preimage, necessarily sent across the given pair.
  have ord : pos b i < pos b j ∧ pos b j < pos b k :=
    (starts_iff i j k b).mp (by rw [hb]; exact (e u).property.2.1)
  let q : T := (⟨b, mem_filter.mpr ⟨mem_univ _, ord⟩⟩,
    ⟨(e u).val.2, Nat.lt_succ_of_le (e u).property.2.2⟩)
  obtain ⟨p, hp⟩ := surj q
  have hit := hf p
  rw [hp] at hit
  dsimp only [rel, q] at hit
  rw [if_neg bf] at hit
  obtain ⟨v, hv, he⟩ := hit
  have heq : (e v).val = (e u).val := he.trans (Prod.ext hb rfl)
  have vu : v = u := e.injective (Subtype.ext heq)
  subst v
  exact Or.inl ⟨p.1.val, p.1.property, (congrArg Prod.fst hv).symm⟩

end UStar

end

section
namespace UStar
open UBound Finset
variable {n : ℕ}

/-- The two orders can be matched on marked rows. If every matched pair meets
the family, its first slice is constant under reorderings of ordinary letters. -/
private def Matching (x y z i j k : Fin n) : Prop :=
  ∃ e : Domain x y z ≃ Domain i j k, (∀ p, Flip p.val.1 (e p).val.1) ∧
    ∀ H : Row n → Prop, (∀ a, H a → a.Perm (List.finRange n)) →
      (∀ a b, H a → H b → ¬ Flip a b) →
      (∀ u : Domain x y z, H u.val.1 ∨ H (e u).val.1) →
      ∀ a b : Row n, a.Perm b → Starts x y z a → Starts x y z b → (H a ↔ H b)

private lemma match_layout (src dst : Bool) (x y z : Fin n) :
    Matching (headOf src x y) (headOf src y x) z (headOf dst x z) (headOf dst z x) y := by
  let e : Slice src x y z ≃ Slice dst x z y :=
    ⟨move src dst x y z,move dst src x z y,move_back src dst x y z,move_back dst src x z y⟩
  refine ⟨e,?_,?_⟩
  · intro u
    have h := (certificate src dst x y z (pick src x y z u)).2
    rw [pick_spec] at h
    exact h
  intro H valid free sat
  have jump (p q : Pieces n) (l : leftTrace x q = leftTrace x p)
      (r : rightTrace y z q = rightTrace y z p) (hp : H (emit src x y z p).1) :
      H (emit src x y z q).1 := by
    have a := layout src x y z p
    have b := layout src x y z q
    rw [l,r] at b
    have ok := b.2.2.symm.trans (a.2.2.trans (valid _ hp))
    let u := asDomain src x y z q ok
    rcases sat u with h | h
    · exact h
    have tag : pick src x y z u = q := by
      apply emit_inj src x y z
      · exact pick_spec src x y z u
      rw [pick_spec]
      exact u.property.1
    exfalso
    apply free _ _ hp h
    change Flip _ (move src dst x y z u).val.1
    rw [move_val,tag]
    have partner := layout dst x z y (dual q)
    have sl : leftTrace x (dual q) = (leftTrace x p).reverse := by
      rw [← l]
      simp [leftTrace,dual,List.append_assoc]
    have sr : rightTrace z y (dual q) = (rightTrace y z p).reverse := by
      rw [← r]
      simp [rightTrace,dual,List.append_assoc]
    rw [sl,sr] at partner
    exact ⟨_,_,a.1,a.2.1,partner.1,partner.2.1,
      fun i hi => List.mem_append.mp (a.2.2.mem_iff.mpr hi)⟩
  have good (p : Pieces n) (g : Gap) :
      H (emit src x y z p).1 ↔ H (emit src x y z {p with gap := g}).1 :=
    ⟨jump p {p with gap := g} rfl rfl,jump {p with gap := g} p rfl rfl⟩
  intro a b ab ha hb
  exact linked src x y z H good ab ha hb

private lemma match_swap (x y z : Fin n) : Matching x y z y x z := by
  obtain ⟨f,h,lift⟩ := show Matching z y x z x y from match_layout false false z y x
  refine ⟨((reflectEquiv x y z).trans f).trans (reflectEquiv z x y),?_,?_⟩
  · intro p
    have he := reflect_flip (h (reflectEquiv x y z p))
    change Flip p.val.1.reverse.reverse (f (reflectEquiv x y z p)).val.1.reverse at he
    rw [List.reverse_reverse] at he
    exact he
  intro H valid free sat a b ab ha hb
  have flipStart (c : Row n) (hc : Starts x y z c) : Starts z y x c.reverse := by
    obtain ⟨A,B,C,D,hc⟩ := hc
    exact ⟨D.reverse,C.reverse,B.reverse,A.reverse,by simp [hc,List.append_assoc]⟩
  have hfull (p : Domain z y x) : H p.val.1.reverse ∨ H (f p).val.1.reverse := by
    have h' := sat (reflectRow z y x p)
    change H p.val.1.reverse ∨
      H (f (reflectRow x y z (reflectRow z y x p))).val.1.reverse at h'
    rwa [reflectRow_twice] at h'
  have res := lift (fun w => H w.reverse)
    (fun c hc => (List.reverse_perm c).symm.trans (valid _ hc))
    (fun _ _ hc hd e => free _ _ hc hd (reflect_flip e))
    hfull a.reverse b.reverse ((List.reverse_perm _).trans (ab.trans (List.reverse_perm _).symm)) (flipStart a ha) (flipStart b hb)
  simpa only [List.reverse_reverse] using res

end UStar

end

open UStar UBound Finset

theorem ulam_three_two_orders {n : ℕ} (hn : 3 ≤ n) (x y z i j k : Fin n)
    (eq : ({i,j,k} : UBound.Pool n) = {x,y,z})
    (F : UBound.Fam n) (anti : UBound.Anti F (n-3))
    (two : ∀ a ∈ F, (UBound.pos a x < UBound.pos a y ∧ UBound.pos a y < UBound.pos a z) ∨
        (UBound.pos a i < UBound.pos a j ∧ UBound.pos a j < UBound.pos a k)) :
    F.card ≤ n.descFactorial (n-3) ∧
      (n.descFactorial (n-3) ≤ F.card →
        ∃ a : UBound.Word n, F = UBound.cylinder a (Finset.univ \ {x,y,z})) := by
  classical
  by_cases no : ∀ a ∈ F, pos a i < pos a j ∧ pos a j < pos a k
  · refine ⟨UStar.cap i j k F no,?_⟩
    intro big
    obtain ⟨a,af⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr (show n-3 ≤ n by omega)).trans_le big)
    obtain ⟨sub,hq⟩ := UStar.pureSub i j k F no a af
    rw [eq] at sub hq
    exact ⟨a,eq_of_subset_of_card_le sub (by rw [card_cylinder,hq]; exact big)⟩
  push Not at no
  obtain ⟨a,ha,h⟩ := no
  have na : ¬ (pos a i < pos a j ∧ pos a j < pos a k) := by omega
  obtain ⟨h1,h2⟩ := (two a ha).resolve_right na
  have xy : x ≠ y := fun e => (ne_of_lt h1) (congrArg (pos a) e)
  have yz : y ≠ z := fun e => (ne_of_lt h2) (congrArg (pos a) e)
  have xz : x ≠ z := fun e => (ne_of_lt (h1.trans h2)) (congrArg (pos a) e)
  have dx : x ∈ ({i,j,k} : Pool n) := by rw [eq]; simp
  have dy : y ∈ ({i,j,k} : Pool n) := by rw [eq]; simp
  have dz : z ∈ ({i,j,k} : Pool n) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at dx dy dz
  have alts : (i=x ∧ j=z ∧ k=y) ∨ (i=z ∧ j=x ∧ k=y) ∨
      (i=y ∧ j=z ∧ k=x) ∨ (i=z ∧ j=y ∧ k=x) ∨ (i=y ∧ j=x ∧ k=z) := by
    grind
  have tr : UStar.Matching x y z i j k := by
    rcases alts with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact match_layout false false _ _ _
    · exact match_layout false true _ _ _
    · exact match_layout true false _ _ _
    · exact match_layout true true _ _ _
    · exact match_swap _ _ _
  obtain ⟨e,op,transport⟩ := tr
  obtain ⟨bd,sat⟩ := countFull hn x y z i j k F anti two e op
  refine ⟨bd,?_⟩
  intro big
  let H (w : Row n) := ∃ b ∈ F, line b = w
  have valid (w : Row n) (h : H w) : w.Perm (List.finRange n) := by
    obtain ⟨b,_,rfl⟩ := h
    exact line_perm b
  have free (v w : Row n) (hv : H v) (hw : H w) : ¬ Flip v w := by
    obtain ⟨b,bf,rfl⟩ := hv
    obtain ⟨c,cf,rfl⟩ := hw
    intro flip
    have := flip_bad _ _ flip
    have := anti b bf c cf
    omega
  let Q := (univ : Pool n) \ {x,y,z}
  have qc : Q.card = n-3 := by
    unfold Q
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [xy,xz,yz]
  have sub : cylinder a Q ⊆ F := by
    intro b hb
    have ord := mem_cylinder.mp hb
    rw [show univ \ Q = {x,y,z} by ext v; simp [Q]] at ord
    have bx : pos b x < pos b y := (ord x (by simp) y (by simp)).mpr h1
    have byz : pos b y < pos b z := (ord y (by simp) z (by simp)).mpr h2
    have hit : H (line b) := (transport H valid free (sat big) (line a) (line b)
      ((line_perm a).trans (line_perm b).symm) ((starts_iff _ _ _ _).mpr ⟨h1,h2⟩)
      ((starts_iff _ _ _ _).mpr ⟨bx,byz⟩)).mp ⟨a,ha,rfl⟩
    obtain ⟨c,cf,cb⟩ := hit
    exact line_inj cb ▸ cf
  exact ⟨a,(eq_of_subset_of_card_le sub (by rw [card_cylinder,qc]; exact bd)).symm⟩
