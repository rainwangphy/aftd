import AFTD.Prelude

/-!
# tree_partition_missing_boundary_examples

Topic: graphs   Node: 531fdd5850d3

Provenance: helper lemma. OP-3798, IN-2355. Certify the nonterminal boundary examples of In2298/Plan.md. Run simultaneous reachability on every edge coloring using a bit column for each edge and one bit per coloring. Count common successes by adding adjacent blocks and filter them by the red degree parities.

Index the vertices from zero and use the two explicit lists of edges eight and nine in Q3798All. Enumerate all ordered red and blue partitions for which both colors connect every vertex to vertex zero. Record the count, the bit mask of vertices of odd degree in the entire graph, and the binary table of partitions having a specified red odd-degree mask. For eight vertices and target 154 the triple is (492,60,0). For nine vertices and target 136 the triple is (1204,85,0). Thus neither target occurs.
-/

set_option maxHeartbeats 3800000
set_option maxRecDepth 4200
namespace Q3798All

def ones (m : Nat) : Nat := (1 <<< (1 <<< m)) - 1

def low (m i : Nat) : Nat := ones m / ((1 <<< (1 <<< i)) + 1)

def pop (m x : Nat) : Nat :=
  (List.range m).foldl (fun a i =>
    (a &&& low m i) + ((a >>> (1 <<< i)) &&& low m i)) x

abbrev Link := Nat × Nat

def color (m i : Nat) (blue : Bool) :=
  if blue then low m i else ones m ^^^ low m i

def walk (E : List Link) (blue : Bool) (R : List Nat) : List Nat :=
  E.zipIdx.foldl (fun a p =>
    let u := p.1.1
    let v := p.1.2
    let b := color E.length p.2 blue
    let x := a[u]!
    let y := a[v]!
    (a.set u (x ||| (b &&& y))).set v (y ||| (b &&& x))) R

def spanning (n : Nat) (E : List Link) (blue : Bool) : Nat :=
  let f := ones E.length
  let a := (List.range (n-1)).foldl (fun r _ => walk E blue r)
      (f :: List.replicate (n-1) 0)
  a.foldl (· &&& ·) f

def degreeBit (E : List Link) (v : Nat) : Nat :=
  E.zipIdx.foldl (fun x p =>
    if p.1.1 == v || p.1.2 == v then x ^^^ color E.length p.2 false else x) 0

def only (n : Nat) (E : List Link) (r : Nat) : Nat :=
  (List.range n).foldl (fun x v =>
    x &&& (degreeBit E v ^^^ (if (r >>> v) &&& 1 == 1 then 0 else ones E.length)))
    (ones E.length)

def summary (n : Nat) (E : List Link) (r : Nat) : Nat × Nat × Nat :=
  let t := spanning n E false &&& spanning n E true
  let full := E.foldl (fun x p => x ^^^ (1 <<< p.1) ^^^ (1 <<< p.2)) (0:Nat)
  (pop E.length t,full,t &&& only n E r)

def eight : List Link :=
  [(0,3),(0,4),(0,5),(0,7),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6)]

def nine : List Link :=
  [(0,3),(0,4),(0,8),(1,4),(1,5),(1,6),(1,8),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),
   (4,7),(5,7),(5,8)]

end Q3798All

open Q3798All in
theorem tree_partition_missing_boundary_examples :
    summary 8 eight 154 = (492,60,0) ∧ summary 9 nine 136 = (1204,85,0) := by
  decide +kernel
