import AFTD.Prelude

/-!
# ejr_star_donor_gap

Topic: social_choice   Node: 29c30c187e7e

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Obstruction to the one-copy donor template for ejr_prepaid_dense_prices. Pair and matching incidence graph, with a short-path coloring of its line graph. It still admits double repairs.

The displayed 45-demand graph passes the following finite tests. White means disjoint, blue means meeting on fresh voters, all other distinct pairs meet on seeds. White and blue are symmetric, loopless and disjoint. At each vertex the four white neighbors form two isolated white pairs. For either resulting white triple exactly three outside vertices avoid seed contact with it. They are pairwise blue and meet three different pairs of marks in blue. Also the following budget relaxation for such a triple has no solution. Let u,b,c,p count unpromoted t-copy, promoted full, promoted partial and promoted t-copy marks, of total three. At most one donor k is available. Without a donor require at least two marks among u and b. With one donor but fewer than two unpromoted marks require 400≤50(k+b+c+p) for the overlap. Require 200u+100b≤200k+102c+p. These are necessary arithmetic tests for the template at t=100, quota 10000, seed count 50 per demand, fresh count 10050, and 400 fresh voters per blue edge.
-/

namespace EJRDonor
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
abbrev Row := Nat × Nat × Nat × Nat × Nat
abbrev Table := List (Nat × Row × Row)

def table : Table :=
  [(22033259187120, (3, 6, 1, 4, 7), (1, 2, 3, 35, 11)),
   (13288763107544, (35, 44, 0, 33, 42), (0, 2, 35, 3, 11)),
   (36778546696, (11, 20, 0, 9, 18), (0, 1, 11, 3, 35)),
   (2783893805190, (0, 6, 4, 1, 7), (4, 5, 0, 26, 14)),
   (1718037595331, (26, 41, 3, 24, 39), (3, 5, 26, 0, 14)),
   (1548235265, (14, 29, 3, 12, 27), (3, 4, 14, 0, 26)),
   (348976742418, (0, 3, 7, 1, 4), (7, 8, 0, 23, 17)),
   (3362137115, (23, 32, 6, 21, 30), (6, 8, 23, 0, 17)),
   (755956810241, (17, 38, 6, 15, 36), (6, 7, 17, 0, 23)),
   (1652527948069, (12, 15, 10, 13, 16), (10, 11, 12, 31, 2)),
   (2823001583764, (31, 40, 9, 30, 39), (9, 11, 31, 12, 2)),
   (36507488267, (2, 20, 9, 0, 18), (9, 10, 2, 12, 31)),
   (13196964465708, (9, 15, 13, 10, 16), (13, 14, 9, 22, 5)),
   (22058962880162, (22, 43, 12, 21, 42), (12, 14, 22, 9, 5)),
   (205521433, (5, 29, 12, 3, 27), (12, 13, 5, 9, 22)),
   (369417528640, (9, 12, 16, 10, 13), (16, 17, 9, 25, 8)),
   (43168053010, (25, 34, 15, 24, 33), (15, 17, 25, 9, 8)),
   (68761420481, (8, 38, 15, 6, 36), (15, 16, 8, 9, 25)),
   (206674406037, (21, 24, 19, 22, 25), (19, 20, 21, 28, 2)),
   (895154651428, (28, 37, 18, 27, 36), (18, 20, 28, 21, 2)),
   (270533121, (2, 11, 18, 0, 9), (18, 19, 2, 21, 28)),
   (13199811817668, (18, 24, 22, 19, 25), (22, 23, 18, 13, 7)),
   (4398097650336, (13, 43, 21, 12, 42), (21, 23, 13, 18, 7)),
   (1074143553, (7, 32, 21, 6, 30), (21, 22, 7, 18, 13)),
   (2774553690136, (18, 21, 25, 19, 22), (25, 26, 18, 16, 4)),
   (8597177104, (16, 34, 24, 15, 33), (24, 26, 16, 18, 4)),
   (549756157993, (4, 41, 24, 3, 39), (24, 25, 4, 18, 16)),
   (264141362346, (30, 33, 28, 31, 34), (28, 29, 30, 19, 5)),
   (97713913892, (19, 37, 27, 18, 36), (27, 29, 19, 30, 5)),
   (1074270216, (5, 14, 27, 3, 12), (27, 28, 5, 30, 19)),
   (1667263629024, (27, 33, 31, 28, 34), (31, 32, 27, 10, 7)),
   (575928277636, (10, 40, 30, 9, 39), (30, 32, 10, 27, 7)),
   (136315968, (7, 23, 30, 6, 21), (30, 31, 7, 27, 10)),
   (21992698904579, (27, 30, 34, 28, 31), (34, 35, 27, 16, 1)),
   (3640688642, (16, 25, 33, 15, 24), (33, 35, 16, 27, 1)),
   (4398180796429, (1, 44, 33, 0, 42), (33, 34, 1, 27, 16)),
   (29687217562962, (39, 42, 37, 40, 43), (37, 38, 39, 19, 8)),
   (14843541455104, (19, 28, 36, 18, 27), (36, 38, 19, 39, 8)),
   (549756371008, (8, 17, 36, 6, 15), (36, 37, 8, 39, 19)),
   (9211715520280, (36, 42, 40, 37, 43), (40, 41, 36, 10, 4)),
   (13401371705872, (10, 31, 39, 9, 30), (39, 41, 10, 36, 4)),
   (68736254984, (4, 26, 39, 3, 24), (39, 40, 4, 36, 10)),
   (1279906557955, (36, 39, 43, 37, 40), (43, 44, 36, 13, 1)),
   (1855427973122, (13, 22, 42, 12, 21), (42, 44, 13, 36, 1)),
   (77309419521, (1, 35, 42, 0, 33), (42, 43, 1, 36, 13))]
def cell (T : Table) (i : Nat) := T.getD i (0,(0,0,0,0,0),(0,0,0,0,0))
def bit (n : Nat) : Nat := 1 <<< n
def tri (i a b : Nat) := bit i ||| bit a ||| bit b

def white (T : Table) (i : Nat) : Nat :=
  let (_, (a,b,_,_,_), (c,d,_,_,_)) := cell T i
  bit a ||| bit b ||| bit c ||| bit d

def blue (T : Table) (i : Nat) := (cell T i).1
def allowed (T : Table) (i : Nat) := white T i ||| blue T i

def rowTest (T : Table) (i : Nat) (r : Row) : Bool :=
  let (a,b,x,y,z) := r
  let m := tri i a b
  let l := tri x y z
  a < T.length && b < T.length && x < T.length && y < T.length && z < T.length &&
  x != y && y != z && z != x &&
  (white T i &&& white T a) == bit b &&
  (white T i &&& white T b) == bit a &&
  (allowed T i &&& allowed T a &&& allowed T b) == l &&
  (l &&& m) == 0 &&
  (blue T x &&& m) == (bit a ||| bit b) &&
  (blue T y &&& m) == (bit i ||| bit b) &&
  (blue T z &&& m) == (bit i ||| bit a) &&
  (blue T x &&& l) == (bit y ||| bit z) &&
  (blue T y &&& l) == (bit x ||| bit z) &&
  (blue T z &&& l) == (bit x ||| bit y)

def validAt (T : Table) (i : Nat) : Bool :=
  let (w,(a,b,x,y,z),(c,d,p,q,s)) := cell T i
  a != b && a != c && a != d && b != c && b != d && c != d &&
  (bit i &&& allowed T i) == 0 && (w &&& white T i) == 0 &&
  w < bit T.length &&
  (List.range T.length).all (fun j =>
    (w &&& bit j == 0) == (blue T j &&& bit i == 0) &&
    (white T i &&& bit j == 0) == (white T j &&& bit i == 0)) &&
  rowTest T i (a,b,x,y,z) && rowTest T i (c,d,p,q,s)

def valid (T : Table) := (List.range T.length).all (validAt T)

def possible : Prop :=
  ∃ u b c p k : Nat, u+b+c+p=3 ∧ k≤1 ∧ (k=0 → 2≤u+b) ∧
    (k=1 → u<2 → 400≤50*(k+b+c+p)) ∧
    200*u+100*b ≤ 200*k+102*c+p
end EJRDonor

open EJRDonor
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem ejr_star_donor_gap :
    table.length=45 ∧ valid table=true ∧ ¬EJRDonor.possible := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  rintro ⟨u,b,c,p,k,s,q,d,m,r⟩
  omega
