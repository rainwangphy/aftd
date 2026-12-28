import AFTD.Prelude

/-!
# ef1_four_pivot_star_obstruction

Topic: fair_division   Node: 9c5b88c45a9e

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Local obstruction to using the odd counts of ef1_four_six_axis_parity and ef1_four_pivot_star_parity for a low-first upper rule. Private bases are fixed. Experiments 87369, 87371, 87373, 87375, 87379, 87381.

Four immovable private bases, six movable items. One observer always takes slot 0 and two have strict rankings of all 256 states. The exact union of all spare shortenings over the 4096 placements using one mobile deletion per comparison is nonempty and contains no state of 0 or 1, so both slots are always occupied and neither can be covered. Yet with center 1 and leaves 322303 in item order the six-axis count has exactly one passing flag. The lower rule uses the repeated or absent favorite and the upper rule prefers the spare shadow, breaking ties by the smaller second observer score. All six leaf additions cross the center score and exactly one of the six centered triples has odd lower parity.
-/

namespace EfStarEx
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
abbrev Board := ℕ × ℕ × ℕ × ℕ
abbrev Axis := ℕ × ℕ

/-- A byte for each of the four private labels and 64 mobile masks. -/
def score (v x : ℕ) : ℕ := (v >>> (8*x)) % 256
def strict (v : ℕ) : Prop :=
  ∃ inv : ℕ, (List.range 256).all (fun x => score inv (score v x) == x) = true

def short (x : ℕ) : List ℕ :=
  x :: (([1,2,4,8,16,32].filter fun i => (x &&& i) != 0).map (x - ·))

def best (v x : ℕ) : ℕ := ((short x).map (score v)).foldl max 0
def worst (v x : ℕ) : ℕ := ((short x).map (score v)).foldl min 256

/-- Either one own deletion or one rival deletion. -/
def cmp (v x y : ℕ) : Bool :=
  decide (score v y ≤ best v x) || decide (worst v y ≤ score v x)

def takes (v x a y z : ℕ) : Bool := cmp v x a && cmp v x y && cmp v x z

def mask (x : ℕ) : ℕ := (short x).foldl (fun m y => m ||| (1 <<< y)) 0

/-- Observer 3 always takes slot 0. Try both orders for observers 1 and 2. -/
def offer (u v a x y t : ℕ) : ℕ :=
  if (takes u x a y t && takes v y a x t) || (takes v x a y t && takes u y a x t)
  then mask t else 0

/-- Bitwise union of all shortenings of all possible spares. -/
def sweep (u v : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a,b,c,d => offer u v a b c d ||| offer u v a b d c ||| offer u v a c d b
  | n+1, a,b,c,d =>
    let i := 1 <<< n
    sweep u v n (a+i) b c d ||| sweep u v n a (b+i) c d |||
      sweep u v n a b (c+i) d ||| sweep u v n a b c (d+i)

def shadow (u v : ℕ) : ℕ := sweep u v 6 0 64 128 192

/-- Smaller score wins ties within each class. Slot 1 is the pivot. -/
def beats (u s x : ℕ) : Bool :=
  let l := (s >>> x) % 2
  let p := (s >>> 64) % 2
  decide (p < l) || (l == p && decide (score u x < score u 64))

def crosses (u s : ℕ) : Bool :=
  [(0,16),(128,2),(128,4),(192,8),(192,1),(192,32)].all fun (x,i) =>
    beats u s x != beats u s (x+i)

def fav (u : ℕ) (r : Board) : ℕ :=
  let (a,b,c,d) := r
  let x := if score u a < score u b then b else a
  let y := if score u c < score u d then d else c
  (if score u x < score u y then y else x) / 64

def vote (u v : ℕ) (r : Board) : ℕ :=
  let x := fav u r
  let y := fav v r
  if x == y then x else if x == 0 || y == 0 then 0 else 6 - (x+y)

def put (r : Board) (i : Axis) : Board :=
  let (a,b,c,d) := r
  if i.2 = 0 then (a+i.1,b,c,d) else
  if i.2 = 1 then (a,b+i.1,c,d) else
  if i.2 = 2 then (a,b,c+i.1,d) else (a,b,c,d+i.1)

def flags (u v : ℕ) (r : Board) (i j k : Axis) : ℕ :=
  let A := put r i
  let B := put A j
  let C := put B k
  if ((1 <<< vote u v A) ||| (1 <<< vote u v B) ||| (1 <<< vote u v C)) = (7 : ℕ) then 1 else 0

def oddRoot (u v b c : ℕ) : ℕ :=
  let R : Board := (16,64,128+b,192+c)
  let faces := [8,1,32].filter (· != c)
  let count := ([1,2].map fun x => ([1,3].map fun y => ([1,3].map fun z =>
    let i := (6-b,x)
    let j := (faces[0]?.getD 0,y)
    let k := (faces[1]?.getD 0,z)
    flags u v R i j k + flags u v R i k j + flags u v R j i k +
      flags u v R j k i + flags u v R k i j + flags u v R k j i).sum).sum).sum
  count % 2

def roots (u v : ℕ) : List ℕ :=
  [2,4].flatMap fun b => [8,1,32].map fun c => oddRoot u v b c

def axes : List Axis := [(16,0),(2,2),(4,2),(8,3),(1,3),(32,3)]

def trios : List Axis → List (List Axis × List Axis)
  | [] => [([],[])]
  | i :: t =>
    let ss := trios t
    ss.map (fun (l,r) => (i::l,r)) ++ ss.map (fun (l,r) => (l,i::r))

def choices : List Axis → List (List Axis)
  | [] => [[]]
  | i :: t =>
    let ss := choices t
    ss.map ((i.1,1) :: ·) ++ ss.map (i :: ·)

def upper (v s : ℕ) (r : Board) : ℕ :=
  let key := fun x => 256 * (1 - (s >>> x) % 2) + score v x
  let (a,b,c,d) := r
  let x := if key a < key b then a else b
  let y := if key c < key d then c else d
  (if key x < key y then x else y) / 64

def order (f : Board → ℕ) (r : Board) (i j k : Axis) : ℕ :=
  let A := put r i
  let B := put A j
  let C := put B k
  if ((1 <<< f r) ||| (1 <<< f A) ||| (1 <<< f B) ||| (1 <<< f C)) = (15 : ℕ)
    then 1 else 0

def count (f : Board → ℕ) (r : Board) : List Axis → ℕ
  | [i,j,k] => order f r i j k + order f r i k j + order f r j i k +
    order f r j k i + order f r k i j + order f r k j i
  | _ => 0

/-- Group all 64 × 720 flags by the three items present at the shared board. -/
def total (u v s : ℕ) : ℕ :=
  let empty : Board := (0,64,128,192)
  ((trios axes).map fun (es,ls) =>
    if es.length = 3 then
      ((choices es).map fun p =>
        let r := p.foldl put empty
        let m := count (upper v s) empty p
        if m = 0 then 0 else m * ((choices ls).map (count (vote u v) r)).sum).sum
    else 0).sum

def U : ℕ := 0x77756f465f4d6c2c60106d68414c6b407b4f0f1137133f35291214262378727462196e655e63392b1b182267247c3880614e151c36643e2e1a271d8828847183764b6a0e81480d1f5a3251435547340c5c490b3d570a093b08315042532033165d4a520758062f25593a05305417047e5b70693c5644032d020100212a857a92bbadcfd0b7a8f2a3f9acb2a4b5a5ae8ad4d1d2f6f3a6fe8bb9aab086b38d907df0edeefcf4a7ff8cbaabb187b48ece79efc8fdcab68faf82b8a9897f9166d34593d694d795d8c3e796eaa0e5a11ec9f897d99ddf9ee0c5e89fe1c1fba2f7c6e998da99db9adcc4f59bddc0faece6d5cd9cdebfe2bde3c7f1bce4c2ebbecbcc73
def V : ℕ := 0x3f553d0c464c45367b6d7738794b76667f127e223e2b3224163023252c2a651c645a615062595f577a6c605878261787631d520d2d1851861e2e4d374e9a75843c4a3a480b41424074497147724f6f1b3b7d3919311a290a1509080714060f0e5e6a5c685d695b6773207027801f6e7c0504340302012133002813435485538c9f99b2b09bd3e0a89ccbedacd4e7f0a59dc7c9aed593fda6ce96ccaaef89e8569e98d8afda94ffa7dc97c8abfe92cd11ded7d9addb8ab16bdd95f1a98b8844358d8ea0a1b9f4baf58fc5a2e4c0f6e1fc90d0a381bdf7befab6f3b7e5c2fbe2d291eaa410bbf8bcecb4f2b5e6c1f9e32fb3eee983bfebcfcab8d6dfd1c3c6c482
def S : ℕ := 0x5f7f7fff7ffffffe7f7f7fff7ffffffe00000000000000000000000000000000

lemma sweep0 : sweep U V 5 32 64 128 192 = 0x5f5f7ffe000000007f7f7ffe00000000000000000000000000000000 := by decide +kernel
lemma sweep1 : sweep U V 5 0 96 128 192 = 0x5ffffffe000000007ffffffe00000000000000000000000000000000 := by decide +kernel
lemma sweep2 : sweep U V 5 0 64 160 192 = 0x7ffefffa7f7f7fff7f7f7ffe00000000000000000000000000000000 := by decide +kernel
lemma sweep3 : sweep U V 5 0 64 128 224 = 0x5f7f7fff5f7f7ffe000000007ffffffe00000000000000000000000000000000 := by decide +kernel

lemma shadow_eq : shadow U V = S := by
  change (sweep U V 5 32 64 128 192 ||| sweep U V 5 0 96 128 192 |||
    sweep U V 5 0 64 160 192 ||| sweep U V 5 0 64 128 224) = S
  rw [sweep0, sweep1, sweep2, sweep3]
  decide +kernel

end EfStarEx

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open EfStarEx in
theorem ef1_four_pivot_star_obstruction :
    ∃ u v s : ℕ, EfStarEx.strict u ∧ EfStarEx.strict v ∧ EfStarEx.shadow u v = s ∧
      s ≠ 0 ∧ s % (2^128) = 0 ∧ EfStarEx.crosses v s = true ∧
      EfStarEx.roots u v = [1,0,0,0,0,0] ∧ EfStarEx.total u v s = 1 := by
  refine ⟨EfStarEx.U,EfStarEx.V,EfStarEx.S,⟨0x59694d5c24147730226c185b6b79085f4f5d5e1304362028381234060a0c262a2c0e161a1c1e2e3a3c3e116f416d6e7c7d511001024c314e09212919390525150d030b077f5767477b4b73536375556549717e765666467a5a6a727478233335272b2d0f171b1d1f2f373b3d3f8043614a526258687045c4546482c2c048bbd0449060d2ef8150e2ffbffee000e1c18efdddf5f9f1bd8df4d442dccadadfcff7fbdb9faf8fb7979bab8bb393a39db5a5eecefaf2be9eaebab2fc408ab4a4f3f0e9c9ac8ca896d9d1ebcbe8b1a1b6a69499c888f8d883e7c3c6e498d3e3d584a2b832c5ccd7c7ded692a0cde5eae6ecf6edbcb9b0adaaa9a79c9a959189878685,?_⟩,⟨0x595369302228121a2a32383a26164571630e75180a1e0d617214243411213179054f47574b5b4d5d4e066b737a20042e0967516576086d556e023601032313330b292b191b393b07252715170f7d497c5c6c4c74546444785868701d2d353c3d7f5f6f777bc27e5e5666465a6a521f2f373e3f80434a6242d0c882c00c002c93efedae90f7d7f3d3f5f1c1b797b3b595b191f6d6489e9a9c98f0e1dfcfdbddd5d99f9b9d99dedad4d860fe8381cdc9dcb2c3c5faf2beb6bcb4fbf94184b9bab8ffebfdbfafbdadf4c4f8408d88e9abe610c6cbe3eae2a98694d2e4e8e5ec899692c7cee0b0aaaccad1e7a7a385ee501ca1a0ccfcbba8a6a5a4a28f8e8c8b8a87,?_⟩,EfStarEx.shadow_eq,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel
