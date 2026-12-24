import AFTD.Prelude

/-!
# condorcet_clock_merge_conditioning_obstruction

Topic: social_choice   Node: 22641e4ddbb1

Provenance: helper lemma. OP-4157, IN-2719. Experiment 77228, state/campaigns/condorcet_four_tools/clock_incidence.md. An obstruction only to conditioning on all the other activations.

With active masks 4 and 8 fixed, the two endpoints of the normalized clock-merger comparison are the first one negative by 1/12 and the second one zero at activation one, before averaging over the fixed masks. The raw integral is scaled by 14944849920.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockMerge

-- Each five-bit field counts seeds hitting the indicated subset of observers.
def tag (m : ℕ) : ℕ :=
  (if m &&& 1 = 0 then 0 else 1) +
  (if m &&& 2 = 0 then 0 else 32) +
  (if m &&& 3 = 0 then 0 else 1024) +
  (if m &&& 4 = 0 then 0 else 32768) +
  (if m &&& 5 = 0 then 0 else 1048576) +
  (if m &&& 6 = 0 then 0 else 33554432) +
  (if m &&& 7 = 0 then 0 else 1073741824) +
  (if m &&& 8 = 0 then 0 else 34359738368) +
  (if m &&& 9 = 0 then 0 else 1099511627776) +
  (if m &&& 10 = 0 then 0 else 35184372088832) +
  (if m &&& 11 = 0 then 0 else 1125899906842624) +
  (if m &&& 12 = 0 then 0 else 36028797018963968) +
  (if m &&& 13 = 0 then 0 else 1152921504606846976) +
  (if m &&& 14 = 0 then 0 else 36893488147419103232) +
  (if m &&& 15 = 0 then 0 else 1180591620717411303424)

def hits (g j : ℕ) := g / 32^(j-1) % 32

-- 720720 divides out the denominators 1 through 16 in the time integral.
-- Each observer contributes a factor 12. A zero degree has zero echo mass.
def raw (g : ℕ) : ℕ :=
  let a := 12 / hits g 1
  let a' := 12 - a
  let b := 12 / hits g 2
  let b' := 12 - b
  let c := 12 / hits g 4
  let c' := 12 - c
  let d := 12 / hits g 8
  let d' := 12 - d
  let e := a'*b'*c'*d'
  let k1 := 720720 / hits g 1
  let k2 := 720720 / hits g 2
  let k3 := 720720 / hits g 3
  let k4 := 720720 / hits g 4
  let k5 := 720720 / hits g 5
  let k6 := 720720 / hits g 6
  let k7 := 720720 / hits g 7
  let k8 := 720720 / hits g 8
  let k9 := 720720 / hits g 9
  let k10 := 720720 / hits g 10
  let k11 := 720720 / hits g 11
  let k12 := 720720 / hits g 12
  let k13 := 720720 / hits g 13
  let k14 := 720720 / hits g 14
  let k15 := 720720 / hits g 15
  let pos :=
    e*720720 +
    (a*b'*c'*d' + (if (a != 0) then e else 0))*k1 +
    (a'*b*c'*d' + (if (b != 0) then e else 0))*k2 +
    (a*b*c'*d')*k3 +
    (a'*b'*c*d' + (if (c != 0) then e else 0))*k4 +
    (a*b'*c*d')*k5 +
    (a'*b*c*d')*k6 +
    (a*b*c*d' + (if (a != 0 && b != 0 && c != 0) then e else 0))*k7 +
    (a'*b'*c'*d + (if (d != 0) then e else 0))*k8 +
    (a*b'*c'*d)*k9 +
    (a'*b*c'*d)*k10 +
    (a*b*c'*d + (if (a != 0 && b != 0 && d != 0) then e else 0))*k11 +
    (a'*b'*c*d)*k12 +
    (a*b'*c*d + (if (a != 0 && c != 0 && d != 0) then e else 0))*k13 +
    (a'*b*c*d + (if (b != 0 && c != 0 && d != 0) then e else 0))*k14 +
    (a*b*c*d)*k15
  let neg := e*(
    (if (a != 0 && b != 0) then k3 else 0) +
    (if (a != 0 && c != 0) then k5 else 0) +
    (if (b != 0 && c != 0) then k6 else 0) +
    (if (a != 0 && d != 0) then k9 else 0) +
    (if (b != 0 && d != 0) then k10 else 0) +
    (if (c != 0 && d != 0) then k12 else 0) +
    (if (a != 0 && b != 0 && c != 0 && d != 0) then k15 else 0))
  pos - neg

def total : List ℕ → ℕ → ℕ
  | [], g => raw g
  | j::s, g => 29 * total s g + 21 * total s (g + tag j)

def edge (m : ℕ) (s : List ℕ) : Bool :=
  let r := m-1
  let a := total s 0
  let b := total s (tag m)
  let c := total s (tag 1)
  let d := total s (tag r)
  let f := total s (tag 1 + tag r)
  decide (c+d ≤ a+b ∧ 29*(c+d)+21*f ≤ 29*a+50*b)

def fits (g : ℕ) : Bool :=
  hits g 1 < 5 && hits g 2 < 5 && hits g 4 < 5 && hits g 8 < 5

def valid (g i : ℕ) : List ℕ → Prop
  | [] => True
  | j::s => (1 ≤ j ∧ j ≤ i) ∧ fits (g + tag j) = true ∧ valid (g + tag j) j s

end ClockMerge

namespace ClockMerge
-- Fixed active masks 4 and 8, with 4,8 versus 12 as the two other inputs.
def ctx := tag 4 + tag 8
end ClockMerge

theorem condorcet_clock_merge_conditioning_obstruction :
    let g := ClockMerge.ctx
    let a := ClockMerge.raw g
    let b := ClockMerge.raw (g + ClockMerge.tag 12)
    let c := ClockMerge.raw (g + ClockMerge.tag 4)
    let d := ClockMerge.raw (g + ClockMerge.tag 8)
    let f := ClockMerge.raw (g + ClockMerge.tag 4 + ClockMerge.tag 8)
    b = f ∧ 12 * (c+d) = 14944849920 + 12 * (a+b) := by
  decide +kernel
