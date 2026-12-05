import AFTD.Prelude
import AFTD.Kb.Tcs.DemandStripJob

/-!
# alternatingFirstFitSchedule

Topic: online_algorithms   Node: 12536b673b1f

Provenance: formalization of a published result. Source: arXiv:2612.06240 Section 2.1

For a real shift U : ℝ and a list of jobs jobs : List DemandStripJob, alternatingFirstFitSchedule U jobs returns the list of pairs List (DemandStripJob × ℝ) computed by alternating First Fit: wide jobs with j.w > 1 / 2 are placed at start time 0, and narrow jobs with j.w ≤ 1 / 2 are assigned to class k = ⌈Real.log j.h / Real.log 2 - U⌉ and packed by First Fit into shelves, with start time s = W if Even k and s = 1 - W - j.w if Odd k, where W is the shelf's occupied width before insertion.
-/

/-- The schedule constructed by alternating First Fit for a given shift U. -/
noncomputable def alternatingFirstFitSchedule (U : ℝ) (jobs : List DemandStripJob) :
    List (DemandStripJob × ℝ) :=
  let rec insertFF (w : ℝ) : List ℝ → ℝ × List ℝ
    | [] => (0, [w])
    | W :: rest =>
      if W + w ≤ 1 then (W, (W + w) :: rest)
      else
        let (W', rest') := insertFF w rest
        (W', W :: rest')
  let rec loop (st : ℤ → List ℝ) : List DemandStripJob → List (DemandStripJob × ℝ)
    | [] => []
    | j :: js =>
      if j.w > 1 / 2 then
        (j, 0) :: loop st js
      else
        let k : ℤ := ⌈Real.log j.h / Real.log 2 - U⌉
        let (W, newShelves) := insertFF j.w (st k)
        let s := if Even k then W else 1 - W - j.w
        (j, s) :: loop (Function.update st k newShelves) js
  loop (fun _ => []) jobs
