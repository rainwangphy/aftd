import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.C

/-!
# pinwheel_six_team_unknown_pivot_prefix_check

Topic: algorithms   Node: 1c8abaa7203d

Provenance: helper lemma. Prospective-pivot proof for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49266, 49271 and 49291.

The finite six-team prefix checker tests the densest as-yet unchosen pivot in each dyadic density interval, together with the previously fixed team pivots.
-/

section
set_option autoImplicit false
set_option Elab.async false
namespace PinwheelFuture2742
open SixTree2742

def grid : ℕ := 64
def fraction (x : Fr) : ℚ := x.n / (x.d:ℚ)
def ratio (n d : ℕ) : ℚ := n / (d:ℚ)
def cap : ℚ := 869/720
def goal : ℚ := 30221/24480
def interval (ts : List Team) (r m a b : ℕ) : Bool :=
  let raw:=fraction (sum rate ts)
  let low:=ratio a grid
  let high:=ratio b grid
  let fixed:=fraction (sum (fracAfter (grid,a)) ts)
  let spare:=cap-fixed
  let bound (d : ℚ) := raw+d+(1-d+ratio 1 m)*spare
  decide (goal ≤ raw+r*high ∧ 0 < spare ∧ goal < max (bound low) (bound high))

def possible (ts : List Team) (r m : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,a,b => interval ts r m a b
  | h+1,a,b => interval ts r m a b &&
      (let c:=(a+b)/2; possible ts r m h a c || possible ts r m h c b)
def future (ts : List Team) (r m : ℕ) := possible ts r m 6 0 grid

def admissible (r : ℕ) (ts : List Team) (m : ℕ) : Bool :=
  let raw:=sum rate ts
  (ts.all fun a=>pass raw m (row r a ts)) && future ts r m

def scan (admit : ℕ→Bool) (child : ℕ→ℕ→Bool) : ℕ→ℕ→Bool
  | 0,p => !admit p
  | n+1,p => !admit p || ((List.range (p-1)).all (fun i=>child p (i+1)) && scan admit child n (p+1))

def inspect : ℕ→List Team→Bool
  | 0,ts => less (sum rate ts) target || ts.any (fun a=>let r:=row 0 a ts; !less r.fixed r.cap)
  | r+1,ts => !less (sum rate ts) (lim ts.length) ||
      (let low:=top ts+1; scan (admissible (r+1) ts) (fun p x=>inspect r ((p,x)::ts)) (45-low) low)
def start (p : ℕ) := (List.range (p-1)).all fun j=>inspect 5 [(p,j+1)]

end PinwheelFuture2742
end

def pinwheel_six_team_unknown_pivot_prefix_check : ℕ → Bool := PinwheelFuture2742.start
