import AFTD.Prelude
import AFTD.Kb.Tcs.BeadEndpointChooseParameters
import AFTD.Kb.Tcs.BeadEndpointTransferFromFormula
import AFTD.Kb.Tcs.BeadCountExpression

/-!
# bead_endpoint_natural_formula_bound

Topic: graphs   Node: 79545bb15be9

Provenance: helper lemma. Endpoint transfer for an antipodal cycle bead toward arXiv:2612.00029, Conjecture 1.

For natural endpoint sizes a,b, bead size k≥3, and exterior lengths l,r, the exact bead-count expression strictly decreases when the bead is transferred to the left side of no larger rooted count.
-/

theorem bead_endpoint_natural_formula_bound (a b k l r : ℕ)
    (ha : 2 ≤ a) (hk : 3 ≤ k)
    (hside : a*(a-1)/2+l ≤ b*(b-1)/2+r) :
    bead_count_expression
      ((a+k-2)*(a+k-2-1)/2 : ℕ) (b*(b-1)/2 : ℕ) 1 l r 1 2
      (if a+k-2=3 then 1 else 0) (if b=3 then 1 else 0) <
    bead_count_expression
      (a*(a-1)/2 : ℕ) (b*(b-1)/2 : ℕ) (k*(k-1)/2 : ℕ) l r
      (1+(k-1)*(k-1)/4 : ℕ) k
      (if a=3 then 1 else 0) (if b=3 then 1 else 0) := by
  let x : ℤ := (a*(a-1)/2 : ℕ)
  let y : ℤ := (b*(b-1)/2 : ℕ)
  let xp : ℤ := ((a+k-2)*(a+k-2-1)/2 : ℕ)
  let z : ℤ := (k*(k-1)/2 : ℕ)
  let t : ℤ := (k-2 : ℕ)
  let T : ℤ := ((k-2)*(k-2-1)/2 : ℕ)
  let q : ℤ := ((k-1)*(k-1)/4 : ℕ)
  let da : ℤ := if a=3 then 1 else 0
  let dap : ℤ := if a+k-2=3 then 1 else 0
  let db : ℤ := if b=3 then 1 else 0
  have hp := bead_endpoint_choose_parameters a k ha hk
  dsimp only at hp
  change 2*x = (a : ℤ)*((a : ℤ)-1) ∧ xp=x+(a : ℤ)*t+T ∧
    z=1+2*t+T ∧ 2*T=t*(t-1) ∧ 1≤t ∧ 0≤T ∧ t≤q at hp
  obtain ⟨hx,hxp,hz,htri,ht,hT,hq⟩ := hp
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hl : (0 : ℤ) ≤ l := by positivity
  have hside' : x+(l : ℤ) ≤ y+(r : ℤ) := by
    dsimp [x,y]
    exact_mod_cast hside
  have hda : 0 ≤ da ∧ da ≤ 1 := by dsimp [da]; split <;> norm_num
  have hdap : 0 ≤ dap ∧ dap ≤ 1 := by dsimp [dap]; split <;> norm_num
  have htwo : (a : ℤ)=2 → da=0 := by
    intro hh
    have : a=2 := by exact_mod_cast hh
    simp [da, this]
  have hmain := bead_endpoint_transfer_from_formula a x y t T q l r da dap db
    ha' hx ht hT hq hl hside' hda hdap htwo htri
  rw [←hxp, ←hz] at hmain
  have hk' : (k : ℤ)=t+2 := by dsimp [t]; omega
  rw [←hk'] at hmain
  simpa only [x,y,xp,z,t,T,q,da,dap,db, Nat.cast_add, Nat.cast_one] using hmain
