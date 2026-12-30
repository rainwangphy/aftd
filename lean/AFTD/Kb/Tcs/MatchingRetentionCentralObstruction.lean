import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_central_obstruction

Topic: combinatorics   Node: 2c24c2298090

Provenance: helper lemma. IN-3515, OP-4566, arXiv:1801.05471 Conjecture 3. Failure of the four-point projection in traces4.md. Experiments 90254, 90258, 93620, 93628.

On seven unmarked sites the five indicated increasing sections for zero to four exchangeable marks are nested and satisfy the rank-two saturation identities. Every family of masks on the unmarked sites that supplies a disjoint pair inside every central top contains three pairwise disjoint witnesses. For families of nonempty masks these witnesses are distinct.
-/

set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

namespace Retain.Central4
open Retain.Omissions

/-- The truth tables on the seven unmarked sites when zero to four marks
are available. The four marks are exchangeable and together form an edge. -/
def q0 : ℕ := 340017539577909996471214668064120425472
def q1 : ℕ := 340277173277180612992169226919813381120
def q2 : ℕ := 340282365574058490780490329559535255176
def q3 : ℕ := 340282366841710300635515620503556390792
def q4 : ℕ := full 7

def dual (x : ℕ) : ℕ := full 7 ^^^ rev 7 x

/-- Each section is increasing, and adding a mark preserves a win. -/
def nestedSections : Prop :=
  q0.testBit 0 = false ∧
  expand 7 q0 = q0 ∧ expand 7 q1 = q1 ∧ expand 7 q2 = q2 ∧ expand 7 q3 = q3 ∧
  q0 &&& q1 = q0 ∧ q1 &&& q2 = q1 ∧ q2 &&& q3 = q2 ∧ q3 &&& q4 = q3

/-- With i marks, the dual section counts masks containing two disjoint
wins with the remaining 4-i marks split between them in every possible way. -/
def saturatedSections : Prop :=
  dual q0 = (pair 7 q0 q4 ||| pair 7 q1 q3 ||| pair 7 q2 q2) ∧
  dual q1 = (pair 7 q0 q3 ||| pair 7 q1 q2) ∧
  dual q2 = (pair 7 q0 q2 ||| pair 7 q1 q1) ∧
  dual q3 = pair 7 q0 q1 ∧ dual q4 = pair 7 q0 q0

abbrev Mask := Fin 128

/-- Two disjoint members of G in the complement of d. They need not exhaust it. -/
def twoOutside (G : Mask → Prop) (d : Mask) : Prop :=
  ∃ x y : Mask, G x ∧ G y ∧ d.val &&& x.val = 0 ∧ d.val &&& y.val = 0 ∧
    x.val &&& y.val = 0

/-- By central saturation the complements of the losses at two marks
are exactly the central tops. -/
def centralCover (G : Mask → Prop) : Prop :=
  ∀ d : Mask, q2.testBit d.val = false → twoOutside G d

def forced (d a b : Mask) : Prop :=
  ∀ x : Mask, d.val &&& x.val = 0 → q2.testBit x.val = true →
    ∀ y : Mask, d.val &&& y.val = 0 → q2.testBit y.val = true →
      x.val &&& y.val = 0 → x = a ∨ y = a ∨ x = b ∨ y = b

instance (d a b : Mask) : Decidable (forced d a b) := by
  unfold forced
  infer_instance

lemma obstruction (G : Mask → Prop) (cov : centralCover G) :
    ∃ d : Mask, G d ∧ twoOutside G d := by
  by_contra bad
  have inside (x : Mask) (h : G x) : q2.testBit x.val = true := by
    cases e : q2.testBit x.val with
    | true => rfl
    | false => exact (bad ⟨x,h,cov x e⟩).elim
  have hit (d a b : Mask) (hd : q2.testBit d.val = false) (u : forced d a b) :
      G a ∨ G b := by
    obtain ⟨x,y,hx,hy,dx,dy,xy⟩ := cov d hd
    rcases u x dx (inside x hx) y dy (inside y hy) xy with e|e|e|e
    · exact .inl (e ▸ hx)
    · exact .inl (e ▸ hy)
    · exact .inr (e ▸ hx)
    · exact .inr (e ▸ hy)
  -- The central tops 27 and 58 force 3 and 48. Top 109 forces 12 or 72.
  have h3 : G 3 := (hit 100 3 3 (by decide +kernel) (by decide +kernel)).elim id id
  have h48 : G 48 := (hit 69 48 48 (by decide +kernel) (by decide +kernel)).elim id id
  rcases hit 18 12 72 (by decide +kernel) (by decide +kernel) with h|h
  · exact bad ⟨3,h3,48,12,h48,h,by decide,by decide,by decide⟩
  · exact bad ⟨3,h3,48,72,h48,h,by decide,by decide,by decide⟩
end Retain.Central4

open Retain.Central4 in
/-- On seven unmarked sites the five indicated increasing sections for zero to four exchangeable marks are nested and satisfy the rank-two saturation identities. Every family of masks on the unmarked sites that supplies a disjoint pair inside every central top contains three pairwise disjoint witnesses. For families of nonempty masks these witnesses are distinct. -/
theorem matching_retention_central_obstruction :
    nestedSections ∧ saturatedSections ∧
      ∀ G : Mask → Prop, centralCover G → ∃ d : Mask, G d ∧ twoOutside G d := by
  refine ⟨?_,?_,obstruction⟩
  · unfold nestedSections
    repeat' first | apply And.intro | decide +kernel
  · unfold saturatedSections
    repeat' first | apply And.intro | decide +kernel
