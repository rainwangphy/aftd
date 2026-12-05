import AFTD.Prelude
import AFTD.Kb.Tcs.PendantFinalIncrementInversion

/-!
# pendant_ordered_tail_column

Topic: graphs   Node: f7cbfdc680a2

Provenance: helper lemma. Last-increment analysis of the general one-extra rank route for OP-2803.

Take an indexed set of limbs of known lengths, and one extra site lying on one limb or in the surviving interior. In the explicit last-two-token model, summing over the final terminal and over each possible penultimate token equals the displayed column formula depending only on the extra site’s limb length and remaining distance to its terminal.
-/

open Finset

def pendantArmLength {I V : Type*} (L : I → ℕ) (a : V → Option I) (x : V) : ℕ :=
  (a x).elim 0 L

def pendantMissing {I V : Type*} [DecidableEq I] (L : I → ℕ) (a : V → Option I)
    (r : V → ℕ) (x : V) (i : I) : ℕ := if a x = some i then r x else L i

/- Sum over the terminal drawn last. The penultimate token may be the additional
site or any other terminal. Each choice has the same number of order completions. -/
def pendantOrderedTail {I V : Type*} [Fintype I] [DecidableEq I] (L : I → ℕ)
    (a : V → Option I) (r : V → ℕ) (e : ℕ) (T : ℕ → ℚ) (x : V) : ℚ :=
  ∑ i, pendantDelta e (pendantMissing L a r x i) *
    (T (L i - pendantMissing L a r x i) + ∑ j ∈ univ.erase i, T (pendantMissing L a r x j))

open Finset SimpleGraph in
theorem pendant_ordered_tail_column {I V : Type*} [Fintype I] [DecidableEq I]
    (L : I → ℕ) (a : V → Option I) (r : V → ℕ) (hr : ∀ x, a x=none → r x=0)
    (e : ℕ) (hp : 0<e) (T : ℕ → ℚ) :
    pendantOrderedTail L a r e T = pendantFinalColumn L (pendantArmLength L a) r e T := by
  classical
  funext x
  let g := pendantMissing L a r x
  let N := pendantProbe L (pendantDelta e)
  have erase_ (A : I → ℚ) (i : I) : ∑ j ∈ univ.erase i, A j = (∑ j,A j) - A i := by
    have hh := sum_erase_add (s := univ) A (mem_univ i); linarith
  have fold_ (S : Finset I) (z : ℚ) : (∑ i ∈ S, pendantDelta e (L i)*(T 0+z-T (L i))) =
      (∑ i ∈ S, pendantDelta e (L i))*(T 0+z-T e) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _
    by_cases h : L i=e <;> simp [pendantDelta,h]
  rcases hax : a x with _|u
  · have gr (j) : g j=L j := by simp [g,pendantMissing,hax]
    have fr : pendantArmLength L a x=0 := by simp [pendantArmLength,hax]
    have z := hr x hax
    change (∑ i, pendantDelta e (g i)*(T (L i-g i)+∑ j ∈ univ.erase i, T (g j)))=_
    simp only [gr,Nat.sub_self,erase_]
    simp_rw [←add_sub_assoc]
    rw [fold_]
    change N*(T 0+pendantProbe L T-T e)=_
    simp [pendantFinalColumn,fr,z,pendantDelta,show (0:ℕ)≠e by omega,N]
  · have gr : g u=r x := by simp [g,pendantMissing,hax]
    have gr' (j) (hj : j≠u) : g j=L j := by simp [g,pendantMissing,hax,Ne.symm hj]
    have fr : pendantArmLength L a x=L u := by simp [pendantArmLength,hax]
    let A := fun i => pendantDelta e (g i)*(T (L i-g i)+∑ j ∈ univ.erase i,T (g j))
    have exc (F : ℕ → ℚ) :
        (∑ j ∈ univ.erase u, F (g j)) = pendantProbe L F - F (L u) := by
      unfold pendantProbe
      rw [←erase_ (fun j => F (L j)) u]
      exact sum_congr rfl fun j hj => congrArg F (gr' j (ne_of_mem_erase hj))
    have total : (∑ j,T (g j)) = pendantProbe L T - T (L u) + T (r x) := by
      rw [←sum_erase_add (s := univ) (fun j => T (g j)) (mem_univ u),exc,gr]
    have hu : A u = pendantDelta e (r x)*(T (L u-r x)+pendantProbe L T-T (L u)) := by
      dsimp [A]; rw [gr,exc]; ring
    have ho : (∑ i ∈ univ.erase u,A i) =
        (N-pendantDelta e (L u))*(T 0+(pendantProbe L T-T (L u)+T (r x))-T e) := by
      calc _ = ∑ i ∈ univ.erase u, pendantDelta e (L i)*
          (T 0+(pendantProbe L T-T (L u)+T (r x))-T (L i)) := by
            apply sum_congr rfl; intro i hi
            dsimp only [A]
            rw [erase_ (fun j => T (g j)) i,total,gr' i (ne_of_mem_erase hi),Nat.sub_self]
            ring
           _ = _ := by rw [fold_,erase_]; rfl
    change (∑ i,A i)=_
    rw [←sum_erase_add (s := univ) A (mem_univ u),ho,hu]
    unfold pendantFinalColumn
    rw [fr]
    change _ = pendantDelta e (r x)*(T (L u-e)+pendantProbe L T-T (L u))+
      (N-pendantDelta e (L u))*(T 0+pendantProbe L T-T e+T (r x)-T (L u))
    by_cases he : r x=e
    · rw [he]; ring
    · simp only [pendantDelta,if_neg he,zero_mul,add_zero,zero_add]; ring
