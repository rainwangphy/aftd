import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicTwoStreamSingleVacancyInterval

/-!
# cyclic_one_short_nonsparse_profile

Topic: graphs   Node: b9ada9fe71c7

Provenance: helper lemma. Routing step in the one-vacancy branch of Conjecture 4.5, arXiv:2611.06275 (OP-1169).

For capacity-two flow counts on a finite cycle with one vacancy and a clockwise label one short, omit that exceptional label and normalize its source to zero. If neither direction has injective sources and targets, there are two negative labels at the predecessor of zero. Swapping its target with one of theirs yields a full positive layer with the negative labels precisely on the complementary arc; that arc contains the predecessor.
-/

open Finset Fin.CommRing
namespace ShortCycleCounts
variable {n : ℕ} [NeZero n]

private theorem max_gap (F : Fin n→ℕ) (h : Fin n) (inc : ∀v,F (v+1) ≤ F v+(if v=h then 1 else 0))
    (u w : Fin n) : F w≤F u+1 := by
  classical
  let f (j : ℕ) := u+(j:Fin n)
  let b (v : Fin n) := if v=h then 1 else 0
  have path (d : ℕ) : F (f d) ≤ F u+∑ j ∈ range d,b (f j) := by
    induction d with
    | zero => simp [f]
    | succ d ih =>
      rw [sum_range_succ]
      have z := inc (f d)
      change F (f d+1) ≤ F (f d)+b (f d) at z
      rw [show f (d+1)=f d+1 by simp [f,Nat.cast_succ,add_assoc]]
      omega
  let d := (w-u).val
  have hd : d<n := (w-u).isLt
  have inj : Set.InjOn f (↑(range d) : Set ℕ) := by
    intro i hi j hj e
    have ih : i<n := (mem_range.mp hi).trans hd
    have jh : j<n := (mem_range.mp hj).trans hd
    have eq : (i:Fin n)=(j:Fin n) := add_left_cancel e
    have z := congrArg Fin.val eq
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt ih,Nat.mod_eq_of_lt jh] using z
  have part : (∑j ∈ range d,b (f j)) ≤ ∑v,b v := by
    rw [←sum_image inj]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have all : ∑v,b v=1 := by simp [b]
  have z := path d
  have fw : f d=w := by simp [f,d]
  rw [fw] at z
  omega

end ShortCycleCounts

theorem cyclic_one_short_nonsparse_profile {n : ℕ} [NeZero n] (P Q : Fin n→ℕ) (h g : Fin n)
    (row : ∀v,P v+Q v+(if v=0 then 1 else 0)+(if v=h then 1 else 0)=2)
    (col : ∀v,P (v+1)+Q v+(if v+1=-1 then 1 else 0)+(if v=g then 1 else 0)=2)
    (pos : ∃v, 2≤P v+(if v=0 then 1 else 0) ∨ 2≤P v+(if v=-1 then 1 else 0))
    (neg : ∃v, 2≤Q v) :
    let A (v : Fin n) := P v+(if v=0 then 1 else 0)+(if v=-1 then 1 else 0)
    let B (v : Fin n) := Q v-(if v=-1 then 1 else 0)
    Q (-1)=2 ∧ 0<(g-h).val ∧ (g-h).val<((-1:Fin n)-h).val ∧
    ∀v,A v=1+(if 0<(v-h).val ∧ (v-h).val≤(g-h).val then 1 else 0) ∧
        B v=(if (g-h).val<(v-h).val then 1 else 0) := by
  classical
  dsimp only
  let A (v : Fin n) := P v+(if v=0 then 1 else 0)+(if v=-1 then 1 else 0)
  let B (v : Fin n) := Q v-(if v=-1 then 1 else 0)
  have zeroPrev (v : Fin n) : v+1=0 ↔ v=-1 := by
    constructor
    · intro eq
      calc v=v+1-1 := by abel
           _=-1 := by rw [eq]; simp
    · rintro rfl; simp
  have inc (v : Fin n) : A (v+1)≤A v+(if v=h then 1 else 0) := by
    have a := row v
    have b := col v
    dsimp [A]
    simp only [zeroPrev]
    omega
  obtain ⟨w,hw⟩ := pos
  have large : 2≤A w := by dsimp [A]; rcases hw with hw|hw <;> omega
  have one (v : Fin n) : 1≤A v := by have := ShortCycleCounts.max_gap A h inc v w; omega
  obtain ⟨u,hu⟩ := neg
  have atPrev : u=-1 := by
    by_contra ne
    have b := one u
    dsimp [A] at b
    rw [if_neg ne] at b
    have a := row u
    omega
  subst u
  have two : Q (-1)=2 := by have := row (-1); omega
  have trim (v : Fin n) : B v+(if v=-1 then 1 else 0)=Q v := by
    by_cases hv : v=-1
    · subst v; simp [B,two]
    · simp [B,hv]
  have rows (v : Fin n) : A v+B v+(if v=h then 1 else 0)=2 := by
    have t := trim v
    have a := row v
    dsimp [A]
    omega
  have cols (v : Fin n) : A (v+1)+B v+(if v=g then 1 else 0)=2 := by
    have t := trim v
    have a := col v
    dsimp [A]
    simp only [zeroPrev]
    omega
  obtain ⟨d,profile⟩ := cyclic_two_stream_single_vacancy_interval A B h g rows cols ⟨w,large⟩
  have atB := (profile (-1)).2
  have b1 : B (-1)=1 := by simp [B,two]
  rw [b1] at atB
  split_ifs at atB with loc
  · exact ⟨two,d,loc,profile⟩
