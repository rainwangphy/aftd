import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelNoTwoCoverAtSixTypeDensity
import AFTD.Kb.Tcs.PinwheelDistinctPeriodUpperBoundReducesToNoTwo
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Rate

/-!
# pinwheel_six_and_higher_period_upper_bounds_from_two_and_three

Topic: algorithms   Node: 9d8e6273e2f9

Provenance: helper lemma. Finite-arity Conjecture 8.1 and the published two- and three-type guarantees, arXiv:2612.00099. The uniform scale-nine bound is from experiment 49258, and the weighted dyadic inequalities from experiment 49188.

Assume the sharp two- and three-type covering guarantees on inputs with minimum period at least three. Then every positive-period instance with at most k distinct period values reaches the conjectured covering guarantee for that k, simultaneously for every k at least six.
-/

section
set_option autoImplicit false
namespace LargeHead2742
noncomputable def U : ℝ := 30221/24480
noncomputable def rawLimit (x : ℝ) := 2/(2*x+1)+4*(U-2/3)/(3*x+1)

theorem three_slot_bound {n x : ℕ} (a : Fin n→ℕ) (xp : 0 < x) (large : ∀i,2*x+1 ≤ a i)
    (countNat : (Finset.univ.filter (fun i=>quotient x (a i)=3)).card ≤ 2)
    (short : (∑i,(1:ℝ)/quotient x (a i)) < U) :
    (∑i,(1:ℝ)/a i) < rawLimit x := by
  classical
  let q:=fun i=>quotient x (a i)
  let s:=Finset.univ.filter fun i=>q i=3
  have count : (s.card:ℝ) ≤ 2 := by exact_mod_cast countNat
  have xr : (0:ℝ) < x := by exact_mod_cast xp
  let K : ℝ := 4/(3*x+1)
  let delta : ℝ := 1/(2*x+1)-K/3
  have kp : 0 < K := by dsimp [K]; positivity
  have dp : 0 ≤ delta := by
    dsimp [delta,K]
    rw [sub_nonneg,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [show (1:ℝ) ≤ x by exact_mod_cast xp]
  have each (i) : (1:ℝ)/a i ≤ K*(1/(q i:ℝ))+(if q i=3 then delta else 0) := by
    have ap : (0:ℝ) < a i := by exact_mod_cast (show 0 < a i by have := large i; omega)
    by_cases h : q i=3
    · rw [if_pos h,h]; dsimp [delta]
      have A : (2*(x:ℝ)+1) ≤ a i := by exact_mod_cast large i
      have rate := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*x+1) A
      calc
        _ ≤ _ := rate
        _ = _ := by push_cast; ring
    · rw [if_neg h,add_zero]
      have four : 4 ≤ q i := by have z:=at_least_three xp (large i); change 3 ≤ q i at z; omega
      have w := point xp (by exact_mod_cast ap) (by decide : 1 ≤ 4) four
      have Kinv : K*((3*(x:ℝ)+1)/4)=1 := by dsimp [K]; field_simp <;> ring
      have mult:=mul_le_mul_of_nonneg_left w kp.le
      norm_num at mult
      rw [←mul_assoc,Kinv,one_mul] at mult
      simpa [one_div,q] using mult
  have total := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n)))=>each i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter] at total
  have qshort : K*(∑i,(1:ℝ)/q i) < K*U := mul_lt_mul_of_pos_left short kp
  have inc:=mul_le_mul_of_nonneg_right count dp
  have eq : K*U+2*delta=rawLimit x := by dsimp [rawLimit,K,delta]; ring
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  change _ ≤ _+(s.card:ℝ)*delta at total
  exact total.trans_lt ((add_lt_add_of_lt_of_le qshort inc).trans_eq eq)

theorem rawLimit_four (x : ℝ) (hx : 4 ≤ x) : rawLimit x ≤ tail x 3 := by
  obtain ⟨t,ht,rfl⟩ : ∃t:ℝ,0 ≤ t ∧ x=t+4 := ⟨x-4,by linarith,by ring⟩
  apply sub_nonneg.mp; simp only [rawLimit,U,tail]; field_simp; ring_nf; positivity
theorem rawLimit_five (x : ℝ) (hx : 2 ≤ x) : rawLimit x ≤ tail x 4 := by
  obtain ⟨t,ht,rfl⟩ : ∃t:ℝ,0 ≤ t ∧ x=t+2 := ⟨x-2,by linarith,by ring⟩
  apply sub_nonneg.mp; simp only [rawLimit,U,tail]; field_simp; ring_nf; positivity

theorem tail_mono_succ (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : tail x n ≤ tail x (n+1) := by
  induction n generalizing x with
  | zero =>
    have xp : 0 < x := by linarith
    simp only [tail];field_simp; nlinarith
  | succ n ih =>
    simp only [tail]
    exact add_le_add_right (ih (2*x) (by linarith)) _
theorem tail_mono (x : ℝ) (hx : 1 ≤ x) : Monotone (tail x) := monotone_nat_of_le_succ (tail_mono_succ x hx)

theorem three_agents {n : ℕ} (q : Fin n→ℕ) (count : 3 ≤ (Finset.univ.filter (fun i=>q i=3)).card) :
    pinwheel_cover_schedulable q := by
  classical
  have subs : (Finset.univ.filter (fun i=>q i=3)) ⊆ (Finset.univ.filter (fun i=>q i ≤ 3)) := by
    intro i hi; simp_all
  have bound:= count.trans (Finset.card_le_card subs)
  obtain ⟨e,le⟩:=TemplateMatch2742.embed q (fun _ : Fin 3=>3) (fun j=>by have h:=j.isLt; omega)
  let f (t : ℕ) : Fin 3 := ⟨t%3,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun t=>e (f t),?_⟩
  intro t u lt eq
  have fr:=congrArg Fin.val (e.injective eq)
  change t%3=u%3 at fr
  have b:=le (f t)
  change q (e (f t)) ≤ u-t
  omega
end LargeHead2742
namespace DyadicCut2742
def UniformNoTwo : Prop := ∀ n (a : Fin n→ℕ), (∀i,3 ≤ a i) → LargeHead2742.U ≤ density a → pinwheel_cover_schedulable a
theorem target_tail {j : ℕ} (pos : 1 ≤ j) : LargeHead2742.tail 1 (j-1)=target j := by
  have s:=tail_split 0 (j-1)
  simp only [zero_add] at s
  rw [show j-1+1=j by omega] at s
  simpa [pref] using s
theorem six_le {k : ℕ} (hk : 6 ≤ k) : LargeHead2742.U ≤ target k := by
  rw [←target_tail (show 1 ≤ k by omega)]
  have h : LargeHead2742.U=LargeHead2742.tail 1 5 := by norm_num [LargeHead2742.U,LargeHead2742.tail]
  rw [h]; exact LargeHead2742.tail_mono 1 le_rfl (by omega)
theorem uniform_sparse {p n k : ℕ} (hp : 1 ≤ p) (hk : 6 ≤ k) (head : Fin p→ℕ) (a : Fin n→ℕ)
    (hs : ∀i,head i ≤ 2^(i.val+1)) (lo : ∀i,2^i.val < head i) (large : ∀i,2*(2^p)+1 ≤ a i)
    (card : (Finset.univ.image (Fin.append head a)).card ≤ k)
    (D : target k ≤ density (Fin.append head a))
    (small : ∀ j,2 ≤ j → j ≤ 3 → NoTwo j) (uniform : UniformNoTwo) :
    pinwheel_cover_schedulable (Fin.append head a) := by
  classical
  have apert (i) : 0 < a i := by have :=large i; omega
  have counts := (distinct_count head a lo hs (fun i=>by have :=large i; omega)).trans card
  have pk : p ≤ k := by omega
  have D' : target k ≤ density head+density a := by simpa [density,Fin.sum_univ_add] using D
  have front : density head ≤ pref p := max_head head lo
  have nn : 0 < n := by
    by_contra! h
    have e : n=0 := by omega
    subst n
    have z : density a=0 := by simp [density]
    have bad:=empty_impossible pk (by omega); linarith
  have nz : 0 < (Finset.univ.image a).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem a (Finset.mem_univ (⟨0,nn⟩ : Fin n))⟩
  let r:=k-p
  have rpos : 0 < r := by dsimp [r]; omega
  have pr : p+r=k := by dsimp [r]; omega
  have rd := tail_split p (r-1)
  rw [show p+(r-1)+1=k by omega] at rd
  have tailD : LargeHead2742.tail ((2:ℝ)^p) (r-1) ≤ density a := by linarith
  by_cases one : r=1
  · apply one_tail head a hs apert (by omega)
    simpa [one,LargeHead2742.tail] using tailD
  have qr : 2 ≤ r := by omega
  let X : ℕ := 2^p
  have xp : 0 < X := by dsimp [X]; positivity
  have largeX (i) : 2*X+1 ≤ a i := large i
  let q:=fun i=>LargeHead2742.quotient X (a i)
  have cq (i) : 3 ≤ q i := LargeHead2742.at_least_three xp (largeX i)
  have sub : (Finset.univ.image q).card ≤ r := by
    have eq : Finset.univ.image q=(Finset.univ.image a).image (LargeHead2742.quotient X) := by
      rw [Finset.image_image]; rfl
    rw [eq]; exact Finset.card_image_le.trans (by omega)
  have twoX : 2 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have castX : (X:ℝ)=(2:ℝ)^p := by simp [X]
  have tailX : LargeHead2742.tail X (r-1) ≤ density a := by rwa [castX]
  apply LargeHead2742.lift_compressed head a hs
  by_cases sm : r ≤ 3
  · apply small r qr sm n q cq sub
    by_cases e : r=2
    · have pp : 2 ≤ p := by omega
      have four : 4 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) pp
      have h1 : LargeHead2742.tail X 1 ≤ density a := by simpa [e] using tailX
      have h2 := LargeHead2742.two_bound a four largeX h1
      norm_num [target,pref,e,Finset.sum_range_succ,density,q] at h2 ⊢
      exact h2
    have ds:=LargeHead2742.bound_all a xp largeX
    have X2 : (2:ℝ) ≤ X := by exact_mod_cast twoX
    have Kpos : 0 ≤ (2*(X:ℝ)+1)/3 := by positivity
    have cmp:=LargeHead2742.finite_tail_margin (X:ℝ) X2 (r-1) (by omega)
    rw [←target_tail (show 1 ≤ r by omega)]
    exact cmp.trans ((mul_le_mul_of_nonneg_left tailX Kpos).trans ds)
  by_cases many : 3 ≤ (Finset.univ.filter (fun i=>q i=3)).card
  · exact LargeHead2742.three_agents q many
  apply uniform n q cq
  by_contra! short
  have fail:=LargeHead2742.three_slot_bound a xp largeX (by change (Finset.univ.filter (fun i=>q i=3)).card ≤ 2; omega) short
  have X2 : (2:ℝ) ≤ X := by exact_mod_cast twoX
  have sufficient : LargeHead2742.rawLimit X ≤ LargeHead2742.tail X (r-1) := by
    by_cases e : r=4
    · have pp : 2 ≤ p := by omega
      have X4 : 4 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) pp
      simpa [e] using LargeHead2742.rawLimit_four X (by exact_mod_cast X4)
    · exact (LargeHead2742.rawLimit_five X X2).trans (LargeHead2742.tail_mono X (by linarith) (by omega))
  exact (not_lt_of_ge (sufficient.trans tailX)) fail
theorem uniform_sorted (k : ℕ) (hk : 6 ≤ k) (small : ∀ j,2 ≤ j → j ≤ 3 → NoTwo j) (uniform : UniformNoTwo)
    {m : ℕ} (a : Fin m→ℕ) (ord : Monotone a) (hc : (Finset.univ.image a).card ≤ k)
    (hd : target k ≤ density a) : pinwheel_cover_schedulable a := by
  classical
  obtain ⟨p,pm,headOK,tailOK⟩:=cut a ord
  by_cases p0 : p=0
  · apply uniform m a _ ((six_le hk).trans hd)
    intro i
    have h : 2 < a i := by simpa [p0] using tailOK i (by omega)
    omega
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le pm
  let head (i : Fin p) := a (i.castAdd n)
  let tail (i : Fin n) := a (i.natAdd p)
  have eq : Fin.append head tail=a := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [head,tail]
  have hs (i) : head i ≤ 2^(i.val+1) := headOK i
  have later (j : Fin n) : 2*2^p+1 ≤ tail j := by
    have h:= tailOK (j.natAdd p) (by simp)
    simpa [tail,pow_succ,Nat.mul_comm] using h
  rw [←eq] at hd hc ⊢
  by_cases short : ∃j, head j ≤ 2^j.val
  · obtain ⟨j,h⟩:=short; exact miss_head head tail hs j h
  push Not at short
  exact uniform_sparse (by omega) hk head tail hs short later hc hd small uniform
theorem uniform_reduction (k : ℕ) (hk : 6 ≤ k) (small : ∀ j,2 ≤ j → j ≤ 3 → NoTwo j) (uniform : UniformNoTwo) :
    Guarantee k (target k) := by
  classical
  intro m a _ hc hd
  let e:=Tuple.sort a
  let b := a ∘ e
  apply embed b a e e.injective (fun _=>le_rfl)
  apply uniform_sorted k hk small uniform b (Tuple.monotone_sort a)
  · have eq : Finset.univ.image b=Finset.univ.image a := by
      change Finset.univ.image (a ∘ e)=_
      rw [←Finset.image_image, Finset.image_univ_of_surjective e.surjective]
    rwa [eq]
  · have he := Equiv.sum_comp e (fun j=>(1:ℝ)/a j)
    change target k ≤ ∑ j,(1:ℝ)/a (e j)
    rw [he]
    exact hd

end DyadicCut2742
end

theorem pinwheel_six_and_higher_period_upper_bounds_from_two_and_three (k : ℕ) (hk : 6 ≤ k)
    (small : ∀ j : ℕ, 2 ≤ j → j ≤ 3 → ∀ n (a : Fin n → ℕ), (∀ i, 3 ≤ a i) →
      (Finset.univ.image a).card ≤ j →
      (∑ l ∈ Finset.range (j-1), 1/((2 : ℝ)^l+1)) + 1/(2 : ℝ)^(j-1) ≤
        ∑ i, (1 : ℝ)/a i → pinwheel_cover_schedulable a)
    (n : ℕ) (a : Fin n → ℕ) (hp : ∀ i, 0 < a i) (hc : (Finset.univ.image a).card ≤ k)
    (hd : (∑ l ∈ Finset.range (k-1), 1/((2 : ℝ)^l+1)) + 1/(2 : ℝ)^(k-1) ≤
      ∑ i, (1 : ℝ)/a i) : pinwheel_cover_schedulable a := by
  exact DyadicCut2742.uniform_reduction k hk small (fun _ a pos h=>pinwheel_no_two_cover_at_six_type_density a pos h) n a hp hc hd
