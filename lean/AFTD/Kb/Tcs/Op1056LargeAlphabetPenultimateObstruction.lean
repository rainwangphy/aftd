import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056RoughRankOneLiftObstruction
import AFTD.Kb.Tcs.Op1056LargestOnlyCarryOneLiftObstruction
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.Op1056RepeatedMinimumObstruction
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_large_alphabet_penultimate_obstruction

Topic: combinatorics   Node: 4daacc585203

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. When B+d is at least 4A use a prime between A and 2A. Otherwise a carry among two digits other than the largest bounds four times the remaining deficit by B+d+1 after the three largest digits are removed. Choose m congruent to one modulo 30 near half the budget. Ranks through six are coprime to m and larger rank times digit deficit is below m.

Let n≥2 with n sorted information alphabets followed by d and q, with every alphabet at least two. Let A be the largest information alphabet and B the information deficit sum. If d≤B, q≥B+d, A≥161 and A≥n+2, the graph square is not well-covered.
-/

namespace WCPShortLift

open WCPSquare

theorem prior_sum {n : ℕ} (a : Fin (n+2) → ℕ) :
    (∑ i∈Finset.Iio (Fin.last n).castSucc,(a i-1))=∑ j,(info a j-1) := by
  symm
  apply Finset.sum_bij (fun k _ => k.castSucc.castSucc)
  · intro k _; exact Finset.mem_Iio.mpr (show k.castSucc.castSucc < (Fin.last n).castSucc from k.isLt)
  · intro i _ j _ h; exact Fin.ext (congrArg (fun z : Fin (n+2) => z.val) h)
  · intro j hj
    let i : Fin n := ⟨j.val,show j < (Fin.last n).castSucc from Finset.mem_Iio.mp hj⟩
    exact ⟨i,Finset.mem_univ _,Fin.ext rfl⟩
  · intro i _; rfl

theorem prime {n p : ℕ} (a : Fin (n+2) → ℕ) (hn : 2 ≤ n)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (pr : p.Prime) (len : n+2 ≤ p) (head : ∀ i,info a i ≤ p) (room : 2*p ≤ check₂ a) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  let j := (Fin.last n).castSucc
  have f : a j ≤ ∑ i∈Finset.Iio j,(a i-1) := by rw [show j=(Fin.last n).castSucc from rfl,prior_sum]; exact fail
  have cap (i : Fin (n+2)) (hi : j < i) : (i.val-j.val+1)*p ≤ a i := by
    have u : n < i.val:=hi
    have k:=i.isLt
    have il : i=Fin.last (n+1) := Fin.ext (by change i.val=n+1; omega)
    have js : j.val=n := rfl
    rw [show i.val-j.val+1=2 by omega,il]; exact room
  have h := op1056_unit_locator_prefix_obstruction (n+2) a j p lo mono hn pr.two_le
    (fun k hk kl => (pr.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hk h).not_gt (kl.trans_le len))).symm)
    (fun i h => head ⟨i.val,show i.val < n from h⟩) f cap
  simpa [j] using h

theorem caps {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (Finset.univ.filter (fun i => info a i=2)).card ≤ 4 ∧ (Finset.univ.filter (fun i => info a i=3)).card ≤ 27 := by
  classical
  let full (q : ℕ) := Finset.univ.filter (fun i => a i=q)
  let head (q : ℕ) := Finset.univ.filter (fun i => info a i=q)
  have cmp (q : ℕ) : (head q).card ≤ (full q).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.castSucc.castSucc)
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ h; exact Fin.ext (congrArg (fun z : Fin (n+2) => z.val) h)
  have t : (full 2).card ≤ 4 := by
    by_contra! high
    exact op1056_repeated_minimum_obstruction (n+2) 2 a (by decide) lo (by dsimp [full] at high; omega)
      (Or.inr (by dsimp [full] at high; omega)) wc
  have e : Finset.univ.filter (fun i => a i < 3)=full 2 := by
    ext i; simp only [full,Finset.mem_filter,Finset.mem_univ,true_and]; have := lo i; omega
  have u : (full 3).card ≤ 27 := by
    by_contra! high
    let k:=(full 3).card
    have h : 27 < k:=high
    apply op1056_mixed_repetition_budget_obstruction (n+2) 3 ((k+5)/6) a (by decide)
      (fun i => (lo i).trans' (by decide)) (by omega) _ _ wc
    · rw [e]; change 3*((k+5)/6+(full 2).card) < k; omega
    · change k ≤ 6*((k+5)/6); omega
  have s2: (head 2).card ≤ 4 := (cmp 2).trans t
  have s3: (head 3).card ≤ 27 := (cmp 3).trans u
  exact ⟨s2,s3⟩

theorem tally {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    3*n ≤ (∑ i,(info a i-1))+35 := by
  classical
  let head (q : ℕ) := Finset.univ.filter (fun i => info a i=q)
  obtain ⟨s2,s3⟩ := caps a lo wc
  change (head 2).card ≤ 4 at s2
  change (head 3).card ≤ 27 at s3
  have adj (q : ℕ) : (∑ i : Fin n,if info a i=q then 1 else 0)=(head q).card := by
    simp [head,Finset.sum_boole]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (show 3 ≤ (info a i-1)+(if info a i=2 then 1 else 0)+(if info a i=2 then 1 else 0)+
      (if info a i=3 then 1 else 0) by
      have h : 2 ≤ info a i:=lo _; split_ifs <;> omega))
  simp only [Finset.sum_add_distrib,adj,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at le
  omega

end WCPShortLift

namespace WCPRough

theorem near_half (q : ℕ) (big : 480 ≤ q) : ∃ m : ℕ,
    2*m ≤ q ∧ 7*(q+1) < 16*m ∧ (∀ k : ℕ,0 < k → k ≤ 6 → Nat.Coprime k m) := by
  let z:=(q/2-1)/30
  let m:=1+30*z
  have co : Nat.Coprime 30 m := (Nat.coprime_add_mul_left_right 30 1 z).mpr (by simp)
  refine ⟨m,by dsimp [m,z]; omega,by dsimp [m,z]; omega,?_⟩
  intro k hk ku
  have h : k∣30^2 := by interval_cases k <;> decide
  exact Nat.Coprime.of_dvd_left h (co.pow_left 2)

theorem three_rank {n : ℕ} (hn : 3 ≤ n) (b : Fin n → ℕ) (mono : Monotone b)
    (l s h : Fin n) (lv : l.val=n-3) (sv : s.val=n-2) (hv : h.val=n-1)
    (d : ℕ) (Ad : b h+1 ≤ d) (dense : d ≤ b l+b s)
    (tight : (∑ i,b i)+d < 4*(b h+1)) (big : 480 ≤ (∑ i,b i)+d) :
    ∃ m : ℕ, 0 < m ∧ b h+1 ≤ m ∧ 2*m ≤ (∑ i,b i)+d ∧
      ∀ (i : Fin n) (k : ℕ),0 < k → k ≤ n-i.val → Nat.Coprime k m ∨ k*b i < m := by
  classical
  let B:=∑ i,b i
  let q:=B+d
  let S:Finset (Fin n):={l,s,h}
  let T:=∑ i∈Finset.univ\S,b i
  have ls : l ≠ s:=by intro e; have t:=congrArg Fin.val e; omega
  have lh : l ≠ h:=by intro e; have t:=congrArg Fin.val e; omega
  have sh : s ≠ h:=by intro e; have t:=congrArg Fin.val e; omega
  have total : T+(b l+b s+b h)=B := by
    have add:=Finset.sum_sdiff (f:=b) (Finset.subset_univ S)
    simpa [T,B,S,ls,lh,sh,add_assoc] using add
  have small : 4*T ≤ q+1 := by dsimp [q,B] at *; omega
  obtain ⟨m,room,gap,unit⟩:=near_half q big
  have largest : b h+1 ≤ m := by dsimp [q,B] at gap; omega
  refine ⟨m,by omega,largest,room,?_⟩
  intro i k hk kr
  by_cases few : k ≤ 6
  · exact Or.inl (unit k hk few)
  · right
    let r:=n-i.val
    have rr : 7 ≤ r := by dsimp [r]; omega
    have sub : Finset.Ico i l⊆Finset.univ\S := by
      intro j hj
      have jl : j.val < l.val:=(Finset.mem_Ico.mp hj).2
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro mem
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with e|e|e <;> have eq:=congrArg Fin.val e <;> omega
    have count : (r-3)*b i ≤ T := calc
      _=∑ _∈Finset.Ico i l,b i := by simp [Fin.card_Ico,lv,r,Nat.sub_right_comm]
      _ ≤ ∑ j∈Finset.Ico i l,b j := Finset.sum_le_sum (fun j hj => mono (Finset.mem_Ico.mp hj).1)
      _ ≤ _ := Finset.sum_le_sum_of_subset sub
    have scale : 4*r ≤ 7*(r-3) := by omega
    have sc := Nat.mul_le_mul_right (b i) scale
    rw [Nat.mul_assoc,Nat.mul_assoc] at sc
    have cap : 4*(r*b i) ≤ 7*T := sc.trans (Nat.mul_le_mul_left 7 count)
    have fin : k*b i ≤ r*b i := Nat.mul_le_mul_right _ kr
    omega

end WCPRough

open WCPSquare WCPRough WCPShortLift

theorem op1056_large_alphabet_penultimate_obstruction (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+2) → ℕ)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (h : Fin n) (hv : h.val=n-1) (huge : 161 ≤ info a h) (length : n+2 ≤ info a h) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let A:=info a h
  let B:=∑ i,(info a i-1)
  let d:=check₁ a
  let b (i : Fin n):=info a i-1
  have di (i : Fin n) : info a i ≤ d := mono (show i.castSucc.castSucc ≤ (Fin.last n).castSucc from i.isLt.le)
  have order : Monotone (info a) := fun _ _ le => mono (show _ from le)
  have hi (i : Fin n) : info a i ≤ A := order (show i ≤ h by have:=i.isLt; change i.val ≤ h.val; omega)
  have Ad : A ≤ d:=di h
  have hb : b h+1=A := by dsimp [b,A]; omega
  have dpos : 0 < d := by have:=lo (Fin.last n).castSucc; exact Nat.lt_of_lt_of_le (by decide) this
  by_cases roomy : 4*A ≤ B+d
  · obtain ⟨p,pr,ap,pa⟩:=Nat.exists_prime_lt_and_le_two_mul (A-1) (by dsimp [A]; omega)
    change B+d ≤ check₂ a at last
    have up : A ≤ p := by omega
    exact prime a hn lo mono fail pr (length.trans up) (fun i => (hi i).trans up) (by omega)
  by_cases sparse : ∀ i j : Fin n,i < j → j.val+1 < n → b i+b j < d
  · exact op1056_largest_only_carry_one_lift_obstruction n a (fun i => lo _) order di fail dpos last sparse
  push_neg at sparse
  obtain ⟨i,j,ij,jb,c⟩:=sparse
  have ijv : i.val < j.val:=ij
  have n3 : 3 ≤ n := by omega
  let l : Fin n:=⟨n-3,by omega⟩
  let s : Fin n:=⟨n-2,by omega⟩
  have lv : l.val=n-3:=rfl
  have sv : s.val=n-2:=rfl
  have bm : Monotone b := fun _ _ le => Nat.sub_le_sub_right (order le) 1
  have top : d ≤ b l+b s := c.trans (Nat.add_le_add (bm (show i ≤ l by change i.val ≤ l.val; omega))
    (bm (show j ≤ s by change j.val ≤ s.val; omega)))
  have pair : d ≤ B := fail
  have mass : d+b h ≤ B := by
    have ls : l ≠ s:=by intro e; have v:=congrArg Fin.val e; omega
    have lh : l ≠ h:=by intro e; have v:=congrArg Fin.val e; omega
    have sh : s ≠ h:=by intro e; have v:=congrArg Fin.val e; omega
    have z:=Finset.sum_le_sum_of_subset (f:=b) (Finset.subset_univ ({l,s,h}:Finset (Fin n)))
    have z' : b l+(b s+b h) ≤ B := by simpa [ls,lh,sh,B,b] using z
    omega
  have strong : 480 ≤ B+d := by change 161 ≤ A at huge; omega
  obtain ⟨m,mp,fit,cap,rank⟩:=three_rank n3 b bm l s h lv sv hv d (by simpa only [hb] using Ad) top (by rw [hb]; exact Nat.lt_of_not_ge roomy) strong
  apply op1056_rough_rank_one_lift_obstruction n a (fun i => lo _) dpos di fail (by change B+d ≤ check₂ a at last; omega)
    m mp (fun i => (hi i).trans (hb ▸ fit)) (cap.trans last) rank
