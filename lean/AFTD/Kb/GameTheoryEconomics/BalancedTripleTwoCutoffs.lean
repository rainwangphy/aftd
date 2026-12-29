import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleBinarySingleBad
import AFTD.Kb.GameTheoryEconomics.BalancedTripleThresholdPool
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_two_cutoffs

Topic: fair_division   Node: 0b9c9d833d99

Provenance: original. Related work: IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Generalizing the closed matching of balanced_triple_binary_single_bad to private lower and upper cutoffs. Includes three private score levels with sparse bottom triples. See pool.md.

Take a natural number n ≥ 2, observers Fin n, items Fin (4*n), real values vᵢ on finite item sets, and real cutoffs tᵢ ≤ hᵢ for each observer i. For every i, every two-element set p and every set L disjoint from p with vᵢ(p ∪ {x}) < tᵢ for every x in L, suppose |L| ≤ 2. For every i and every four-element set Q with all triple scores for i strictly above tᵢ, suppose every triple in Q scores at least hᵢ for i and at least one scores at most hᵢ. Under these hypotheses there exists a function C from Fin n to finite subsets of Fin (4*n) such that every Cᵢ has size three and vᵢ(Cᵢ) ≥ tᵢ, the Cᵢ are pairwise disjoint, and both of the following spare conditions hold. A spare is any item outside every Cᵢ. A spare d is unsafe at Cⱼ if some observer i values all triples in Cⱼ ∪ {d} strictly above the score vᵢ(Cᵢ) of that observer’s own triple. There is a j at which for every spare d and every observer i, some triple in Cⱼ ∪ {d} has score at most vᵢ(Cᵢ) for i. Moreover, for any j, if two spares d and e are both unsafe at Cⱼ, possibly for different observers, then d = e.
-/

open Finset Rain3290
set_option maxHeartbeats 1900000
namespace TwoCut3369
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
variable {H G : ι → Finset α → Prop} {A : Finset ι} {C : ι → Finset α}

def good (H : ι → Finset α → Prop) (F : ι → Finset α) (j : ι) (x : α) :=
  ∃ Y ⊆ insert x (F j), Y.card = 3 ∧ ∀ i, H i Y → H i (F i)

lemma combine (s : ℕ) (sz : Fintype.card α = 3*Fintype.card ι + s) (hs : 2 ≤ s)
    (se : Fintype.card ι ≤ s)
    (hi : 0 < Fintype.card ι) (hg : ∀ i B, H i B → G i B)
    (low : ∀ i, ∀ p : Finset α, p.card = 2 → ∀ L : Finset α, Disjoint p L →
        (∀ x ∈ L, ¬ G i (insert x p)) → L.card ≤ 2)
    (lock : locked H A C) (few : thin H A C) :
    ∃ F : ι → Finset α, (∀ i, (F i).card = 3 ∧ G i (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      (∃ j, ∀ x, (∀ i, x ∉ F i) → good H F j x) ∧
      ∀ j x y, (∀ i, x ∉ F i) → (∀ i, y ∉ F i) →
        ¬ good H F j x → ¬ good H F j y → x = y := by
  classical
  let R := Aᶜ
  let V := (A.biUnion C)ᶜ
  have close (F : ι → Finset α) (onA : ∀ i ∈ A, F i = C i)
      (j) (hj : j ∈ A) (x) : good H F j x := by
    refine ⟨C j,by rw [onA j hj]; exact subset_insert ..,(lock.1 j hj).1,?_⟩
    intro i h
    have hia := (lock.1 j hj).2.2 i h
    rw [onA i hia]
    exact (lock.1 i hia).2.1
  by_cases emp : R.card = 0
  · have all (j : ι) : j ∈ A := by
      by_contra no
      have h : j ∈ R := mem_compl.mpr no
      simp [card_eq_zero.mp emp] at h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
    have ok j x := close C (fun _ _ => rfl) j (all j) x
    exact ⟨C,fun j => ⟨(lock.1 j (all j)).1,hg _ _ (lock.1 j (all j)).2.1⟩,
      fun i j => lock.2 i (all i) j (all j),⟨i,fun x _ => ok i x⟩,
      fun j x _ _ _ bad => (bad (ok j x)).elim⟩
  have len : V.card = 3*Fintype.card ↥R+s := by
    unfold V R
    rw [Fintype.card_coe,card_compl,card_biUnion (fun i hi j hj ne => lock.2 i hi j hj ne)]
    have eq : ∑ i ∈ A, (C i).card = ∑ _i ∈ A, 3 := sum_congr rfl (fun i h => (lock.1 i h).1)
    rw [eq,sum_const,smul_eq_mul,mul_comm A.card,card_compl]
    have := card_le_univ A
    omega
  let v := fun i : ↥R => fun p : Finset α => if H i p then (1 : ℝ) else if G i p then 0 else -1
  have upper (i : ↥R) (p) : 0 < v i p ↔ H i p := by
    by_cases h : H i p
    · simp [v,h]
    by_cases g : G i p <;> norm_num [v,h,g]
  have lower (i : ↥R) (p) : 0 ≤ v i p ↔ G i p := by
    by_cases h : H i p
    · simp [v,h,hg _ _ h]
    by_cases g : G i p <;> norm_num [v,h,g]
  have rs : Fintype.card ↥R = R.card := Fintype.card_coe R
  obtain ⟨D,base,apart,⟨b,small⟩,guard⟩ := balanced_triple_threshold_pool V
    (R.card-1) s len (by omega) v (fun _ => 0) (by
      intro M high ap
      by_cases h : M.Nonempty
      · have lim : M.card < R.card := few M (by
          intro e he
          obtain ⟨c,w,i,u⟩ := high e he
          exact ⟨c,w,i.val,i.property,(upper i e).mp u⟩) ap h
        omega
      · simp [not_nonempty_iff_eq_empty.mp h]) (by
      intro i p _ cp L hL bad
      have loss := low i p cp L (disjoint_left.mpr
        (fun x hx hy => (mem_sdiff.mp (hL hy)).2 hx))
        (fun x hx g => (not_lt_of_ge ((lower i _).mpr g)) (bad x hx))
      have bound : R.card ≤ Fintype.card ι := card_le_univ R
      omega)
  let F := fun i => if h : i ∈ A then C i else D ⟨i,mem_compl.mpr h⟩
  have onA (i) (h : i ∈ A) : F i = C i := dif_pos h
  have onD (i : ↥R) : F i.val = D i := dif_neg (mem_compl.mp i.property)
  have fv (z) (fr : ∀ i, z ∉ F i) : z ∈ V := by
    apply mem_compl.mpr
    intro h
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp h
    exact fr i ((onA i hi).symm ▸ hz)
  have dis (i) (hi : i ∈ A) (j : ↥R) : Disjoint (F i) (F j.val) := by
    rw [onA i hi,onD]
    exact disjoint_left.mpr (fun x hx hy => mem_compl.mp ((base j).2.1 hy) (mem_biUnion.mpr ⟨i,hi,hx⟩))
  have proof (Y : Finset α) (quiet : ∀ i, v i Y ≤ 0) (i) (m : H i Y) : H i (F i) := by
    by_cases h : i ∈ A
    · rw [onA i h]
      exact (lock.1 i h).2.1
    let a : ↥R := ⟨i,mem_compl.mpr h⟩
    exact ((not_lt_of_ge (quiet a)) ((upper a Y).mpr m)).elim
  have bad (j : ↥R) (x) (fail : ¬ good H F j.val x)
      (W) (sub : W ⊆ insert x (D j)) (cw : W.card = 3) : ∃ i, 0 < v i W := by
    by_contra! no
    apply fail
    exact ⟨W,by rw [onD]; exact sub,cw,proof W no⟩
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ A
    · rw [onA i h]
      exact ⟨(lock.1 i h).1,hg _ _ (lock.1 i h).2.1⟩
    let a : ↥R := ⟨i,mem_compl.mpr h⟩
    change (F a.val).card = 3 ∧ G a.val (F a.val)
    rw [onD]
    exact ⟨(base a).1,(lower a _).mp (base a).2.2⟩
  · intro i j ne
    by_cases h : i ∈ A
    · by_cases k : j ∈ A
      · rw [onA i h,onA j k]
        exact lock.2 i h j k ne
      exact dis i h ⟨j,mem_compl.mpr k⟩
    by_cases k : j ∈ A
    · exact (dis j k ⟨i,mem_compl.mpr h⟩).symm
    let a : ↥R := ⟨i,mem_compl.mpr h⟩
    let c : ↥R := ⟨j,mem_compl.mpr k⟩
    rw [show F i = D a from onD a,show F j = D c from onD c]
    exact apart a c (fun e => ne (congrArg Subtype.val e))
  · exact ⟨b.val,fun x _ => ⟨D b,by rw [onD]; exact subset_insert ..,(base b).1,proof _ small⟩⟩
  · intro j x y fx fy bx by'
    by_cases h : j ∈ A
    · exact (bx (close F onA j h x)).elim
    let a : ↥R := ⟨j,mem_compl.mpr h⟩
    exact guard a x (fv x fx) y (fv y fy) (fun i => by rw [← onD]; exact fx _)
      (fun i => by rw [← onD]; exact fy _) (bad a x bx) (bad a y by')

end TwoCut3369

theorem balanced_triple_two_cutoffs (n : ℕ) (hn : 2 ≤ n)
    (v : Fin n → Finset (Fin (4*n)) → ℝ)
    (t h : Fin n → ℝ) (le : ∀ i, t i ≤ h i)
    (low : ∀ i, ∀ p : Finset (Fin (4*n)), p.card = 2 → ∀ L : Finset (Fin (4*n)),
      Disjoint p L → (∀ x ∈ L, v i (insert x p) < t i) → L.card ≤ 2)
    (top : ∀ i, ∀ Q : Finset (Fin (4*n)), Q.card = 4 →
      (∀ Y ⊆ Q, Y.card = 3 → t i < v i Y) →
      (∀ Y ⊆ Q, Y.card = 3 → h i ≤ v i Y) ∧ (∃ Y ⊆ Q, Y.card = 3 ∧ v i Y ≤ h i)) :
    ∃ C : Fin n → Finset (Fin (4*n)),
      (∀ i, (C i).card = 3 ∧ t i ≤ v i (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∃ j, ∀ d, (∀ i, d ∉ C i) → ∀ i, ∃ Y ⊆ insert d (C j),
        Y.card = 3 ∧ v i Y ≤ v i (C i)) ∧
      ∀ j d e, (∀ i, d ∉ C i) → (∀ i, e ∉ C i) →
        (∃ i, ∀ Y ⊆ insert d (C j), Y.card = 3 → v i (C i) < v i Y) →
        (∃ i, ∀ Y ⊆ insert e (C j), Y.card = 3 → v i (C i) < v i Y) → d = e := by
  classical
  let H := fun i Y => h i ≤ v i Y
  let G := fun i Y => t i ≤ v i Y
  obtain ⟨A,C,lock,few⟩ := lock_max H
  obtain ⟨F,card,ap,one,guard⟩ := TwoCut3369.combine (G := G) n
    (by simp; omega) hn (by simp) (by simp; omega) (fun i _ hi => (le i).trans hi)
    (fun i p cp L off bad => low i p cp L off (fun x hx => lt_of_not_ge (bad x hx))) lock few
  have hit (j) (d) (free : ∀ i, d ∉ F i) (ok : TwoCut3369.good H F j d) (i) :
      ∃ Y ⊆ insert d (F j), Y.card = 3 ∧ v i Y ≤ v i (F i) := by
    by_contra! blocked
    have cq : (insert d (F j)).card = 4 := by rw [card_insert_of_notMem (free j),(card j).1]
    obtain ⟨hard,Y,sub,cy,short⟩ := top i _ cq
      (fun W sw cw => lt_of_le_of_lt (card i).2 (blocked W sw cw))
    obtain ⟨X,x,cx,e⟩ := ok
    exact (not_lt_of_ge (short.trans (e i (hard X x cx)))) (blocked Y sub cy)
  obtain ⟨j,hj⟩ := one
  refine ⟨F,card,ap,⟨j,fun d hd => hit j d hd (hj d hd)⟩,?_⟩
  intro k d e fd fe ad ae
  apply guard k d e fd fe
  · intro ok
    obtain ⟨i,hi⟩ := ad
    obtain ⟨X,sub,cx,good⟩ := hit k d fd ok i
    exact (not_lt_of_ge good) (hi X sub cx)
  · intro ok
    obtain ⟨i,hi⟩ := ae
    obtain ⟨X,sub,cx,good⟩ := hit k e fe ok i
    exact (not_lt_of_ge good) (hi X sub cx)
