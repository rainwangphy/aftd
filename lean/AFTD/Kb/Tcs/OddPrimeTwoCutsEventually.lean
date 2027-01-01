import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDiscountGroupsEventually
import AFTD.Kb.Tcs.OddPrimeSmallGroupSwitch
import AFTD.Kb.Tcs.OddPrimeSortedPair

/-!
# odd_prime_two_cuts_eventually

Topic: graphs   Node: 76c485053571

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Theorem 26 treats finite orders. This is an asymptotic two-family count in the small-prime divisibility construction, allowing shared targets.

For every sufficiently large natural n, let S consist of the odd primes r with r² < 2n. There exists a map a sending S to primes p with 2p² ≤ n. For any two subsets P,Q of the image, the number of i in Fin n for which the images of the divisors of 2i+1 in S include P or include Q, plus floor(n divided by the product over P ∪ Q), is at most the sum of the floors using P and Q separately.
-/

theorem odd_prime_two_cuts_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      ∃ a : ℕ → ℕ, (∀ r ∈ S, (a r).Prime ∧ 2*(a r)*(a r) ≤ n) ∧
        ∀ P Q : Finset ℕ, P ⊆ S.image a → Q ⊆ S.image a →
          (Finset.univ.filter fun i : Fin n =>
            (∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ 2*i.val+1) ∨
            (∀ q ∈ Q, ∃ r ∈ S, a r = q ∧ r ∣ 2*i.val+1)).card +
          n / (∏ p ∈ P ∪ Q, p) ≤
          n / (∏ p ∈ P, p) + n / ∏ q ∈ Q, q := by
  obtain ⟨H,K,hH,N,hN⟩ := odd_prime_discount_groups_eventually
  obtain ⟨J,hJ⟩ := odd_prime_small_group_switch H K hH
  obtain ⟨M,hM⟩ := odd_prime_sorted_pair H J hH
  refine ⟨max M N,?_⟩
  intro n hn S
  obtain ⟨a,ha,cap,rcap,short⟩ := hN n (by omega)
  refine ⟨a,fun r hr => ⟨(ha _ hr).1,(ha _ hr).2.1⟩,?_⟩
  have pr (r : ℕ) (hr : r ∈ S) : r.Prime ∧ 2 < r ∧ (a r).Prime :=
    ⟨(Finset.mem_filter.mp hr).2.1,(Finset.mem_filter.mp hr).2.2.1,(ha _ hr).1⟩
  have strict (p : ℕ) (hp : p ∈ S.image a) :
      (∑ r ∈ S.filter (fun r => a r=p), 1/(r:ℝ)) < 1/(p:ℝ) := by
    have pp : (0:ℝ) < p := by
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
      exact_mod_cast (ha _ hr).1.pos
    have z : 0 < max (H:ℝ) (p:ℝ) := pp.trans_le (le_max_right _ _)
    exact (rcap _ hp).trans_lt (div_lt_div_of_pos_right
      (sub_lt_self _ (one_div_pos.mpr z)) pp)
  let T := S.filter (fun r => a r < H)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have apt (r : ℕ) (hr : r ∈ T) :=
    show r.Prime ∧ 2 < r ∧ (a r).Prime ∧ a r < r ∧ a r < H ∧ r ≤ K from by
      obtain ⟨hs,lt⟩ := Finset.mem_filter.mp hr
      obtain ⟨_,rp,odd,_⟩ := Finset.mem_filter.mp hs
      exact ⟨rp,odd,(ha _ hs).1,(ha _ hs).2.2,lt,short _ hs lt⟩
  have tcap (p : ℕ) (hp : p ∈ T.image a) :
      (∑ r ∈ T.filter (fun r => a r = p), 1/(r:ℝ)) ≤ (1-1/(H:ℝ))/p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    have b := rcap _ (Finset.mem_image_of_mem a (sub hr))
    dsimp only at b
    rw [max_eq_left (by exact_mod_cast (Finset.mem_filter.mp hr).2.le : (a r:ℝ) ≤ H)] at b
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ sub) (fun _ _ _ => by positivity)) b
  have sw (m : ℕ) (hm : J ≤ m) : ∃ e : Equiv.Perm (Fin m),
      ∀ i, ∀ r ∈ S, a r < H → r ∣ 2*i.val+1 → a r ∣ (e i).val+1 := by
    obtain ⟨e,he⟩ := hJ m hm T a apt tcap
    exact ⟨e,fun i r hr lt => he i r (Finset.mem_filter.mpr ⟨hr,lt⟩)⟩
  let U (P : Finset ℕ) := ∏ p ∈ P,p
  let Z (P : Finset ℕ) := fun i : Fin n => ∀ p ∈ P, ∃ r ∈ S, a r=p ∧ r ∣ 2*i.val+1
  have sorted (P Q : Finset ℕ) (hP : P ⊆ S.image a) (hQ : Q ⊆ S.image a)
      (h : U (P \ Q) ≤ U (Q \ P)) :
      (Finset.univ.filter fun i => Z P i ∨ Z Q i).card + n/U (P ∪ Q) ≤ n/U P + n/U Q := by
    have cp : Disjoint (P ∩ Q) (P \ Q) := (Finset.disjoint_sdiff_inter P Q).symm
    have cq : Disjoint (P ∩ Q) (Q \ P) := by
      rw [Finset.inter_comm]
      exact (Finset.disjoint_sdiff_inter Q P).symm
    have pq : Disjoint (P \ Q) (Q \ P) :=
      Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
    have e1 : P ∩ Q ∪ P \ Q = P := by rw [Finset.union_comm,Finset.sdiff_union_inter]
    have e2 : P ∩ Q ∪ Q \ P = Q := by
      rw [Finset.inter_comm,Finset.union_comm,Finset.sdiff_union_inter]
    have ans := hM n (by omega) S a pr strict cap sw (P ∩ Q) (P \ Q) (Q \ P)
      (Finset.inter_subset_left.trans hP) (Finset.sdiff_subset.trans hP)
      (Finset.sdiff_subset.trans hQ) cp cq pq h
    rw [e1,e2] at ans
    exact ans
  intro P Q hP hQ
  rcases le_total (U (P \ Q)) (U (Q \ P)) with h|h
  · exact sorted P Q hP hQ h
  have ans := sorted Q P hQ hP h
  rw [Finset.union_comm,add_comm (n / U Q)] at ans
  simpa only [Z, U,or_comm] using ans
