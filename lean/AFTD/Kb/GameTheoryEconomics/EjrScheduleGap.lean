import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrTwoHitCertificate

/-!
# ejr_schedule_gap

Topic: social_choice   Node: 16f5d629730d

Provenance: original. Related work: IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Limitation of ejr_two_hit_certificate, with all smaller supports allowed. Experiment 92818 incorrectly expected a positive certificate and 92834 confirmed failure on uncompressed voter types for t=3. It tests only the schedule condition.

For each integer t≥2 there is an approval profile on 2t voters and 2(t+1) candidates, with a voter subset S of size t+2 on which positive cohesive levels at size 2t are at most t+1, for which the following certificate does not exist. Take any positive integer L, a list H of k voter sets, and natural numbers d(i),p(i) for each voter. Every i in S must belong to at least d(i) entries, each such entry having at least d(i)+2 common choices. On S require 2L≤p(i) and 2tL≤p(i)+2Ld(i). Require 2tkL plus the sum of p on S to be at most 2tL times the size of S. Each r-cohesive group G inside S at size 2t with r>t must have a voter with d≥r or a subset of size at least t with d≥r−1 throughout or a subset of size at least t with d≥r−2 throughout and total p at least 4tL.
-/

open Finset
namespace EJRGapSchedule

private lemma split {N : ℕ} (S : Finset (Fin N)) (x y : Fin N) (p : Fin N → ℕ)
    (xs : x ∈ S) (ys : y ∈ S) (ne : x ≠ y) :
    ∑ i ∈ S, p i = ∑ i ∈ (S.erase x).erase y, p i + p y + p x := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,ys⟩),sum_erase_add _ _ xs]

private lemma small {t L k : ℕ} (ht : 2 ≤ t) (pos : 0 < L)
    (S : Finset (Fin (2*t))) (size : S.card = t+2)
    (x y : Fin (2*t)) (xs : x ∈ S) (ys : y ∈ S) (ne : x ≠ y)
    (d p : Fin (2*t) → ℕ) (bound : ∀ i ∈ S, d i ≤ k)
    (enough : ∀ i ∈ S, 2*L ≤ p i ∧ 2*t*L ≤ p i + d i*2*L)
    (cost : k*(2*t)*L + (∑ i ∈ S, p i) ≤ S.card*(2*t)*L)
    (wings : d x + d y ≤ k)
    (single : ∀ i ∈ S, d i = k → t ≤ k → d x = 0)
    (needs : ∀ z ∈ S, z = x ∨ z = y →
      (∃ i ∈ S.erase z, t+1 ≤ d i) ∨
      (∃ T ⊆ S.erase z, 2*t ≤ T.card*2 ∧ ∀ i ∈ T, t+1 ≤ d i + 1) ∨
      (∃ T ⊆ S.erase z, 2*t ≤ T.card*2 ∧ 2*(2*t)*L ≤ ∑ i ∈ T, p i ∧
        ∀ i ∈ T, t+1 ≤ d i + 2)) : False := by
  have hpos : 0 < t*L := Nat.mul_pos (by omega) pos
  have base : (t+2)*(2*L) ≤ ∑ i ∈ S, p i := by
    have low := sum_le_sum (s := S) (fun i h => (enough i h).1)
    rwa [sum_const,smul_eq_mul,size] at low
  rw [size] at cost
  have kl : k ≤ t := by
    by_contra! gt
    have inc := Nat.mul_le_mul_right (2*t*L) (show t+1 ≤ k by omega)
    nlinarith only [base,cost,inc,pos]
  have less (i) (hi : i ∈ S) : d i < t := by
    by_contra! bad
    have h := bound i hi
    have zero := single i hi (by omega) (by omega)
    have xmin := (enough x xs).2
    rw [zero,zero_mul,zero_mul,add_zero] at xmin
    have ly := (enough y ys).1
    rw [split S x y p xs ys ne] at cost
    have same : k = t := by omega
    rw [same] at cost
    have rest : t*(2*L) ≤ ∑ j ∈ (S.erase x).erase y, p j := by
      have low := sum_le_sum (s := (S.erase x).erase y)
        (fun j h => (enough j (mem_of_mem_erase (mem_of_mem_erase h))).1)
      rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,ys⟩),
        card_erase_of_mem xs,size] at low
      simpa using low
    nlinarith only [rest,cost,xmin,ly,pos]
  have claim (z) (zs : z ∈ S) (alt : z = x ∨ z = y) :
      ∃ T ⊆ S.erase z, 2*t ≤ T.card*2 ∧ 2*(2*t)*L ≤ ∑ i ∈ T, p i ∧
        ∀ i ∈ T, t+1 ≤ d i + 2 := by
    rcases needs z zs alt with ⟨i,ig,h⟩|⟨T,tg,sz,h⟩|done
    · have := less i (mem_of_mem_erase ig)
      omega
    · obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by omega)
      have := less i (mem_of_mem_erase (tg it))
      have := h i it
      omega
    exact done
  have kl' : t ≤ k+1 := by
    obtain ⟨T,tg,sz,_,hit⟩ := claim x xs (.inl rfl)
    obtain ⟨i,it⟩ := card_pos.mp (show 0 < T.card by omega)
    have := hit i it
    have := bound i (mem_of_mem_erase (tg it))
    omega
  have heavy := (enough x xs).2
  have heavy' := (enough y ys).2
  have wing := Nat.mul_le_mul_right (2*L) wings
  have core : 4*t*L ≤ ∑ i ∈ (S.erase x).erase y, p i := by
    by_cases sat : t ≤ d x + 1
    · obtain ⟨T,tg,sz,pay,hit⟩ := claim x xs (.inl rfl)
      by_cases yy : y ∈ T
      · have := hit y yy
        by_cases eq : k = t
        · have low := sum_le_sum_of_subset tg (f := p)
          have xl := (enough x xs).1
          rw [← sum_erase_add S p xs,eq] at cost
          nlinarith only [pay,low,xl,cost,pos]
        omega
      rw [show 4*t*L = 2*(2*t)*L by ring]
      exact pay.trans (sum_le_sum_of_subset fun i it =>
        mem_erase.mpr ⟨fun e => yy (e ▸ it),tg it⟩)
    obtain ⟨T,tg,sz,pay,hit⟩ := claim y ys (.inr rfl)
    have xx : x ∉ T := by intro u; have := hit x u; omega
    rw [show 4*t*L = 2*(2*t)*L by ring,erase_right_comm]
    exact pay.trans (sum_le_sum_of_subset fun i it =>
      mem_erase.mpr ⟨fun e => xx (e ▸ it),tg it⟩)
  rw [split S x y p xs ys ne] at cost
  rcases (show k=t ∨ k+1=t by omega) with e|e
  · rw [e] at cost
    nlinarith only [cost,core,(enough x xs).1,pos,Nat.zero_le (p y)]
  have a1 := congrArg (fun z : ℕ => z*(2*t)*L) e
  have a2 := congrArg (fun z : ℕ => z*(2*L)) e
  nlinarith only [cost,core,wing,heavy,heavy',a1,a2,pos]

end EJRGapSchedule

theorem ejr_schedule_gap (t : ℕ) (ht : 2 ≤ t) :
    ∃ (A : Fin (2*t) → Finset (Fin (2*(t+1)))) (S : Finset (Fin (2*t))),
      S.card = t+2 ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A (2*t) r G → r ≤ t+1) ∧
      ¬∃ (L k : ℕ) (H : Fin k → Finset (Fin (2*t))) (d p : Fin (2*t) → ℕ),
        0 < L ∧
        (∀ i ∈ S, d i ≤ (univ.filter fun j => i ∈ H j).card) ∧
        (∀ j, ∀ i ∈ S, i ∈ H j → d i + 2 ≤
          (univ.filter fun c => ∀ v ∈ H j, c ∈ A v).card) ∧
        (∀ i ∈ S, 2*L ≤ p i ∧ (2*t)*L ≤ p i + d i*2*L) ∧
        k*(2*t)*L + (∑ i ∈ S, p i) ≤ S.card*(2*t)*L ∧
        (∀ r, 2*t < r*2 → ∀ G ⊆ S, is_ejr_cohesive_group A (2*t) r G →
          (∃ i ∈ G, r ≤ d i) ∨
          (∃ T ⊆ G, 2*t ≤ T.card*2 ∧ ∀ i ∈ T, r ≤ d i + 1) ∨
          (∃ T ⊆ G, 2*t ≤ T.card*2 ∧ 2*(2*t)*L ≤ ∑ i ∈ T, p i ∧ ∀ i ∈ T, r ≤ d i + 2)) := by
  classical
  let x : Fin (2*t) := ⟨0,by omega⟩
  let y : Fin (2*t) := ⟨1,by omega⟩
  have ne : x ≠ y := fun e => by have := congrArg Fin.val e; simp [x,y] at this
  obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ ({x,y} : Finset (Fin (2*t))))
    (show ({x,y} : Finset (Fin (2*t))).card ≤ t+2 by simp [ne])
    (by simp; omega)
  have xs : x ∈ S := sub (by simp)
  have ys : y ∈ S := sub (by simp)
  obtain ⟨P,_,pc⟩ := exists_subset_card_eq
    (show t+1 ≤ (univ : Finset (Fin (2*(t+1)))).card by simp)
  have qc : Pᶜ.card = t+1 := by rw [card_compl, Fintype.card_fin,pc]; omega
  let A (i : Fin (2*t)) := if i=x then P else if i=y then Pᶜ else univ
  let meet (G : Finset (Fin (2*t))) := univ.filter fun c => ∀ v ∈ G, c ∈ A v
  have left {G} (hx : x ∈ G) : meet G ⊆ P := fun _ h =>
    by simpa [A] using (mem_filter.mp h).2 x hx
  have right {G} (hy : y ∈ G) : meet G ⊆ Pᶜ := fun _ h =>
    by simpa [A, ne.symm] using (mem_filter.mp h).2 y hy
  have co (z) (zs : z ∈ S) (alt : z=x ∨ z=y) :
      is_ejr_cohesive_group A (2*t) (t+1) (S.erase z) := by
    refine ⟨by rw [card_erase_of_mem zs,sz,show t+2-1=t+1 by omega],?_⟩
    change t+1 ≤ (meet (S.erase z)).card
    rcases alt with rfl|rfl
    · refine qc.ge.trans (card_le_card fun c h => mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro i hi
      simp only [A, if_neg (mem_erase.mp hi).1]
      split
      · exact h
      · exact mem_univ _
    · refine pc.ge.trans (card_le_card fun c h => mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro i hi
      simp only [A, if_neg (mem_erase.mp hi).1]
      split
      · exact h
      · exact mem_univ _
  refine ⟨A,S,sz,?_,?_⟩
  · intro r hr G gs c
    by_cases hx : x ∈ G
    · exact c.2.trans ((card_le_card (left hx)).trans pc.le)
    have gg : G ⊆ S.erase x := fun i h => mem_erase.mpr ⟨fun e => hx (e ▸ h),gs h⟩
    have z := card_le_card gg
    rw [card_erase_of_mem xs,sz] at z
    exact (Nat.le_of_mul_le_mul_right c.1 (by omega : 0 < 2*t)).trans (by omega)
  rintro ⟨L,k,H,d,p,pos,many,room,enough,cost,cover⟩
  have bound (i) (isub : i ∈ S) : d i ≤ k := (many i isub).trans (by
    simpa using card_le_univ (univ.filter fun j => i ∈ H j))
  have both (j) (hx : x ∈ H j) (hy : y ∈ H j) : False := by
    have hh : d x + 2 ≤ (meet (H j)).card := room j x xs hx
    obtain ⟨c,h⟩ := card_pos.mp (show 0 < (meet (H j)).card by omega)
    exact (mem_compl.mp (right hy h)) (left hx h)
  have wings : d x + d y ≤ k := by
    have dis : Disjoint (univ.filter fun j => x ∈ H j) (univ.filter fun j => y ∈ H j) :=
      disjoint_left.mpr fun j h g => both j (mem_filter.mp h).2 (mem_filter.mp g).2
    refine le_trans (Nat.add_le_add (many x xs) (many y ys)) ?_
    rw [← card_union_of_disjoint dis]
    simpa using card_le_univ ((univ.filter fun j => x ∈ H j) ∪ (univ.filter fun j => y ∈ H j))
  have single (i) (isub : i ∈ S) (eq : d i = k) (tk : t ≤ k) : d x = 0 := by
    have all : (univ.filter fun j => i ∈ H j) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,Fintype.card_fin]
      exact eq.ge.trans (many i isub)
    have none : (univ.filter fun j => x ∈ H j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j h
      have ij : i ∈ H j := (mem_filter.mp (all.symm ▸ mem_univ j :
        j ∈ univ.filter fun l => i ∈ H l)).2
      have h1 := room j i isub ij
      have h2 := (card_le_card (left (mem_filter.mp h).2)).trans pc.le
      change (meet (H j)).card ≤ t+1 at h2
      change d i + 2 ≤ (meet (H j)).card at h1
      omega
    have := many x xs
    rw [none,card_empty] at this
    omega
  exact EJRGapSchedule.small ht pos S sz x y xs ys ne d p bound enough cost wings single
    (fun z zs alt => cover (t+1) (by omega) _ (erase_subset z S) (co z zs alt))
