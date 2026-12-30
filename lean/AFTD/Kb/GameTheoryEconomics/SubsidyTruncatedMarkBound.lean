import AFTD.Prelude

/-!
# subsidy_truncated_mark_bound

Topic: fair_division   Node: d694d89b691f

Provenance: helper lemma. OP-4525, IN-2974. Strengthen the count at a two-pair link by tracking the initial marks at two indices. Experiments 83177 and 83179.

Let S and I be finite sets of states and indices. Each i in I has a set G(i) of at most d+1 marks for a natural number d. Each a in S has a real rank r(a), a set F(a) contained in I with a distinguished element f(a) and at least one further element, and a mark p(a) belonging to G(i) for every i in F(a). Suppose that for every such a there is a z in G(f(a)) different from p(a) such that every other state b in S with f(a) in F(b) and p(b) equal to p(a) or z has strictly smaller rank. Then |S| ≤ (|I|−1)d with natural subtraction.
-/

open Finset
namespace SubsidyTruncate

variable {α β ι : Type} [DecidableEq β] [DecidableEq ι]

def seen (F : α → Finset ι) (p : α → β) (S : Finset α) (i : ι) : Finset β :=
  (S.filter fun a => i ∈ F a).image p

lemma seen_sub (F : α → Finset ι) (p : α → β) (S : Finset α) (i : ι) :
    seen F p S i ⊆ S.image p := image_mono p (filter_subset _ _)

lemma seen_insert [DecidableEq α] (F : α → Finset ι) (p : α → β)
    (S : Finset α) (a : α) (i : ι) (h : i ∈ F a) :
    seen F p (insert a S) i = insert (p a) (seen F p S i) := by
  simp [seen, filter_insert, h]

lemma count (S : Finset α) (I : Finset ι) (F : α → Finset ι) (G : ι → Finset β)
    (p : α → β) (r : α → ℝ) (f : α → ι) (d : ℕ)
    (hg : ∀ i ∈ I, (G i).card ≤ d+1)
    (hf : ∀ a ∈ S, F a ⊆ I ∧ f a ∈ F a ∧ ∃ k ∈ F a, k ≠ f a)
    (hp : ∀ a ∈ S, ∀ i ∈ F a, p a ∈ G i)
    (hl : ∀ a ∈ S, ∃ z ∈ G (f a), z ≠ p a ∧
      ∀ b ∈ S, b ≠ a → f a ∈ F b → p b = p a ∨ p b = z → r b < r a) :
    S.card + min d (S.image p).card ≤ ∑ i ∈ I, min d (seen F p S i).card := by
  classical
  induction S using Finset.induction_on_min_value r with
  | empty => simp
  | insert a S ha top ih =>
    have sub : S ⊆ insert a S := subset_insert _ _
    have old := ih (fun b hb => hf b (sub hb)) (fun b hb => hp b (sub hb))
      (fun b hb => by
        obtain ⟨z,hz,ne,h⟩ := hl b (sub hb)
        exact ⟨z,hz,ne,fun c hc => h c (sub hc)⟩)
    obtain ⟨hi,fa,k,hk,ne⟩ := hf a (mem_insert_self _ _)
    obtain ⟨z,hz,nz,low⟩ := hl a (mem_insert_self _ _)
    have fresh (u : β) (hu : u = p a ∨ u = z) : u ∉ seen F p S (f a) := by
      intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hfb⟩ := mem_filter.mp hb
      exact (top b hb).not_gt (low b (sub hb) (by rintro rfl; contradiction) hfb hu)
    have small : (seen F p S (f a)).card < d := by
      have su : insert z (insert (p a) (seen F p S (f a))) ⊆ G (f a) := by
        refine insert_subset hz (insert_subset (hp a (mem_insert_self _ _) _ fa) ?_)
        intro u hu
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
        obtain ⟨hb,hfb⟩ := mem_filter.mp hb
        exact hp b (sub hb) _ hfb
      have h := (card_le_card su).trans (hg _ (hi fa))
      rw [card_insert_of_notMem (by simp only [mem_insert,not_or]; exact ⟨nz,fresh z (.inr rfl)⟩),
        card_insert_of_notMem (fresh _ (.inl rfl))] at h
      omega
    let cost (T : Finset α) (i : ι) := min d (seen F p T i).card
    have inc i : cost S i ≤ cost (insert a S) i :=
      min_le_min_left _ (card_le_card (image_mono p (filter_subset_filter _ sub)))
    have step (i : ι) (h : i ∈ F a) (h' : p a ∉ seen F p S i)
        (sz : (seen F p S i).card < d) :
        cost S i + 1 ≤ cost (insert a S) i := by
      dsimp [cost]
      rw [seen_insert _ _ _ _ _ h, card_insert_of_notMem h']
      omega
    have primary := step _ fa (fresh _ (.inl rfl)) small
    let e := min d ((insert a S).image p).card - min d (S.image p).card
    have secondary : cost S k + e ≤ cost (insert a S) k := by
      dsimp [e]
      rw [image_insert]
      by_cases mem : p a ∈ S.image p
      · rw [insert_eq_of_mem mem, Nat.sub_self, add_zero]
        exact inc k
      rw [card_insert_of_notMem mem]
      by_cases h : (S.image p).card < d
      · have w := step k hk (fun h' => mem (seen_sub F p S k h'))
          ((card_le_card (seen_sub F p S k)).trans_lt h)
        omega
      have := inc k
      omega
    have total : (∑ i ∈ I, cost S i) + 1 + e ≤ ∑ i ∈ I, cost (insert a S) i := by
      have comp : ∀ i ∈ I, cost S i + (if f a = i then 1 else 0) +
          (if k = i then e else 0) ≤ cost (insert a S) i := by
        intro i _
        by_cases h : f a = i
        · subst i
          simpa [ne] using primary
        by_cases h' : k = i
        · subst i
          simpa [h] using secondary
        simp [h,h',inc]
      have c := sum_le_sum comp
      simpa only [sum_add_distrib, sum_ite_eq, if_pos (hi fa), if_pos (hi hk)] using c
    rw [card_insert_of_notMem ha]
    change S.card + min d (S.image p).card ≤ ∑ i ∈ I, cost S i at old
    change _ ≤ ∑ i ∈ I, cost (insert a S) i
    dsimp [e] at total
    omega

end SubsidyTruncate

theorem subsidy_truncated_mark_bound {α β ι : Type}
    (S : Finset α) (I : Finset ι) (F : α → Finset ι) (G : ι → Finset β)
    (p : α → β) (r : α → ℝ) (f : α → ι) (d : ℕ)
    (hg : ∀ i ∈ I, (G i).card ≤ d+1)
    (hf : ∀ a ∈ S, F a ⊆ I ∧ f a ∈ F a ∧ ∃ k ∈ F a, k ≠ f a)
    (hp : ∀ a ∈ S, ∀ i ∈ F a, p a ∈ G i)
    (hl : ∀ a ∈ S, ∃ z ∈ G (f a), z ≠ p a ∧
      ∀ b ∈ S, b ≠ a → f a ∈ F b → p b = p a ∨ p b = z → r b < r a) :
    S.card ≤ (I.card - 1) * d := by
  classical
  rcases S.eq_empty_or_nonempty with hs|⟨a,ha⟩
  · simp [hs]
  have pos : 1 ≤ I.card := card_pos.mpr ⟨f a,(hf a ha).1 (hf a ha).2.1⟩
  let m := min d (S.image p).card
  have c : S.card + m ≤ I.card * m := by
    refine (SubsidyTruncate.count S I F G p r f d hg hf hp hl).trans ?_
    have v : (∑ _i ∈ I, m) = I.card * m := by simp
    rw [← v]
    exact sum_le_sum fun i _ => min_le_min_left _ (card_le_card (SubsidyTruncate.seen_sub F p S i))
  have b := Nat.mul_le_mul_left (I.card-1) (show m ≤ d from min_le_left _ _)
  rw [Nat.sub_mul,one_mul] at b
  omega
