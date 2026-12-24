import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_avoidable_class_extension

Topic: fair_division   Node: 9d7bcd4adde4

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. A sufficient step in the extension route of state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4 on the open question and arXiv:2502.05141 on the few-agent case.

Consider a family P of k-label prefixes and a set F of their extensions by one label a of an additional row U with n disjoint classes and monotone self-dual rules. Assume F has size at least (n−k)|P|. For each prefix, choose at least n−k labels b of one more row V with monotone self-dual rules. For every such b and every a in that fiber of F, require a disjoint realization in which the k prefix winners avoid the class of b. The winner of U may still use that class. Every family G containing all feasible extensions to the k+2 rows has size at least (n−k−1)|F|.
-/

set_option maxHeartbeats 1200000
namespace MmsClean
open Finset Classical
noncomputable section
variable {β : Type} [DecidableEq β] {n k : ℕ}

def trials (F : Finset (β × Fin n)) (T : β → Finset (Fin n)) :=
  (F ×ˢ (univ : Finset (Fin n))).filter fun u => u.2 ∈ T u.1.1

lemma rows (F : Finset (β × Fin n)) (P : Finset β)
    (sub : ∀ q ∈ F, q.1 ∈ P) (T : β → Finset (Fin n))
    (sz : ∀ p ∈ P, (T p).card = n-k) :
    (trials F T).card = F.card * (n-k) := by
  have h (q) (hq : q ∈ F) :
      ((trials F T).filter fun u => u.1 = q).card = n-k := by
    have eq : ((trials F T).filter fun u => u.1 = q) = (T q.1).image (Prod.mk q) := by
      ext u
      rcases u with ⟨v,b⟩
      by_cases e : v = q
      · subst v; simp [trials,hq]
      simp [trials,e,Ne.symm e]
    rw [eq,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),sz _ (sub _ hq)]
  rw [card_eq_sum_card_fiberwise (s:=trials F T) (t:=F) (f:=Prod.fst)
    (fun _ hu => (mem_product.mp (mem_filter.mp hu).1).1)]
  exact (sum_congr rfl h).trans (by simp)

lemma grow (P : Finset β) (F : Finset (β × Fin n)) (G : Finset ((β × Fin n) × Fin n))
    (sub : ∀ q ∈ F, q.1 ∈ P) (T : β → Finset (Fin n))
    (sz : ∀ p ∈ P, n-k ≤ (T p).card)
    (uniq : ∀ p ∈ P, ∀ b ∈ T p, ∀ a d, (p,a) ∈ F → (p,d) ∈ F →
      ((p,a),b) ∉ G → ((p,d),b) ∉ G → a = d)
    (prev : (n-k)*P.card ≤ F.card) :
    (n-(k+1))*F.card ≤ G.card := by
  have sel (p : β) : ∃ U : Finset (Fin n), U ⊆ T p ∧ (p ∈ P → U.card = n-k) := by
    by_cases h : p ∈ P
    · obtain ⟨U,s,c⟩ := exists_subset_card_eq (sz p h)
      exact ⟨U,s,fun _ => c⟩
    exact ⟨∅,empty_subset _,fun a => (h a).elim⟩
  choose U su size using sel
  let A := trials F U
  let H := (P ×ˢ (univ : Finset (Fin n))).filter fun u => u.2 ∈ U u.1
  have h : H.card = P.card * (n-k) := by
    have w (p) (hp : p ∈ P) : (H.filter fun u => u.1 = p).card = n-k := by
      have eq : (H.filter fun u => u.1 = p) = (U p).image (Prod.mk p) := by
        ext u
        rcases u with ⟨v,b⟩
        by_cases e : v = p
        · subst v; simp [H,hp]
        simp [H,e,Ne.symm e]
      rw [eq,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),size _ hp]
    rw [card_eq_sum_card_fiberwise (s:=H) (t:=P) (f:=Prod.fst)
      (fun _ hu => (mem_product.mp (mem_filter.mp hu).1).1)]
    exact (sum_congr rfl w).trans (by simp)
  have m : (A \ G).card ≤ H.card := by
    refine card_le_card_of_injOn (fun t => (t.1.1,t.2)) ?_ ?_
    · intro t ht
      obtain ⟨g,b⟩ := mem_filter.mp (mem_sdiff.mp ht).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub t.1 (mem_product.mp g).1,mem_univ _⟩,b⟩
    rintro ⟨⟨p,a⟩,b⟩ h1 ⟨⟨q,d⟩,c⟩ h2 eq
    change (p,b) = (q,c) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨g1,f1⟩ := mem_sdiff.mp h1
    obtain ⟨g2,f2⟩ := mem_sdiff.mp h2
    have q1 := (mem_product.mp (mem_filter.mp g1).1).1
    have q2 := (mem_product.mp (mem_filter.mp g2).1).1
    have z := uniq p (sub _ q1) b (su _ (mem_filter.mp g1).2) _ _ q1 q2 f1 f2
    rw [z]
  have a : A.card = F.card*(n-k) := rows _ _ sub _ size
  have e : A.card ≤ (A \ G).card + G.card := by
    rw [←card_sdiff_add_card_inter A G]
    exact Nat.add_le_add_left (card_le_card inter_subset_right) _
  rw [h,mul_comm] at m
  rw [a,mul_comm] at e
  by_cases g : k < n
  · rw [show n-(k+1) = n-k-1 by omega,Nat.sub_mul,one_mul]
    omega
  rw [show n-(k+1) = 0 by omega,zero_mul]
  exact Nat.zero_le _

end
end MmsClean

theorem mms_avoidable_class_extension {α : Type} [DecidableEq α] (k n : ℕ)
    (W : Fin k → Fin n → Finset α → Prop)
    (C D : Fin n → Finset α) (U V : Fin n → Finset α → Prop)
    (sep : Pairwise fun a b => Disjoint (C a) (C b))
    (u : ∀ a, mms_self_dual (C a) (U a)) (v : ∀ b, mms_self_dual (D b) (V b))
    (P : Finset (Fin k → Fin n)) (F : Finset ((Fin k → Fin n) × Fin n))
    (G : Finset (((Fin k → Fin n) × Fin n) × Fin n))
    (sub : ∀ q ∈ F, q.1 ∈ P) (prev : (n-k)*P.card ≤ F.card)
    (T : (Fin k → Fin n) → Finset (Fin n))
    (sz : ∀ p ∈ P, n-k ≤ (T p).card)
    (free : ∀ p ∈ P, ∀ b ∈ T p, ∀ a, (p,a) ∈ F →
      ∃ (X : Fin k → Finset α) (A : Finset α), (∀ i, W i (p i) (X i)) ∧
        (Pairwise fun i j => Disjoint (X i) (X j)) ∧ U a A ∧
        (∀ i, Disjoint (X i) A) ∧ ∀ i, Disjoint (X i) (D b))
    (record : ∀ (p : Fin k → Fin n) (a b : Fin n) (X : Fin k → Finset α) (A B : Finset α),
      (∀ i, W i (p i) (X i)) → (Pairwise fun i j => Disjoint (X i) (X j)) →
      U a A → V b B → Disjoint A B → (∀ i, Disjoint (X i) A) →
      (∀ i, Disjoint (X i) B) → ((p,a),b) ∈ G) :
    (n-(k+1))*F.card ≤ G.card := by
  classical
  refine MmsClean.grow P F G sub T sz ?_ prev
  intro p hp b hb a d pa pd ma md
  have holds (l) (pl : (p,l) ∈ F) (miss : ((p,l),b) ∉ G) : V b (C l) := by
    obtain ⟨X,A,w,s,h,m,f⟩ := free p hp b hb l pl
    by_contra no
    have y : V b (D b \ C l) := Classical.byContradiction fun q => no (((v b).2 _).mpr q)
    apply miss
    exact record p l b X (C l ∩ A) (D b \ C l) w s ((mms_self_dual_local (u l) A).mpr h) y
      (Finset.disjoint_left.mpr fun _ z t => (Finset.mem_sdiff.mp t).2 (Finset.mem_inter.mp z).1)
      (fun i => (m i).mono_right Finset.inter_subset_right)
      (fun i => (f i).mono_right Finset.sdiff_subset)
  by_contra ne
  apply ((v b).2 _).mp (holds a pa ma)
  apply (v b).1 _ _ _ ((mms_self_dual_local (v b) _).mpr (holds d pd md))
  exact fun _ z => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp z).1,
    fun g => Finset.disjoint_left.mp (sep ne) g (Finset.mem_inter.mp z).2⟩
