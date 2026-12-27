import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_replica_deadline_cost

Topic: social_choice   Node: 0e496682b461

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Reduction to weighted deadlines for disjoint copies, developed to test the cost of extending a fixed prefix. See experiment 83158 and the tool ejr_deadline_cost.

For every approval profile A on n voters and m candidates and positive integer h, some profile B on nh voters and mh candidates has the following property. For any ranking of B and any natural prices p(k), there is an increasing family W(k) of sets of original candidates whose total price-weighted size, multiplied by h, is at most the price-weighted sum of k over k from 0 through mh. At each such k where the ranking prefix has EJR, every group G of original voters with k times its size at least rnh and at least r common approved candidates, for r at least one, has a member approving at least r members of W(k).
-/

namespace EJRReplica
open Finset
variable {n m h : ℕ}

def slot (m : ℕ) (j : Fin h) : Fin m ↪ Fin (m*h) where
  toFun c := finProdFinEquiv (c,j)
  inj' := fun _ _ e => congrArg Prod.fst (finProdFinEquiv.injective e)

def block (c : Fin (m*h)) : Fin h := (finProdFinEquiv.symm c).2

theorem slot_block (j : Fin h) (c : Fin m) : block (slot m j c) = j := by
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (c,j))

theorem slot_of_block (j : Fin h) (c : Fin (m*h)) (e : block c = j) :
    ∃ x, slot m j x = c := by
  subst j
  exact ⟨(finProdFinEquiv.symm c).1,finProdFinEquiv.apply_symm_apply c⟩

def part (j : Fin h) (W : Finset (Fin (m*h))) : Finset (Fin m) :=
  univ.filter fun c => slot m j c ∈ W

theorem mem_part (j : Fin h) (W : Finset (Fin (m*h))) (c : Fin m) :
    c ∈ part j W ↔ slot m j c ∈ W := by simp [part]

theorem part_mono (j : Fin h) : Monotone (part (m := m) j) := by
  intro U V sub c hc
  exact (mem_part ..).mpr (sub ((mem_part ..).mp hc))

theorem total (W : Finset (Fin (m*h))) :
    ∑ j : Fin h, (part j W).card = W.card := by
  have e (j : Fin h) : (part j W).map (slot m j) = W.filter (fun c => block c = j) := by
    ext c
    rw [mem_map,mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(mem_part ..).mp hx,slot_block j x⟩
    · rintro ⟨hc,hb⟩
      obtain ⟨x,rfl⟩ := slot_of_block j c hb
      exact ⟨x,(mem_part ..).mpr hc,rfl⟩
  rw [card_eq_sum_card_fiberwise (f := block) (s := W) (t := univ) (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun j _ => by rw [← e,card_map]

def copies (h : ℕ) (A : Fin n → Finset (Fin m)) (u : Fin (n*h)) : Finset (Fin (m*h)) :=
  (A (finProdFinEquiv.symm u).1).map (slot m (block u))

theorem copies_slot (A : Fin n → Finset (Fin m)) (j : Fin h) (v : Fin n) :
    copies h A (slot n j v) = (A v).map (slot m j) := by
  have e : finProdFinEquiv.symm (slot n j v) = (v,j) :=
    finProdFinEquiv.symm_apply_apply (v,j)
  rw [copies,slot_block,e]

theorem utility (A : Fin n → Finset (Fin m)) (j : Fin h) (v : Fin n)
    (W : Finset (Fin (m*h))) :
    (copies h A (slot n j v) ∩ W).card = (A v ∩ part j W).card := by
  have e : copies h A (slot n j v) ∩ W = (A v ∩ part j W).map (slot m j) := by
    ext c
    rw [copies_slot,mem_inter,mem_map,mem_map]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hs⟩
      exact ⟨x,mem_inter.mpr ⟨hx,(mem_part ..).mpr hs⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,(mem_inter.mp hx).1,rfl⟩,(mem_part ..).mp (mem_inter.mp hx).2⟩
  rw [e,card_map]

theorem project (A : Fin n → Finset (Fin m)) (j : Fin h)
    {W : Finset (Fin (m*h))} {k : ℕ} (ok : is_ejr_committee (copies h A) k W)
    (r : ℕ) (hr : 1 ≤ r) (G : Finset (Fin n))
    (size : r * (n*h) ≤ G.card * k)
    (common : r ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card) :
    ∃ i ∈ G, r ≤ (A i ∩ part j W).card := by
  have cg : is_ejr_cohesive_group (copies h A) k r (G.map (slot n j)) := by
    refine ⟨by rw [card_map]; exact size,?_⟩
    let C := univ.filter fun c => ∀ i ∈ G, c ∈ A i
    have sub : C.map (slot m j) ⊆
        univ.filter fun c => ∀ u ∈ G.map (slot n j), c ∈ copies h A u := by
      intro c hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      rw [copies_slot]
      exact mem_map.mpr ⟨x,(mem_filter.mp hx).2 v hv,rfl⟩
    exact le_trans (by rw [card_map]; exact common) (card_le_card sub)
  obtain ⟨u,hu,hc⟩ := ok.2 r hr _ cg
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
  rw [utility] at hc
  exact ⟨v,hv,hc⟩

def pref (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  univ.filter fun c => (σ c).val < k

theorem pref_card (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k ≤ m) : (pref σ k).card = k := by
  calc
    _ = (univ.filter fun c : Fin m => c.val < k).card :=
      card_equiv σ (by intro c; simp [pref])
    _ = _ := by rw [Fin.card_filter_val_lt,min_eq_right hk]

theorem pref_mono (σ : Equiv.Perm (Fin m)) : Monotone (pref σ) :=
  fun _ _ h _ hc => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hc).2 h⟩

end EJRReplica
open Finset EJRReplica
set_option maxHeartbeats 1000000 in

theorem ejr_replica_deadline_cost {n m h : ℕ} (A : Fin n → Finset (Fin m)) (hh : 0 < h) :
    ∃ B : Fin (n*h) → Finset (Fin (m*h)),
      ∀ (σ : Equiv.Perm (Fin (m*h))) (p : ℕ → ℕ),
      ∃ W : ℕ → Finset (Fin m), Monotone W ∧
        h * (∑ k ∈ Finset.range (m*h+1), p k * (W k).card) ≤
          ∑ k ∈ Finset.range (m*h+1), p k * k ∧
        ∀ k, k ≤ m*h → is_ejr_committee B k (Finset.univ.filter fun c => (σ c).val < k) →
          ∀ r, 1 ≤ r → ∀ G : Finset (Fin n), r * (n*h) ≤ G.card * k →
            r ≤ (Finset.univ.filter fun c => ∀ i ∈ G, c ∈ A i).card →
            ∃ i ∈ G, r ≤ (A i ∩ W k).card := by
  refine ⟨copies h A,?_⟩
  intro σ p
  let D := range (m*h+1)
  let C (j : Fin h) := ∑ k ∈ D, p k * (part j (pref σ k)).card
  obtain ⟨j,_,small⟩ := exists_min_image (univ : Finset (Fin h)) C
    ⟨⟨0,hh⟩,mem_univ _⟩
  refine ⟨fun k => part j (pref σ k),(part_mono j).comp (pref_mono σ),?_,?_⟩
  · calc
      _ = ∑ _i : Fin h, C j := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      _ ≤ ∑ i : Fin h, C i := sum_le_sum fun i hi => small i hi
      _ = _ := by
        unfold C
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro k hk
        rw [← mul_sum,total,pref_card σ (Nat.le_of_lt_succ (mem_range.mp hk))]
  exact fun k _ ok => project A j ok
