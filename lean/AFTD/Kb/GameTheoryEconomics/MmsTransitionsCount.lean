import AFTD.Prelude

/-!
# mms_transitions_count

Topic: fair_division   Node: b4476cb808f7

Provenance: helper lemma. IN-3198, OP-4106, step toward subadditive_half_mms_five. See state/campaigns/subadditive_half_mms_five/transitions.md and experiments 86165 and 86180. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4.

Let F be a relation on ordered triples of five positions. For every split into two pairs and a singleton, suppose the pairs can be ordered so that F holds with first entry from the first pair, second from the second pair and third either the unused member of the second pair or the singleton. At most eighteen ordered triples of distinct positions fail F.
-/

set_option maxHeartbeats 2000000
namespace MmsTransitionCount

open scoped Classical

def SplitRule (F : Fin 5 → Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ (p x i y j : Fin 5), [p,x,i,y,j].Nodup →
    ((F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
      F x i y ∧ F x i j ∧ F x y i ∧ F x y j) ∨
     (F i p x ∧ F i p j ∧ F i x p ∧ F i x j ∧
      F y p x ∧ F y p j ∧ F y x p ∧ F y x j))

variable (F : Fin 5 → Fin 5 → Fin 5 → Prop)

noncomputable def loss (a b : Fin 5) : ℕ :=
  (Finset.univ.filter fun x : Fin 5 => [a,b,x].Nodup ∧ ¬ F a b x).card

noncomputable def cost (a b : Fin 5) : ℕ := loss F a b + loss F b a

-- A list of witnesses excluded from the possible missing transitions.
theorem budget (a b : Fin 5) (s : List (Fin 5)) (nd : s.Nodup)
    (ok : ∀ x ∈ s, x = a ∨ x = b ∨ F a b x) : loss F a b + s.length ≤ 5 := by
  let T := Finset.univ.filter fun x : Fin 5 => [a,b,x].Nodup ∧ ¬ F a b x
  have sep : Disjoint T s.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨d, no⟩ := (Finset.mem_filter.mp hx).2
    rcases ok x (List.mem_toFinset.mp hs) with rfl | rfl | hit
    · simp [List.nodup_cons] at d
    · simp [List.nodup_cons] at d
    · exact no hit
  change T.card + s.length ≤ 5
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_union_of_disjoint sep]
  simpa using (T ∪ s.toFinset).card_le_univ

theorem atMostThree (a b : Fin 5) (ab : a ≠ b) : loss F a b ≤ 3 := by
  have t : loss F a b + 2 ≤ 5 := budget F a b [a,b] (by simp [ab]) (by simp)
  omega

theorem atMostOne (a b c d : Fin 5) (nd : [a,b,c,d].Nodup)
    (hc : F a b c) (hd : F a b d) : loss F a b ≤ 1 := by
  have t : loss F a b + 4 ≤ 5 := budget F a b [a,b,c,d] nd (by simp [hc, hd])
  omega

theorem zero (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup)
    (hc : F a b c) (hd : F a b d) (he : F a b e) : loss F a b = 0 := by
  have t : loss F a b + 5 ≤ 5 := budget F a b [a,b,c,d,e] nd (by simp [hc, hd, he])
  omega

theorem diagonal (a : Fin 5) : loss F a a = 0 := by
  simp [loss, List.nodup_cons]

-- Only the two directions of one pair are needed here. Use the split ac | bd.
theorem twoHits (h : SplitRule F) (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup) :
    (F a b d ∧ F a b e) ∨ (F b a c ∧ F b a e) := by
  have dn : [a,c,b,d,e].Nodup := by
    simp [List.nodup_cons, not_or] at nd ⊢
    grind
  rcases h a c b d e dn with t | t
  · exact .inl ⟨t.1, t.2.1⟩
  · exact .inr ⟨t.1, t.2.1⟩

-- The majority of three cyclically chosen splits covers one whole direction.
theorem oneWay (h : SplitRule F) (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup) :
    loss F a b = 0 ∨ loss F b a = 0 := by
  have t₁ := twoHits F h a b c d e nd
  have t₂ := twoHits F h a b d e c (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have t₃ := twoHits F h a b e c d (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have fwd := zero F a b c d e nd
  have rev := zero F b a c d e (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  rcases t₁ with ⟨fd, fe⟩ | ⟨rc, re⟩
  · rcases t₂ with ⟨_, fc⟩ | ⟨rd, rc⟩
    · exact .inl (fwd fc fd fe)
    · rcases t₃ with ⟨fc, _⟩ | ⟨re, _⟩
      · exact .inl (fwd fc fd fe)
      · exact .inr (rev rc rd re)
  · rcases t₂ with ⟨fe, fc⟩ | ⟨rd, _⟩
    · rcases t₃ with ⟨_, fd⟩ | ⟨_, rd⟩
      · exact .inl (fwd fc fd fe)
      · exact .inr (rev rc rd re)
    · exact .inr (rev rc rd re)

-- The same split controls one direction on each of two disjoint pairs.
theorem shared (h : SplitRule F) (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup) :
    (loss F a b ≤ 1 ∧ loss F c d ≤ 1) ∨ (loss F b a ≤ 1 ∧ loss F d c ≤ 1) := by
  have dn : [a,c,b,d,e].Nodup := by
    simp [List.nodup_cons, not_or] at nd ⊢
    grind
  rcases h a c b d e dn with ⟨u,v,_,_,_,_,w,z⟩ | ⟨u,v,_,_,_,_,w,z⟩
  · refine Or.inl ⟨atMostOne F a b d e ?_ u v, atMostOne F c d b e ?_ w z⟩
    · simp [List.nodup_cons, not_or] at nd ⊢; grind
    · simp [List.nodup_cons, not_or] at nd ⊢; grind
  · refine Or.inr ⟨atMostOne F b a c e ?_ u v, atMostOne F d c a e ?_ w z⟩
    · simp [List.nodup_cons, not_or] at nd ⊢; grind
    · simp [List.nodup_cons, not_or] at nd ⊢; grind

theorem adjacent (h : SplitRule F) (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup) :
    cost F a b ≤ 3 ∧ (cost F a b ≤ 1 ∨ cost F c d ≤ 1) := by
  have ab : a ≠ b := by simp [List.nodup_cons, not_or] at nd; grind
  have u := atMostThree F a b ab
  have v := atMostThree F b a ab.symm
  have m := oneWay F h a b c d e nd
  have n := oneWay F h c d a b e (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have s := shared F h a b c d e nd
  have t := shared F h a b d c e (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  unfold cost
  omega

-- Consecutive pairs in this order are disjoint. At most two can cost over one.
theorem pentagon (h : SplitRule F) (a b c d e : Fin 5) (nd : [a,b,c,d,e].Nodup) :
    cost F a b + cost F c d + cost F e a + cost F b c + cost F d e ≤ 9 := by
  have p := adjacent F h a b c d e nd
  have q := adjacent F h c d e a b (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have r := adjacent F h e a b c d (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have s := adjacent F h b c d e a (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  have t := adjacent F h d e a b c (by simp [List.nodup_cons, not_or] at nd ⊢; grind)
  omega

theorem sumFive (w : Fin 5 → ℕ) :
    (∑ i : Fin 5, w i) = w 0 + (w 1 + (w 2 + (w 3 + w 4))) := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide,
    Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1,2,3,4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2,3,4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3,4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_singleton]

end MmsTransitionCount

open MmsTransitionCount

open scoped Classical in
theorem mms_transitions_count (F : Fin 5 → Fin 5 → Fin 5 → Prop)
    (h : ∀ (p x i y j : Fin 5), [p,x,i,y,j].Nodup →
      ((F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
        F x i y ∧ F x i j ∧ F x y i ∧ F x y j) ∨
       (F i p x ∧ F i p j ∧ F i x p ∧ F i x j ∧
        F y p x ∧ F y p j ∧ F y x p ∧ F y x j))) :
    (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card ≤ 18 := by
  have count :
      (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
        [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card =
        ∑ p : Fin 5, ∑ i : Fin 5, loss F p i := by
    simp only [loss, Finset.card_filter, Fintype.sum_prod_type]
  -- The two pentagons partition the ten unordered pairs.
  have first := pentagon F h 0 1 2 3 4 (by decide)
  have second := pentagon F h 0 2 4 1 3 (by decide)
  rw [count]
  simp only [sumFive, diagonal]
  unfold cost at first second
  omega
