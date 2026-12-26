import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_mass_split_game_closed

Topic: fair_division   Node: cbc821adffa0

Provenance: helper lemma. OP-4379, auxiliary step for cake_cut_minimax_threshold. Uses the mass game and the finite table method of cake_finite_query_game_criterion.

For each number of agents, interval cap and cut budget, the real envy tolerances winning the game from the single unit column form a closed set.
-/

set_option maxHeartbeats 1200000
namespace CakeClosure
open Set
noncomputable section
variable {n : ℕ} {X : Type} [TopologicalSpace X]
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev I := Set.Icc (0:ℝ) 1

lemma allClosed {α : Type} {P : X → α → Prop} (h : ∀ a, IsClosed {x | P x a}) :
    IsClosed {x | ∀ a, P x a} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

lemma someClosed {α : Type} [Finite α] {P : X → α → Prop}
    (h : ∀ a, IsClosed {x | P x a}) : IsClosed {x | ∃ a, P x a} := by
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite h

lemma compactClosed {P : X → I → Prop} (h : IsClosed {z : X × I | P z.1 z.2}) :
    IsClosed {x | ∃ a, P x a} := by
  have e : {x | ∃ a, P x a} = Prod.fst '' {z : X × I | P z.1 z.2} := by
    ext x
    exact ⟨fun ⟨a,ha⟩ => ⟨(x,a),ha,rfl⟩, fun ⟨z,hz,e⟩ => e ▸ ⟨z.2,hz⟩⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

def Label (C : WithTop ℕ) {m : ℕ} (w : Fin m → Fin n) : Prop :=
  ∃ (k : ℕ) (g : Fin m → Fin k) (o : Fin k → Fin n), Monotone g ∧
    (∀ i, ((Finset.univ.filter fun r => o r = i).card : WithTop ℕ) ≤ C) ∧
    ∀ l, o (g l) = w l

lemma stopMap {A : Type} (s : List A) (f : A → Row n) (e : ℝ) (C : WithTop ℕ) :
    cake_mass_stop e C (s.map f) ↔ ∃ w : Fin s.length → Fin n, Label C w ∧
      ∀ i j, (∑ l, if w l = j then f (s.get l) i else 0) ≤
        (∑ l, if w l = i then f (s.get l) i else 0) + e := by
  let d := finCongr (List.length_map (f := f) (as := s)).symm
  have md : Monotone d := fun _ _ h => h
  have md' : Monotone d.symm := fun _ _ h => h
  have eq (w : Fin s.length → Fin n) (v : Fin (s.map f).length → Fin n)
      (hw : ∀ l, v (d l) = w l) (i j : Fin n) :
      (∑ l, if v l = j then (s.map f).get l i else 0) =
      ∑ l, if w l = j then f (s.get l) i else 0 := by
    symm
    apply Fintype.sum_equiv d
    intro l
    rw [hw]
    simp [d,List.get_eq_getElem]
  constructor
  · rintro ⟨k,g,o,m,c,h⟩
    refine ⟨fun l => o (g (d l)),⟨k,g ∘ d,o,m.comp md,c,fun _ => rfl⟩,fun i j => ?_⟩
    have a := eq (fun l => o (g (d l))) (fun l => o (g l)) (fun _ => rfl)
    rw [← a i j, ← a i i]
    exact h i j
  rintro ⟨w,⟨k,g,o,m,c,hw⟩,h⟩
  refine ⟨k,g ∘ d.symm,o,m.comp md',c,fun i j => ?_⟩
  have a := eq w (fun l => o ((g ∘ d.symm) l)) (fun l => by simp [hw])
  rw [a i j,a i i]
  exact h i j

def Good (f : X → Row n) : Prop := Continuous f ∧ ∀ x j, 0 ≤ f x j
def atX (s : List (X → Row n)) (x : X) := s.map (fun f => f x)

lemma stopClosed (C : WithTop ℕ) (e : X → ℝ) (he : Continuous e)
    (s : List (X → Row n)) (hs : ∀ f ∈ s, Good f) :
    IsClosed {x | cake_mass_stop (e x) C (atX s x)} := by
  simp only [atX,stopMap]
  apply someClosed
  intro w
  by_cases hw : Label C w
  · simp only [hw,true_and]
    apply allClosed
    intro i
    apply allClosed
    intro j
    have cont (a : Fin n) :
        Continuous (fun x => ∑ l, if w l = a then s.get l x i else 0) := by
      apply continuous_finsetSum
      intro l _
      by_cases hl : w l = a
      · simp only [hl,↓reduceIte]
        exact (continuous_apply i).comp (hs _ (List.get_mem s l)).1
      simp only [hl,↓reduceIte]
      exact continuous_const
    exact isClosed_le (cont j) ((cont i).add he)
  simp [hw]

lemma choiceClosed {A : Type} (s : List A) (P : List A → A → List A → X → Prop)
    (hc : ∀ l u r, s = l ++ u :: r → IsClosed {x | P l u r x}) :
    IsClosed {x | ∃ l u r, s = l ++ u :: r ∧ P l u r x} := by
  induction s generalizing P with
  | nil => simp
  | cons a s ih =>
    have eq : {x | ∃ l u r, a :: s = l ++ u :: r ∧ P l u r x} =
        {x | P [] a s x} ∪ {x | ∃ l u r, s = l ++ u :: r ∧ P (a :: l) u r x} := by
      ext x
      constructor
      · rintro ⟨_|⟨b,l⟩,u,r,e,h⟩
        · simp only [List.nil_append,List.cons.injEq] at e
          exact Or.inl (by rw [e.1,e.2]; exact h)
        simp only [List.cons_append,List.cons.injEq] at e
        exact Or.inr ⟨l,u,r,e.2,by rw [e.1]; exact h⟩
      rintro (h | ⟨l,u,r,e,h⟩)
      · exact ⟨[],a,s,rfl,h⟩
      exact ⟨a::l,u,r,congrArg (List.cons a) e,h⟩
    rw [eq]
    exact (hc [] a s rfl).union (ih (fun l => P (a::l))
      (fun l u r e => hc _ _ _ (congrArg (List.cons a) e)))


lemma fraction {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    ∃ r : I, (r:ℝ)*b = a := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨⟨0,le_rfl,zero_le_one⟩,by simp; linarith⟩
  exact ⟨⟨a/b,div_nonneg ha h.le,(div_le_one h).mpr hb⟩,div_mul_cancel₀ _ h.ne'⟩

def piece (u : Row n) (i : Fin n) (a : I) (r : Fin n → I) : Row n :=
  fun j => (if j = i then (a:ℝ) else (r j:ℝ)) * u j

lemma pieceBds {u : Row n} (hu : ∀ j, 0 ≤ u j) (i : Fin n) (a : I) (r : Fin n → I)
    (j : Fin n) : 0 ≤ piece u i a r j ∧ piece u i a r j ≤ u j := by
  have b : (if j = i then (a:ℝ) else (r j:ℝ)) ∈ I := by split <;> exact Subtype.property _
  exact ⟨mul_nonneg b.1 (hu j),mul_le_of_le_one_left (hu j) b.2⟩

lemma turn {u : Row n} (hu : ∀ j, 0 ≤ u j) (i : Fin n) (P : Row n → Prop) :
    (∃ a, 0 ≤ a ∧ a ≤ u i ∧ ∀ v : Row n, v i = a → (∀ j, 0 ≤ v j ∧ v j ≤ u j) → P v) ↔
    ∃ a : I, ∀ r, P (piece u i a r) := by
  constructor
  · rintro ⟨x,hx,hb,h⟩
    obtain ⟨a,ha⟩ := fraction hx hb
    exact ⟨a,fun r => h _ (by simp [piece,ha]) (pieceBds hu i a r)⟩
  rintro ⟨a,h⟩
  refine ⟨(a:ℝ)*u i,mul_nonneg a.property.1 (hu i),mul_le_of_le_one_left (hu i) a.property.2,?_⟩
  intro v hv hb
  choose r hr using fun j => fraction (hb j).1 (hb j).2
  have eq : piece u i a r = v := by
    funext j
    by_cases e : j = i
    · simp [piece,e,hv]
    simp [piece,e,hr]
  exact eq ▸ h r

lemma gameStep (C : WithTop ℕ) (e : ℝ) (b : ℕ)
    (s : List (X → Row n)) (hs : ∀ f ∈ s, Good f) (x : X) :
    cake_mass_split_game e C (b+1) (atX s x) ↔ cake_mass_stop e C (atX s x) ∨
      ∃ l u r, s = l ++ u :: r ∧ ∃ i : Fin n, ∃ a : I, ∀ t : Fin n → I,
        cake_mass_split_game e C b
          (atX l x ++ piece (u x) i a t :: (u x - piece (u x) i a t) :: atX r x) := by
  unfold cake_mass_split_game
  apply or_congr_right
  constructor
  · rintro ⟨L,v,R,h,i,ht⟩
    obtain ⟨l,p,he,rfl,hp⟩ := List.map_eq_append_iff.mp h
    obtain ⟨u,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hp
    refine ⟨l,u,r,he,i,?_⟩
    exact (turn ((hs u (by simp [he])).2 x) i
      (fun v => cake_mass_split_game e C b (atX l x ++ v :: (u x - v) :: atX r x))).mp ht
  rintro ⟨l,u,r,he,i,ht⟩
  refine ⟨atX l x,u x,atX r x,by simp [he,atX],i,?_⟩
  exact (turn ((hs u (by simp [he])).2 x) i
    (fun v => cake_mass_split_game e C b (atX l x ++ v :: (u x - v) :: atX r x))).mpr ht

lemma closed (C : WithTop ℕ) (b : ℕ) (e : X → ℝ) (he : Continuous e)
    (s : List (X → Row n)) (hs : ∀ f ∈ s, Good f) :
    IsClosed {x | cake_mass_split_game (e x) C b (atX s x)} := by
  induction b generalizing X with
  | zero => exact stopClosed C e he s hs
  | succ b ih =>
    simp only [gameStep C _ b s hs,Set.ofPred_or]
    apply (stopClosed C e he s hs).union
    apply choiceClosed
    intro l u r eq
    apply someClosed
    intro i
    apply compactClosed
    apply allClosed
    intro t
    have hu := hs u (by simp [eq])
    let lift := fun (f : X → Row n) (z : X × I) => f z.1
    let v := fun (z : X × I) => piece (u z.1) i z.2 t
    have cv : Continuous v := by
      apply continuous_pi
      intro j
      have c := (continuous_apply j).comp (hu.1.comp (continuous_fst (Y := I)))
      by_cases h : j = i
      · simp only [v,piece,h,↓reduceIte]
        exact (continuous_subtype_val.comp continuous_snd).mul
          ((continuous_apply i).comp (hu.1.comp continuous_fst))
      simp only [v,piece,h,↓reduceIte]
      exact continuous_const.mul c
    have bv (z : X × I) (j : Fin n) : 0 ≤ v z j ∧ v z j ≤ lift u z j :=
      pieceBds (hu.2 z.1) i z.2 t j
    have hf (f : X → Row n) (h : f ∈ s) : Good (lift f) :=
      ⟨(hs f h).1.comp continuous_fst,fun z => (hs f h).2 z.1⟩
    let S := l.map lift ++ v :: (lift u - v) :: r.map lift
    have H : ∀ f ∈ S, Good f := by
      simp only [S,List.mem_append,List.mem_cons,List.mem_map]
      rintro _ (⟨f,h,rfl⟩ | rfl | rfl | ⟨f,h,rfl⟩)
      · exact hf f (by simp [eq,h])
      · exact ⟨cv,fun z j => (bv z j).1⟩
      · exact ⟨(hu.1.comp continuous_fst).sub cv,fun z j => sub_nonneg.mpr (bv z j).2⟩
      · exact hf f (by simp [eq,h])
    simpa only [S,atX,List.map_append,List.map_cons,List.map_map,Function.comp_def,
      Pi.sub_apply,lift,v] using ih (fun z : X × I => e z.1) (he.comp continuous_fst) S H
end
end CakeClosure

theorem cake_mass_split_game_closed {n : ℕ} (C : WithTop ℕ) (B : ℕ) :
    IsClosed {ε : ℝ | cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]} := by
  exact CakeClosure.closed C B id continuous_id [fun _ : ℝ => fun _ : Fin n => (1:ℝ)]
    (by simp [CakeClosure.Good]; fun_prop)
