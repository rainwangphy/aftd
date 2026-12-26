import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCriticalMatrix

/-!
# ef1_four_critical_rows

Topic: fair_division   Node: 7f768a859762

Provenance: helper lemma. Step toward ef1_arbitrary_valuations_four_agents (OP-4560), extending the local argument of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf, §4 to four agents.

Index four agents by distinct starting favorites. In each of two rows of votes, changing slot p lets agent p stay or move to a fixed distinct runner-up and every other agent stay or move to p. Suppose for each pair of columns p,q there is no injective choice from the two resulting votes per agent, also allowing agents outside p and q to stay when p and q differ. Select one slot with at least two votes per column. If every slot is selected somewhere, one row is constant.
-/

namespace EfCritical

def Row (d : Fin 4 → Fin 4) (X : Fin 4 → Fin 4 → Fin 4) : Prop :=
  (∀ p i, i ≠ p → X p i = i ∨ X p i = p) ∧ (∀ p, X p p = p ∨ X p p = d p)

def Blocked (X Y : Fin 4 → Fin 4 → Fin 4) : Prop :=
  ∀ p q : Fin 4, ∀ f : Fin 4 → Fin 4, Function.Injective f →
    (∀ i, f i = X p i ∨ f i = Y q i ∨ (i ≠ p ∧ i ≠ q ∧ p ≠ q ∧ f i = i)) → False
open Finset

def moves (X : Fin 4 → Fin 4 → Fin 4) (p : Fin 4) :=
  univ.filter fun i => i ≠ p ∧ X p i = p

variable {d : Fin 4 → Fin 4} {X Y : Fin 4 → Fin 4 → Fin 4} {p q i : Fin 4}
@[simp] lemma mov : i ∈ moves X p ↔ i ≠ p ∧ X p i = p := by simp [moves]
lemma off (X : Fin 4 → Fin 4 → Fin 4) (p) : p ∉ moves X p := by simp
lemma block_swap (h : Blocked X Y) : Blocked Y X := by
  intro p q f hf he
  refine h q p f hf fun i => ?_
  rcases he i with he|he|⟨ha,hb,hc,hd⟩
  · exact Or.inr (Or.inl he)
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨hb,ha,hc.symm,hd⟩)

lemma no_swap (h : Blocked X Y) (hne : p ≠ q)
    (hp : X p p = q ∨ Y q p = q) (hq : X p q = p ∨ Y q q = p) : False := by
  refine h p q (Equiv.swap p q) (Equiv.swap p q).injective fun i => ?_
  by_cases he : i = p
  · subst i; rw [Equiv.swap_apply_left]; tauto
  by_cases he' : i = q
  · subst i; rw [Equiv.swap_apply_right]; tauto
  exact Or.inr (Or.inr ⟨he,he',hne,Equiv.swap_apply_of_ne_of_ne he he'⟩)

lemma no_stay (h : Blocked X Y) (hne : p ≠ q)
    (hp : X p p = p ∨ Y q p = p) (hq : X p q = q ∨ Y q q = q) : False := by
  refine h p q id Function.injective_id fun i => ?_
  by_cases he : i = p
  · subst i; simp only [id_eq]; tauto
  by_cases he' : i = q
  · subst i; simp only [id_eq]; tauto
  exact Or.inr (Or.inr ⟨he,he',hne,rfl⟩)

lemma cross (hx : Row d X) (hy : Row d Y) (h : Blocked X Y) (hne : i ≠ p) :
    i ∈ moves X p ↔ p ∉ moves Y i := by
  constructor
  · exact fun ha hb => no_swap h hne.symm (Or.inr (mov.mp hb).2) (Or.inl (mov.mp ha).2)
  · intro hn
    have hyi : Y i p = p := (hy.1 i p hne.symm).resolve_right fun e => hn (mov.mpr ⟨hne.symm,e⟩)
    exact mov.mpr ⟨hne,(hx.1 p i hne).resolve_left fun e =>
      no_stay h hne.symm (Or.inr hyi) (Or.inl e)⟩

lemma stay_all (hx : Row d X) (h : Blocked X Y) (hs : X p p = p) :
    ∀ i, X p i = p := by
  intro i
  by_cases he : i = p
  · subst i; exact hs
  exact (hx.1 _ _ he).resolve_left fun e => no_stay h (Ne.symm he) (Or.inl hs) (Or.inl e)

lemma stay_size (hx : Row d X) (h : Blocked X Y) (hs : X p p = p) :
    (moves X p).card = 3 := by
  have he : moves X p = univ.erase p := by ext; simp [stay_all hx h hs]
  rw [he]; simp

lemma missing_size (hn : i ≠ p) (hm : i ∉ moves X p) : (moves X p).card < 3 := by
  have hl : moves X p ⊂ univ.erase p := by
    refine ⟨fun j hj => mem_erase.mpr ⟨(mov.mp hj).1,mem_univ _⟩,?_⟩
    exact fun hs => hm (hs (mem_erase.mpr ⟨hn,mem_univ _⟩))
  simpa using card_lt_card hl

lemma must_stay (h : Blocked X Y) (hc : (moves X p).card = 3) : X p p = p := by
  by_contra he
  have hm : X p p ∉ moves X p :=
    fun hm => no_swap h (Ne.symm he) (Or.inl rfl) (Or.inl (mov.mp hm).2)
  exact (missing_size he hm).ne hc

lemma opposite (hx : Row d X) (hy : Row d Y) (h : Blocked X Y) (hc : (moves X p).card = 3) :
    (moves Y p).Nonempty := by
  by_contra he
  refine h p p id Function.injective_id fun i => ?_
  by_cases hi : i = p
  · subst i; exact Or.inl (must_stay h hc).symm
  exact Or.inr (Or.inl ((hy.1 p i hi).resolve_right fun e => he ⟨i,mov.mpr ⟨hi,e⟩⟩).symm)

lemma grow (hx : Row d X) (hy : Row d Y) (h : Blocked X Y) (hd : ∀ i, d i ≠ i)
    (hc : (moves X p).card < 3) : moves X p ⊆ moves X (d p) := by
  have hp := (hx.2 p).resolve_left (fun e => hc.ne (stay_size hx h e))
  intro i hi
  obtain ⟨hip,hxi⟩ := mov.mp hi
  have hid : i ≠ d p := by
    intro he
    exact no_swap h hip.symm (Or.inl (hp.trans he.symm)) (Or.inl hxi)
  apply (cross hx hy h hid).mpr
  intro hbad
  have hyi := (mov.mp hbad).2
  let f := (Equiv.swap p i).trans (Equiv.swap i (d p))
  refine h p i f f.injective fun k => ?_
  by_cases hkp : k = p
  · subst k
    exact Or.inl (by simp [f,hp])
  by_cases hki : k = i
  · subst k
    exact Or.inl (by simp [f,hxi,Equiv.swap_apply_def,hip.symm,(hd p).symm])
  by_cases hkd : k = d p
  · subst k
    exact Or.inr (Or.inl (by simp [f,hyi,Equiv.swap_apply_of_ne_of_ne (hd p) hid.symm]))
  exact Or.inr (Or.inr ⟨hkp,hki,hip.symm,by
    simp [f,Equiv.swap_apply_of_ne_of_ne hkp hki,Equiv.swap_apply_of_ne_of_ne hki hkd]⟩)

lemma label_cases (hx : Row d X) (h : Blocked X Y)
    (hpop : 2 ≤ (univ.filter fun i => X p i = q).card) :
    (q = p ∧ 2 ≤ (moves X p).card) ∨ (q = d p ∧ (moves X p).card < 3) := by
  by_cases he : X p p = p
  · have hqp : q = p := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => X p i = q).card by omega)
      exact (mem_filter.mp hi).2.symm.trans (stay_all hx h he i)
    exact Or.inl ⟨hqp,(stay_size hx h he).symm ▸ (by decide : 2 ≤ 3)⟩
  have hlt := missing_size (X := X) (p := p) he fun hm =>
    no_swap h (Ne.symm he) (Or.inl rfl) (Or.inl (mov.mp hm).2)
  by_cases heq : q = p
  · subst q
    have hs : (univ.filter fun i => X p i = p) ⊆ moves X p := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact mov.mpr ⟨by rintro rfl; contradiction,hh⟩
    exact Or.inl ⟨rfl,hpop.trans (card_le_card hs)⟩
  have hp : X p p = q := by
    by_contra hn
    have hs : (univ.filter fun i => X p i = q) ⊆ {q} := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      have hip : i ≠ p := by rintro rfl; contradiction
      rcases hx.1 p i hip with e|e
      · exact mem_singleton.mpr (e.symm.trans hh)
      · exact (heq (hh.symm.trans e)).elim
    exact (by simpa using hpop.trans (card_le_card hs))
  exact Or.inr ⟨hp.symm.trans ((hx.2 _).resolve_left he),hlt⟩
end EfCritical

open EfCritical in
theorem ef1_four_critical_rows (d u v : Fin 4 → Fin 4) (X Y : Fin 4 → Fin 4 → Fin 4)
    (hd : ∀ i, d i ≠ i) (hx : Row d X) (hy : Row d Y) (h : Blocked X Y)
    (hu : ∀ p, 2 ≤ (Finset.univ.filter fun i => X p i = u p).card)
    (hv : ∀ p, 2 ≤ (Finset.univ.filter fun i => Y p i = v p).card)
    (hall : ∀ p, (∃ i, u i = p) ∨ ∃ i, v i = p) :
    (∃ p, ∀ i, u i = p) ∨ ∃ p, ∀ i, v i = p := by
  exact ef1_four_critical_matrix (moves X) (moves Y) d u v hd (off _) (off _)
    (fun _ _ he => cross hx hy h he)
    (fun _ => grow hx hy h hd) (fun _ => grow hy hx (block_swap h) hd)
    (fun _ => opposite hx hy h) (fun _ => opposite hy hx (block_swap h))
    (fun p => label_cases hx h (hu p)) (fun p => label_cases hy (block_swap h) (hv p)) hall
