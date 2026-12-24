import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_adjacent_grid_obstruction

Topic: fair_division   Node: c788f1bd16aa

Provenance: helper lemma. Obstruction to omitting the avoidance assumptions in mms_adjacent_shared_private_reserve, OP-4106 IN-2706. Compare state/campaigns/subadditive_half_mms/session7.md, experiments 77066 and 77070. Neither alternative in this example can avoid either fixed class.

It is false that for every type with decidable equality, two finite classes A,B and two disjoint finite alternatives C₀,C₁ with monotone self-dual rules X,Y,Z₀,Z₁, if X and Y can both win on their respective private parts in each of the two triples, some one triple passes every four-test challenge. Passing means two realizations by disjoint winning sets can have their common occupation miss at least one of four pairwise disjoint finite tests. There is no condition on either alternative avoiding A or B.
-/

namespace MmsTwoTips
open Finset
noncomputable section
abbrev Good := Bool ⊕ ((Bool × Bool) ⊕ (Bool × Fin 4 × Fin 4))
abbrev Bag := Finset Good

def tip (z : Bool) : Good := Sum.inl z
def arm (i z : Bool) : Good := Sum.inr (.inl (i,z))
def pt (i : Bool) (r c : Fin 4) : Good := Sum.inr (.inr (i,r,c))

def owner (i : Bool) : Good → Bool
  | .inl _ => true
  | .inr (.inl (j,_)) => i == j
  | .inr (.inr (j,_,_)) => i == j

def board (i : Bool) : Bag := univ.filter fun v => owner i v = true
def alt (z : Bool) : Bag := {tip z,arm false z,arm true z}
def maj (z : Bool) (T : Bag) :=
  (arm false z ∈ T ∧ arm true z ∈ T) ∨
  (tip z ∈ T ∧ (arm false z ∈ T ∨ arm true z ∈ T))

def full (i : Bool) (S : Bag) := ∀ r c, pt i r c ∈ S
def someCell (i : Bool) (S : Bag) := ∃ r c, pt i r c ∈ S
def hit (i : Bool) (S : Bag) := ∀ c, ∃ r, pt i r c ∈ S
def line (i : Bool) (S : Bag) := ∃ c, ∀ r, pt i r c ∈ S

def win (i : Bool) (S : Bag) :=
  full i S ∨ (someCell i S ∧ ((tip false ∈ S ∧ tip true ∈ S) ∨
  ((tip false ∈ S ∨ tip true ∈ S) ∧
  ((arm i false ∈ S ∧ hit i S) ∨ (arm i true ∈ S ∧ line i S) ∨
    (arm i false ∈ S ∧ arm i true ∈ S)))))

lemma tri (z : Bool) : mms_self_dual (alt z) (maj z) := by
  constructor
  · simp only [maj,subset_iff]
    grind
  intro S
  simp [alt,maj]
  grind

@[local simp] lemma memBoard (i : Bool) (v : Good) : v ∈ board i ↔ owner i v = true := by
  rw [board,mem_filter, and_iff_right (mem_univ _)]

lemma grid (i : Bool) : mms_self_dual (board i) (win i) := by
  constructor
  · intro S T h p
    have a : full i S → full i T := fun g r c => h (g r c)
    have b : someCell i S → someCell i T := by
      rintro ⟨r,c,g⟩
      exact ⟨r,c,h g⟩
    have d : hit i S → hit i T := by
      intro g c
      obtain ⟨r,v⟩ := g c
      exact ⟨r,h v⟩
    have e : line i S → line i T := by
      rintro ⟨c,g⟩
      exact ⟨c,fun r => h (g r)⟩
    simp only [subset_iff,win] at h p ⊢
    grind
  intro S
  have a : full i (board i \ S) ↔ ¬ someCell i S := by
    simp [full,someCell,pt,owner]
  have b : someCell i (board i \ S) ↔ ¬ full i S := by
    simp [full,someCell,pt,owner,not_forall]
  have c : hit i (board i \ S) ↔ ¬ line i S := by
    simp [hit,line,pt,owner,not_forall]
  have d : line i (board i \ S) ↔ ¬ hit i S := by
    simp [hit,line,pt,owner,not_forall]
  have e : full i S → someCell i S := fun w => ⟨0,0,w 0 0⟩
  have r (z : Bool) : tip z ∈ board i \ S ↔ tip z ∉ S := by simp [tip,owner]
  have t (z : Bool) : arm i z ∈ board i \ S ↔ arm i z ∉ S := by simp [arm,owner]
  simp only [win,a,b,c,d,r,t]
  grind

def colour (z : Bool) : Good → Fin 4
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl (false,_)) => 2
  | .inr (.inl (true,_)) => 3
  | .inr (.inr (_,r,c)) => if z then c else r

def test (z : Bool) (j : Fin 4) : Bag := univ.filter fun v => colour z v = j

def touches (i z : Bool) (S : Bag) := ∀ j : Fin 4, ∃ r c,
    pt i r c ∈ S ∧ colour z (pt i r c) = j

lemma quiet {i z : Bool} {S : Bag} (p : win i S) (a : arm i z ∉ S)
    (b : ¬ (tip false ∈ S ∧ tip true ∈ S)) : touches i z S := by
  cases z
  · have e : full i S ∨ line i S := by unfold win at p; grind
    intro j
    rcases e with e|⟨c,g⟩
    · exact ⟨j,0,e j 0,rfl⟩
    exact ⟨j,c,g j,rfl⟩
  have e : full i S ∨ hit i S := by unfold win at p; grind
  intro j
  rcases e with e|g
  · exact ⟨0,j,e 0 j,rfl⟩
  obtain ⟨r,w⟩ := g j
  exact ⟨r,j,w,rfl⟩

end
end MmsTwoTips


namespace MmsTwoTips
open Finset
noncomputable section

def usesAll (z : Bool) (S : Bag) :=
  tip false ∈ S ∧ tip true ∈ S ∧ arm false z ∈ S ∧ arm true z ∈ S
def big (S : Bag) := full false S ∨ full true S
def both (z : Bool) (S : Bag) := touches false z S ∧ touches true z S
def fits (z : Bool) (S T U : Bag) :=
  win false S ∧ win true T ∧ maj z U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S

lemma count {z : Bool} {S T U : Bag} (a : fits z S T U) :
    (big (S ∪ T ∪ U) ∨ both z (S ∪ T ∪ U)) ∧
    (usesAll z (S ∪ T ∪ U) ∨ big (S ∪ T ∪ U) ∧ both z (S ∪ T ∪ U)) := by
  obtain ⟨p,q,m,st,tu,us⟩ := a
  have f : full false S → big (S ∪ T ∪ U) :=
    fun w => Or.inl fun r c => mem_union_left _ (mem_union_left _ (w r c))
  have g : full true T → big (S ∪ T ∪ U) :=
    fun w => Or.inr fun r c => mem_union_left _ (mem_union_right _ (w r c))
  have h (a : full false S ∨ arm false z ∉ S) (b : full true T ∨ arm true z ∉ T)
      (e : ¬ (tip false ∈ S ∧ tip true ∈ S)) (d : ¬ (tip false ∈ T ∧ tip true ∈ T)) :
      both z (S ∪ T ∪ U) := by
    constructor
    · intro j
      rcases a with l|a
      · exact ⟨j,j,mem_union_left _ (mem_union_left _ (l j j)),by cases z <;> rfl⟩
      obtain ⟨r,c,v,w⟩ := quiet p a e j
      exact ⟨r,c,mem_union_left _ (mem_union_left _ v),w⟩
    intro j
    rcases b with l|b
    · exact ⟨j,j,mem_union_left _ (mem_union_right _ (l j j)),by cases z <;> rfl⟩
    obtain ⟨r,c,v,w⟩ := quiet q b d j
    exact ⟨r,c,mem_union_left _ (mem_union_right _ v),w⟩
  have e : full false S ∨ (tip false ∈ S ∨ tip true ∈ S) := by unfold win at p; grind
  have d : full true T ∨ (tip false ∈ T ∨ tip true ∈ T) := by unfold win at q; grind
  cases z <;> simp only [disjoint_left,maj,usesAll,mem_union] at m st tu us ⊢ <;> grind

lemma common {z : Bool} {S T : Bag} (s : big S) (t : both z T) (j : Fin 4) :
    ¬ Disjoint (S ∩ test z j) T := by
  intro bad
  rcases s with g|g
  · obtain ⟨r,c,p,q⟩ := t.1 j
    exact disjoint_left.mp bad (mem_inter.mpr ⟨g r c,by simp [test,q]⟩) p
  obtain ⟨r,c,p,q⟩ := t.2 j
  exact disjoint_left.mp bad (mem_inter.mpr ⟨g r c,by simp [test,q]⟩) p

lemma symbols {z : Bool} {S T : Bag} (s : usesAll z S) (t : usesAll z T) (j : Fin 4) :
    ¬ Disjoint (S ∩ test z j) T := by
  intro bad
  fin_cases j
  · exact disjoint_left.mp bad (mem_inter.mpr ⟨s.1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) t.1
  · exact disjoint_left.mp bad (mem_inter.mpr ⟨s.2.1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) t.2.1
  · exact disjoint_left.mp bad (mem_inter.mpr ⟨s.2.2.1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) t.2.2.1
  exact disjoint_left.mp bad (mem_inter.mpr ⟨s.2.2.2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) t.2.2.2

lemma block {z : Bool} {S T U L M N : Bag} (j : Fin 4) (s : fits z S T U) (t : fits z L M N)
    (d : Disjoint ((S ∪ T ∪ U) ∩ test z j) (L ∪ M ∪ N)) : False := by
  have e : Disjoint ((L ∪ M ∪ N) ∩ test z j) (S ∪ T ∪ U) := by
    simp only [disjoint_left,mem_inter] at d ⊢
    grind
  obtain ⟨a,b⟩ := count s
  obtain ⟨c,f⟩ := count t
  rcases b with b|⟨u,v⟩
  · rcases f with f|⟨l,m⟩
    · exact symbols b f j d
    exact a.elim (fun p => common p m j d) (fun p => common l p j e)
  exact c.elim (fun p => common p v j e) (fun p => common u p j d)

end
end MmsTwoTips


open MmsTwoTips

theorem mms_adjacent_grid_obstruction :
    ¬ (∀ {α : Type} [DecidableEq α] (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop),
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint (C false) (C true) →
    (∀ t, X (A \ (B ∪ C t))) → (∀ t, Y (B \ (C t ∪ A))) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N)) := by
  intro all
  have r : ∀ z, MmsTwoTips.win false (MmsTwoTips.board false \ (MmsTwoTips.board true ∪ MmsTwoTips.alt z)) := by
    intro z
    left
    intro p q
    simp [MmsTwoTips.pt,MmsTwoTips.board,MmsTwoTips.owner,MmsTwoTips.alt,MmsTwoTips.tip,MmsTwoTips.arm]
  have s : ∀ z, MmsTwoTips.win true (MmsTwoTips.board true \ (MmsTwoTips.alt z ∪ MmsTwoTips.board false)) := by
    intro z
    left
    intro p q
    simp [MmsTwoTips.pt,MmsTwoTips.board,MmsTwoTips.owner,MmsTwoTips.alt,MmsTwoTips.tip,MmsTwoTips.arm]
  obtain ⟨z,v⟩ := all (MmsTwoTips.board false) (MmsTwoTips.board true) MmsTwoTips.alt (MmsTwoTips.win false) (MmsTwoTips.win true)
    MmsTwoTips.maj (MmsTwoTips.grid false) (MmsTwoTips.grid true) MmsTwoTips.tri
    (by simp [MmsTwoTips.alt,MmsTwoTips.tip,MmsTwoTips.arm]) r s
  have d : Pairwise fun i j => Disjoint (MmsTwoTips.test z i) (MmsTwoTips.test z j) := by
    intro i j n
    simp only [MmsTwoTips.test,Finset.disjoint_left,Finset.mem_filter]
    grind
  obtain ⟨j,S,T,U,L,M,N,a,b,e⟩ := v (MmsTwoTips.test z) d
  exact MmsTwoTips.block j a b e
