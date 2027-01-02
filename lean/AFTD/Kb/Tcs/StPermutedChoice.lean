import AFTD.Prelude
import AFTD.Kb.Tcs.StOppositeArrows
import AFTD.Kb.Tcs.StCrowdedOfInterrupted
import AFTD.Kb.Tcs.StClearPair
import AFTD.Kb.Tcs.StOrderedCutGain
import AFTD.Kb.Tcs.StFlexibleSlot

/-!
# st_permuted_choice

Topic: graphs   Node: f2869fbd9b09

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiment 104610.

In the separated ordered triple problem with nonempty S and donor alphabet T of size at most |S|+1, suppose that every right donor is among the left donors in that same row. For any such S of size at most m, with internal centers separated by at least three positions, there is a nonempty collection of disjoint permitted cuts, each used label occurs twice, and the rejoined path is connected.
-/

open STJoin STSplice
open scoped Classical

theorem st_opposite_delete {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i : I} {j k : Fin 3}
    (sp : Spacing N p) (hi : i ∈ S) (before : p i j < p i k)
    (first : a i k = b i j) (last : a i j = b i k) (dif : a i j ≠ a i k)
    (smaller : Wins N (S.erase i) p (fun r s => merge (a i j) (a i k) (a r s))
      (fun r s => merge (a i j) (a i k) (b r s))) :
    Wins N S p a b := by
  let x := p i j - 1
  let y := p i k - 1
  have pos := sp.1 i j
  have pos' := sp.1 i k
  have sep := sp.2 i j i k (Or.inr (by rintro rfl; omega))
  have bound : y+2 ≤ N := by unfold y; omega
  have gap : x+3 ≤ y := by unfold x y; omega
  obtain ⟨D,f,ok,legal⟩ := smaller
  let q := merge (a i j) (a i k)
  obtain ⟨g,fg,old⟩ := st_restore_cuts (S := S.erase i) (p := p) (a := a) (b := b) q ok legal
  have info (u) (hit : Hit D u) :
      (u < x ∨ x+2 < u) ∧ (u < y ∨ y+2 < u) ∧ g u ≠ Sum.inl i := by
    obtain ⟨t,d,e⟩ := STFlex.incident ok hit
    obtain ⟨r,hr,s,h⟩ := old _ d
    have ne := (Finset.mem_erase.mp hr).1
    have lo := sp.2 r s i j (Or.inl ne)
    have hi' := sp.2 r s i k (Or.inl ne)
    unfold x y
    rcases h with ⟨e',l,r'⟩|⟨e',l,r'⟩ <;>
      refine ⟨by omega,by omega,?_⟩ <;> rcases e with rfl|rfl <;> simp [l,r',ne]
  have equ (u v) (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v ∨
      (g u = Sum.inr (a i j) ∧ g v = Sum.inr (a i k)) ∨
      (g u = Sum.inr (a i k) ∧ g v = Sum.inr (a i j)) := by
    rw [fg u hu,fg v hv]
    exact merge_eq _ _ _ _
  obtain ⟨E,h,good,avail⟩ := st_opposite_arrows (c := Sum.inl i) ok gap bound
    (fun z hz => (info z hz).1) (fun z hz => (info z hz).2.1)
    (show (Sum.inr (a i j) : I ⊕ A) ≠ Sum.inr (a i k) from fun e => dif (Sum.inr.inj e))
    (by simp) (by simp) (fun z hz => (info z hz).2.2) equ
  refine ⟨E,h,good,?_⟩
  intro u d
  rcases avail u d with ⟨d',l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩|⟨e,l,r⟩
  · obtain ⟨t,ht,w,c⟩ := old _ d'
    rw [l,r]
    exact ⟨t,(Finset.mem_erase.mp ht).2,w,c⟩
  · exact ⟨i,hi,j,Or.inl ⟨by unfold x at e; omega,l,r⟩⟩
  · exact ⟨i,hi,j,Or.inr ⟨by unfold x at e; omega,l,by rw [r,first]⟩⟩
  · exact ⟨i,hi,k,Or.inl ⟨by unfold y at e; omega,l,r⟩⟩
  · exact ⟨i,hi,k,Or.inr ⟨by unfold y at e; omega,l,by rw [r,last]⟩⟩

open STJoin STSplice
open scoped Classical

namespace STPermute

theorem crossed {I A : Type} {N x y z t : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {d e f g : I ⊕ A}
    (h₁ : x+1 < y) (h₂ : y+1 < z) (h₃ : z+1 < t) (end' : t < N)
    (de : d ≠ e) (df : d ≠ f) (dg : d ≠ g) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (p₀ : Legal S p a b x d e) (p₁ : Legal S p a b y f g)
    (p₂ : Legal S p a b z e d) (p₃ : Legal S p a b t g f) : Wins N S p a b := by
  let D (u v : ℕ) := ((u=x ∨ u=y ∨ u=z ∨ u=t) ∧ u+1=v) ∨
    ((v=x ∨ v=y ∨ v=z ∨ v=t) ∧ v+1=u)
  let F (u : ℕ) := if u=x ∨ u=z+1 then d else if u=x+1 ∨ u=z then e
    else if u=y ∨ u=t+1 then f else g
  have cut (u) : D u (u+1) ↔ u=x ∨ u=y ∨ u=z ∨ u=t := by unfold D; omega
  have hit (u) : Hit D u ↔ ((u=x ∨ u=z+1) ∨ (u=x+1 ∨ u=z) ∨
      (u=y ∨ u=t+1) ∨ (u=y+1 ∨ u=t)) := by
    constructor
    · rintro ⟨v,h⟩; unfold D at h; omega
    · intro h; unfold Hit D
      by_cases k : u=x ∨ u=y ∨ u=z ∨ u=t
      · exact ⟨u+1,by omega⟩
      exact ⟨u-1,by omega⟩
  have fd (u) (h : u=x ∨ u=z+1) : F u = d := if_pos h
  have fe (u) (h : u=x+1 ∨ u=z) : F u = e := by unfold F; split_ifs <;> first | rfl | omega
  have ff (u) (h : u=y ∨ u=t+1) : F u = f := by unfold F; split_ifs <;> first | rfl | omega
  have fg' (u) (h : u=y+1 ∨ u=t) : F u = g := by unfold F; split_ifs <;> first | rfl | omega
  refine ⟨D,F,⟨?_,?_,?_,⟨x,x+1,(cut _).mpr (by omega)⟩,?_,?_⟩,?_⟩
  · intro u v h; exact Or.symm h
  · intro u v h; unfold D at h; omega
  · intro u v w h k; unfold D at h k; omega
  · have fiber (k : I ⊕ A) : {w | Hit D w ∧ F w = k} =
        {w | ((w=x ∨ w=z+1) ∧ d=k) ∨ ((w=x+1 ∨ w=z) ∧ e=k) ∨
          ((w=y ∨ w=t+1) ∧ f=k) ∨ ((w=y+1 ∨ w=t) ∧ g=k)} := by
      ext w
      simp only [Set.mem_ofPred_eq,hit]
      constructor
      · rintro ⟨h|h|h|h,q⟩
        · exact .inl ⟨h,(fd _ h).symm.trans q⟩
        · exact .inr (.inl ⟨h,(fe _ h).symm.trans q⟩)
        · exact .inr (.inr (.inl ⟨h,(ff _ h).symm.trans q⟩))
        · exact .inr (.inr (.inr ⟨h,(fg' _ h).symm.trans q⟩))
      · rintro (⟨h,q⟩|⟨h,q⟩|⟨h,q⟩|⟨h,q⟩)
        · exact ⟨.inl h,(fd _ h).trans q⟩
        · exact ⟨.inr (.inl h),(fe _ h).trans q⟩
        · exact ⟨.inr (.inr (.inl h)),(ff _ h).trans q⟩
        · exact ⟨.inr (.inr (.inr h)),(fg' _ h).trans q⟩
    intro u hu
    rw [fiber]
    rcases (hit u).mp hu with h|h|h|h
    · rw [fd u h]; simp only [eq_self,de.symm,df.symm,dg.symm,and_false,and_true,or_false]
      exact Set.ncard_pair (by omega : x ≠ z+1)
    · rw [fe u h]; simp only [eq_self,de,ef.symm,eg.symm,and_false,and_true,or_false,false_or]
      exact Set.ncard_pair (by omega : x+1 ≠ z)
    · rw [ff u h]; simp only [eq_self,df,ef,fg.symm,and_false,and_true,or_false,false_or]
      exact Set.ncard_pair (by omega : y ≠ t+1)
    · rw [fg' u h]; simp only [eq_self,dg,eg,fg,and_false,and_true,false_or]
      exact Set.ncard_pair (by omega : y+1 ≠ t)
  · intro U start stay join
    have run (l r : ℕ) (lr : l ≤ r) : r ≤ N →
        (∀ i, l ≤ i → i < r → i ≠ x ∧ i ≠ y ∧ i ≠ z ∧ i ≠ t) → (l ∈ U ↔ r ∈ U) := by
      induction r,lr using Nat.le_induction with
      | base => exact fun _ _ => Iff.rfl
      | succ r lr ih =>
        intro le avoid
        have h := avoid r lr (Nat.lt_succ_self r)
        exact (ih (by omega) (fun i li ir => avoid i li (by omega))).trans
          (stay r le (by rw [cut]; omega))
    have ax : x ∈ U := (run 0 x (by omega) (by omega) (by intros; omega)).mp start
    have az : z+1 ∈ U := join x ax ((hit _).mpr (by omega)) _ ((hit _).mpr (by omega))
      ((fd x (.inl rfl)).trans (fd (z+1) (.inr rfl)).symm)
    have bt := (run (z+1) t (by omega) (by omega) (by intros; omega)).mp az
    have ay : y+1 ∈ U := join t bt ((hit _).mpr (by omega)) _ ((hit _).mpr (by omega))
      ((fg' t (.inr rfl)).trans (fg' (y+1) (.inl rfl)).symm)
    have bz := (run (y+1) z (by omega) (by omega) (by intros; omega)).mp ay
    have bx : x+1 ∈ U := join z bz ((hit _).mpr (by omega)) _ ((hit _).mpr (by omega))
      ((fe z (.inr rfl)).trans (fe (x+1) (.inl rfl)).symm)
    have by' := (run (x+1) y (by omega) (by omega) (by intros; omega)).mp bx
    have at' : t+1 ∈ U := join y by' ((hit _).mpr (by omega)) _ ((hit _).mpr (by omega))
      ((ff y (.inl rfl)).trans (ff (t+1) (.inr rfl)).symm)
    intro w le
    by_cases wx : w ≤ x
    · exact (run 0 w (by omega) le (by intros; omega)).mp start
    by_cases wy : w ≤ y
    · exact (run (x+1) w (by omega) le (by intros; omega)).mp bx
    by_cases wz : w ≤ z
    · exact (run (y+1) w (by omega) le (by intros; omega)).mp ay
    by_cases wt : w ≤ t
    · exact (run (z+1) w (by omega) le (by intros; omega)).mp az
    exact (run (t+1) w (by omega) le (by intros; omega)).mp at'
  · intro u hu
    rcases (cut _).mp hu with h|h|h|h <;> subst u
    · rw [fd x (.inl rfl),fe (x+1) (.inl rfl)]; exact p₀
    · rw [ff y (.inl rfl),fg' (y+1) (.inl rfl)]; exact p₁
    · rw [fe z (.inr rfl),fd (z+1) (.inr rfl)]; exact p₂
    · rw [fg' t (.inr rfl),ff (t+1) (.inr rfl)]; exact p₃

end STPermute

open STJoin STSplice
open scoped Classical

namespace STPermute
variable {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i r : I} {j k s t : Fin 3} {d e : A}

def Mate (a b : I → Fin 3 → A) (i : I) (j k : Fin 3) (d : A) : Prop :=
  (a i j = d ∧ b i k = d) ∨ (b i j = d ∧ a i k = d)

def Ends (i : I) (d : A) (l h : I ⊕ A) : Prop :=
  (l = Sum.inl i ∧ h = Sum.inr d) ∨ (l = Sum.inr d ∧ h = Sum.inl i)

lemma mate_cut (sp : Spacing N p) (hi : i ∈ S) (m : Mate a b i j k d) :
    ∃ x z l h, (x = p i j ∨ x+1 = p i j) ∧ (z = p i k ∨ z+1 = p i k) ∧
      Ends i d l h ∧ Legal S p a b x l h ∧ Legal S p a b z h l := by
  have pj := sp.1 i j
  have pk := sp.1 i k
  rcases m with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨p i j - 1,p i k,Sum.inr d,Sum.inl i,by omega,by omega,.inr ⟨rfl,rfl⟩,
      ⟨i,hi,j,.inl ⟨by omega,congrArg Sum.inr u.symm,rfl⟩⟩,
      ⟨i,hi,k,.inr ⟨rfl,rfl,congrArg Sum.inr v.symm⟩⟩⟩
  · exact ⟨p i j,p i k - 1,Sum.inl i,Sum.inr d,by omega,by omega,.inl ⟨rfl,rfl⟩,
      ⟨i,hi,j,.inr ⟨rfl,rfl,congrArg Sum.inr u.symm⟩⟩,
      ⟨i,hi,k,.inl ⟨by omega,congrArg Sum.inr v.symm,rfl⟩⟩⟩

lemma no_cross (sp : Spacing N p) (bad : ¬ Wins N S p a b)
    (hi : i ∈ S) (hr : r ∈ S) (ir : i ≠ r)
    (h₁ : p i j < p r s) (h₂ : p r s < p i k) (h₃ : p i k < p r t)
    (m : Mate a b i j k d) (m' : Mate a b r s t e) : d = e := by
  by_contra h
  apply bad
  obtain ⟨x,z,l,q,cx,cz,eq,px,pz⟩ := mate_cut sp hi m
  obtain ⟨y,w,u,v,cy,cw,eq',py,pw⟩ := mate_cut sp hr m'
  have h₄ := sp.2 i j r s (.inl ir)
  have h₅ := sp.2 i k r s (.inl ir)
  have h₆ := sp.2 i k r t (.inl ir)
  have h₇ := sp.1 r t
  refine crossed (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ px py pz pw
  all_goals
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ir,h]

lemma separated (sp : Spacing N p) (bad : ¬ Wins N S p a b)
    (hi : i ∈ S) (hr : r ∈ S) (ir : i ≠ r) (m : Mate a b i j k d)
    (h₁ : p i j < p r s) (h₂ : p r s < p i k)
    (m' : Mate a b r s t e) (out : ¬(p i j < p r t ∧ p r t < p i k)) : d = e := by
  have b₁ := sp.2 i j r t (.inl ir)
  have b₂ := sp.2 i k r t (.inl ir)
  by_cases h : p i k < p r t
  · exact no_cross sp bad hi hr ir h₁ h₂ h m m'
  have rev : Mate a b r t s e := by
    unfold Mate at *
    exact m'.elim (fun z => .inr z.symm) (fun z => .inl z.symm)
  exact (no_cross sp bad hr hi ir.symm (by omega : p r t < p i j) h₁ h₂ rev m).symm

def Triangle (a b : I → Fin 3 → A) (i : I) : Prop :=
  (∀ j k, j ≠ k → ∃ d, Mate a b i j k d) ∧
  (∀ j k l, j ≠ k → j ≠ l → k ≠ l → ∀ d, Mate a b i j k d → ¬ Mate a b i j l d)

lemma together (sp : Spacing N p) (bad : ¬ Wins N S p a b)
    (hi : i ∈ S) (hr : r ∈ S) (ir : i ≠ r) (tr : Triangle a b r)
    (m : Mate a b i j k d) (h₁ : p i j < p r s) (h₂ : p r s < p i k) :
    ∀ t, p i j < p r t ∧ p r t < p i k := by
  intro t
  by_contra h
  have st : s ≠ t := by intro e; subst t; exact h ⟨h₁,h₂⟩
  obtain ⟨e,me⟩ := tr.1 _ _ st
  have de := separated sp bad hi hr ir m h₁ h₂ me h
  subst e
  obtain ⟨l,sl,tl⟩ : ∃ l : Fin 3, s ≠ l ∧ t ≠ l := by
    exact (show ∀ u v : Fin 3, ∃ l : Fin 3, u ≠ l ∧ v ≠ l by decide) s t
  by_cases hl : p i j < p r l ∧ p r l < p i k
  · obtain ⟨e,m'⟩ := tr.1 _ _ tl
    have rev : Mate a b r l t e := m'.elim (fun z => .inr z.symm) (fun z => .inl z.symm)
    have de := separated sp bad hi hr ir m hl.1 hl.2 rev h
    subst e
    have q : Mate a b r t s d := me.elim (fun z => .inr z.symm) (fun z => .inl z.symm)
    exact tr.2 _ _ _ st.symm tl sl _ q m'
  · obtain ⟨e,m'⟩ := tr.1 _ _ sl
    have de := separated sp bad hi hr ir m h₁ h₂ m' hl
    subst e
    exact tr.2 _ _ _ st sl tl _ me m'

end STPermute

open STJoin STSplice STPermute
open scoped Classical

namespace STPermute

variable {I A : Type} {N : ℕ} {S : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} {i : I}

lemma cases_three (ai : Function.Injective (a i)) (bi : Function.Injective (b i))
    (sub : ∀ j, ∃ k, b i j = a i k)
    (fixed : ∀ j k, j ≠ k → a i j = b i j → a i k ≠ b i k)
    (swap : ∀ j k, j ≠ k → a i j = b i k → a i k ≠ b i j) :
    Triangle a b i := by
  choose q spec using sub
  have inj : Function.Injective q := fun j k e =>
    bi ((spec j).trans ((congrArg (a i) e).trans (spec k).symm))
  have no (j : Fin 3) : q j ≠ j := by
    intro eq
    obtain ⟨k,l,jk,jl,kl⟩ : ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      exact (show ∀ j : Fin 3, ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l by decide) j
    have ej : a i j = b i j := by rw [spec j,eq]
    have k1 : q k ≠ q j := fun e => jk (inj e.symm)
    have l1 : q l ≠ q j := fun e => jl (inj e.symm)
    have k2 : q k ≠ k := fun e => fixed j k jk ej (by rw [spec k,e])
    have l2 : q l ≠ l := fun e => fixed j l jl ej (by rw [spec l,e])
    have k3 : q k = l := by omega
    have l3 : q l = k := by omega
    exact swap k l kl (by rw [spec l,l3]) (by rw [spec k,k3])
  have nf (j) : a i j ≠ b i j := fun e => no j (ai ((spec j).symm.trans e.symm))
  constructor
  · intro j k ne
    have n := no j
    have n' := no k
    have diff : q j ≠ q k := fun e => ne (inj e)
    rcases (show q j = k ∨ q k = j by omega) with e|e
    · exact ⟨a i k,.inr ⟨by rw [spec j,e],rfl⟩⟩
    · exact ⟨a i j,.inl ⟨rfl,by rw [spec k,e]⟩⟩
  · intro j k l _ _ ne d h h'
    rcases h with ⟨x,y⟩|⟨x,y⟩ <;> rcases h' with ⟨u,v⟩|⟨u,v⟩
    · exact ne (bi (y.trans v.symm))
    · exact nf j (x.trans u.symm)
    · exact nf j (u.trans x.symm)
    · exact ne (ai (y.trans v.symm))

lemma clear_triple (sp : Spacing N p) (bad : ¬ Wins N S p a b) (ne : S.Nonempty)
    (tri : ∀ r ∈ S, Triangle a b r) :
    ∃ i ∈ S, ∃ j k, p i j < p i k ∧ b i j ≠ a i k ∧
      ¬∃ r ∈ S.erase i, ∃ s, p i j < p r s ∧ p r s < p i k := by
  let low (u : I) := min (p u 0) (min (p u 1) (p u 2))
  let high (u : I) := max (p u 0) (max (p u 1) (p u 2))
  obtain ⟨i,hi,mn⟩ := Finset.exists_min_image S (fun r => high r - low r) ne
  have sep (u v : Fin 3) (n : u ≠ v) : p i u ≠ p i v := by
    have := sp.2 i u i v (.inr n)
    omega
  have s₁ := sep 0 1 (by decide)
  have s₂ := sep 0 2 (by decide)
  have s₃ := sep 1 2 (by decide)
  obtain ⟨j,k,l,h₁,h₂⟩ : ∃ j k l, p i j < p i k ∧ p i k < p i l := by
    rcases lt_or_gt_of_ne s₁ with h|h
    · by_cases m : p i 0 < p i 2
      · rcases lt_or_gt_of_ne s₃ with e|e
        · exact ⟨0,1,2,h,e⟩
        · exact ⟨0,2,1,m,e⟩
      · exact ⟨2,0,1,by omega,h⟩
    · by_cases m : p i 1 < p i 2
      · rcases lt_or_gt_of_ne s₂ with e|e
        · exact ⟨1,0,2,h,e⟩
        · exact ⟨1,2,0,m,e⟩
      · exact ⟨2,1,0,by omega,h⟩
  have km : k ≠ l := fun e => Nat.ne_of_lt h₂ (congrArg (p i) e)
  have inj := (st_slots_injective sp bad i hi).1
  obtain ⟨q,pq,dif⟩ : ∃ q, p i j < p i q ∧ b i j ≠ a i q := by
    by_cases f : b i j = a i k
    · exact ⟨l,by omega,fun h => km (inj (f.symm.trans h))⟩
    · exact ⟨k,h₁,f⟩
  refine ⟨i,hi,j,q,pq,dif,?_⟩
  rintro ⟨r,hr,s,l₁,l₂⟩
  obtain ⟨ri,rs⟩ := Finset.mem_erase.mp hr
  obtain ⟨d,md⟩ := (tri i hi).1 j q (fun e => Nat.ne_of_lt pq (congrArg (p i) e))
  have all := together sp bad hi rs ri.symm (tri r rs) md l₁ l₂
  have u₀ := all 0
  have u₁ := all 1
  have u₂ := all 2
  have sm := mn r rs
  have low' (t : Fin 3) : low i ≤ p i t := by
    unfold low; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
  have high' (t : Fin 3) : p i t ≤ high i := by
    unfold high; rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with e|e|e <;> subst t <;> omega
  have lo := low' j
  have up := high' q
  unfold high low at sm
  unfold low at lo
  unfold high at up
  omega
end STPermute

open STJoin STSplice STPermute
open scoped Classical

theorem st_permuted_choice {I A : Type} {N : ℕ} {p : I → Fin 3 → ℕ}
    (sp : Spacing N p) (m : ℕ) :
    ∀ (S : Finset I) (T : Finset A) (a b : I → Fin 3 → A), S.card ≤ m →
      S.Nonempty → T.card ≤ S.card + 1 → Covers S T a b →
      (∀ i ∈ S, ∀ j, ∃ k, b i j = a i k) → Wins N S p a b := by
  induction m with
  | zero =>
    intro S T a b size ne
    have := Finset.card_pos.mpr ne
    omega
  | succ m ih =>
    intro S T a b size ne cnt cov loc
    by_contra bad
    have inj := st_slots_injective sp bad
    have solve (i) (hi : i ∈ S) (u v) (hu : u ∈ T) (hv : v ∈ T) (dif : u ≠ v) :
        Wins N (S.erase i) p (fun r s => merge u v (a r s))
          (fun r s => merge u v (b r s)) := by
      have c1 := Finset.card_erase_of_mem hi
      have c2 := Finset.card_erase_of_mem hu
      have many : 3 ≤ T.card := by
        have sub : Finset.univ.image (a i) ⊆ T := by
          intro z hz
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
          exact (cov i hi j).1
        simpa [Finset.card_image_of_injective _ (inj i hi).1] using Finset.card_le_card sub
      refine ih _ (T.erase u) _ _ (by omega) (Finset.card_pos.mp (by omega)) (by omega) ?_ ?_
      · have mem {z} (hz : z ∈ T) : merge u v z ∈ T.erase u := by
          apply Finset.mem_erase.mpr
          unfold merge
          split
          · exact ⟨dif.symm,hv⟩
          · exact ⟨by assumption,hz⟩
        intro r hr t
        have h := cov r (Finset.mem_erase.mp hr).2 t
        exact ⟨mem h.1,mem h.2⟩
      · intro r hr s
        obtain ⟨k,h⟩ := loc r (Finset.mem_erase.mp hr).2 s
        exact ⟨k,congrArg (merge u v) h⟩
    have tri (i) (hi : i ∈ S) : Triangle a b i := by
      have small (j k) (before : p i j < p i k) :
          (a i j = b i j → a i k ≠ b i k) ∧ (a i j = b i k → a i k ≠ b i j) := by
        have dif : a i j ≠ a i k := fun m => Nat.ne_of_lt before (congrArg (p i) ((inj i hi).1 m))
        have less := solve i hi _ _ (cov i hi j).1 (cov i hi k).1 dif
        exact ⟨fun q e => bad (st_flexible_delete sp hi before q e dif less),
          fun q e => bad (st_opposite_delete sp hi before e q dif less)⟩
      apply cases_three (inj i hi).1 (inj i hi).2 (loc i hi)
      · intro j k d h t
        rcases sp.2 i j i k (.inr d) with l|l
        · exact (small j k (by omega)).1 h t
        · exact (small k j (by omega)).1 t h
      · intro j k d h t
        rcases sp.2 i j i k (.inr d) with l|l
        · exact (small j k (by omega)).2 h t
        · exact (small k j (by omega)).2 t h
    obtain ⟨i,hi,j,k,before,dif,clear⟩ := clear_triple sp bad ne tri
    exact bad (st_clear_pair sp hi before dif (Finset.erase_subset i S)
      (Finset.notMem_erase i S) clear (solve i hi _ _ (cov i hi j).2 (cov i hi k).1 dif))
