import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsMinimalFourTwoOneLabels
import AFTD.Kb.GameTheoryEconomics.MmsFourPhaseReassignment
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend

/-!
# mms_tight_four_two_one

Topic: fair_division   Node: 31a2325be4bf

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. The main exchange for the next six-slot quota. See state/campaigns/subadditive_half_mms_five/lifetimes.md and experiment 80615.

On a finite ground set five rows each have five pairwise disjoint classes covering the ground set. Each row has a winning predicate on finite subsets which rejects the empty set and accepts at least one side of every split of each class of that row. Assume seven mutually disjoint wins with multiplicities 4,2,1 for three distinct rows. Then for some four distinct rows there are six mutually disjoint wins with multiplicities 2,2,1,1.
-/

namespace MmsFourTwoOne
open MmsDouble MmsAge Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {i j k l : I} {G A B X Y U V Z P Q : Finset α}

theorem join (p : Pack W 2 i A) (q : Pack W 2 i B) (d : Disjoint A B) :
    Pack W 4 i (A ∪ B) := by
  have toSlots {D} (g : Pack W 2 i D) :
      mms_pack_slots W ∅ D (List.replicate 2 (i,false)) := by
    obtain ⟨f,s,v,t⟩ := g
    exact mms_pack_family.mpr ⟨f,fun a => ⟨v a,s a⟩,t⟩
  have h := mms_pack_slots_append (toSlots p) (toSlots q) d
  rw [← List.replicate_add] at h
  obtain ⟨f,v,u⟩ := mms_pack_family.mp h
  exact ⟨f,fun a => (v a).2,fun a => (v a).1,u⟩

theorem Parts.stock (p : Parts W G i j k X Y U V Z) :
    Stock W G i j k (X ∪ Y) (U ∪ V) Z :=
  ⟨p.ij,p.ik,p.jk,p.sub,join p.x p.y p.xy,pair p.u p.v p.uv,p.c,p.ab,p.az,p.bz⟩

theorem Parts.full (p : Parts W G i j k X Y U V Z) (mn : Least W G) :
    G = X ∪ U ∪ Z ∪ (Y ∪ V) := by
  refine Subset.antisymm ?_ p.retain.2.2
  rw [show X ∪ U ∪ Z ∪ (Y ∪ V) = X ∪ Y ∪ (U ∪ V) ∪ Z by ac_rfl]
  exact mn _ p.sub i j k _ _ _ { p.stock with sub := Subset.rfl }

def Live (W : I → Finset α → Prop) (G : Finset α) (i j k : I) (w : α → Fin 3) :=
  ∃ X P Q U V Z, Parts W G i j k X (P ∪ Q) U V Z ∧ W i P ∧ W i Q ∧ Disjoint P Q ∧
    ∀ x ∈ G, (w x = 0 ↔ x ∈ X ∪ U ∪ Z) ∧ (w x = 2 ↔ x ∈ P)

theorem beginLive (s : Stock W G i j k A B Z) (ne : ∀ i, ¬ W i ∅) :
    ∃ w z, Live W G i j k w ∧ z ∈ G ∧ w z = 0 := by
  obtain ⟨U,V,h,u,v,d⟩ := two s.b
  obtain ⟨f,_,_,w⟩ := s.parts h u v d
  have e := w first size_first
  let X := first.biUnion f
  obtain ⟨P,Q,r,p,q,b⟩ := two e.y
  have t : Parts W G i j k X (P ∪ Q) U V Z :=
    ⟨e.ij,e.ik,e.jk,(union_subset_union
        (union_subset_union (union_subset_union (Subset.refl _) r) (Subset.refl _))
        (Subset.refl _)).trans e.sub,
      e.x,pair p q b,u,v,e.c,e.xy.mono_right r,d,
      e.ab.mono_left (union_subset_union (Subset.refl _) r),
      e.az.mono_left (union_subset_union (Subset.refl _) r),e.bz⟩
  let K := X ∪ U ∪ Z
  let g (x : α) : Fin 3 := if x ∈ K then 0 else if x ∈ P then 2 else 1
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr (show Z ≠ ∅ from fun a => ne _ (a ▸ s.c))
  have zk : z ∈ K := mem_union_right _ hz
  have sep : Disjoint K P := t.retain.1.mono_right (subset_union_left.trans subset_union_left)
  refine ⟨g,z,⟨X,P,Q,U,V,Z,t,p,q,b,?_⟩,t.retain.2.2 (mem_union_left _ zk),by simp [g,zk]⟩
  intro x _
  have off : x ∈ K → x ∉ P := fun e => disjoint_left.mp sep e
  change (g x = 0 ↔ x ∈ K) ∧ (g x = 2 ↔ x ∈ P)
  by_cases a : x ∈ K
  · simp [g,a,off a]
  by_cases b : x ∈ P <;> simp [g,a,b]

def assign (C : I → Finset α) (a b : I) (x : α) : Fin 3 :=
  if x ∈ C a then 1 else if x ∈ C b then 2 else 0

theorem adjust (cut : mms_cut_blocks W C) (ab : i ≠ j) (l : I) :
    (fun x => flip (assign (C l) i j x)) = assign (C l) j i := by
  funext x
  by_cases h : x ∈ C l i
  · simp [assign,h,disjoint_left.mp ((cut l).1 ab) h]; decide
  by_cases v : x ∈ C l j <;> simp [assign,h,v] <;> decide

theorem Active (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G)
    (p : Parts W G i j k X Y U V Z) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    (touch (C l) G).card = 4 ∧
    ∀ a ∈ touch (C l) G, W l (C l a ∩ (X ∪ U ∪ Z)) := by
  have b := exactFour cut ne no mn p.stock il jl kl
  obtain ⟨_,a,_,h⟩ := rotate cut ne no mn p il jl kl
  have e := eq_of_subset_of_card_le (touch_up (C := C l)
    (subset_union_left.trans p.retain.2.2)) (b.trans a.symm).le
  exact ⟨b,by rw [← e]; exact h⟩

theorem liveStep (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    {w} (s : Live W G i j k w) (a b : I) (ab : a ≠ b)
    (ha : a ∈ touch (C l) G) (hb : b ∈ touch (C l) G) :
    Live W G l i j (fun x => reset (assign (C l) a b x) (w x)) := by
  obtain ⟨X,P,Q,U,V,Z,t,p,q,d,f⟩ := s
  let K := X ∪ U ∪ Z
  let L := touch (C l) G \ {a,b}
  let A := C l a ∩ K
  let B := C l b ∩ K
  let R := K \ (C l a ∪ C l b)
  obtain ⟨num,h⟩ := Active cut ne no mn t il jl kl
  have n : 2 ≤ L.card := by
    have lo := le_card_sdiff ({a,b} : Finset I) (touch (C l) G)
    rw [card_pair ab,num] at lo
    exact lo
  have r : Pack W 2 l R := by
    apply pick (fun m => C l m ∩ K) n
      (fun _ _ e => Disjoint.mono inter_subset_left inter_subset_left ((cut l).1 e))
      (fun _ z => h _ (mem_sdiff.mp z).1)
    intro m z x y
    have e := (mem_sdiff.mp z).2
    simp only [mem_insert,mem_singleton,not_or] at e
    obtain ⟨g,u⟩ := mem_inter.mp y
    exact mem_sdiff.mpr ⟨u,fun v => (mem_union.mp v).elim
      (disjoint_left.mp ((cut l).1 e.1) g) (disjoint_left.mp ((cut l).1 e.2) g)⟩
  have sa : A ⊆ K := inter_subset_right
  have sb : B ⊆ K := inter_subset_right
  have off : Disjoint B A := Disjoint.mono inter_subset_left inter_subset_left ((cut l).1 ab.symm)
  have sub : R ∪ (B ∪ A) ⊆ K := union_subset sdiff_subset (union_subset sb sa)
  have pq : Q ∪ P ⊆ P ∪ Q := by rw [union_comm]
  obtain ⟨dv,uv,g⟩ := t.retain
  have all : R ∪ (B ∪ A) ∪ (Q ∪ P) ∪ V ⊆ G := by
    rw [union_assoc (R ∪ _)]
    exact (union_subset_union sub (union_subset_union pq (Subset.refl _))).trans g
  have sub' : B ∪ A ⊆ C l a ∪ C l b := union_subset
    (inter_subset_left.trans subset_union_right) (inter_subset_left.trans subset_union_left)
  have stepP : Parts W G l i j R (B ∪ A) Q P V :=
    ⟨il.symm,jl.symm,t.ij,all,r,pair (h b hb) (h a ha) off,q,p,t.v,
      Disjoint.mono_right sub' sdiff_disjoint,d.symm,
      dv.mono sub (pq.trans subset_union_left),dv.mono sub subset_union_right,
      uv.mono_left pq⟩
  refine ⟨R,B,A,Q,P,V,stepP,h b hb,h a ha,off,?_⟩
  intro x hx
  obtain ⟨h0,h2⟩ := f x hx
  by_cases y : x ∈ K
  · have yn := disjoint_left.mp dv y
    simp only [mem_union,not_or] at yn
    have zero : w x = 0 := h0.mpr y
    by_cases u : x ∈ C l a
    · have v := disjoint_left.mp ((cut l).1 ab) u
      simp [reset,assign,zero,u,v,y,R,B,yn.1.2,yn.2]
    by_cases v : x ∈ C l b <;> simp [reset,assign,zero,u,v,y,R,B,yn.1.2,yn.2]
  have used : x ∈ P ∪ Q ∪ V := (mem_union.mp ((t.full mn).subset hx)).resolve_left y
  by_cases xp : x ∈ P
  · have w2 := h2.mpr xp
    have nq := disjoint_left.mp d xp
    have nv := disjoint_left.mp uv (mem_union_left _ xp)
    simp [reset,w2,R,B,y,nq,nv]
  have w1 : w x = 1 := by
    have nw : w x ≠ 0 := fun e => y (h0.mp e)
    have nw' : w x ≠ 2 := fun e => xp (h2.mp e)
    omega
  have v : x ∈ Q ∨ x ∈ V :=
    (mem_union.mp used).imp_left (fun e => (mem_union.mp e).resolve_left xp)
  rcases v with v|v <;> simp [reset,w1,R,B,y,v]

def pool (G : Finset α) (w : α → Fin 3) := G.filter fun x => w x = 0

theorem minimalSlot (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (no : No W) (mn : Least W G) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    {w} (s : Live W G i j k w) {a} (ha : a ∈ touch (C l) G) :
    W l (C l a ∩ pool G w) ∧
    ∀ D ⊆ C l a ∩ pool G w, W l D → C l a ∩ pool G w ⊆ D := by
  obtain ⟨X,P,Q,U,V,Z,t,r,q,d,h⟩ := s
  let K := X ∪ U ∪ Z
  obtain ⟨off,yv,g⟩ := t.retain
  have kg : K ⊆ G := subset_union_left.trans g
  have eq : pool G w = K := by
    ext x
    exact ⟨fun e => (h x (mem_filter.mp e).1).1.mp (mem_filter.mp e).2,
      fun e => mem_filter.mpr ⟨kg e,(h x (kg e)).1.mpr e⟩⟩
  obtain ⟨c,v⟩ := Active cut ne no mn t il jl kl
  rw [eq]
  refine ⟨v a ha,?_⟩
  intro D sub u
  let T := D ∪ (K \ C l a)
  let F (b) := if b = a then D else C l b ∩ K
  have inc (b) : F b ⊆ C l b := by
    by_cases e : b = a
    · simpa [F,e] using (sub.trans inter_subset_left : D ⊆ C l a)
    simp [F,e]
  have play : Pack W 4 l T := by
    apply pick F c.ge (fun _ _ h => Disjoint.mono (inc _) (inc _) ((cut l).1 h))
    · intro b hb
      by_cases e : b = a
      · simpa [F,e] using u
      simpa only [F,if_neg e] using v b hb
    intro b _ x hx
    by_cases e : b = a
    · exact mem_union_left _ (by simpa [F,e] using hx)
    have m : x ∈ C l b ∩ K := by simpa [F,e] using hx
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp m).2,
      disjoint_left.mp ((cut l).1 e) (mem_inter.mp m).1⟩)
  have sub' : T ⊆ K := union_subset (sub.trans inter_subset_right) sdiff_subset
  have gg : T ∪ (P ∪ Q) ∪ V ⊆ G := by
    rw [union_assoc]
    exact (union_subset_union sub' (Subset.refl _)).trans g
  have back := mn _ gg l i j T (P ∪ Q) V
    ⟨il.symm,jl.symm,t.ij,Subset.rfl,play,t.y,t.v,off.mono sub' subset_union_left,
      off.mono sub' subset_union_right,yv⟩
  rw [union_assoc T] at back
  intro x hx
  obtain ⟨a1,a2⟩ := mem_inter.mp hx
  have b : x ∈ T := (mem_union.mp (back (kg a2))).resolve_right (disjoint_left.mp off a2)
  exact (mem_union.mp b).resolve_right fun x => (mem_sdiff.mp x).2 a1

theorem impossible [Finite α] (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ r x, ∃ a, x ∈ C r a)
    (no : No W) (mn : Least W G) (s : Stock W G i j k A B Z) : False := by
  obtain ⟨w,z,h,zg,wz⟩ := beginLive s ne
  obtain ⟨l,il,jl,kl⟩ : ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
    exact (show ∀ i j k : Fin 5, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l by decide) i j k
  let r : Fin 4 → I := ![l,k,j,i]
  have inj : Function.Injective r := by
    have ij := s.ij
    have ik := s.ik
    have jk := s.jk
    intro x y e
    fin_cases x <;> fin_cases y <;> simp [r] at e ⊢ <;> grind
  let good (u : State α) := Live W G (r (u.1+3)) (r (u.1+2)) (r (u.1+1)) u.2
  have start : good (0,w) := h
  choose a ha using fun p : Fin 4 => cov (r p) z
  have act (p) : a p ∈ touch (C (r p)) G := touched.mpr
    (not_disjoint_iff.mpr ⟨z,ha p,zg⟩)
  have other (p) : ∃ b, (touch (C (r p)) G).card = 4 →
      a p ≠ b ∧ b ∈ touch (C (r p)) G := by
    by_cases e : (touch (C (r p)) G).card = 4
    · obtain ⟨b,m,v⟩ := exists_mem_ne (show 1 < (touch (C (r p)) G).card by omega) (a p)
      exact ⟨b,fun _ => ⟨v.symm,m⟩⟩
    exact ⟨0,fun t => (e t).elim⟩
  choose b hb using other
  let L (p) := assign (C (r p)) (a p) (b p)
  have one (p) : L p z = 1 := by simp [L,assign,ha p]
  have x1 (p : Fin 4) : r (p+3) ≠ r p := inj.ne ((by decide : ∀ p : Fin 4, p+3 ≠ p) p)
  have x2 (p : Fin 4) : r (p+2) ≠ r p := inj.ne ((by decide : ∀ p : Fin 4, p+2 ≠ p) p)
  have x3 (p : Fin 4) : r (p+1) ≠ r p := inj.ne ((by decide : ∀ p : Fin 4, p+1 ≠ p) p)
  have both (t : State α) (p : good t) :
      good (step L t) ∧ good (step (fun i x => flip (L i x)) t) := by
    have cnt : (touch (C (r t.1)) G).card = 4 := by
      obtain ⟨_,_,_,_,_,_,f,_⟩ := p
      exact (Active cut ne no mn f (x1 t.1) (x2 t.1) (x3 t.1)).1
    obtain ⟨n,v⟩ := hb _ cnt
    have e : ∀ i : Fin 4, i+1+3=i ∧ i+1+2=i+3 ∧ i+1+1=i+2 := by decide
    obtain ⟨f,g,h⟩ := e t.1
    simp only [good,step,f,g,h,L]
    constructor
    · exact liveStep cut ne no mn (x1 _) (x2 _) (x3 _) p _ _ n (act _) v
    have sw := adjust cut n (r t.1)
    have h' := liveStep cut ne no mn (x1 _) (x2 _) (x3 _) p _ _ n.symm v (act _)
    rw [← sw] at h'
    exact h'
  obtain ⟨u,v,gu,gv,e,sub,no'⟩ := mms_four_phase_reassignment G L good z zg one
    (0,w) start wz (fun t p => (both t p).1) (fun t p => (both t p).2)
  have eq (s : State α) : slot G L s = C (r s.1) (a s.1) ∩ pool G s.2 := by
    ext x
    by_cases e : x ∈ C (r s.1) (a s.1)
    · simp [slot,pool,L,assign,e]
    by_cases f : x ∈ C (r s.1) (b s.1) <;> simp [slot,pool,L,assign,e,f]
  rw [eq u,eq v,← e] at sub no'
  have m := minimalSlot cut ne no mn (x1 _) (x2 _) (x3 _) gu (act u.1)
  have n := (minimalSlot cut ne no mn (x1 _) (x2 _) (x3 _) gv (act v.1)).1
  rw [← e] at n
  exact no' (m.2 _ sub n)

end
end MmsFourTwoOne

open Finset MmsDouble MmsFourTwoOne

theorem mms_tight_four_two_one {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    (cut : mms_cut_blocks W C) (ne : ∀ i, ¬ W i ∅)
    (cov : ∀ i x, ∃ a, x ∈ C i a)
    {i j k : Fin 5} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : mms_pack_slots W ∅ univ
      [(i,false),(i,false),(i,false),(i,false),(j,false),(j,false),(k,false)]) :
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      mms_pack_slots W ∅ univ [(a,false),(a,false),(b,false),(b,false),(c,false),(d,false)] := by
  classical
  by_contra no
  have fail : MmsFourTwoOne.No W := by
    intro a b c d ab ac ad bc bd cd A B X Y p q r s u v w t m z
    have slots {i T} (v : Pack W 2 i T) :
        mms_pack_slots W ∅ T (List.replicate 2 (i,false)) := by
      obtain ⟨f,w,g,d⟩ := v
      exact mms_pack_family.mpr ⟨f,fun i => ⟨g i,w i⟩,d⟩
    have aux : mms_pack_slots W ∅ (X ∪ Y) [(c,false),(d,false)] :=
      ⟨X,subset_union_left,r,by simp,Y,
        fun _ h => mem_sdiff.mpr ⟨mem_union_right _ h,disjoint_left.mp z.symm h⟩,s,by simp,trivial⟩
    have sep : Disjoint (A ∪ B) (X ∪ Y) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨v,w⟩,disjoint_union_right.mpr ⟨t,m⟩⟩
    exact no ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,mms_pack_slots_mono (mms_pack_slots_append
      (mms_pack_slots_append (slots p) (slots q) u) aux sep) (subset_univ _) (Subset.refl _)⟩
  let H := fun G => ∃ i j k A B Z, MmsFourTwoOne.Stock W G i j k A B Z
  have init : H univ := by
    obtain ⟨A,T,_,_,d,x,y,_⟩ := mms_pack_slots_split (L := List.replicate 4 (i,false))
      (K := [(j,false),(j,false),(k,false)]) h
    obtain ⟨B,Q,g,r,e,v,s,_⟩ := mms_pack_slots_split (L := List.replicate 2 (j,false))
      (K := [(k,false)]) y
    obtain ⟨Z,u,w,_⟩ := s
    obtain ⟨f,ff,fd⟩ := mms_pack_family.mp x
    obtain ⟨l,ll,ld⟩ := mms_pack_family.mp v
    exact ⟨i,j,k,A,B,Z,ij,ik,jk,subset_univ _,⟨f,fun a => (ff a).2,fun a => (ff a).1,fd⟩,
      ⟨l,fun a => (ll a).2,fun a => (ll a).1,ld⟩,w,d.mono_right g,d.mono_right (u.trans r),
      e.mono_right u⟩
  obtain ⟨G,g,mn⟩ := exists_min_image ((univ : Finset (Finset α)).filter H) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have least : MmsFourTwoOne.Least W G := by
    intro M sub i j k A B Z s
    exact (eq_of_subset_of_card_le sub (mn M (mem_filter.mpr
      ⟨mem_univ _,i,j,k,A,B,Z,s⟩))).symm.subset
  obtain ⟨a,b,c,A,B,Z,s⟩ := (mem_filter.mp g).2
  exact impossible cut ne cov fail least s
