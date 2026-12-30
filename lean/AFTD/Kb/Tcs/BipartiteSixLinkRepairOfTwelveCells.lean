import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteTwoContactReduction
import AFTD.Kb.Tcs.BipartiteTilingOfFourLinkRepair
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_six_link_repair_of_twelve_cells

Topic: graphs   Node: fdb1493dba0e

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425, the symmetric packing route in the campaign packing note.

A packing on a Boolean matrix with half-true rows and columns is a set of disjoint alternating rectangles, each given by two ordered rows and two ordered columns. Mark one of these rectangles. Start with at most four uncovered true cells. At each step keep the mark, delete any set of other rectangles and optionally insert one alternating rectangle disjoint from those retained. In the new rectangle all positions except possibly the first row and first column intersection must already have been uncovered before the step. Allow at most six uncovered true cells after each step, equivalently at most twelve uncovered cells in total. The packing property requires a finite sequence to zero uncovered true cells from every such start. For fixed dimensions this property implies the following vertical repair criterion. On every such matrix match the true and false rows within each column bijectively, directing each pair from true to false. Fix the pairs of a prescribed alternating rectangle. Suppose the discrepancies (directed counts minus opposite counts) equal the signed sum of the edges of a directed square of rows, allowing repetitions. Then one can reach zero discrepancy by repeatedly matching two opposite entries of one column and matching their former partners, preserving both prescribed pairs and keeping the sum of all positive discrepancies at most six after each step.
-/

namespace LinkSquare.Paving
open DistantSwitch Finset LinkSquare.Flow
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {r s : Fin m → Fin n → Fin m}
  {i k a b x y : Fin m} {p q u v t : Fin n}

abbrev Pane (m n : ℕ) := Fin m × Fin m × Fin n × Fin n
abbrev Layout (m n : ℕ) := Finset (Pane m n)
variable {L G J : Layout m n} {B Z : Pane m n}

def Appears (B : Pane m n) (x : Fin m) (t : Fin n) : Prop :=
  (x = B.1 ∨ x = B.2.1) ∧ (t = B.2.2.1 ∨ t = B.2.2.2)

def FreeSite (L : Layout m n) (x : Fin m) (t : Fin n) : Prop :=
  ∀ B ∈ L, ¬ Appears B x t

def Lawful (A : Fin m → Fin n → Bool) (L : Layout m n) : Prop :=
  (∀ B ∈ L, Alt A B.1 B.2.1 B.2.2.1 B.2.2.2) ∧
  ∀ B ∈ L, ∀ C ∈ L, ∀ x t, Appears B x t → Appears C x t → B = C

def RealizesGrid (L : Layout m n) (r : Fin m → Fin n → Fin m) : Prop :=
  ∀ B ∈ L, r B.1 B.2.2.1 = B.2.1 ∧ r B.1 B.2.2.2 = B.2.1

open scoped Classical in
noncomputable def uncovered (A : Fin m → Fin n → Bool) (L : Layout m n) : ℕ :=
  ∑ x, ∑ t, if A x t = true ∧ FreeSite L x t then 1 else 0

def Edit (A : Fin m → Fin n → Bool) (Z : Pane m n) (L G : Layout m n) : Prop :=
  Lawful A G ∧ Z ∈ G ∧ uncovered A G ≤ 6 ∧
  (G ⊆ L ∨ ∃ J : Layout m n, J ⊆ L ∧ Z ∈ J ∧
    ∃ a b u v, G = insert (a,b,u,v) J ∧
      FreeSite L a v ∧ FreeSite L b v ∧ FreeSite L b u)

def Twelve (m n : ℕ) : Prop :=
  ∀ A : Fin m → Fin n → Bool, Regular A → ∀ (Z : Pane m n) (L : Layout m n),
    Lawful A L → Z ∈ L → uncovered A L ≤ 4 →
    ∃ G, Relation.ReflTransGen (Edit A Z) L G ∧ uncovered A G = 0

lemma appear_mate (h : Vertical A r) (g : RealizesGrid L r)
    (l : B ∈ L) (e : Appears B x t) : Appears B (r x t) t := by
  obtain ⟨a,b,u,v⟩ := B
  have f : r a u = b ∧ r a v = b := g _ l
  have g1 : r b u = a := by rw [← f.1,(h a u).1]
  have g2 : r b v = a := by rw [← f.2,(h a v).1]
  simp only [Appears] at e ⊢
  grind

lemma free_mate (h : Vertical A r) (g : RealizesGrid L r) :
    FreeSite L (r x t) t ↔ FreeSite L x t := by
  constructor
  · exact fun f B l e => f B l (appear_mate h g l e)
  · intro f B l e
    exact f B l (by simpa only [(h x t).1] using appear_mate h g l e)

lemma lawful_sub (h : Lawful A L) (le : G ⊆ L) : Lawful A G :=
  ⟨fun B mB => h.1 B (le mB),
    fun B mB C mC => h.2 B (le mB) C (le mC)⟩

lemma grid_sub (h : RealizesGrid L r) (le : G ⊆ L) : RealizesGrid G r :=
  fun B mB => h B (le mB)

lemma new_free (h : Lawful A (insert (a,b,u,v) L)) (f : (a,b,u,v) ∉ L)
    (ha : x = a ∨ x = b) (hu : t = u ∨ t = v) : FreeSite L x t := by
  intro B hB e
  have eq := h.2 _ (mem_insert_self _ _) B (mem_insert_of_mem hB) x t ⟨ha,hu⟩ e
  exact f (eq.symm ▸ hB)

open scoped Classical in
lemma parts (law : Lawful A L) (h : Vertical A r) (g : RealizesGrid L r) (x y : Fin m) :
    (∑ t, if FreeSite L x t then line A r x y t else 0) = gap A r x y := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp [gap,FreeSite]
  | @insert B L out ih =>
    obtain ⟨a,b,u,v⟩ := B
    have f : r a u = b ∧ r a v = b := g _ (mem_insert_self _ _)
    have alt : Alt A a b u v := law.1 _ (mem_insert_self _ _)
    have le := subset_insert (a,b,u,v) L
    have ih' := ih (lawful_sub law le) (grid_sub g le)
    let piece (t : Fin n) := if Appears (a,b,u,v) x t then line A r x y t else 0
    have part (t : Fin n) :
        (if FreeSite (insert (a,b,u,v) L) x t then line A r x y t else 0) + piece t =
          (if FreeSite L x t then line A r x y t else 0) := by
      have iff : FreeSite (insert (a,b,u,v) L) x t ↔
          ¬ Appears (a,b,u,v) x t ∧ FreeSite L x t := by simp [FreeSite]
      by_cases e : Appears (a,b,u,v) x t
      · have q1 := new_free law out e.1 e.2
        simp [piece,iff,e,q1]
      · simp [piece,iff,e]
    have zv : ∑ t, piece t = 0 := by
      have ne := alt.ne.2.1
      by_cases xe : x = a ∨ x = b
      · have sn : line A r x y u = -line A r x y v := by
          have g1 : r b u = a := by rw [← f.1,(h a u).1]
          have g2 : r b v = a := by rw [← f.2,(h a v).1]
          rcases xe with rfl|rfl
          · simp only [line,f.1,f.2,sign_ne alt.2.2,neg_mul]
          · have eq : A x u ≠ A x v := alt.ne.2.2
            simp only [line,g1,g2,sign_ne eq,neg_mul]
        have pe (t : Fin n) : piece t =
            (if t = u then line A r x y u else 0) + (if t = v then line A r x y v else 0) := by
          simp only [piece,Appears,xe,true_and]
          split_ifs <;> grind
        simp_rw [pe]
        simp [sum_add_distrib,sn]
      · simp [piece,Appears,xe]
    have tot := congrArg (fun f : Fin n → ℤ => ∑ t, f t) (funext part)
    rw [sum_add_distrib,zv,add_zero,ih'] at tot
    exact tot

open scoped Classical in
noncomputable def countOut (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m)
    (L : Layout m n) (x y : Fin m) : ℕ :=
  ∑ t, if (A x t = true ∧ FreeSite L x t) ∧ r x t = y then 1 else 0

lemma count_gap (law : Lawful A L) (h : Vertical A r) (g : RealizesGrid L r) (x y : Fin m) :
    gap A r x y = (countOut A r L x y : ℤ) - countOut A r L y x := by
  classical
  rw [← parts law h g]
  simp only [countOut,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have f := h x t
  have l := h y t
  by_cases e : r x t = y
  · subst y
    simp only [line,unit,sign,free_mate h g,(h x t).1]
    split_ifs <;> simp_all
  · have en : r y t ≠ x := by grind
    simp [line,unit,e,en,Ne.symm e]

lemma count_all (L : Layout m n) (A : Fin m → Fin n → Bool)
    (r : Fin m → Fin n → Fin m) : (∑ x, ∑ y, countOut A r L x y) = uncovered A L := by
  classical
  refine sum_congr rfl fun x _ => ?_
  unfold LinkSquare.Paving.countOut
  rw [sum_comm]
  simp [ite_and]

lemma cost_le (law : Lawful A L) (h : Vertical A r) (g : RealizesGrid L r) :
    cost A r ≤ uncovered A L := by
  rw [← count_all L A r]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by rw [count_gap law h g]; omega

lemma free_of_count (c : 0 < countOut A r L x y) :
    ∃ t, A x t = true ∧ FreeSite L x t ∧ r x t = y := by
  classical
  by_contra! bad
  have z : countOut A r L x y = 0 := by
    apply sum_eq_zero
    intro t _
    split <;> grind
  omega

lemma start_layout (alt : Alt A i k p q) (z : State A i k p q r) :
    ∃ L, Lawful A L ∧ (i,k,p,q) ∈ L ∧ RealizesGrid L r ∧ uncovered A L = cost A r := by
  classical
  let X := (univ : Finset (Layout m n)).filter
    fun L => Lawful A L ∧ (i,k,p,q) ∈ L ∧ RealizesGrid L r
  have ini : {(i,k,p,q)} ∈ X := by
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,mem_singleton_self _,?_⟩
    · intro B l
      rw [mem_singleton.mp l]
      exact alt
    · intro B l D j _ _ _ _
      exact (mem_singleton.mp l).trans (mem_singleton.mp j).symm
    · intro B l
      rw [mem_singleton.mp l]
      exact z.2
  obtain ⟨L,hL,mx⟩ := exists_max_image X card ⟨_,ini⟩
  obtain ⟨law,pin,g⟩ := (mem_filter.mp hL).2
  refine ⟨L,law,pin,g,le_antisymm ?_ (cost_le law z.1 g)⟩
  rw [← count_all L A r]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [count_gap law z.1 g]
  by_cases d : countOut A r L x y = 0 ∨ countOut A r L y x = 0
  · omega
  obtain ⟨u,hu,fu,xu⟩ := free_of_count (show 0 < countOut A r L x y by omega)
  obtain ⟨v,hv,fv,yv⟩ := free_of_count (show 0 < countOut A r L y x by omega)
  have fuy : FreeSite L y u := xu ▸ (free_mate z.1 g).mpr fu
  have fvx : FreeSite L x v := yv ▸ (free_mate z.1 g).mpr fv
  have xv : r x v = y := by rw [← yv,(z.1 y v).1]
  have xu' := (z.1 x u).2
  have yv' := (z.1 y v).2
  have al : Alt A x y u v := by unfold DistantSwitch.Alt; grind
  let B : Pane m n := (x,y,u,v)
  have fresh (s j) (hs : Appears B s j) : FreeSite L s j := by
    simp only [B,Appears] at hs
    grind
  have out : B ∉ L := fun l => fu B l ⟨.inl rfl,.inl rfl⟩
  have extL : insert B L ∈ X := by
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,mem_insert_of_mem pin,?_⟩
    · intro C l
      rcases mem_insert.mp l with rfl|l
      · exact al
      exact law.1 C l
    · intro C l D j w t hc hd
      rcases mem_insert.mp l with h1|h1 <;> rcases mem_insert.mp j with h2|h2
      · exact h1.trans h2.symm
      · exact (fresh w t (h1 ▸ hc) D h2 hd).elim
      · exact (fresh w t (h2 ▸ hd) C h1 hc).elim
      · exact law.2 C h1 D h2 w t hc hd
    · intro C l
      rcases mem_insert.mp l with rfl|l
      · exact ⟨xu,xv⟩
      exact g C l
  have nn := mx (insert B L) extL
  rw [card_insert_of_notMem out] at nn
  omega

lemma patch_kept (h : Vertical A r) (g : RealizesGrid L r)
    (fa : FreeSite L a t) (fb : FreeSite L b t) :
    RealizesGrid L (patchColumn r a b t) := by
  intro B l
  obtain ⟨x,y,u,v⟩ := B
  have avoid (j) (e : j = u ∨ j = v) :
      patchColumn r a b t x j = r x j := by
    by_cases tj : j = t
    · subst j
      have notF : ¬ FreeSite L x t := fun h1 => h1 _ l ⟨.inl rfl,e⟩
      have f1 := (free_mate h g).mpr fa
      have f2 := (free_mate h g).mpr fb
      unfold LinkSquare.patchColumn
      split_ifs <;> grind
    simp [patchColumn,tj]
  have pa := g _ l
  exact ⟨(avoid u (.inl rfl)).trans pa.1,(avoid v (.inr rfl)).trans pa.2⟩

lemma step_grid (h : Vertical A r) (diff : A a t ≠ A b t)
    (law : Lawful A G) (pin : (i,k,p,q) ∈ G) (budget : uncovered A G ≤ 6)
    (g : RealizesGrid G (patchColumn r a b t)) :
    Step A i k p q 6 r (patchColumn r a b t) :=
  ⟨⟨a,b,t,diff,rfl⟩,(g _ pin).1,(g _ pin).2,(cost_le law (vertical_change h diff) g).trans budget⟩

lemma travel (h : Vertical A r) (g : RealizesGrid L r)
    (law : Lawful A L) (pin : (i,k,p,q) ∈ L) (budget : uncovered A L ≤ 6)
    (mv : Edit A (i,k,p,q) L G) :
    ∃ s, Vertical A s ∧ RealizesGrid G s ∧ Relation.ReflTransGen (Step A i k p q 6) r s := by
  obtain ⟨ok,has,lim,sub|⟨J,jl,pj,a,b,u,v,rfl,fav,fbv,_⟩⟩ := mv
  · exact ⟨r,h,grid_sub g sub,.refl⟩
  have al : Alt A a b u v := ok.1 _ (mem_insert_self _ _)
  have out : (a,b,u,v) ∉ J := fun l => fav _ (jl l) ⟨.inl rfl,.inr rfl⟩
  have fau := new_free ok out (.inl rfl) (.inl rfl)
  have fbu := new_free ok out (.inr rfl) (.inl rfl)
  let r' := patchColumn r a b v
  have h' : Vertical A r' := vertical_change h al.2.1
  have g' : RealizesGrid L r' := patch_kept h g fav fbv
  let s := patchColumn r' a b u
  have h'' : Vertical A s := vertical_change h' al.1
  have g'' : RealizesGrid (insert (a,b,u,v) J) s := by
    intro B hb
    rcases mem_insert.mp hb with e|e
    · subst B
      have ne : v ≠ u := al.ne.2.1.symm
      simp [s,r',patchColumn,ne]
    exact patch_kept h' (grid_sub g' jl) fau fbu B e
  refine ⟨s,h'',g'',?_⟩
  exact (Relation.ReflTransGen.single (step_grid h al.2.1 law pin budget g')).tail
    (step_grid h' al.1 ok has lim g'')

lemma simulate (h : Vertical A r) (g : RealizesGrid L r)
    (law : Lawful A L) (pin : (i,k,p,q) ∈ L) (budget : uncovered A L ≤ 6)
    (path : Relation.ReflTransGen (Edit A (i,k,p,q)) L G) :
    Lawful A G ∧ (i,k,p,q) ∈ G ∧ uncovered A G ≤ 6 ∧
    ∃ s, Vertical A s ∧ RealizesGrid G s ∧ Relation.ReflTransGen (Step A i k p q 6) r s := by
  induction path with
  | refl => exact ⟨law,pin,budget,r,h,g,.refl⟩
  | tail _ mv ih =>
    obtain ⟨ok,has,lim,s,hs,gs,rs⟩ := ih
    obtain ⟨t,ht,gt,st⟩ := travel hs gs ok has lim mv
    exact ⟨mv.1,mv.2.1,mv.2.2.1,t,ht,gt,rs.trans st⟩

lemma close_layout (h : Vertical A r) (g : RealizesGrid L r)
    (law : Lawful A L) (zero : uncovered A L = 0) : ∀ x y, gap A r x y = 0 := by
  rw [← count_all L A r] at zero
  have eq (x y : Fin m) : countOut A r L x y = 0 := by
    have h1 := single_le_sum (f := fun i => ∑ j, countOut A r L i j)
      (fun i _ => Nat.zero_le _) (mem_univ x)
    have h2 := single_le_sum (f := fun j => countOut A r L x j)
      (fun j _ => Nat.zero_le _) (mem_univ y)
    omega
  intro x y
  rw [count_gap law h g,eq,eq]
  simp

end LinkSquare.Paving

open LinkSquare LinkSquare.Flow LinkSquare.Paving in
theorem bipartite_six_link_repair_of_twelve_cells {m n : ℕ} (pack : Twelve m n) :
    Repair m n := by
  intro A reg i k p q alt r h pp qq sq
  obtain ⟨L,law,pin,g,cnt⟩ := start_layout alt ⟨h,pp,qq⟩
  obtain ⟨a,b,c,d,f⟩ := to_form sq
  have lim : uncovered A L ≤ 4 := cnt.trans_le (box_cost f)
  obtain ⟨G,path,zero⟩ := pack A reg _ L law pin lim
  obtain ⟨ok,_,_,s,hs,gs,rs⟩ := simulate h g law pin (lim.trans (by decide)) path
  exact ⟨s,rs,close_layout hs gs ok zero⟩
