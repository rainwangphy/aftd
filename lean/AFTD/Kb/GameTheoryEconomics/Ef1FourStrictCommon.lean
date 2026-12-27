import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourLocalCrossingParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourFlagCrossing
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourLowerCrossingParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_strict_common

Topic: fair_division   Node: 8eff98947f2f

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Translate physical labels by item index and color by the strict best part, falling back to the first live label on ties.

For n+7 at least 28, every injective real valuation shared by the first three observers and any binary valuation of the fourth have a full EF1 allocation. Each comparison can discard at most one item from the union of the two bundles.
-/

namespace EfPaint
open EfBox EfCycle EfTests Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {n : ℕ}

/-- Twist each item separately so a constant block of four gives four different owners. -/
def part (p : B n) (s : Col) : EfBridge.Bag (n+7) :=
  univ.filter fun i => p i = some (move s ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)

lemma undo : ∀ a b c : Col, a = move b c ↔ move a c = b := by decide +kernel
lemma mem (F : Pos n) (T : Finset (Item n)) (s : Col) (x : Item n) :
    x ∈ part (mark F T) s ↔ x ∉ T ∧ physical F x = s := by
  by_cases h : x ∈ T
  · simp [part,mark,h]
  simp [part,mark,h,physical,undo]

lemma translatePart (g : Col) (p : B n) (s : Col) :
    part (shift g p) (move g s) = part p s := by
  ext i
  have inj : Function.Injective (move g) := (perm g).injective
  simp only [part,mem_filter,mem_univ,true_and,shift,← compose]
  cases p i <;> simp [inj.eq_iff]

def high (v : EfBridge.Bag (n+7) → ℝ) (p : B n) (s : Col) :=
  EfFlag.best (fun t => v (part p t)) s
lemma unique {v : EfBridge.Bag (n+7) → ℝ} {p : B n} {a b : Col}
    (ha : high v p a) (hb : high v p b) : a = b := by
  by_contra ne
  exact (ha _ (Ne.symm ne)).not_ge (hb _ ne).le
lemma translated (g : Col) {v : EfBridge.Bag (n+7) → ℝ} {p : B n} {s : Col}
    (hs : high v p s) : high v (shift g p) (move g s) := by
  intro t ht
  obtain ⟨u,rfl⟩ := (perm g).surjective t
  change v (part (shift g p) (move g u)) < v (part (shift g p) (move g s))
  rw [translatePart,translatePart]
  exact hs _ (fun e => ht (congrArg (move g) e))

noncomputable def paint (v : EfBridge.Bag (n+7) → ℝ) (p : B n) : Col := by
  classical
  exact if h : ∃ s, high v p s then h.choose else refColor p

lemma selected {v : EfBridge.Bag (n+7) → ℝ} {p : B n} (h : ∃ s, high v p s) :
    high v p (paint v p) := by
  classical
  rw [paint,dif_pos h]
  exact h.choose_spec

theorem paints (v : EfBridge.Bag (n+7) → ℝ) : Paints (paint v) := by
  classical
  intro g p live
  by_cases ex : ∃ s, high v p s
  · have ht := translated g (selected ex)
    exact unique (selected ⟨_,ht⟩) ht
  have no : ¬ ∃ s, high v (shift g p) s := by
    rintro ⟨s,hs⟩
    have eq : shift g (shift g p) = p := by
      funext i
      simp only [shift]
      cases p i <;> simp [invol]
    have t := translated g hs
    rw [eq] at t
    exact ex ⟨_,t⟩
  simp only [paint,dif_neg no,dif_neg ex]
  exact refPaints g p live

lemma part_inj (p : B n) (hp : ∀ s, (part p s).Nonempty) :
    Function.Injective (part p) := by
  intro a b e
  obtain ⟨i,hi⟩ := hp a
  have hj : i ∈ part p b := e ▸ hi
  have eq := Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have undoR : ∀ x y z : Col, move x z = move y z → x = y := by decide +kernel
  exact undoR _ _ _ eq

lemma wins (v : EfBridge.Bag (n+7) → ℝ) (hv : Function.Injective v)
    (p : B n) (hp : ∀ s, (part p s).Nonempty) (σ : Equiv.Perm Col) :
    EfFlag.best (fun s => v (part p (σ s))) (σ.symm (paint v p)) := by
  have hi := hv.comp (part_inj p hp)
  have ex : ∃ s, high v p s := by
    obtain ⟨s,_,hs⟩ := exists_max_image univ (fun t => v (part p t)) univ_nonempty
    exact ⟨s,fun t ht => lt_of_le_of_ne (hs t (mem_univ t)) (hi.ne ht)⟩
  intro s ne
  simp only [σ.apply_symm_apply]
  exact selected ex _ (fun e => ne (σ.eq_symm_apply.mpr e))

lemma full_perm (σ : Equiv.Perm Col) (a b c d : Col) :
    full (σ a) (σ b) (σ c) (σ d) = full a b c d := by
  simp only [full,ne_eq,σ.injective.eq_iff]

end EfPaint


namespace EfPaint
open EfBox EfCycle EfTests Finset EfFlag
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ}

lemma changes (v : EfBridge.Bag (n+7) → ℝ) (F : Pos n)
    (T : Finset (Item n)) (i : Item n) (σ : Equiv.Perm Col) :
    changeAt (fun s => v (part (mark F T) (σ s)))
      (fun s => v (part (mark F (insert i T)) (σ s))) (σ.symm (physical F i)) := by
  intro s ne
  apply congrArg v
  ext j
  have en : physical F i ≠ σ s := by
    intro e
    exact ne (σ.eq_symm_apply.mpr e.symm)
  rw [mem,mem,mem_insert]
  grind

lemma makeFrame (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6)
    (keep : ∀ s, (part (mark F {f,e,d,c,b,a}) s).Nonempty)
    (σ : Equiv.Perm Col) (q : Col)
    (dst : EfFlag.quad (σ.symm (physical F d)) (σ.symm (physical F e))
      (σ.symm (physical F f)) q) :
    ∃ G : EfBridge.Frame (n+7),
      (∀ s, G.S s = part (mark F {c,b,a}) (σ s)) ∧ G.L = ![a,b,c] ∧
      (∀ s, G.S s \ G.U s = part (mark F {f,e,d,c,b,a}) (σ s)) := by
  let A := fun s => part (mark F {c,b,a}) (σ s)
  let D := fun s => part (mark F {f,e,d,c,b,a}) (σ s)
  let L : Fin 3 → Item n := ![a,b,c]
  have sub (s : Col) : D s ⊆ A s := by
    intro i hi
    simp only [D,A,mem,mem_insert,mem_singleton] at hi ⊢
    tauto
  obtain ⟨cb,ca,ba⟩ := lowerDistinct card
  have li : Function.Injective L := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [L] at eq ⊢ <;> grind
  have cover (i : Item n) : (∃ s, i ∈ A s) ∨ ∃ j, L j = i := by
    by_cases h : i ∈ ({c,b,a} : Finset (Item n))
    · right
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨0,rfl⟩
    exact Or.inl ⟨σ.symm (physical F i), (mem _ _ _ _).mpr ⟨h,(σ.apply_symm_apply _).symm⟩⟩
  have apart {i : Item n} {s t : Col} (u : i ∈ A s) (w : i ∈ A t) : s = t :=
    σ.injective (((mem _ _ _ _).mp u).2.symm.trans ((mem _ _ _ _).mp w).2)
  have fresh (j : Fin 3) (s : Col) : L j ∉ A s := by
    fin_cases j <;> simp [A,L,mem]
  have one (s) : ∀ x ∈ A s \ D s, ∀ y ∈ A s \ D s, x = y := by
    have sep : physical F d ≠ physical F e ∧ physical F d ≠ physical F f ∧
        physical F e ≠ physical F f :=
      ⟨fun h => dst.1 (congrArg σ.symm h),fun h => dst.2.1 (congrArg σ.symm h),
        fun h => dst.2.2.2.1 (congrArg σ.symm h)⟩
    have opt (x) (hx : x ∈ A s \ D s) :
        (x = f ∨ x = e ∨ x = d) ∧ physical F x = σ s := by
      simp only [A,D,mem_sdiff,mem,mem_insert,mem_singleton] at hx
      tauto
    intro x hx y hy
    have px := opt x hx
    have py := opt y hy
    grind
  have safe (s) : ∃ x ∈ A s, x ∉ A s \ D s := by
    obtain ⟨x,hx⟩ := keep (σ s)
    exact ⟨x,sub s hx,fun he => (mem_sdiff.mp he).2 hx⟩
  refine ⟨⟨A,L,fun s => A s \ D s,li,cover,@apart,fresh,fun _ => sdiff_subset,one,safe⟩,
    fun _ => rfl,rfl,?_⟩
  intro s
  change A s \ (A s \ D s) = D s
  ext x
  simp only [mem_sdiff]
  have h : x ∈ D s → x ∈ A s := fun h => sub s h
  tauto

lemma sorted_up (G : EfBridge.Frame (n+7)) (v : EfBridge.Bag (n+7) → ℝ)
    (sorted : StrictMono (fun s => v (G.S s))) (x y z q : Col)
    (quad : EfFlag.quad x y z q)
    (sx : straddle (v (G.S q)) (v (G.S x)) (v (G.S x \ G.U x)))
    (sy : straddle (v (G.S q)) (v (G.S y)) (v (G.S y \ G.U y)))
    (sz : straddle (v (G.S q)) (v (G.S z)) (v (G.S z \ G.U z))) :
    EfBridge.up G v q := by
  intro s
  by_cases e : s = q
  · subst s
    simp
  have t : straddle (v (G.S q)) (v (G.S s)) (v (G.S s \ G.U s)) := by
    rcases four _ _ _ _ s quad with rfl|rfl|rfl|rfl
    · exact sx
    · exact sy
    · exact sz
    exact (e rfl).elim
  constructor
  · intro lt
    rcases t with l|h
    · exact l.2
    exact (h.2.not_ge (sorted lt).le).elim
  intro lt
  rcases t with l|h
  · exact (l.1.not_ge (sorted lt).le).elim
  exact h.1

lemma upper_frame (hm : 28 ≤ n+7) (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6)
    (nz : coeff F {f,e,d,c,b,a} ≠ 0)
    (v : EfBridge.Bag (n+7) → ℝ) (hv : Function.Injective v)
    (good : upper (paint v) F a b c d e f = 1) :
    ∃ (σ : Equiv.Perm Col) (G : EfBridge.Frame (n+7)) (q : Col),
      (∀ s, G.S s = part (mark F {c,b,a}) (σ s)) ∧ G.L = ![a,b,c] ∧
      StrictMono (fun s => v (G.S s)) ∧ EfBridge.up G v q := by
  let T : Finset (Item n) := {f,e,d,c,b,a}
  have alive (P : Finset (Item n)) (sub : P ⊆ T) (s : Col) :
      (part (mark F P) s).Nonempty := by
    obtain ⟨x,_,hx,hs⟩ := EfCycle.guard hm F T card.le nz s
    exact ⟨x,(mem _ _ _ _).mpr ⟨fun hi => hx (sub hi),hs⟩⟩
  have r : ({e,d,c,b,a} : Finset (Item n)) ⊆ T := subset_insert _ _
  have t : ({d,c,b,a} : Finset (Item n)) ⊆ T := (subset_insert _ _).trans r
  have l : ({c,b,a} : Finset (Item n)) ⊆ T := (subset_insert _ _).trans t
  let score := fun s => v (part (mark F {c,b,a}) s)
  let σ := Tuple.sort score
  have hi : Function.Injective score := hv.comp (part_inj _ (alive _ l))
  have st : StrictMono (fun s => score (σ s)) := by
    intro i j e
    exact lt_of_le_of_ne (Tuple.monotone_sort score e.le) (hi.ne (σ.injective.ne e.ne))
  have w₀ := wins v hv _ (alive _ l) σ
  have w₁ := wins v hv _ (alive _ t) σ
  have w₂ := wins v hv _ (alive _ r) σ
  have w₃ := wins v hv _ (alive T (Subset.refl _)) σ
  have c₁ := changes v F {c,b,a} d σ
  have c₂ := changes v F {d,c,b,a} e σ
  have c₃ := changes v F {e,d,c,b,a} f σ
  unfold upper R at good
  rw [← full_perm σ.symm] at good
  obtain ⟨q,quad,_⟩ := layout w₀ w₁ w₂ w₃ c₁ c₂ c₃ good
  obtain ⟨sx,sy,sz,_⟩ := (path w₀ w₁ w₂ w₃ c₁ c₂ c₃ quad).mp good
  obtain ⟨G,hs,hl,hk⟩ := makeFrame F a b c d e f card (alive T (Subset.refl _)) σ q quad
  have sorted : StrictMono (fun s => v (G.S s)) := by
    simp only [hs]
    exact st
  refine ⟨σ,G,q,hs,hl,sorted,sorted_up G v sorted _ _ _ _ quad ?_ ?_ ?_⟩
  · rw [hk,hs,hs]
    exact sx
  · rw [hk,hs,hs]
    exact sy
  rw [hk,hs,hs]
  exact sz

end EfPaint


namespace EfPaint
open EfBox EfCycle EfTests Finset
variable {n : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- T records movers already inserted. The remaining movers are still blank. -/
def pending (L : Fin 3 → Item n) (T : Finset (Fin 3)) : Finset (Item n) :=
  (univ \ T).image L

def unroll (W : B n → Col) (P : Pos n) (σ : Equiv.Perm Col) (L : Fin 3 → Item n) :
    EfFlag.Winners := fun T => σ.symm (W (mark P (pending L T)))

lemma revStep (W : B n → Col) (P : Pos n) (σ : Equiv.Perm Col) (L : Fin 3 → Item n)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    EfFlag.hitOrder (unroll W P σ L) i j k = lowerStep W P (L k) (L j) (L i) := by
  have table : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (univ \ ∅ : Finset (Fin 3)) = {i,j,k} ∧
      (univ \ {i} : Finset (Fin 3)) = {j,k} ∧
      (univ \ {j,i} : Finset (Fin 3)) = {k} ∧
      (univ \ {k,j,i} : Finset (Fin 3)) = ∅ := by decide +kernel
  obtain ⟨h0,h1,h2,h3⟩ := table i j k ij ik jk
  have rev : ∀ a b c d : Col, full a b c d = full d c b a := by decide +kernel
  simp only [EfFlag.hitOrder,unroll,pending,full_perm,h0,h1,h2,h3,
    image_insert,image_singleton,image_empty,lowerStep,R]
  exact rev _ _ _ _

lemma revSix (W : B n → Col) (P : Pos n) (σ : Equiv.Perm Col) (L : Fin 3 → Item n) :
    EfFlag.six (unroll W P σ L) = lower W P (L 0) (L 1) (L 2) := by
  have eq := revStep W P σ L
  rw [EfFlag.six,eq 0 1 2 (by decide) (by decide) (by decide),
    eq 0 2 1 (by decide) (by decide) (by decide),
    eq 1 0 2 (by decide) (by decide) (by decide),
    eq 1 2 0 (by decide) (by decide) (by decide),
    eq 2 0 1 (by decide) (by decide) (by decide),
    eq 2 1 0 (by decide) (by decide) (by decide)]
  unfold lower orders
  abel

lemma pend0 (L : Fin 3 → Item n) : pending L ∅ = {L 2,L 1,L 0} := by
  have t : (univ \ ∅ : Finset (Fin 3)) = {2,1,0} := by decide +kernel
  simp only [pending,t,image_insert,image_singleton]

lemma pend_sub (L : Fin 3 → Item n) (T : Finset (Fin 3)) :
    pending L T ⊆ pending L ∅ := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨j,by simp,rfl⟩

lemma pend_step (L : Fin 3 → Item n) (inj : Function.Injective L)
    (T : Finset (Fin 3)) (i : Fin 3) :
    pending L (insert i T) = (pending L T).erase (L i) := by
  ext x
  simp only [pending,mem_image,mem_erase,mem_sdiff,mem_univ,mem_insert,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨fun e => hj (.inl (inj e)),j,fun e => hj (.inr e),rfl⟩
  rintro ⟨ne,j,hj,rfl⟩
  exact ⟨j,fun e => e.elim (fun h => ne (congrArg L h)) hj,rfl⟩

lemma rise (P : Pos n) (G : EfBridge.Frame (n+7)) (σ : Equiv.Perm Col)
    (d : Fin 3 → Col) (hd : ∀ i, physical P (G.L i) = σ (d i))
    (T : Finset (Fin 3)) (i : Fin 3) (s : Col) :
    part (mark P (pending G.L (insert i T))) (σ s) =
      if s = d i then insert (G.L i) (part (mark P (pending G.L T)) (σ s))
      else part (mark P (pending G.L T)) (σ s) := by
  rw [pend_step G.L G.inj]
  split_ifs with e
  · ext x
    rw [mem,mem_erase,mem_insert,mem]
    by_cases hx : x = G.L i
    · subst x
      simp [hd,e]
    simp [hx]
  ext x
  rw [mem,mem_erase,mem]
  by_cases hx : x = G.L i
  · subst x
    simp [hd,Ne.symm e]
  simp [hx]

lemma value_lower (P : Pos n) (G : EfBridge.Frame (n+7)) (σ : Equiv.Perm Col)
    (v : EfBridge.Bag (n+7) → ℝ) (hv : Function.Injective v)
    (sorted : StrictMono (fun s => v (G.S s)))
    (hs0 : ∀ s, part (mark P (pending G.L ∅)) (σ s) = G.S s)
    (d : Fin 3 → Col) (hd : ∀ i, physical P (G.L i) = σ (d i)) :
    lower (paint v) P (G.L 0) (G.L 1) (G.L 2) =
      EfLower.indicator (fun s => v (G.S s)) (fun i s => v (insert (G.L i) (G.S s)))
        (d 0) (d 1) (d 2) := by
  let S : EfFlag.Scores := fun T s => v (part (mark P (pending G.L T)) (σ s))
  rw [← revSix (paint v) P σ G.L]
  refine ef1_four_flag_crossing d (fun s => v (G.S s))
    (fun i s => v (insert (G.L i) (G.S s))) S (unroll (paint v) P σ G.L)
    ?_ ?_ ?_ ?_ sorted.injective ?_
  · funext s
    exact congrArg v (hs0 s)
  · intro i
    have he : ({i} : Finset (Fin 3)) = insert i ∅ := by simp
    dsimp only [S]
    rw [he,rise P G σ d hd,if_pos rfl,hs0]
  · intro T i s ne
    dsimp only [S]
    rw [rise P G σ d hd,if_neg ne]
  · intro T
    refine wins v hv (mark P (pending G.L T)) ?_ σ
    intro s
    obtain ⟨r,rfl⟩ := σ.surjective s
    obtain ⟨x,hx,_⟩ := G.keep r
    rw [← hs0 r,mem] at hx
    exact ⟨x,(mem _ _ _ _).mpr ⟨fun h => hx.1 (pend_sub G.L T h),hx.2⟩⟩
  intro i j ne eq
  have hh : G.L i ∈ insert (G.L j) (G.S (d j)) := by
    rw [← hv eq]
    exact mem_insert_self _ _
  rcases mem_insert.mp hh with e|hm
  · exact ne (congrArg d (G.inj e))
  exact G.fresh i _ hm

/-- Convert the sorted physical owner to a raw color, separately for each mover. -/
def orient (σ : Equiv.Perm Col) (i : Item n) : Equiv.Perm Col :=
  σ.trans (perm ⟨i.val % 4,Nat.mod_lt _ (by decide)⟩)

lemma phys_at (P : Pos n) (i : Item n) (σ : Equiv.Perm Col) (x : Col)
    (e : P i = orient σ i x) : physical P i = σ x := by
  have inv : ∀ i x : Col, move (move i x) i = x := by decide +kernel
  rw [physical,e]
  exact inv ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ (σ x)

lemma triplePerm (W : Triple Col) (A B D : Equiv.Perm Col) :
    (∑ x, ∑ y, ∑ z, W (A x) (B y) (D z)) = ∑ x, ∑ y, ∑ z, W x y z := by
  rw [Equiv.sum_comp A (fun t => ∑ y, ∑ z, W t (B y) (D z))]
  apply sum_congr rfl
  intro x _
  rw [Equiv.sum_comp B (fun t => ∑ z, W x t (D z))]
  apply sum_congr rfl
  intro y _
  exact Equiv.sum_comp D (W x y)

lemma lower_zero (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6)
    (v : EfBridge.Bag (n+7) → ℝ) (h : EfBridge.Bag (n+7) → Prop)
    (hv : Function.Injective v) (no : ¬ EfBridge.solution v h)
    (σ : Equiv.Perm Col) (G : EfBridge.Frame (n+7))
    (hs : ∀ s, G.S s = part (mark F {c,b,a}) (σ s)) (hl : G.L = ![a,b,c])
    (sorted : StrictMono (fun s => v (G.S s))) (q : Col) (hu : EfBridge.up G v q) :
    oddLower (paint v) F a b c d e f = 0 := by
  let A := orient σ a
  let B' := orient σ b
  let D := orient σ c
  let K : Triple Col := fun x y z => C F a b c d e f (A x) (B' y) (D z)
  obtain ⟨l1,l2,l3⟩ := lines F a b c d e f card
  have lx (y z : Col) : ∑ x, K x y z = 0 :=
    (Equiv.sum_comp A (fun t => C F a b c d e f t (B' y) (D z))).trans (l1 _ _)
  have ly (x z : Col) : ∑ y, K x y z = 0 :=
    (Equiv.sum_comp B' (fun t => C F a b c d e f (A x) t (D z))).trans (l2 _ _)
  have lz (x y : Col) : ∑ z, K x y z = 0 :=
    (Equiv.sum_comp D (fun t => C F a b c d e f (A x) (B' y) t)).trans (l3 _ _)
  calc
    _ = ∑ x, ∑ y, ∑ z, K x y z * lower (paint v) (fill F a b c (A x) (B' y) (D z)) a b c :=
      (triplePerm (fun x y z => C F a b c d e f x y z *
          lower (paint v) (fill F a b c x y z) a b c) A B' D).symm
    _ = ∑ x, ∑ y, ∑ z, K x y z * EfLower.indicator
        (fun s => v (G.S s)) (fun i s => v (insert (G.L i) (G.S s))) x y z := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      let P := fill F a b c (A x) (B' y) (D z)
      have hs0 (s : Col) : part (mark P (pending G.L ∅)) (σ s) = G.S s := by
        rw [pend0,hl,hs]
        exact congrArg (fun p => part p (σ s))
          (mark_fill F a b c {c,b,a} (by simp) (by simp) (by simp) (A x) (B' y) (D z))
      obtain ⟨cb,ca,ba⟩ := lowerDistinct card
      have hd : ∀ i, physical P (G.L i) = σ (![x,y,z] i) := by
        rw [hl]
        intro i
        fin_cases i
        · apply phys_at P a σ x
          simp [P,fill,ca.symm,ba.symm,A]
        · apply phys_at P b σ y
          simp [P,fill,cb.symm,B']
        apply phys_at P c σ z
        simp [P,fill,D]
      have hval := value_lower P G σ v hv sorted hs0 ![x,y,z] hd
      rw [congrFun hl 0,congrFun hl 1,congrFun hl 2] at hval
      exact congrArg (fun t => K x y z * t) hval
    _ = 0 := ef1_four_local_crossing_parity (n+7) G v h q hv sorted hu no K lx ly lz

end EfPaint


open EfBridge EfPaint EfTests

theorem ef1_four_strict_common (n : ℕ) (hm : 28 ≤ n+7) (v : Bag (n+7) → ℝ)
    (h : Bag (n+7) → Prop) (hv : Function.Injective v) : solution v h := by
  by_contra no
  obtain ⟨a,b,c,d,e,f,F,card,nz,good,odd⟩ := ef1_four_two_erasure_flags n _ _ (paints v) (paints v)
  obtain ⟨σ,G,q,hs,hl,sorted,hu⟩ := upper_frame hm F a b c d e f card nz v hv good
  exact odd (lower_zero F a b c d e f card v h hv no σ G hs hl sorted q hu)
