import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightExactMaximum
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSevenTriples
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleStructure
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares

/-!
# two_weakly_compatible_eight_seed

Topic: combinatorics   Node: 970e15962036

Provenance: helper lemma. OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. The two full chains leave six possible ordered pairs. Experiments 92317 and 92378.

A complement-closed 2-weakly compatible family of at least 120 sides on eight labels that contains all sets of size at most two contains the fourteen displayed sides for some ordering p,a,b,c,d,u,v,w and some distinct i,j among u,v,w.
-/

namespace SplitEightSeed
open Finset SplitPuncture SplitEightTotal SplitEight OP2807.Bridge

variable {S : Fam} {U R : Set8} {p a b c d r : Fin 8}

/-- A triangle in the graph of triples through p. -/
def Found (T : Fam) : Prop :=
  ∃ p a b c : Fin 8, [p,a,b,c].Nodup ∧
    {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T

set_option maxHeartbeats 1000000 in
lemma child_of_no_triangle (nf : ¬ Found S) (n : U.card = 4) :
    (child S U).card ≤ 2 := by
  by_contra! m
  obtain ⟨a,b,c,u,v,w,ab,ac,bc⟩ := two_lt_card_iff.mp m
  obtain ⟨ha,ua⟩ := mem_child.mp u
  obtain ⟨hb,ub⟩ := mem_child.mp v
  obtain ⟨hc,uc⟩ := mem_child.mp w
  have e : ({a,b,c} : Set8).card = 3 := by simp [ab,ac,bc]
  obtain ⟨p,hp,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Set8).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have eq : ({p,a,b,c} : Set8) = U :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,ha,hb,hc])
      (by rw [n,card_insert_of_notMem (by simp [nt]),e])
  have qa : ({p,a,b} : Set8) = U.erase c := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qb : ({p,a,c} : Set8) = U.erase b := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qc : ({p,b,c} : Set8) = U.erase a := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  exact nf ⟨p,a,b,c,by simp [nt,ab,ac,bc],qa.symm ▸ uc,qb.symm ▸ ub,qc.symm ▸ ua⟩

lemma edges_of_no_triangle (nf : ¬ Found S) :
    e S 3 ≤ 2 * (rank S 4).card := by
  rw [SplitEightTotal.reverse]
  calc
    _ ≤ ∑ _U ∈ rank S 4, (2 : ℕ) := by
      apply sum_le_sum
      intro U m
      have n : U.card = 4 := (mem_rank.mp m).2
      have sub : (rank S 3).filter (fun A => A ⊆ U) ⊆ (child S U).image (fun i => U.erase i) := by
        intro A hA
        obtain ⟨k,z⟩ := mem_filter.mp hA
        obtain ⟨s,f⟩ := mem_rank.mp k
        obtain ⟨i,ni,u⟩ := Finset.exists_eq_insert_iff.mpr ⟨z,by omega⟩
        have hi : i ∈ U := by rw [← u]; exact mem_insert_self i A
        have d : U.erase i = A := by rw [← u,erase_insert ni]
        exact mem_image.mpr ⟨i,mem_child.mpr ⟨hi,by rwa [d]⟩,d⟩
      exact (card_le_card sub).trans (card_image_le.trans (child_of_no_triangle nf n))
    _ = _ := by simp [mul_comm]

lemma projected (g : Good S) (x : Fin 8) : (del S x).card ≤ 84 :=
  SplitBridge.project two_weakly_compatible_seven_triples S g.sym g.ok x

lemma cost (g : Good S) (sz : 120 ≤ S.card) (x : Fin 8) : 36 ≤ (face S x).card := by
  have h := projected g x
  have q := SplitPuncture.partition S x
  omega

/-- A triangle is forced even at 60, by keeping the dependence of each
deletion loss on the actual size of the family. -/
lemma triangle (g : Good S) (hp : ∀ U : Set8, U.card ≤ 2 → U ∈ S)
    (sz : 120 ≤ S.card) : Found S := by
  by_contra nf
  have hc := g.sym
  have e1 := SplitEight.e₁ g
  have e2 := edges_of_no_triangle nf
  have r₀ : (rank S 0).card = 1 := (small_full hp (by decide : 0 ≤ 2)).trans (by decide)
  have r₁ : (rank S 1).card = 8 := (small_full hp (by decide : 1 ≤ 2)).trans (by decide)
  have r₂ : (rank S 2).card = 28 := (small_full hp (by decide : 2 ≤ 2)).trans (by decide)
  have sizes : 2*(rank S 3).card + (rank S 4).card + 74 = S.card := by
    have h : ∑ k ∈ range 9, (rank S k).card = S.card := by
      have q := sum_card_fiberwise_eq_card_filter S (range 9) Finset.card
      rw [all_sizes S] at q
      exact q
    rw [nine,pair_rank (k := 8) (l := 0) hc rfl,pair_rank (k := 7) (l := 1) hc rfl,
      pair_rank (k := 6) (l := 2) hc rfl,pair_rank (k := 5) (l := 3) hc rfl,
      r₀,r₁,r₂] at h
    omega
  have edges : 4*S.card ≤ 400 + 3*(rank S 3).card + e S 3 := by
    have z : 8*S.card ≤ ∑ x : Fin 8, (84 + (face S x).card) := by
      calc
        8*S.card = ∑ _x : Fin 8, S.card := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          exact (SplitPuncture.partition S x).le.trans (Nat.add_le_add_right (projected g x) _)
    have z₀ : (∑ _x : Fin 8, (84 : ℕ)) = 672 := by simp
    rw [sum_add_distrib,z₀,count_edges,nine,top_zero,pair_edges (k := 7) (l := 0) hc rfl,
      pair_edges (k := 6) (l := 1) hc rfl,pair_edges (k := 5) (l := 2) hc rfl,
      pair_edges (k := 4) (l := 3) hc rfl] at z
    have a : e S 0 ≤ 1 * (rank S 1).card := lower_bound S 0
    have b : e S 1 ≤ 2 * (rank S 2).card := lower_bound S 1
    have c : e S 2 ≤ 3 * (rank S 3).card := lower_bound S 2
    omega
  omega

lemma half_cost_eq (g : Good S) (pr : p ≠ r) (big : 36 ≤ (face S p).card) :
    18 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set8 => (insert p A)ᶜ
  have sub : face S p ⊆ D ∪ D.image f := by
    intro B hb
    obtain ⟨b,n,i⟩ := mem_face.mp hb
    by_cases e : r ∈ B
    · have q : insert p (insert p B)ᶜ = Bᶜ := by
        ext k
        by_cases t : k = p <;> simp [t,n]
      have w : (insert p B)ᶜ ∈ D := by
        apply mem_face.mpr
        rw [q]
        exact ⟨mem_filter.mpr ⟨(g.sym _).mp i,by simp [e]⟩,by simp,
          mem_filter.mpr ⟨(g.sym _).mp b,by simp [e]⟩⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,w,by dsimp [f]; rw [q,compl_compl]⟩))
    exact mem_union.mpr (Or.inl (mem_face.mpr
      ⟨mem_filter.mpr ⟨b,e⟩,n,mem_filter.mpr ⟨i,by simp [e,pr.symm]⟩⟩))
  have h := big.trans ((card_le_card sub).trans (card_union_le _ _))
  have h' : (D.image f).card ≤ D.card := card_image_le
  change 18 ≤ D.card
  omega

open SplitThree SplitTriangle

/-- A chain attaining five values on four labels meets each cardinality. -/
lemma all_ranks {F : Fam} (h : ChainOn R F) (hr : R.card = 4) (hs : F.card = 5)
    (k : ℕ) (hk : k < 5) : ∃ U ∈ F, U.card = k := by
  have eq : F.image Finset.card = range 5 := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨A,m,rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (by have := card_le_card (h.1 A m); omega)
    · have inj : (F.image Finset.card).card = F.card := by
        apply card_image_of_injOn
        intro A a B b e
        rcases h.2 A a B b with l|l
        · exact eq_of_subset_of_card_le l e.ge
        · exact (eq_of_subset_of_card_le l e.le).symm
      simpa only [card_range,inj,hs] using (show (5 : ℕ) ≤ 5 from le_rfl)
  exact mem_image.mp (show k ∈ F.image Finset.card from eq.symm ▸ mem_range.mpr hk)

lemma two_steps {F : Fam} (h : ChainOn R F) (hr : R.card = 4) (hs : F.card = 5)
    (hd : {d} ∈ F) : ∃ u ∈ R, ∃ v ∈ R,
      d ≠ u ∧ d ≠ v ∧ u ≠ v ∧ {d,u} ∈ F ∧ {d,u,v} ∈ F := by
  obtain ⟨X,x,x2⟩ := all_ranks h hr hs 2 (by decide)
  obtain ⟨Y,y,y3⟩ := all_ranks h hr hs 3 (by decide)
  have sd : ({d} : Set8).card = 1 := card_singleton _
  have dx : {d} ⊆ X := (h.2 _ hd X x).resolve_right (fun m => by
    have := card_le_card m
    omega)
  have xy : X ⊆ Y := (h.2 X x Y y).resolve_right (fun m => by
    have := card_le_card m
    omega)
  obtain ⟨u,ux,nu⟩ := exists_mem_notMem_of_card_lt_card (show ({d} : Set8).card < X.card by omega)
  obtain ⟨v,vy,nv⟩ := exists_mem_notMem_of_card_lt_card (show X.card < Y.card by omega)
  have md : d ∈ X := dx (mem_singleton_self d)
  have du := ne_of_mem_of_not_mem (mem_singleton_self d) nu
  have dv := ne_of_mem_of_not_mem md nv
  have uv := ne_of_mem_of_not_mem ux nv
  have xeq : ({d,u} : Set8) = X :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,md,ux]) (by simp [x2,du])
  have yeq : ({d,u,v} : Set8) = Y :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,xy md,xy ux,vy])
      (by simp [y3,du,dv,uv])
  exact ⟨u,h.1 X x ux,v,h.1 Y y vy,du,dv,uv,xeq.symm ▸ x,yeq.symm ▸ y⟩

lemma from_cut (g : Good S) (h : Side (cut S r) U) : U ∈ S := by
  rcases h with h|h
  · exact (mem_filter.mp h).1
  exact (g.sym U).mpr (mem_filter.mp h).1

lemma distinct {u v w : Fin 8} (H : [p,a,b,c].Nodup)
    (O : ∀ i ∈ R, i ≠ p ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c)
    (hd : d ∈ R) (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
    (du : d ≠ u) (dv : d ≠ v) (uv : u ≠ v) (nw : w ∉ ({d,u,v} : Set8)) :
    [p,a,b,c,d,u,v,w].Nodup := by
  have dd := O d hd
  have uu := O u hu
  have vv := O v hv
  have ww := O w hw
  simp at H nw ⊢
  grind

def Seed (T : Fam) : Prop :=
  ∃ p a b c d u v w : Fin 8, [p,a,b,c,d,u,v,w].Nodup ∧
      {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T ∧
      {p,a,d} ∈ T ∧ {p,b,d} ∈ T ∧ {p,c,d} ∈ T ∧
      {a,d,u} ∈ T ∧ {p,a,d,u} ∈ T ∧ {a,d,u,v} ∈ T ∧ {p,a,d,u,v} ∈ T ∧
      ∃ i j : Fin 8, i ∈ ({u,v,w} : Finset (Fin 8)) ∧ j ∈ ({u,v,w} : Finset (Fin 8)) ∧
        i ≠ j ∧ {b,d,i} ∈ T ∧ {p,b,d,i} ∈ T ∧ {b,d,i,j} ∈ T ∧ {p,b,d,i,j} ∈ T

lemma from_chains (g : Good S) (t : Triangle (cut S r) R p a b c)
    (hr : R.card = 4) (hd : d ∈ R)
    (da : {d} ∈ caps (cut S r) R p a)
    (db : {d} ∈ caps (cut S r) R p b)
    (dc : {d} ∈ caps (cut S r) R p c)
    (a5 : (caps (cut S r) R p a).card = 5)
    (b5 : (caps (cut S r) R p b).card = 5) : Seed S := by
  obtain ⟨u,hu,v,hv,du,dv,uv,au,av⟩ := two_steps t.chain hr a5 da
  obtain ⟨i,hi,j,hj,di,dj,ij,bi,bj⟩ := two_steps t.rot.chain hr b5 db
  have z : ({d,u,v} : Set8).card = 3 := by simp [du,dv,uv]
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card (show ({d,u,v} : Set8).card < R.card by omega)
  have cover : R = {d,u,v,w} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hd,hu,hv,hw]
    · rw [hr]
      have ew : ({d,u,v,w} : Set8) = insert w {d,u,v} := by ext k; simp; tauto
      rw [ew,card_insert_of_notMem nw,z]
  have rest (k : Fin 8) (hk : k ∈ R) (dk : d ≠ k) : k ∈ ({u,v,w} : Set8) :=
    (mem_insert.mp (cover.subset hk)).resolve_left dk.symm
  exact ⟨p,a,b,c,d,u,v,w,distinct t.dist t.out hd hu hv hw du dv uv nw,
    from_cut g t.ab,from_cut g t.ac,from_cut g t.bc,
    from_cut g (mem_caps.mp da).2.2,from_cut g (mem_caps.mp db).2.2,from_cut g (mem_caps.mp dc).2.2,
    from_cut g (mem_caps.mp au).2.1,from_cut g (mem_caps.mp au).2.2,
    from_cut g (mem_caps.mp av).2.1,from_cut g (mem_caps.mp av).2.2,
    i,j,rest i hi di,rest j hj dj,ij,
    from_cut g (mem_caps.mp bi).2.1,from_cut g (mem_caps.mp bi).2.2,
    from_cut g (mem_caps.mp bj).2.1,from_cut g (mem_caps.mp bj).2.2⟩

lemma seed (T : Finset (Finset (Fin 8))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (hp : ∀ A : Finset (Fin 8), A.card ≤ 2 → A ∈ T)
    (sz : 120 ≤ T.card) :
    ∃ p a b c d u v w : Fin 8, [p,a,b,c,d,u,v,w].Nodup ∧
      {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T ∧
      {p,a,d} ∈ T ∧ {p,b,d} ∈ T ∧ {p,c,d} ∈ T ∧
      {a,d,u} ∈ T ∧ {p,a,d,u} ∈ T ∧ {a,d,u,v} ∈ T ∧ {p,a,d,u,v} ∈ T ∧
      ∃ i j : Fin 8, i ∈ ({u,v,w} : Finset (Fin 8)) ∧ j ∈ ({u,v,w} : Finset (Fin 8)) ∧
        i ≠ j ∧ {b,d,i} ∈ T ∧ {p,b,d,i} ∈ T ∧ {b,d,i,j} ∈ T ∧ {p,b,d,i,j} ∈ T := by
  have g : Good T := ⟨sym,ok⟩
  obtain ⟨p,a,b,c,h,ab,ac,bc⟩ := triangle g hp sz
  have pa : p ≠ a := by simp at h; tauto
  let R := ({p,a,b,c} : Set8)ᶜ
  have t : Triangle (cut T a) R p a b c :=
    ⟨cut_ok g a,h,by simp [R],cut_side g a ab,cut_side g a ac,cut_side g a bc⟩
  have hr : R.card = 4 := by
    have m : ({p,a,b,c} : Set8).card = 4 := by
      simp at h
      rw [card_insert_of_notMem (show p ∉ ({a,b,c} : Set8) by simp; grind),
          card_insert_of_notMem (show a ∉ ({b,c} : Set8) by simp; grind),
          card_insert_of_notMem (show b ∉ ({c} : Set8) by simp; grind),card_singleton]
    unfold R; rw [card_compl,m,Fintype.card_fin]
  obtain ⟨le,E⟩ := two_weakly_compatible_triangle_structure.1 (cut T a) p a b c a t.ok
    pa (fun _ z => (mem_filter.mp z).2) h t.ab t.ac t.bc
  have ge := half_cost_eq g pa (cost g sz p)
  obtain ⟨⟨d,hd,da,db,dc⟩,_,_,_,L⟩ := E (by omega)
  rcases L with ⟨a5,b5,_⟩|⟨b5,c5,_⟩|⟨c5,a5,_⟩
  · exact from_chains g t hr hd da db dc a5 b5
  · exact from_chains g t.rot hr hd db dc da b5 c5
  · exact from_chains g t.rot.rot hr hd dc da db c5 a5

end SplitEightSeed

theorem two_weakly_compatible_eight_seed (T : Finset (Finset (Fin 8))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (hp : ∀ A : Finset (Fin 8), A.card ≤ 2 → A ∈ T)
    (sz : 120 ≤ T.card) :
    ∃ p a b c d u v w : Fin 8, [p,a,b,c,d,u,v,w].Nodup ∧
      {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T ∧
      {p,a,d} ∈ T ∧ {p,b,d} ∈ T ∧ {p,c,d} ∈ T ∧
      {a,d,u} ∈ T ∧ {p,a,d,u} ∈ T ∧ {a,d,u,v} ∈ T ∧ {p,a,d,u,v} ∈ T ∧
      ∃ i j : Fin 8, i ∈ ({u,v,w} : Finset (Fin 8)) ∧ j ∈ ({u,v,w} : Finset (Fin 8)) ∧
        i ≠ j ∧ {b,d,i} ∈ T ∧ {p,b,d,i} ∈ T ∧ {b,d,i,j} ∈ T ∧ {p,b,d,i,j} ∈ T := by
  exact SplitEightSeed.seed T sym ok hp sz
