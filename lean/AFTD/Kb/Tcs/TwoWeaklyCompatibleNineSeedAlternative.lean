import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNineProjectionThreshold
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleStructure
import AFTD.Kb.Tcs.TwoWeaklyCompatibleRankIncidenceBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleLiftTreeSound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss

/-!
# two_weakly_compatible_nine_seed_alternative

Topic: combinatorics   Node: 6e512d0b6ccd

Provenance: helper lemma. OP-3554. Uses the six-label exclusion in arXiv:2612.01710 §2 and the deletion and incidence methods of the AFTD technique note 2026-12-13-op-2807-3. The weighted estimate reduces the complete classification to two finite searches. Experiments 92431 and 92439.

A complement-closed compatible family of 160 sides on nine labels containing all sets of size at most two either projects to at least 120 sides or contains the eighteen sides in a tight triangle seed.
-/

namespace SplitNineSeed
open Finset SplitPuncture SplitNineReduce SplitNineCost OP2807.Bridge

variable {S : Fam} {U R : Set9} {p a b c d r : Fin 9}

/-- A triangle in the graph of triples through p. -/
def Found (T : Fam) : Prop :=
  ∃ p a b c : Fin 9, [p,a,b,c].Nodup ∧
    {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T

lemma half_cost_eq (g : Good S) (pr : p ≠ r) (big : 42 ≤ (face S p).card) :
    21 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set9 => (insert p A)ᶜ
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
  change 21 ≤ D.card
  omega

open SplitThree SplitTriangle

/-- A chain attaining six values on five labels meets each cardinality. -/
lemma all_ranks {F : Fam} (h : ChainOn R F) (hr : R.card = 5) (hs : F.card = 6)
    (k : ℕ) (hk : k < 6) : ∃ U ∈ F, U.card = k := by
  have eq : F.image Finset.card = range 6 := by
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
      simpa only [card_range,inj,hs] using (show (6 : ℕ) ≤ 6 from le_rfl)
  exact mem_image.mp (show k ∈ F.image Finset.card from eq.symm ▸ mem_range.mpr hk)

lemma three_steps {F : Fam} (h : ChainOn R F) (hr : R.card = 5) (hs : F.card = 6)
    (hd : {d} ∈ F) : ∃ u ∈ R, ∃ v ∈ R, ∃ w ∈ R,
      d ≠ u ∧ d ≠ v ∧ d ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      {d,u} ∈ F ∧ {d,u,v} ∈ F ∧ {d,u,v,w} ∈ F := by
  obtain ⟨X,x,x2⟩ := all_ranks h hr hs 2 (by decide)
  obtain ⟨Y,y,y3⟩ := all_ranks h hr hs 3 (by decide)
  obtain ⟨Z,z,z4⟩ := all_ranks h hr hs 4 (by decide)
  have sd : ({d} : Set9).card = 1 := card_singleton _
  have dx : {d} ⊆ X := (h.2 _ hd X x).resolve_right (fun m => by
    have := card_le_card m
    omega)
  have xy : X ⊆ Y := (h.2 X x Y y).resolve_right (fun m => by
    have := card_le_card m
    omega)
  have yz : Y ⊆ Z := (h.2 Y y Z z).resolve_right (fun m => by
    have := card_le_card m
    omega)
  obtain ⟨u,ux,nu⟩ := exists_mem_notMem_of_card_lt_card (show ({d} : Set9).card < X.card by omega)
  obtain ⟨v,vy,nv⟩ := exists_mem_notMem_of_card_lt_card (show X.card < Y.card by omega)
  obtain ⟨w,wz,nw⟩ := exists_mem_notMem_of_card_lt_card (show Y.card < Z.card by omega)
  have md : d ∈ X := dx (mem_singleton_self d)
  have du := ne_of_mem_of_not_mem (mem_singleton_self d) nu
  have dv := ne_of_mem_of_not_mem md nv
  have uv := ne_of_mem_of_not_mem ux nv
  have dw := ne_of_mem_of_not_mem (xy md) nw
  have uw := ne_of_mem_of_not_mem (xy ux) nw
  have vw := ne_of_mem_of_not_mem vy nw
  have xeq : ({d,u} : Set9) = X :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,md,ux]) (by simp [x2,du])
  have yeq : ({d,u,v} : Set9) = Y :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,xy md,xy ux,vy])
      (by simp [y3,du,dv,uv])
  have zeq : ({d,u,v,w} : Set9) = Z :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,yz (xy md),yz (xy ux),yz vy,wz])
      (by simp [z4,du,dv,dw,uv,uw,vw])
  exact ⟨u,h.1 X x ux,v,h.1 Y y vy,w,h.1 Z z wz,du,dv,dw,uv,uw,vw,
    xeq.symm ▸ x,yeq.symm ▸ y,zeq.symm ▸ z⟩

lemma from_cut (g : Good S) (h : Side (cut S r) U) : U ∈ S := by
  rcases h with h|h
  · exact (mem_filter.mp h).1
  exact (g.sym U).mpr (mem_filter.mp h).1

set_option maxHeartbeats 1000000 in
lemma distinct {u v w z : Fin 9} (H : [p,a,b,c].Nodup)
    (O : ∀ i ∈ R, i ≠ p ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c)
    (hd : d ∈ R) (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
    (hz : z ∈ R) (du : d ≠ u) (dv : d ≠ v) (dw : d ≠ w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (nz : z ∉ ({d,u,v,w} : Set9)) :
    [p,a,b,c,d,u,v,w,z].Nodup := by
  have dd := O d hd
  have uu := O u hu
  have vv := O v hv
  have ww := O w hw
  have zz := O z hz
  simp at H nz ⊢
  grind

def Seed (T : Fam) : Prop :=
  ∃ p a b c d u v w z : Fin 9, [p,a,b,c,d,u,v,w,z].Nodup ∧
      {p,a,b} ∈ T ∧ {p,a,c} ∈ T ∧ {p,b,c} ∈ T ∧
      {p,a,d} ∈ T ∧ {p,b,d} ∈ T ∧ {p,c,d} ∈ T ∧
      {a,d,u} ∈ T ∧ {p,a,d,u} ∈ T ∧ {a,d,u,v} ∈ T ∧ {p,a,d,u,v} ∈ T ∧
      {a,d,u,v,w} ∈ T ∧ {p,a,d,u,v,w} ∈ T ∧
      ∃ i j k : Fin 9, i ∈ ({u,v,w,z} : Set9) ∧ j ∈ ({u,v,w,z} : Set9) ∧
        k ∈ ({u,v,w,z} : Set9) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        {b,d,i} ∈ T ∧ {p,b,d,i} ∈ T ∧ {b,d,i,j} ∈ T ∧ {p,b,d,i,j} ∈ T ∧
        {b,d,i,j,k} ∈ T ∧ {p,b,d,i,j,k} ∈ T

set_option maxHeartbeats 1000000 in
lemma from_chains (g : Good S) (t : Triangle (cut S r) R p a b c)
    (hr : R.card = 5) (hd : d ∈ R)
    (da : {d} ∈ caps (cut S r) R p a)
    (db : {d} ∈ caps (cut S r) R p b)
    (dc : {d} ∈ caps (cut S r) R p c)
    (a6 : (caps (cut S r) R p a).card = 6)
    (b6 : (caps (cut S r) R p b).card = 6) : Seed S := by
  obtain ⟨u,hu,v,hv,w,hw,du,dv,dw,uv,uw,vw,au,av,aw⟩ := three_steps t.chain hr a6 da
  obtain ⟨i,hi,j,hj,k,hk,di,dj,dk,ij,ik,jk,bi,bj,bk⟩ := three_steps t.rot.chain hr b6 db
  have q : ({d,u,v,w} : Set9).card = 4 := by simp [du,dv,dw,uv,uw,vw]
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({d,u,v,w} : Set9).card < R.card by omega)
  have cover : R = {d,u,v,w,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hd,hu,hv,hw,hz]
    · rw [hr]
      have ez : ({d,u,v,w,z} : Set9) = insert z {d,u,v,w} := by ext t; simp; tauto
      rw [ez,card_insert_of_notMem nz,q]
  have rest (l : Fin 9) (hl : l ∈ R) (dl : d ≠ l) : l ∈ ({u,v,w,z} : Set9) :=
    (mem_insert.mp (cover.subset hl)).resolve_left dl.symm
  exact ⟨p,a,b,c,d,u,v,w,z,distinct t.dist t.out hd hu hv hw hz du dv dw uv uw vw nz,
    from_cut g t.ab,from_cut g t.ac,from_cut g t.bc,
    from_cut g (mem_caps.mp da).2.2,from_cut g (mem_caps.mp db).2.2,from_cut g (mem_caps.mp dc).2.2,
    from_cut g (mem_caps.mp au).2.1,from_cut g (mem_caps.mp au).2.2,
    from_cut g (mem_caps.mp av).2.1,from_cut g (mem_caps.mp av).2.2,
    from_cut g (mem_caps.mp aw).2.1,from_cut g (mem_caps.mp aw).2.2,
    i,j,k,rest i hi di,rest j hj dj,rest k hk dk,ij,ik,jk,
    from_cut g (mem_caps.mp bi).2.1,from_cut g (mem_caps.mp bi).2.2,
    from_cut g (mem_caps.mp bj).2.1,from_cut g (mem_caps.mp bj).2.2,
    from_cut g (mem_caps.mp bk).2.1,from_cut g (mem_caps.mp bk).2.2⟩

lemma seed (T : Finset (Finset (Fin 9))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (nf : Found T) (cost : ∀ x, 42 ≤ (SplitPuncture.face T x).card) : Seed T := by
  have g : Good T := ⟨sym,ok⟩
  obtain ⟨p,a,b,c,h,ab,ac,bc⟩ := nf
  have pa : p ≠ a := by simp at h; tauto
  let R := ({p,a,b,c} : Set9)ᶜ
  have t : Triangle (cut T a) R p a b c :=
    ⟨cut_ok g a,h,by simp [R],cut_side g a ab,cut_side g a ac,cut_side g a bc⟩
  have hr : R.card = 5 := by
    have m : ({p,a,b,c} : Set9).card = 4 := by
      simp at h
      rw [card_insert_of_notMem (show p ∉ ({a,b,c} : Set9) by simp; grind),
          card_insert_of_notMem (show a ∉ ({b,c} : Set9) by simp; grind),
          card_insert_of_notMem (show b ∉ ({c} : Set9) by simp; grind),card_singleton]
    unfold R; rw [card_compl,m,Fintype.card_fin]
  obtain ⟨le,E⟩ := two_weakly_compatible_triangle_structure.1 (cut T a) p a b c a t.ok
    pa (fun _ z => (mem_filter.mp z).2) h t.ab t.ac t.bc
  have ge := half_cost_eq g pa (cost p)
  obtain ⟨⟨d,hd,da,db,dc⟩,_,_,_,L⟩ := E (by omega)
  rcases L with ⟨a6,b6,_⟩|⟨b6,c6,_⟩|⟨c6,a6,_⟩
  · exact from_chains g t hr hd da db dc a6 b6
  · exact from_chains g t.rot hr hd db dc da b6 c6
  · exact from_chains g t.rot.rot hr hd dc da db c6 a6

end SplitNineSeed

namespace SplitNineSeed
open Finset SplitPuncture SplitNineReduce SplitNineCost
variable {S : Fam} {U : Set9} {p r : Fin 9}

set_option maxHeartbeats 1000000 in
lemma child_of_no_triangle (nf : ¬ Found S) (n : U.card = 4) :
    (child S U).card ≤ 2 := by
  by_contra! m
  obtain ⟨a,b,c,u,v,w,ab,ac,bc⟩ := two_lt_card_iff.mp m
  obtain ⟨ha,ua⟩ := mem_child.mp u
  obtain ⟨hb,ub⟩ := mem_child.mp v
  obtain ⟨hc,uc⟩ := mem_child.mp w
  have e : ({a,b,c} : Set9).card = 3 := by simp [ab,ac,bc]
  obtain ⟨p,hp,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Set9).card < U.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have eq : ({p,a,b,c} : Set9) = U :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,ha,hb,hc])
      (by rw [n,card_insert_of_notMem (by simp [nt]),e])
  have qa : ({p,a,b} : Set9) = U.erase c := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qb : ({p,a,c} : Set9) = U.erase b := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  have qc : ({p,b,c} : Set9) = U.erase a := by
    rw [← eq]; ext x; simp only [mem_insert,mem_singleton,mem_erase]; grind
  exact nf ⟨p,a,b,c,by simp [nt,ab,ac,bc],qa.symm ▸ uc,qb.symm ▸ ub,qc.symm ▸ ua⟩

lemma edges_of_no_triangle (nf : ¬ Found S) :
    e S 3 ≤ 2 * (rank S 4).card := by
  rw [SplitNineCost.reverse]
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

lemma impossible_free (hc : ∀ U, U ∈ S ↔ Uᶜ ∈ S)
    (loss : ∀ x, 42 ≤ (SplitPuncture.face S x).card)
    (hp : ∀ U : Finset (Fin 9), U.card ≤ 2 → U ∈ S) (sz : S.card = 160)
    (e1 : e S 3 ≤ 3*(rank S 3).card) (e2 : e S 3 ≤ 2*(rank S 4).card)
    (e3 : 2 * e S 4 ≤ 5*(rank S 4).card) : False := by
  have r₀ : (rank S 0).card = 1 := (small_full hp (by decide : 0 ≤ 2)).trans (by decide)
  have r₁ : (rank S 1).card = 9 := (small_full hp (by decide : 1 ≤ 2)).trans (by decide)
  have r₂ : (rank S 2).card = 36 := (small_full hp (by decide : 2 ≤ 2)).trans (by decide)
  have sizes : (rank S 3).card + (rank S 4).card = 34 := by
    have h : ∑ k ∈ range 10, (rank S k).card = S.card := by
      have q := sum_card_fiberwise_eq_card_filter S (range 10) Finset.card
      rw [all_sizes S] at q
      exact q
    rw [ten,pair_rank (k := 9) (l := 0) hc rfl,pair_rank (k := 8) (l := 1) hc rfl,
      pair_rank (k := 7) (l := 2) hc rfl,pair_rank (k := 6) (l := 3) hc rfl,
      pair_rank (k := 5) (l := 4) hc rfl,r₀,r₁,r₂,sz] at h
    omega
  have edges : 216 ≤ 6*(rank S 3).card + 2*e S 3 + e S 4 := by
    have z : 378 ≤ ∑ x : Fin 9, (face S x).card := by
      calc
        378 = ∑ _x : Fin 9, (42 : ℕ) := by simp
        _ ≤ _ := sum_le_sum (fun x _ => loss x)
    rw [count_edges,ten,top_zero,pair_edges (k := 8) (l := 0) hc rfl,
      pair_edges (k := 7) (l := 1) hc rfl,pair_edges (k := 6) (l := 2) hc rfl,
      pair_edges (k := 5) (l := 3) hc rfl] at z
    have a : e S 0 ≤ 1 * (rank S 1).card := lower_bound S 0
    have b : e S 1 ≤ 2 * (rank S 2).card := lower_bound S 1
    have c : e S 2 ≤ 3 * (rank S 3).card := lower_bound S 2
    omega
  have large : 24 ≤ (rank S 4).card := by omega
  have small : (rank S 4).card ≤ 20 := by omega
  omega

lemma half_odd (g : Good S) (pr : p ≠ r) (big : 41 ≤ (face S p).card) :
    21 ≤ (face (cut S r) p).card := by
  let D := face (cut S r) p
  let f := fun A : Set9 => (insert p A)ᶜ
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
  change 21 ≤ D.card
  omega

/-- Every insertion has a reflected insertion with the opposite root bit. -/
lemma raise_cost (g : Good S) (p : Fin 9) (big : 41 ≤ (face S p).card) :
    42 ≤ (face S p).card := by
  obtain ⟨r,hr⟩ := exists_ne p
  let D := face (cut S r) p
  let f := fun A : Set9 => (insert p A)ᶜ
  have inv (A : Set9) (m : A ∈ D) : f (f A) = A := by
    have h := (mem_face.mp m).2.1
    ext i
    by_cases t : i = p <;> simp [f,t,h]
  have fi : (D.image f).card = D.card := by
    apply card_image_of_injOn
    intro A a B b eq
    exact (inv A a).symm.trans ((congrArg f eq).trans (inv B b))
  have d : Disjoint D (D.image f) := by
    refine disjoint_left.mpr ?_
    intro B b m
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp (mem_face.mp b).1).2
      (mem_compl.mpr (fun h => (mem_insert.mp h).elim hr (mem_filter.mp (mem_face.mp a).1).2))
  have sub : D ∪ D.image f ⊆ face S p := by
    intro B hb
    rcases mem_union.mp hb with b|b
    · obtain ⟨a,n,i⟩ := mem_face.mp b
      exact mem_face.mpr ⟨(mem_filter.mp a).1,n,(mem_filter.mp i).1⟩
    obtain ⟨A,a,rfl⟩ := mem_image.mp b
    obtain ⟨c,t,i⟩ := mem_face.mp a
    have q : insert p (f A) = Aᶜ := by
      ext k
      by_cases u : k = p <;> simp [f,u,t]
    apply mem_face.mpr
    rw [q]
    exact ⟨(g.sym _).mp (mem_filter.mp i).1,by simp [f],(g.sym _).mp (mem_filter.mp c).1⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint d,fi] at h
  have sh : 21 ≤ D.card := half_odd g hr.symm big
  omega


lemma force (g : Good S) (hp : ∀ A : Set9, A.card ≤ 2 → A ∈ S) (sz : S.card = 160) :
    (∃ x : Fin 9, 120 ≤ (del S x).card) ∨ Seed S := by
  by_cases h : ∃ x : Fin 9, 120 ≤ (del S x).card
  · exact Or.inl h
  have cost (x : Fin 9) : 42 ≤ (face S x).card := by
    apply raise_cost g
    have small : ¬120 ≤ (del S x).card := fun q => h ⟨x,q⟩
    have eq := SplitPuncture.partition S x
    omega
  apply Or.inr
  refine seed _ g.sym g.ok ?_ cost
  by_contra nf
  apply impossible_free g.sym cost hp sz (e₁ g) (edges_of_no_triangle nf)
  have b : 4 * e S 4 ≤ 6 * (rank S 4).card + 4 * (rank S 5).card :=
    two_weakly_compatible_rank_incidence_bound (r := 4) S g.sym g.ok (by decide) (by decide)
  rw [pair_rank (k := 5) (l := 4) g.sym rfl] at b
  omega
end SplitNineSeed

namespace SplitNineCatalog
open Finset SplitLiftTest SplitTransport
set_option maxRecDepth 8500
set_option maxHeartbeats 6000000
def families : Fin 7 → List (SideSet 9) :=
  ![[{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,3,4,5},{0,2,3,4,5},{0,1,2,3,4,5},{0,1,2,3,4,6},{1,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,3,4,5,6},{2,5,7},{2,4,5,7},{0,2,4,5,7},{0,2,3,4,5,7},{2,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,4,5,6,7},{0,1,4,5,6,7},{2,4,5,6,7},{0,2,4,5,6,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{0,2,3,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{2,3,7},{0,2,3,7},{0,1,2,4,7},{0,2,3,4,7},{0,1,2,3,4,7},{2,5,7},{2,4,5,7},{0,2,4,5,7},{0,1,2,4,5,7},{0,2,3,4,5,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{0,2,3,4,5},{0,1,2,3,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{2,3,7},{0,2,3,7},{0,1,2,4,7},{0,2,3,4,7},{2,5,7},{2,4,5,7},{0,2,4,5,7},{0,1,2,4,5,7},{0,2,3,4,5,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{0,2,3,4,5},{0,1,2,3,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{2,3,7},{0,2,3,7},{0,1,2,4,7},{0,2,3,4,7},{0,1,2,3,4,7},{2,5,7},{2,4,5,7},{0,2,4,5,7},{0,2,3,4,5,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{0,2,3,4,5},{0,1,2,3,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{2,3,7},{0,2,3,7},{0,1,2,4,7},{0,2,3,4,7},{0,1,2,3,4,7},{2,5,7},{2,4,5,7},{0,2,4,5,7},{0,1,2,4,5,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{3,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{1,6,7},{3,6,7},{1,3,6,7},{0,1,3,6,7},{0,1,3,4,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,4,5,6,7},{0,1,4,5,6,7}],
    [{0,1,2},{0,1,3},{0,2,3},{0,1,4},{0,2,4},{0,1,2,4},{0,3,4},{0,1,3,4},{0,2,3,4},{0,1,2,3,4},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{0,1,2,4,5},{1,3,6},{0,1,3,6},{0,1,3,4,6},{0,1,2,3,4,6},{1,5,6},{3,5,6},{1,4,5,6},{0,1,4,5,6},{0,1,2,4,5,6},{0,1,3,4,5,6},{1,6,7},{3,6,7},{1,3,6,7},{0,1,3,6,7},{0,1,3,4,6,7},{5,6,7},{1,5,6,7},{1,4,5,6,7},{0,1,4,5,6,7}]]

def core (c : Fin 7) := (families c).toFinset
def full (c : Fin 7) := sides (small 9 ∪ core c)
def Contains (T : Family 9) :=
  ∃ (c : Fin 7) (f : Fin 9 → Fin 9), Function.Injective f ∧ ∀ A ∈ core c, A.image f ∈ T
def TypeOf (T : Family 9) :=
  ∃ (c : Fin 7) (f : Fin 9 → Fin 9), Function.Injective f ∧
    ∀ A : SideSet 9, A ∈ full c ↔ A.image f ∈ T
def Models (tab : ℕ → SideSet 9) (width : ℕ)
    (data : List (ℕ × Fin 7 × (Fin 9 → Fin 9))) :=
  ∀ w ∈ data, (∀ i j, w.2.2 i = w.2.2 j → i = j) ∧
    ∀ A ∈ core w.2.1, A.image w.2.2 ∈ sides ((slots width w.1).image tab)
lemma extract {F : Family 9} (sym : ∀ A, A ∈ F ↔ Aᶜ ∈ F)
    {tab : ℕ → SideSet 9} {width : ℕ}
    {data : List (ℕ × Fin 7 × (Fin 9 → Fin 9))}
    (m : Models tab width data)
    (win : ∃ a ∈ data.map Prod.fst, live tab width F = slots width a) : Contains F := by
  obtain ⟨a,ha,h⟩ := win
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  obtain ⟨inj,cov⟩ := m w hw
  have sub : (slots width w.1).image tab ⊆ F := by
    rw [← h]
    intro A b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    exact (mem_filter.mp hi).2
  refine ⟨w.2.1,w.2.2,fun _ _ e => inj _ _ e,?_⟩
  intro A hA
  rcases mem_sides.mp (cov A hA) with u|u
  · exact sub u
  exact (sym _).mpr (sub u)

lemma transport {T : Family 9} {e : Fin 9 → Fin 9} (h : Function.Injective e)
    (u : Contains (pull T e)) : Contains T := by
  obtain ⟨c,f,g,t⟩ := u
  refine ⟨c,e ∘ f,h.comp g,?_⟩
  intro A m
  rw [image_comp]
  exact (mem_pull h _).mp (t A m)

lemma full_count : ∀ c : Fin 7, (full c).card = 160 := by decide +kernel
lemma finish {T : Family 9} (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (sm : ∀ A : SideSet 9, A.card ≤ 2 → A ∈ T) (sz : T.card = 160)
    (u : Contains T) : TypeOf T := by
  obtain ⟨c,f,h,sub⟩ := u
  have s : small 9 ∪ core c ⊆ pull T f := by
    intro A a
    apply (mem_pull h _).mpr
    rcases mem_union.mp a with b|b
    · exact sm _ (card_image_le.trans (mem_filter.mp b).2)
    exact sub A b
  have v : full c ⊆ pull T f := by
    intro A a
    rcases mem_sides.mp a with b|b
    · exact s b
    exact (SplitTransport.symm sym f _).mpr (s b)
  have eq : full c = pull T f :=
    eq_of_subset_of_card_le v (by rw [size T h,sz,full_count])
  refine ⟨c,f,h,?_⟩
  intro A
  rw [eq,mem_pull h]
end SplitNineCatalog

theorem two_weakly_compatible_nine_seed_alternative
    (T : Finset (Finset (Fin 9))) (sym : ∀ A, A ∈ T ↔ Aᶜ ∈ T)
    (ok : split_sides_two_weakly_compatible T)
    (hp : ∀ A : Finset (Fin 9), A.card ≤ 2 → A ∈ T) (sz : T.card = 160) :
    (∃ x : Fin 9, 120 ≤ (SplitPuncture.del T x).card) ∨ SplitNineSeed.Seed T := by
  exact SplitNineSeed.force ⟨sym,ok⟩ hp sz
