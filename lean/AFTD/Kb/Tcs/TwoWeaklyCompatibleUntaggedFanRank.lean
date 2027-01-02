import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_untagged_fan_rank

Topic: combinatorics   Node: b48959f5a4b5

Provenance: helper lemma. OP-3554. Experiments 101564 and 101571 on the untagged rows led to this bound. Uses the endpoint chains of AFTD OP-2807 and the forbidden configuration of arXiv:2612.01710, section 2.

Let S be a 2-weakly compatible split system on n labels. A set is represented when it or its complement belongs to S. Let P be a set of three tags disjoint from A with at least two labels in A, and assume that A augmented by each single tag is represented. Take a represented side V disjoint from A and P. Let U be a subset of V. Suppose for each tag t in P, each pair of different points x,y of U can be separated by a represented side containing all of A and meeting P exactly at t. Then U has at most five points.
-/

set_option maxHeartbeats 2400000
namespace SplitStrict
open Finset OP2807.Bridge
variable {n : ℕ} {U : Finset (Fin n)} {f g h : Fin n → ℕ}

def Clash (U : Finset (Fin n)) (f g h : Fin n → ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, y ≠ z →
    f x < f y → f x < f z → g x < g y → g x < g z → h y < h x → h z < h x → False

structure Laws (U : Finset (Fin n)) (f g h : Fin n → ℕ) : Prop where
  fi : Set.InjOn f (U : Set (Fin n))
  gi : Set.InjOn g (U : Set (Fin n))
  hi : Set.InjOn h (U : Set (Fin n))
  stop : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y →
    f x < f z → g x < g z → h x < h z → f y < f z → g y < g z → h y < h z → False
  fg : Clash U f g h
  gh : Clash U g h f
  hf : Clash U h f g
end SplitStrict
namespace SplitStrict
open Finset OP2807.Bridge
variable {n : ℕ} {U V : Finset (Fin n)} {f g h : Fin n → ℕ} {x y z w : Fin n}

private def Before (f g h : Fin n → ℕ) (x y : Fin n) :=
  f x < f y ∧ g x < g y ∧ h x < h y

private lemma Before.rot (e : Before f g h x y) : Before g h f x y :=
  ⟨e.2.1,e.2.2,e.1⟩

private lemma Laws.rot (t : Laws U f g h) : Laws U g h f := by
  refine ⟨t.gi,t.hi,t.fi,?_,t.gh,t.hf,t.fg⟩
  intro a ha b hb c hc ab g₁ h₁ f₁ g₂ h₂ f₂
  exact t.stop a ha b hb c hc ab f₁ g₁ h₁ f₂ g₂ h₂

-- A unanimous predecessor cannot be preceded in two orders.
private lemma Laws.shield (t : Laws U f g h) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (yz : Before f g h y z) (fx : f x < f y) (gx : g x < g y) : False := by
  have fz := fx.trans yz.1
  have gz := gx.trans yz.2.1
  have zx : h z < h x := by
    rcases lt_trichotomy (h z) (h x) with a|a|a
    · exact a
    · exact (fz.ne (congrArg f (t.hi hz hx a).symm)).elim
    exact (t.stop x hx y hy z hz xy fz gz a yz.1 yz.2.1 yz.2.2).elim
  have ne : y ≠ z := fun e => yz.1.ne (congrArg f e)
  exact t.fg x hx y hy z hz ne fx fz gx gz (yz.2.2.trans zx) zx

private lemma Laws.source (t : Laws U f g h) (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hw : w ∈ U) (xy : Before f g h x y) (zw : Before f g h z w) :
    x = z := by
  by_contra ne
  have df : f x ≠ f z := fun e => ne (t.fi hx hz e)
  have dg : g x ≠ g z := fun e => ne (t.gi hx hz e)
  have dh : h x ≠ h z := fun e => ne (t.hi hx hz e)
  have fg := t.shield hx hz hw ne zw
  have gh := t.rot.shield hx hz hw ne zw.rot
  have hf := t.rot.rot.shield hx hz hw ne zw.rot.rot
  have fg' := t.shield hz hx hy (Ne.symm ne) xy
  have gh' := t.rot.shield hz hx hy (Ne.symm ne) xy.rot
  have hf' := t.rot.rot.shield hz hx hy (Ne.symm ne) xy.rot.rot
  rcases lt_or_gt_of_ne df with a|a <;> rcases lt_or_gt_of_ne dg with b|b
  · exact fg a b
  · rcases lt_or_gt_of_ne dh with c|c
    · exact hf c a
    exact gh' b c
  · rcases lt_or_gt_of_ne dh with c|c
    · exact gh b c
    exact hf' c a
  exact fg' a b

private lemma Laws.double_first (t : Laws U f g h) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (yz : y ≠ z) (xy : ¬Before f g h x y) (xz : ¬Before f g h x z)
    (fy : f x < f y) (fz : f x < f z) (gy : g x < g y) (gz : g x < g z) : False := by
  have yh : h y < h x :=
    lt_of_le_of_ne (le_of_not_gt fun e => xy ⟨fy,gy,e⟩)
      (fun e => fy.ne (congrArg f (t.hi hy hx e).symm))
  have zh : h z < h x :=
    lt_of_le_of_ne (le_of_not_gt fun e => xz ⟨fz,gz,e⟩)
      (fun e => fz.ne (congrArg f (t.hi hz hx e).symm))
  exact t.fg x hx y hy z hz yz fy fz gy gz yh zh

/-- With no unanimous comparison the three first points of every
triple must be distinct. -/
private lemma Laws.four_bound (t : Laws U f g h) (sub : V ⊆ U)
    (none : ∀ x ∈ V, ∀ y ∈ V, ¬Before f g h x y) : V.card ≤ 4 := by
  by_contra! big
  obtain ⟨a,ha,ma⟩ := exists_min_image V f (card_pos.mp (by omega))
  have sa := card_erase_of_mem ha
  obtain ⟨b,hb,mb⟩ := exists_min_image (V.erase a) f (card_pos.mp (by omega))
  have sb := card_erase_of_mem hb
  obtain ⟨ba,bv⟩ := mem_erase.mp hb
  let W := (V.erase a).erase b
  have info {z : Fin n} (hz : z ∈ W) : z ∈ V ∧ f a < f z ∧ f b < f z := by
    obtain ⟨zb,za'⟩ := mem_erase.mp hz
    obtain ⟨za,zv⟩ := mem_erase.mp za'
    exact ⟨zv,lt_of_le_of_ne (ma z zv) (fun e => za (t.fi (sub ha) (sub zv) e).symm),
      lt_of_le_of_ne (mb z za') (fun e => zb (t.fi (sub bv) (sub zv) e).symm)⟩
  have ab := lt_of_le_of_ne (ma b bv) (fun e => ba (t.fi (sub ha) (sub bv) e).symm)
  let G := W.filter fun z => g b < g z
  let H := W.filter fun z => h b < h z
  have cover : W ⊆ G ∪ H := by
    intro z hz
    obtain ⟨zv,az,bz⟩ := info hz
    have bz' : b ≠ z := fun e => bz.ne (congrArg f e)
    by_cases gg : g b < g z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,gg⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hz,?_⟩)
    by_contra hh
    have zg := lt_of_le_of_ne (le_of_not_gt gg) (fun e => bz' (t.gi (sub zv) (sub bv) e).symm)
    have zh := lt_of_le_of_ne (le_of_not_gt hh) (fun e => bz' (t.hi (sub zv) (sub bv) e).symm)
    have ga : g z < g a := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) (fun e => az.ne
        (congrArg f (t.gi (sub zv) (sub ha) e).symm))
      intro ag
      exact t.double_first (sub ha) (sub bv) (sub zv) bz' (none a ha b bv)
        (none a ha z zv) ab az (ag.trans zg) ag
    have ha' : h z < h a := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) (fun e => az.ne
        (congrArg f (t.hi (sub zv) (sub ha) e).symm))
      intro ah
      exact t.rot.rot.double_first (sub ha) (sub bv) (sub zv) bz'
        (fun e => none a ha b bv e.rot) (fun e => none a ha z zv e.rot)
        (ah.trans zh) ah ab az
    exact t.gh z (sub zv) a (sub ha) b (sub bv) ba.symm ga zg ha' zh az bz
  have sg : G.card ≤ 1 := by
    by_contra! many
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp many
    obtain ⟨uw,gu⟩ := mem_filter.mp hu
    obtain ⟨vw,gv⟩ := mem_filter.mp hv
    obtain ⟨uV,_,bu⟩ := info uw
    obtain ⟨vV,_,bv'⟩ := info vw
    exact t.double_first (sub bv) (sub uV) (sub vV) uv (none b bv u uV)
      (none b bv v vV) bu bv' gu gv
  have sh : H.card ≤ 1 := by
    by_contra! many
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp many
    obtain ⟨uw,hu'⟩ := mem_filter.mp hu
    obtain ⟨vw,hv'⟩ := mem_filter.mp hv
    obtain ⟨uV,_,bu⟩ := info uw
    obtain ⟨vV,_,bv'⟩ := info vw
    exact t.rot.rot.double_first (sub bv) (sub uV) (sub vV) uv
      (fun e => none b bv u uV e.rot) (fun e => none b bv v vV e.rot)
      hu' hv' bu bv'
  have le := (card_le_card cover).trans (card_union_le G H)
  change W.card = (V.erase a).card - 1 at sb
  omega

lemma Laws.bound (t : Laws U f g h) : U.card ≤ 5 := by
  by_cases e : ∃ x ∈ U, ∃ y ∈ U, Before f g h x y
  · obtain ⟨x,hx,y,hy,xy⟩ := e
    have sub := erase_subset x U
    have le : (U.erase x).card ≤ 4 := by
      apply t.four_bound sub
      intro z hz w hw zw
      exact (mem_erase.mp hz).1 (t.source hx hy (sub hz) (sub hw) xy zw).symm
    rw [card_erase_of_mem hx] at le
    omega
  have le := t.four_bound (Subset.refl U)
    (fun x hx y hy xy => e ⟨x,hx,y,hy,xy⟩)
  omega

end SplitStrict
namespace SplitStrict
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V W B C D : Finset (Fin n)}
  {t p q r x y z w : Fin n}

structure Cut (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (t : Fin n)
    (B : Finset (Fin n)) : Prop where
  side : Side S B
  sub : A ⊆ B
  tag : B ∩ P = {t}

structure Setting (S : Finset (Finset (Fin n))) (A P U V : Finset (Fin n)) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  large : 2 ≤ A.card
  side : Side S V
  avoid : V ⊆ (A ∪ P)ᶜ
  uv : U ⊆ V
  split : ∀ t ∈ P, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ B, Cut S A P t B ∧ (x ∈ B ↔ y ∉ B)

open scoped Classical in
noncomputable def past (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (t x : Fin n) :=
  univ.filter fun B => Cut S A P t B ∧ x ∉ B

noncomputable def rank (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (t x : Fin n) :=
  (past S A P t x).card

lemma Cut.at_tag (b : Cut S A P t B) (hp : p ∈ P) : p ∈ B ↔ p = t := by
  rw [← mem_singleton,← b.tag,mem_inter,and_iff_left hp]

lemma Setting.nest (m : Setting S A P U V) (b : Cut S A P t B) (c : Cut S A P t C) :
    B ⊆ C ∨ C ⊆ B := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp m.large
  have many : 1 < (P \ B).card := by
    have g := card_sdiff_add_card_inter P B
    rw [inter_comm,b.tag,card_singleton,m.fan.1] at g
    omega
  have imp {Y Z : Finset (Fin n)} (s : A ⊆ Z) (le : Y ∩ Aᶜ ⊆ Z ∩ Aᶜ) : Y ⊆ Z := by
    intro a ha
    by_cases v : a ∈ A
    · exact s v
    exact (mem_inter.mp (le (mem_inter.mpr ⟨ha,mem_compl.mpr v⟩))).1
  exact (m.fan.chain m.ok b.side c.side (b.tag.trans c.tag.symm) many
    (mem_inter.mpr ⟨b.sub hi,hi⟩) (c.sub hi) (mem_inter.mpr ⟨b.sub hj,hj⟩) (c.sub hj) ne).imp
    (imp c.sub) (imp b.sub)

lemma Setting.earlier (m : Setting S A P U V) (b : Cut S A P t B)
    (xb : x ∈ B) (yb : y ∉ B) : rank S A P t x < rank S A P t y := by
  classical
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro W hw
    obtain ⟨a,w,h⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨a,w,?_⟩
    rcases m.nest b w with l|l
    · exact (h (l xb)).elim
    exact fun yW => yb (l yW)
  intro s
  exact (mem_filter.mp (s (show B ∈ past S A P t y from
    mem_filter.mpr ⟨mem_univ _,b,yb⟩))).2.2 xb

lemma Setting.strict (m : Setting S A P U V) (ht : t ∈ P) :
    Set.InjOn (rank S A P t) (U : Set (Fin n)) := by
  intro x hx y hy eq
  by_contra ne
  obtain ⟨B,b,h⟩ := m.split t ht x hx y hy ne
  by_cases xB : x ∈ B
  · exact (m.earlier b xB (h.mp xB)).ne eq
  exact (m.earlier b (show y ∈ B by by_contra yB; exact xB (h.mpr yB)) xB).ne eq.symm

lemma cross (lt : rank S A P t x < rank S A P t y) :
    ∃ B, Cut S A P t B ∧ x ∈ B ∧ y ∉ B := by
  classical
  by_contra! bad
  apply lt.not_ge
  apply card_le_card
  intro B h
  obtain ⟨a,b,yb⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,b,fun xb => yb (bad B b xb)⟩

lemma Setting.late (m : Setting S A P U V)
    (u : rank S A P t x < rank S A P t z) (v : rank S A P t y < rank S A P t z) :
    ∃ B, Cut S A P t B ∧ x ∈ B ∧ y ∈ B ∧ z ∉ B := by
  obtain ⟨B,b,xB,zB⟩ := cross u
  obtain ⟨C,c,yC,zC⟩ := cross v
  rcases m.nest b c with h|h
  · exact ⟨C,c,h xB,yC,zC⟩
  exact ⟨B,b,xB,h yC,zB⟩

lemma Setting.early (m : Setting S A P U V)
    (u : rank S A P t x < rank S A P t y) (v : rank S A P t x < rank S A P t z) :
    ∃ B, Cut S A P t B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B := by
  obtain ⟨B,b,xB,yB⟩ := cross u
  obtain ⟨C,c,xC,zC⟩ := cross v
  rcases m.nest b c with h|h
  · exact ⟨B,b,xB,yB,fun g => zC (h g)⟩
  exact ⟨C,c,xC,fun g => yB (h g),zC⟩

lemma Setting.off (m : Setting S A P U V) (ht : t ∈ P) : t ∉ V :=
  fun g => mem_compl.mp (m.avoid g) (mem_union_right _ ht)
end SplitStrict
namespace SplitStrict
open Finset OP2807.Bridge
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P U V : Finset (Fin n)}
  {p q r : Fin n}

lemma Setting.clash (m : Setting S A P U V) (hp : p ∈ P) (hq : q ∈ P) (_hr : r ∈ P)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    Clash U (rank S A P p) (rank S A P q) (rank S A P r) := by
  intro x hx y hy z hz yz a b c d e f
  obtain ⟨B,v,xB,yB,zB⟩ := m.early a b
  obtain ⟨C,u,xC,yC,zC⟩ := m.early c d
  obtain ⟨D,l,yD,zD,xD⟩ := m.late e f
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) m.large)
  have out {x : Fin n} {W : Finset (Fin n)} (h : x ∈ W) : x ∉ Wᶜ := fun g => mem_compl.mp g h
  exact four m.ok yz m.side u.side.flip v.side.flip l.side
    (m.uv hy) (mem_compl.mpr yC) (mem_compl.mpr yB) yD
    (m.uv hz) (mem_compl.mpr zC) (mem_compl.mpr zB) zD
    (m.uv hx) (out xC) (out xB) xD
    (m.off hp) (mem_compl.mpr fun h => pq ((u.at_tag hp).mp h)) (out ((v.at_tag hp).mpr rfl))
      (fun h => pr ((l.at_tag hp).mp h))
    (m.off hq) (out ((u.at_tag hq).mpr rfl)) (mem_compl.mpr fun h => pq ((v.at_tag hq).mp h).symm)
      (fun h => qr ((l.at_tag hq).mp h))
    (fun h => mem_compl.mp (m.avoid h) (mem_union_left _ hw))
      (out (u.sub hw)) (out (v.sub hw)) (l.sub hw)

lemma Setting.bound (m : Setting S A P U V) : U.card ≤ 5 := by
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := card_eq_three.mp m.fan.1
  have hp : p ∈ P := by rw [eq]; simp
  have hq : q ∈ P := by rw [eq]; simp
  have hr : r ∈ P := by rw [eq]; simp
  have cond : Laws U (rank S A P p) (rank S A P q) (rank S A P r) := by
    refine ⟨m.strict hp,m.strict hq,m.strict hr,?_,m.clash hp hq hr pq pr qr,
      m.clash hq hr hp qr pq.symm pr.symm,m.clash hr hp hq pr.symm qr.symm pq⟩
    intro x hx y hy z hz xy a b c d e f
    obtain ⟨B,v,xB,yB,zB⟩ := m.late a d
    obtain ⟨C,u,xC,yC,zC⟩ := m.late b e
    obtain ⟨D,l,xD,yD,zD⟩ := m.late c f
    exact four m.ok xy m.side v.side u.side l.side
      (m.uv hx) xB xC xD (m.uv hy) yB yC yD (m.uv hz) zB zC zD
      (m.off hp) ((v.at_tag hp).mpr rfl) (fun h => pq ((u.at_tag hp).mp h))
        (fun h => pr ((l.at_tag hp).mp h))
      (m.off hq) (fun h => pq ((v.at_tag hq).mp h).symm) ((u.at_tag hq).mpr rfl)
        (fun h => qr ((l.at_tag hq).mp h))
      (m.off hr) (fun h => pr ((v.at_tag hr).mp h).symm) (fun h => qr ((u.at_tag hr).mp h).symm)
        ((l.at_tag hr).mpr rfl)
  exact cond.bound

end SplitStrict

theorem two_weakly_compatible_untagged_fan_rank {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P U V : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (large : 2 ≤ A.card) (side : OP2807.Bridge.Side S V)
    (avoid : V ⊆ (A ∪ P)ᶜ) (uv : U ⊆ V)
    (sep : ∀ t ∈ P, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ B, OP2807.Bridge.Side S B ∧ A ⊆ B ∧ B ∩ P = {t} ∧ (x ∈ B ↔ y ∉ B)) :
    U.card ≤ 5 := by
  apply SplitStrict.Setting.bound (S := S) (A := A) (P := P) (V := V)
  refine ⟨fan,ok,large,side,avoid,uv,?_⟩
  intro t ht x hx y hy ne
  obtain ⟨B,b,s,e,k⟩ := sep t ht x hx y hy ne
  exact ⟨B,⟨b,s,e⟩,k⟩
