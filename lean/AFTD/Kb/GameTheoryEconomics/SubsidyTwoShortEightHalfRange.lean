import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoSlotExchange
import AFTD.Kb.GameTheoryEconomics.SubsidyPlateauChargeImpossible

/-!
# subsidy_two_short_eight_half_range

Topic: fair_division   Node: 67ecacc92167

Provenance: original. Related work: OP-4525, IN-2974. Minimizing the sum of two assignment scores in the eight-good residual. Local incidence types tested in experiments 84114 and 84121.

Take real scores w(i,B) on four rows indexed 0 through 3 and all finite subsets B of eight goods indexed 0 through 7. For every row i and all goods x,y assume w(i,{x}) ≤ w(i,{y})+2, and whenever x and y are distinct require w(i,{x,y}) ≤ w(i,{x}). There exists an allocation of the eight goods to labels 0 through 4 in which labels 0 and 1 each have one good and all other labels have two each. For every label a below 2 and label b at least 2, and every injective assignment π of the four rows to the five labels avoiding a, there exists an injective assignment ρ avoiding b such that the total score of the four assigned bundles under π is strictly less than the corresponding total under ρ plus one.
-/

section


theorem subsidy_plateau_move {V : Type*} (H : V → V → ℝ)
    (hs : ∀ a b, H a b = H b a)
    (he : ∀ a b c d, H a b + H c d ≤ max (H a c + H b d) (H a d + H b c))
    (B x y d E F : V)
    (hbound : ∀ b, b = x ∨ b = y → ∀ c, H d c ≤ H b c + 2)
    (hxy : H x B ≤ H y B + 2)
    (hE : ∀ z, H E z ≤ H y z) (hF : ∀ z, H F z ≤ H x z)
    (hminE : H B x + H B y ≤ H E x + H E d)
    (hminF : H B x + H B y ≤ H F y + H F d)
    (hbad : H x y + 1 ≤ H B x) :
    H B x = H x y + 1 ∧ H B y ≤ H B x ∧ H E x = H B x - 1 ∧
      H E d = H B y + 1 ∧ H B x - 2 ≤ H B y := by
  have bound (a b : V) (hb : b = x ∨ b = y) : H b d + H B a ≤ H B b + H a b + 2 := by
    rcases le_max_iff.mp (he b d B a) with h | h
    · linarith only [h, hbound b hb a, hs b B, hs b a]
    · linarith only [h, hbound b hb B, hs b B, hs b a]
  have step : H y x ≤ H B x - 1 := by linarith only [hbad,hs y x]
  have ex : H E x ≤ H B x - 1 := (hE x).trans step
  have ed : H E d ≤ H B y + 1 := by
    linarith only [hE d, bound x y (.inr rfl), step, hs y x]
  have gap : H B x = H x y + 1 := by
    linarith only [hminE, ed, hE x, step, hs y x]
  refine ⟨gap, ?_, ?_, ?_, ?_⟩
  · linarith only [hminF, hF y, hF d, bound y x (.inl rfl), hs y x, gap]
  · linarith only [hminE, ed, ex]
  · linarith only [hminE, ed, ex]
  · linarith only [hxy, hs x B, hs y B]
end
open Finset Function

namespace SubScore

variable {V : Type} [DecidableEq V] [Fintype V]

private theorem attain (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V))
    (hT : T.card = 4) :
    ∃ t : ℝ, (∀ π : Fin 4 → Finset V, Injective π → (∀ i, π i ∈ T) →
      (∑ i, w i (π i)) ≤ t) ∧
      ∃ π : Fin 4 → Finset V, Injective π ∧ (∀ i, π i ∈ T) ∧ t = ∑ i, w i (π i) := by
  classical
  let S := univ.filter fun π : Fin 4 → Finset V => Injective π ∧ ∀ i, π i ∈ T
  let e : Fin 4 ≃ T := (Finset.equivFinOfCardEq hT).symm
  have ne : S.Nonempty := by
    refine ⟨fun i => (e i).val, mem_filter.mpr ⟨mem_univ _, ?_, fun i => (e i).property⟩⟩
    intro i j hij
    exact e.injective (Subtype.ext hij)
  obtain ⟨π,hπ,top⟩ := exists_max_image S (fun π => ∑ i, w i (π i)) ne
  obtain ⟨inj,inside⟩ := (mem_filter.mp hπ).2
  exact ⟨_, fun ρ hρ hr => top ρ (mem_filter.mpr ⟨mem_univ _,hρ,hr⟩),
    π,inj,inside,rfl⟩

noncomputable def score (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) : ℝ :=
  if hT : T.card = 4 then Classical.choose (attain w T hT) else 0

theorem spec (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) (hT : T.card = 4) :
    (∀ π : Fin 4 → Finset V, Injective π → (∀ i, π i ∈ T) →
      (∑ i, w i (π i)) ≤ score w T) ∧
    (∃ π : Fin 4 → Finset V, Injective π ∧ (∀ i, π i ∈ T) ∧
      score w T = ∑ i, w i (π i)) := by
  rw [score, dif_pos hT]
  exact Classical.choose_spec (attain w T hT)

private theorem by_slots (w : Fin 4 → Finset V → ℝ)
    (T : Finset (Finset V)) (hT : T.card = 4)
    (C : Fin 4 → Finset V) (hC : univ.image C = T) :
    (∀ π : Equiv.Perm (Fin 4), (∑ i, w (π i) (C i)) ≤ score w T) ∧
    ∃ π : Equiv.Perm (Fin 4), score w T = ∑ i, w (π i) (C i) := by
  have inj : Injective C := by
    have h : (univ.image C).card = (univ : Finset (Fin 4)).card := by
      rw [hC,hT]
      simp
    intro i j hij
    exact (card_image_iff.mp h) (mem_univ i) (mem_univ j) hij
  have inside (i : Fin 4) : C i ∈ T := hC ▸ mem_image_of_mem C (mem_univ i)
  constructor
  · intro π
    have upper := (spec w T hT).1 (fun j => C (π.symm j))
      (inj.comp π.symm.injective) (fun j => inside _)
    rw [← Equiv.sum_comp π (fun j => w j (C (π.symm j)))] at upper
    simpa only [Equiv.symm_apply_apply] using upper
  · obtain ⟨f,hf,hm,hv⟩ := (spec w T hT).2
    have full : univ.image f = T := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact hm i
      · rw [card_image_of_injective _ hf,hT]
        simp
    have pick (j : Fin 4) : ∃ i, f i = C j := by
      obtain ⟨i,_,hi⟩ := mem_image.mp (show C j ∈ univ.image f by rw [full]; exact inside j)
      exact ⟨i,hi⟩
    choose g hg using pick
    have gi : Injective g := by
      intro i j hij
      apply inj
      rw [← hg i, ← hg j, hij]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
    have hπ (i : Fin 4) : f (π i) = C i := hg i
    refine ⟨π,?_⟩
    rw [hv, ← Equiv.sum_comp π (fun j => w j (f j))]
    simp only [hπ]

set_option maxHeartbeats 1400000 in
theorem extend (w : Fin 4 → Finset V → ℝ)
    (hw : ∀ i x y, w i {x} ≤ w i {y} + 2)
    (U : Finset (Finset V)) (hu : U.card = 2) :
    ∃ H : Finset V → Finset V → ℝ,
      (∀ a b, H a b = H b a) ∧
      (∀ a b c d, H a b + H c d ≤ max (H a c + H b d) (H a d + H b c)) ∧
      (∀ (a b : V) c, H {a} c ≤ H {b} c + 2) ∧
      (∀ a b, (∀ i, w i a ≤ w i b) → ∀ c, H a c ≤ H b c) ∧
      (∀ a b, (insert a (insert b U)).card = 4 →
        H a b = score w (insert a (insert b U))) := by
  classical
  obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hu
  let W := fun (u v : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) =>
    w (π 2) p + w (π 3) q + u (π 0) + v (π 1)
  have opt (u v : Fin 4 → ℝ) : ∃ t : ℝ,
      (∀ π, W u v π ≤ t) ∧ ∃ π, t = W u v π := by
    obtain ⟨π,_,best⟩ := exists_max_image univ (W u v) ⟨Equiv.refl _,mem_univ _⟩
    exact ⟨W u v π, fun ρ => best ρ (mem_univ _), π, rfl⟩
  choose G hG using opt
  let X := fun (a : Finset V) (i : Fin 4) => w i a
  let H := fun a b => G (X a) (X b)
  let C := fun (a b : Finset V) => ![a,b,p,q]
  have total (a b : Finset V) (π : Equiv.Perm (Fin 4)) :
      W (X a) (X b) π = ∑ i, w (π i) (C a b i) := by
    simp [Fin.sum_univ_four,C,W,X]
    <;> ring
  have rev (a b : Finset V) : H a b ≤ H b a := by
    obtain ⟨π,hπ⟩ := (hG (X a) (X b)).2
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    refine (le_of_eq hπ).trans (le_trans ?_ ((hG (X b) (X a)).1 (τ.trans π)))
    have h₂ : τ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h₃ : τ 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [W, Equiv.trans_apply, show τ 0 = 1 from Equiv.swap_apply_left _ _,
      show τ 1 = 0 from Equiv.swap_apply_right _ _,h₂,h₃]
    exact le_of_eq (by ring)
  refine ⟨H, fun a b => le_antisymm (rev a b) (rev b a), ?_, ?_, ?_, ?_⟩
  · let A := fun (j i : Fin 4) => if j = 2 then w i p else w i q
    have base (π : Equiv.Perm (Fin 4)) :
        (∑ j, if j = 0 ∨ j = 1 then 0 else A j (π j)) = w (π 2) p + w (π 3) q := by
      simp +decide [Fin.sum_univ_four,A]
    have exch := subsidy_two_slot_exchange (0 : Fin 4) 1 (by decide) A G
    have maxG : ∀ u v : Fin 4 → ℝ, (∀ π : Equiv.Perm (Fin 4),
          (∑ j, if j = 0 ∨ j = 1 then 0 else A j (π j)) + u (π 0) + v (π 1) ≤ G u v) ∧
        ∃ π : Equiv.Perm (Fin 4), G u v =
          (∑ j, if j = 0 ∨ j = 1 then 0 else A j (π j)) + u (π 0) + v (π 1) := by
      intro u v
      simpa only [base,W] using hG u v
    exact fun a b c d => exch maxG (X a) (X b) (X c) (X d)
  · intro a b c
    obtain ⟨π,hπ⟩ := (hG (X {a}) (X c)).2
    have u := hw (π 0) a b
    have z := (hG (X {b}) (X c)).1 π
    change G (X {a}) (X c) ≤ G (X {b}) (X c) + 2
    dsimp only [W,X] at hπ z ⊢
    linarith only [hπ,z,u]
  · intro a b hab c
    obtain ⟨π,hπ⟩ := (hG (X a) (X c)).2
    refine (le_of_eq hπ).trans (le_trans ?_ ((hG (X b) (X c)).1 π))
    exact add_le_add (add_le_add le_rfl (hab _)) le_rfl
  · intro a b h
    have img : univ.image (C a b) = insert a (insert b {p,q}) := by
      ext z
      simp [C,Fin.exists_fin_succ,eq_comm,or_assoc]
    obtain ⟨le,best⟩ := by_slots w _ h (C a b) img
    apply le_antisymm
    · obtain ⟨π,hπ⟩ := (hG (X a) (X b)).2
      exact hπ.le.trans ((total a b π).le.trans (le π))
    · obtain ⟨π,hπ⟩ := best
      exact hπ.le.trans ((total a b π).ge.trans ((hG (X a) (X b)).1 π))

end SubScore

set_option maxHeartbeats 2200000
namespace SubFace
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {G : Finset V} {E C : Finset V → Prop}
  {M : Finset V → Option V}

def Mid (R S : ℝ) : Prop := R ≠ S ∧ R < S + 2 ∧ S < R + 2

lemma middle {R S : ℝ} {k : Prop} (flag : k ↔ Mid R S)
    (le : S ≤ R) (lo : R - 2 ≤ S) :
    (R = S ∨ k → R - 1 < S + 1) ∧
    (R ≠ S → ¬ k → R - 1 = S + 1) ∧
    (k ↔ Mid (R-1) (S+1)) := by
  rw [flag]
  unfold Mid
  refine ⟨?_,?_,?_⟩
  · rintro (eq|⟨_,l,_⟩) <;> linarith
  · intro ne h
    apply le_antisymm (by linarith)
    by_contra! bad
    exact h ⟨ne,by linarith,by linarith⟩
  · constructor
    · rintro ⟨ne,l,_⟩
      have := lt_of_le_of_ne le (Ne.symm ne)
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨ne,_,l⟩
      have lt : R - 1 < S + 1 := lt_of_le_of_ne (by linarith) ne
      exact ⟨by linarith,by linarith,by linarith⟩

lemma fourHoles {Q R : Finset V} {x : V} (size : G.card = 4)
    (hq : Two G Q) (hr : Two G R) (neq : R ≠ Q)
    (xg : x ∈ G) (xq : x ∉ Q) (xr : x ∉ R) :
    ∃ y d c : V, x ≠ y ∧ x ≠ d ∧ x ≠ c ∧ y ≠ c ∧ d ≠ c ∧
      Q = {d,c} ∧ R = {y,c} ∧ G \ Q = {x,y} ∧ G \ R = {x,d} ∧
      Two G {x,c} ∧ G \ {x,c} = {y,d} ∧ y ≠ d := by
  have pair (x : V) (S : Finset V) (hs : S.card = 2) (mx : x ∈ S) :
      ∃ y, x ≠ y ∧ S = {x,y} := by
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hs
    rcases mem_insert.mp mx with rfl|hb
    · exact ⟨b,ab,rfl⟩
    rw [mem_singleton] at hb
    subst b
    exact ⟨a,ab.symm,pair_comm _ _⟩
  obtain ⟨y,xy,hy⟩ := pair x _ (opposite size hq).2 (mem_sdiff.mpr ⟨xg,xq⟩)
  obtain ⟨d,xd,hd⟩ := pair x _ (opposite size hr).2 (mem_sdiff.mpr ⟨xg,xr⟩)
  have yg : y ∈ G ∧ y ∉ Q := mem_sdiff.mp (by rw [hy]; simp)
  have dg : d ∈ G ∧ d ∉ R := mem_sdiff.mp (by rw [hd]; simp)
  have dq : d ∈ Q := by
    by_contra nd
    have m : d ∈ G \ Q := mem_sdiff.mpr ⟨dg.1,nd⟩
    rw [hy, mem_insert, mem_singleton] at m
    have dy := m.resolve_left xd.symm
    have s : R ⊆ Q := by
      intro z hz
      by_contra nz
      have f : z ∈ G \ Q := mem_sdiff.mpr ⟨hr.1 hz,nz⟩
      rw [hy,← dy,← hd] at f
      exact (mem_sdiff.mp f).2 hz
    exact neq (eq_of_subset_of_card_le s (by rw [hq.2,hr.2]))
  have yd : y ≠ d := by rintro rfl; exact yg.2 dq
  obtain ⟨c,dc,hc⟩ := pair (x := d) _ hq.2 dq
  have cq : c ∈ Q := by rw [hc]; simp
  have yc : y ≠ c := fun e => yg.2 (e.symm ▸ cq)
  have xc : x ≠ c := by rintro rfl; contradiction
  have cr : c ∈ R := by
    by_contra h
    have v : c ∈ G \ R := mem_sdiff.mpr ⟨hq.1 cq,h⟩
    simp [hd,xc.symm,dc.symm] at v
  have yr : y ∈ R := by
    by_contra h
    have v : y ∈ G \ R := mem_sdiff.mpr ⟨yg.1,h⟩
    simp [hd,xy.symm,yd] at v
  have r : {y,c} ⊆ R := insert_subset yr (singleton_subset_iff.mpr cr)
  have xct : Two G {x,c} :=
    ⟨insert_subset xg (singleton_subset_iff.mpr (hq.1 cq)),by simp [xc]⟩
  have ds : {y,d} ⊆ G \ ({x,c} : Finset V) := by
    refine insert_subset (mem_sdiff.mpr ⟨yg.1,by simp [xy.symm,yc]⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨dg.1,by simp [xd.symm,dc]⟩))
  exact ⟨y,d,c,xy,xd,xc,yc,dc,hc,(eq_of_subset_of_card_le r (by simp [hr.2,yc])).symm,
    hy,hd,xct,(eq_of_subset_of_card_le ds (by rw [(opposite size xct).2]; simp [yd])).symm,yd⟩

structure Cell (E C : Finset V → Prop) (M : Finset V → Option V)
    (H : Finset V → Finset V → ℝ) (μ : ℝ) (k : Prop) (Q : Finset V) (x y : V) : Prop where
  lower : μ ≤ H Q {x} + H Q {y}
  active : E Q ↔ H Q {x} + H Q {y} = μ ∧ (k ↔ Mid (H Q {x}) (H Q {y}))
  fired : C Q → E Q ∧ H {x} {y} + 1 ≤ max (H Q {x}) (H Q {y})
  tie : M Q = none ↔ H Q {x} = H Q {y}
  win : ∀ u, M Q = some u ↔
    (u = x ∧ H Q {y} < H Q {x}) ∨ (u = y ∧ H Q {x} < H Q {y})

lemma rulesOfCells (μ : ℝ) (k : Prop) (H : Finset V → Finset V → ℝ)
    (size : G.card = 4)
    (sym : ∀ a b, H a b = H b a)
    (exc : ∀ a b c d, H a b + H c d ≤ max (H a c + H b d) (H a d + H b c))
    (bnd : ∀ (a b : V) c, H {a} c ≤ H {b} c + 2)
    (dom : ∀ a b : V, a ≠ b → ∀ Z, H {a,b} Z ≤ H {a} Z)
    (info : ∀ Q, Two G Q → ∀ x y, x ≠ y → G \ Q = {x,y} → Cell E C M H μ k Q x y) :
    Rules G E C M k := by
  refine ⟨size,?_,?_,?_,?_⟩
  · intro Q hq c
    obtain ⟨x,y,ne,h⟩ := card_eq_two.mp (opposite size hq).2
    exact ((info _ hq x y ne h).fired c).1
  · intro Q hq _ u hu
    obtain ⟨x,y,ne,h⟩ := card_eq_two.mp (opposite size hq).2
    have v := ((info _ hq x y ne h).win u).mp hu
    apply mem_sdiff.mp
    rw [h,mem_insert,mem_singleton]
    exact v.imp And.left And.left
  · intro Q hq e ho eq
    obtain ⟨x,y,ne,h⟩ := card_eq_two.mp (opposite size hq).2
    have a := info _ hq x y ne h
    exact ((a.active.mp e).2.mp ho).1 (a.tie.mp eq)
  · intro Q hq cq x xg xq mx R hr ne xr
    obtain ⟨y,d,c,xy,xd,xc,yc,dc,hQ,hR,hy,hd,hf,hf',yd⟩ := fourHoles size hq hr ne xg xq xr
    have a := info _ hq x y xy hy
    have b := info _ hr x d xd hd
    have f := info _ hf y d yd hf'
    obtain ⟨e,bad⟩ := a.fired cq
    obtain ⟨t,flag⟩ := a.active.mp e
    have m : H Q {y} ≤ H Q {x} := by
      rcases mx with m|m
      · rcases (a.win x).mp m with v|v
        · exact v.2.le
        exact (xy v.1).elim
      · exact (a.tie.mp m).symm.le
    rw [max_eq_left m] at bad
    have ry : ∀ Z, H R Z ≤ H {y} Z := by rw [hR]; exact dom y c yc
    have fx := dom x c xc
    have bmin : H Q {x} + H Q {y} ≤ H R {x} + H R {d} := t.le.trans b.lower
    have fmin : H Q {x} + H Q {y} ≤ H {x,c} {y} + H {x,c} {d} := t.le.trans f.lower
    obtain ⟨gap,_,rx,rd,lo⟩ := subsidy_plateau_move H sym exc Q {x} {y} {d}
      R {x,c} (by rintro _ (rfl|rfl) <;> exact bnd d _) (bnd x y Q) ry fx bmin fmin bad
    have comp := middle flag m lo
    have safe : H R {d} < H {x} {d} + 1 := by
      by_cases eq : H Q {x} = H Q {y}
      · have bad' : H {y} {x} + 1 ≤ H Q {y} := by rwa [sym {y} {x},← eq]
        have o := subsidy_plateau_move H sym exc Q {y} {x} {d}
          {x,c} R (by rintro _ (rfl|rfl) <;> exact bnd d _) (bnd y x Q) fx ry (by rw [add_comm]; exact fmin) (by rw [add_comm]; exact bmin) bad'
        linarith only [rd,eq,o.2.2.2.1,fx {d}]
      · have domQ : H Q {x} ≤ H {x} {d} := by
          rw [hQ,sym {x} {d}]
          exact dom d c dc _
        have u : H Q {y} < H Q {x} := lt_of_le_of_ne m (Ne.symm eq)
        linarith only [rd,domQ,u]
    refine ⟨b.active.mpr ⟨by linarith only [rx,rd,t],by rw [rx,rd]; exact comp.2.2⟩,?_,?_,?_⟩
    · intro cr
      have w := (b.fired cr).2
      exact (not_le.mpr (max_lt (by linarith only [lo,rx,rd,safe]) safe)) w
    · intro h
      have z := comp.1 (h.imp_left a.tie.mp)
      exact ⟨d,by simp [hQ],(b.win d).mpr (.inr ⟨rfl,by linarith only [z,rx,rd]⟩)⟩
    · intro h ho
      have z := comp.2.1 (fun t' => h (a.tie.mpr t')) ho
      exact b.tie.mpr (by linarith only [z,rx,rd])

end SubFace

set_option maxHeartbeats 2600000
namespace SubPack
open SubFace SubScore Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def val (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) (x : V) :=
  score w (insert {x} T)

noncomputable def pot (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) :=
  ∑ x ∈ holes T, val w T x

noncomputable def mark (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) : Option V :=
  if h : ∃ x ∈ holes T, ∀ y ∈ holes T, y ≠ x → val w T y < val w T x
    then some h.choose else none

lemma markInfo (w : Fin 4 → Finset V → ℝ) (T : Finset (Finset V)) (x y : V)
    (ne : x ≠ y) (h : holes T = {x,y}) :
    (mark w T = none ↔ val w T x = val w T y) ∧
    ∀ u, mark w T = some u ↔
      (u = x ∧ val w T y < val w T x) ∨ (u = y ∧ val w T x < val w T y) := by
  have pos (a b : V) (e : holes T = {a,b}) (p : val w T b < val w T a) :
      mark w T = some a := by
    have k : ∃ u ∈ holes T, ∀ v ∈ holes T, v ≠ u → val w T v < val w T u := by
      refine ⟨a,by simp [e],fun v hv nv => ?_⟩
      rw [e,mem_insert,mem_singleton] at hv
      rwa [hv.resolve_left nv]
    unfold mark
    rw [dif_pos k]
    have l := k.choose_spec.2 a (by simp [e])
    have casesU : ∀ z ∈ holes T, z = a ∨ z = b := by simp [e]
    have m := casesU _ k.choose_spec.1
    rcases m with m|m
    · rw [m]
    · rw [m] at l
      exact (p.not_ge (l (by rintro rfl; exact lt_irrefl _ p)).le).elim
  rcases lt_trichotomy (val w T y) (val w T x) with p|p|p
  · simp [pos x y h p,p,p.not_gt,p.ne.symm,p.ne,eq_comm]
  · have bad : ¬ ∃ u ∈ holes T, ∀ v ∈ holes T, v ≠ u → val w T v < val w T u := by
      rintro ⟨u,hu,hp⟩
      simp only [h,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact p.not_lt (hp y (by simp [h]) ne.symm)
      · exact p.symm.not_lt (hp x (by simp [h]) ne)
    simp [mark,bad,p]
  · have q := pos y x (by rw [h,pair_comm]) p
    simp [q,p,p.not_gt,p.ne,p.ne.symm,eq_comm]

lemma plate (hv : Fintype.card V = 8)
    (w : Fin 4 → Finset V → ℝ)
    (hw : ∀ i x y, w i {x} ≤ w i {y} + 2)
    (dom : ∀ i x y, x ≠ y → w i {x,y} ≤ w i {x})
    (seed : ∃ T : Finset (Finset V), Pack T ∧ T.card = 3) :
    ∃ T : Finset (Finset V), Pack T ∧ T.card = 3 ∧
      ∀ B ∈ T, ∀ x y, x ≠ y → holes T = {x,y} →
      score w (insert {x} T) < score w (insert {x} (insert {y} (T.erase B))) + 1 := by
  classical
  by_contra! no
  let A := univ.filter (fun T : Finset (Finset V) => Pack T ∧ T.card = 3)
  have start : A.Nonempty := by
    obtain ⟨T,hT⟩ := seed
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨s,hs,minimal⟩ := exists_min_image A (pot w) start
  let μ := pot w s
  let J := fun T => ∀ x ∈ holes T, ∀ y ∈ holes T, x ≠ y → Mid (val w T x) (val w T y)
  let k := J s
  let E := fun T => T ∈ A ∧ pot w T = μ ∧ (k ↔ J T)
  have ex : ∃ T, E T := ⟨s,hs,rfl,Iff.rfl⟩
  let bad := fun (T U : Finset (Finset V)) =>
    ∃ x y, x ≠ y ∧ holes T = {x,y} ∧
      score w (insert {x} (insert {y} U)) + 1 ≤ val w T x
  have select (T : Finset (Finset V)) :
      ∃ U, (E T → U ∈ faces T ∧ bad T U) ∧ (¬E T → U = T) := by
    by_cases e : E T
    · obtain ⟨p,k⟩ := (mem_filter.mp e.1).2
      obtain ⟨B,b,h⟩ := no T p k
      exact ⟨T.erase B,fun _ => ⟨face_iff.mpr ⟨B,b,rfl⟩,h⟩,fun ne => (ne e).elim⟩
    exact ⟨T,fun h => (e h).elim,fun _ => rfl⟩
  choose f hf using select
  refine subsidy_plateau_charge_impossible hv E f (mark w) k ex ?_ ?_
  · intro T h
    obtain ⟨p,k⟩ := (mem_filter.mp h.1).2
    exact ⟨p,k,((hf T).1 h).1⟩
  intro U pack hu
  obtain ⟨H,sym,exc,bnd,mono,ev⟩ := SubScore.extend w hw U hu
  have size : (holes U).card = 4 := by
    have v := holes_card pack
    omega
  apply subsidy_plateau_local_capacity
  refine SubFace.rulesOfCells μ k H size sym exc bnd (fun a b h => mono _ _ (fun i => dom i a b h)) ?_
  intro Q hq x y xy eq
  let T := insert Q U
  obtain ⟨pt,nu⟩ := insert_pack pack hq.2 hq.1
  have nt : T.card = 3 := by unfold T; rw [card_insert_of_notMem nu,hu]
  have ht : T ∈ A := mem_filter.mpr ⟨mem_univ _,pt,nt⟩
  have hol : holes T = {x,y} := (holes_insert Q U).trans eq
  have four (z : V) : (insert {z} T).card = 4 := by
    have n : ({z} : Finset V) ∉ T := fun h => by simpa using pt.1 _ h
    rw [card_insert_of_notMem n,nt]
  have vs (z : V) : val w T z = H Q {z} := by
    rw [sym Q {z},ev _ _ (four z)]
    rfl
  have sum : pot w T = H Q {x} + H Q {y} := by
    rw [pot,hol,sum_pair xy,vs,vs]
  have markI := markInfo w T x y xy hol
  rw [vs x,vs y] at markI
  have mode : J T ↔ Mid (H Q {x}) (H Q {y}) := by
    rw [← vs x,← vs y]
    refine ⟨fun j => j x (by simp [hol]) y (by simp [hol]) xy,?_⟩
    intro h a ha b hb ab
    simp only [hol,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (ab rfl).elim
    · exact h
    · exact ⟨h.1.symm,h.2.2,h.2.1⟩
    · exact (ab rfl).elim
  refine ⟨(minimal T ht).trans sum.le,?_,?_,markI.1,markI.2⟩
  · change E T ↔ _
    exact ⟨fun h => ⟨sum.symm.trans h.2.1,h.2.2.trans mode⟩,
      fun h => ⟨ht,sum.trans h.1,h.2.trans mode.symm⟩⟩
  · intro charged
    change f T = U at charged
    have et : E T := by
      by_contra ne
      have same := ((hf T).2 ne).symm.trans charged
      rw [same] at nt
      omega
    have bx := ((hf T).1 et).2
    rw [charged] at bx
    have lu (z : V) : ({z} : Finset V) ∉ U := fun h => by simpa using pack.1 _ h
    have both : (insert {x} (insert {y} U)).card = 4 := by
      rw [card_insert_of_notMem (by simp [xy,lu]),card_insert_of_notMem (lu y),hu]
    refine ⟨et,?_⟩
    rw [ev _ _ both]
    obtain ⟨u,v,uv,hh,lt⟩ := bx
    rw [hol] at hh
    have mu : u ∈ ({x,y} : Finset V) := by rw [hh]; simp
    have mv : v ∈ ({x,y} : Finset V) := by rw [hh]; simp
    simp only [mem_insert,mem_singleton] at mu mv
    rw [vs u] at lt
    rcases mu with rfl|rfl <;> rcases mv with rfl|rfl
    · exact (uv rfl).elim
    · exact le_trans lt (le_max_left _ _)
    · rw [insert_comm] at lt
      exact le_trans lt (le_max_right _ _)
    · exact (uv rfl).elim

end SubPack

namespace SubPack

open Finset SubScore

set_option maxHeartbeats 1600000 in
theorem allocate (w : Fin 4 → Finset (Fin 8) → ℝ) (T : Finset (Finset (Fin 8)))
    (ht : Pack T) (h3 : T.card = 3)
    (pass : ∀ B ∈ T, ∀ x y, x ≠ y → holes T = {x,y} →
      score w (insert {x} T) < score w (insert {x} (insert {y} (T.erase B))) + 1) :
    ∃ σ : Fin 8 → Fin 5,
      (∀ j, (bundle_of σ j).card = if j.val < 2 then 1 else 2) ∧
      ∀ (a b : Fin 5), a.val < 2 → 2 ≤ b.val →
      ∀ π : Fin 4 → Fin 5, Function.Injective π → (∀ i, π i ≠ a) →
      ∃ ρ : Fin 4 → Fin 5, Function.Injective ρ ∧ (∀ i, ρ i ≠ b) ∧
        (∑ i, w i (bundle_of σ (π i))) < (∑ i, w i (bundle_of σ (ρ i))) + 1 := by
  classical
  have h2 : (holes T).card = 2 := by
    have h := holes_card ht
    rw [h3, Fintype.card_fin] at h
    omega
  obtain ⟨x,y,hxy,hh⟩ := Finset.card_eq_two.mp h2
  have outside (z : Fin 8) : ({z} : Finset (Fin 8)) ∉ T := by
    intro hz
    have h := ht.1 _ hz
    rw [card_singleton] at h
    omega
  have nx : ({x} : Finset (Fin 8)) ∉ insert {y} T := by
    simp only [mem_insert, Finset.singleton_inj, hxy, outside, or_self, not_false_eq_true]
  have ny : ({y} : Finset (Fin 8)) ∉ insert {x} T := by
    simp only [mem_insert, Finset.singleton_inj, hxy.symm, outside, or_self, not_false_eq_true]
  let M := insert ({x} : Finset (Fin 8)) (insert {y} T)
  have hm : M.card = 5 := by
    rw [show M = insert {x} (insert {y} T) from rfl, card_insert_of_notMem nx,
      card_insert_of_notMem (outside y), h3]
  let e : Fin 3 ≃ T := (Finset.equivFinOfCardEq h3).symm
  let C : Fin 5 → Finset (Fin 8) := fun j =>
    if h : 2 ≤ j.val then (e ⟨j.val - 2, by omega⟩).val
    else if j.val = 0 then {x} else {y}
  have c0 : C 0 = {x} := by simp [C]
  have c1 : C 1 = {y} := by simp [C]
  have large (j : Fin 5) (hj : 2 ≤ j.val) : C j ∈ T := by
    dsimp only [C]
    rw [dif_pos hj]
    exact (e _).property
  have inside (j : Fin 5) : C j ∈ M := by
    by_cases h : 2 ≤ j.val
    · exact mem_insert_of_mem (mem_insert_of_mem (large j h))
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [M,c0,c1]
  have onto (B : Finset (Fin 8)) (hb : B ∈ M) : ∃ j, C j = B := by
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨0,c0⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨1,c1⟩
    obtain ⟨k,hk⟩ := e.surjective ⟨B,hb⟩
    let j : Fin 5 := ⟨k.val + 2, by omega⟩
    have hj : 2 ≤ j.val := by dsimp [j]; omega
    have back : (⟨j.val - 2, by omega⟩ : Fin 3) = k := by
      apply Fin.ext
      dsimp [j]
      omega
    refine ⟨j,?_⟩
    dsimp only [C]
    rw [dif_pos hj,back,hk]
  have inj : Function.Injective C := by
    have rangeC : univ.image C = M := by
      ext B
      constructor
      · intro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact inside j
      · intro h
        obtain ⟨j,hj⟩ := onto B h
        exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    have hc : (univ.image C).card = (univ : Finset (Fin 5)).card := by
      rw [rangeC,hm,card_univ,Fintype.card_fin]
    exact fun i j h => (card_image_iff.mp hc) (mem_univ i) (mem_univ j) h
  have covered (z : Fin 8) : ∃ j, z ∈ C j := by
    by_cases hz : z ∈ holes T
    · rw [hh,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by rw [c0]; exact mem_singleton_self _⟩
      · exact ⟨1, by rw [c1]; exact mem_singleton_self _⟩
    have h : z ∈ T.biUnion id := by
      by_contra hn
      exact hz (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨B,hB,hzB⟩ := mem_biUnion.mp h
    obtain ⟨j,hj⟩ := onto B (mem_insert_of_mem (mem_insert_of_mem hB))
    exact ⟨j, by rw [hj]; exact hzB⟩
  choose σ hσ using covered
  have bundle (j : Fin 5) : bundle_of σ j = C j := by
    ext z
    simp only [bundle_of,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      rw [← h]
      exact hσ z
    intro hz
    apply inj
    by_cases hole : z ∈ holes T
    · have single (B : Finset (Fin 8)) (hb : B ∈ M) (hmz : z ∈ B) : B = {z} := by
        rcases mem_insert.mp hb with rfl | hb
        · rw [mem_singleton.mp hmz]
        rcases mem_insert.mp hb with rfl | hb
        · rw [mem_singleton.mp hmz]
        exact False.elim ((mem_sdiff.mp hole).2 (mem_biUnion.mpr ⟨B,hb,hmz⟩))
      exact (single _ (inside _) (hσ z)).trans (single _ (inside j) hz).symm
    · have paired (B : Finset (Fin 8)) (hb : B ∈ M) (hmz : z ∈ B) : B ∈ T := by
        rcases mem_insert.mp hb with rfl | hb
        · exact False.elim (hole (by rw [hh]; exact mem_insert.mpr (Or.inl (mem_singleton.mp hmz))))
        rcases mem_insert.mp hb with rfl | hb
        · exact False.elim (hole (by rw [hh]; exact mem_insert_of_mem hmz))
        exact hb
      by_contra hne
      exact disjoint_left.mp (ht.2 (paired _ (inside _) (hσ z))
        (paired _ (inside j) hz) hne) (hσ z) hz
  have four (j : Fin 5) : (M.erase (C j)).card = 4 := by
    rw [card_erase_of_mem (inside j),hm]
  refine ⟨σ,?_,?_⟩
  · intro j
    rw [bundle]
    by_cases h : j.val < 2
    · rw [if_pos h]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [c0,c1]
    · rw [if_neg h]
      exact ht.1 _ (large j (by omega))
  intro a b ha hb π hπ skip
  have cb := large b hb
  have eb : M.erase (C b) = insert {x} (insert {y} (T.erase (C b))) := by
    have ne (z : Fin 8) : ({z} : Finset (Fin 8)) ≠ C b := by
      intro h
      exact outside z (h.symm ▸ cb)
    rw [show M = insert {x} (insert {y} T) from rfl,
      erase_insert_of_ne (ne x),erase_insert_of_ne (ne y)]
  have comp : score w (M.erase (C a)) < score w (M.erase (C b)) + 1 := by
    rw [eb]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · have ex : M.erase {x} = insert {y} T := erase_insert nx
      rw [c0,ex,Finset.insert_comm ({x} : Finset (Fin 8)) {y} (T.erase (C b))]
      exact pass _ cb y x hxy.symm (hh.trans (Finset.pair_comm _ _))
    · have ey : M.erase {y} = insert {x} T := by
        rw [show M = insert {y} (insert {x} T) from Finset.insert_comm _ _ _,erase_insert ny]
      rw [c1,ey]
      exact pass _ cb x y hxy hh
  have ub := (SubScore.spec w _ (four a)).1 (fun i => C (π i))
    (inj.comp hπ) (fun i => mem_erase.mpr ⟨fun h => skip i (inj h),inside _⟩)
  obtain ⟨f,hf,hfm,hval⟩ := (SubScore.spec w _ (four b)).2
  choose ρ hρ using fun i => onto (f i) (mem_of_mem_erase (hfm i))
  refine ⟨ρ,?_,?_,?_⟩
  · intro i j h
    apply hf
    rw [← hρ i,← hρ j,h]
  · intro i h
    apply ne_of_mem_erase (hfm i)
    rw [← hρ i,h]
  · simp only [bundle,hρ]
    rw [hval] at comp
    exact ub.trans_lt comp

end SubPack

theorem subsidy_two_short_eight_half_range
    (w : Fin 4 → Finset (Fin 8) → ℝ)
    (levels : ∀ i x y, w i {x} ≤ w i {y} + 2)
    (hw : ∀ i x y, x ≠ y → w i {x,y} ≤ w i {x}) :
    ∃ σ : Fin 8 → Fin 5,
      (∀ j, (bundle_of σ j).card = if j.val < 2 then 1 else 2) ∧
      ∀ (a b : Fin 5), a.val < 2 → 2 ≤ b.val →
      ∀ π : Fin 4 → Fin 5, Function.Injective π → (∀ i, π i ≠ a) →
      ∃ ρ : Fin 4 → Fin 5, Function.Injective ρ ∧ (∀ i, ρ i ≠ b) ∧
        (∑ i, w i (bundle_of σ (π i))) < (∑ i, w i (bundle_of σ (ρ i))) + 1 := by
  classical
  have seed : ∃ T : Finset (Finset (Fin 8)), SubPack.Pack T ∧ T.card = 3 := by
    refine ⟨{{0,1},{2,3},{4,5}},⟨?_,?_⟩,by decide⟩
    · intro B h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> decide
    · intro P hp Q hq ne
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
        first | exact (ne rfl).elim | decide
  obtain ⟨T,ht,h3,pass⟩ := SubPack.plate (by simp) w levels hw seed
  exact SubPack.allocate w T ht h3 pass
