import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxColumnBoundaryTies
import AFTD.Kb.GameTheoryEconomics.EfxTightVacancyLottery
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_column_boundary_lottery

Topic: fair_division   Node: ec2b3ea7fdb8

Provenance: original. Related work: OP-7, IN-3824. Uses efx_column_boundary_ties and the incidence-vector method of efx_tight_vacancy_lottery. The latter replaces one row and uses smallest positive deficits. Here all rows share one pair of profiles and selected objections come from actual complete EFX assignments at the common boundary.

Let n agents and m goods have nonnegative additive values u, and fix a good g strictly positive for every agent. Assume no assignment satisfies EFX for u. Assume also that for every nonnegative additive profile z on the same n agents and m goods, and every agent i, there exists an assignment of all m goods (with the original labels) giving exactly {g} to i and satisfying EFX for z between all distinct j,k other than i. For every array p of strictly positive real prices p_i(x), there exist two nonnegative additive profiles w and v on the same agents and goods. Every w_i(g) is strictly positive, no assignment satisfies EFX for w, every v_i(g) equals 1, and every strict comparison between two bundles in any v row is strict in the same direction in the corresponding w row. For each i call an assignment σ eligible when it satisfies EFX at v and at w every agent other than i passes against every rival, including i. At least one eligible σ gives g to i. Define cut(y) by setting y(x) to zero wherever w_i(x)=0, leaving all other entries unchanged. For every set P of ordered pairs of bundles (D,A) with w_i(D)>w_i(A) and v_i(D)=v_i(A) for each pair, suppose that for EVERY eligible assignment σ there are j distinct from i and an item x of j's bundle in σ such that (j's bundle with x erased, i's own bundle in σ) belongs to P. Write F(D,A)=cut(1_D−1_A), the restricted difference of incidence vectors, and e_x for a coordinate unit vector. The real convex hull of F(P) contains c times (cut(p_i)−⟨p_i,v_i⟩e_g) for some c>0. For every x with w_i(x)>0 and v_i(x)=0 it also contains c_x e_x for some c_x>0. For every real vector y orthogonal to F(D,A) for each pair in P one has cut(y)=y(g) v_i. All EFX comparisons include deletions of goods valued at zero.
-/

set_option maxHeartbeats 730000
namespace EfxBoundaryWeights
open Finset EfxMargin
variable {m n : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℝ

lemma ray {P : Set (Test m)} (F : Test m → Vec m) (w p : Vec m) (ne : p ≠ 0)
    (strict : ∀ t ∈ P, 0 < lin w (F t))
    (test : ∀ b : Vec m, 0 < lin b p → ∃ t ∈ P, 0 < lin b (F t)) :
    ∃ c : ℝ, 0 < c ∧ c • p ∈ convexHull ℝ (F '' P) := by
  have hp : 0 < lin p p := by
    change 0 < dotProduct p p
    exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun eq => ne (dotProduct_self_eq_zero.mp eq.symm))
  obtain ⟨t,tp,_⟩ := test p hp
  have hn : (F '' P).Nonempty := ⟨F t,Set.mem_image_of_mem F tp⟩
  have hit : (0 : Vec m) ∈ convexHull ℝ (insert (-p) (F '' P)) := by
    by_contra no
    have fin := ((Set.toFinite P).image F).insert (-p)
    obtain ⟨f,u,l,h⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (fin.isCompact_convexHull ℝ).isClosed no
    rw [map_zero] at l
    let b : Vec m := fun x => -f (Pi.single x (1:ℝ))
    have expr (y : Vec m) : lin b y = -f y := by
      have eval : f y = ∑ x, y x * f (Pi.single x (1:ℝ)) := by
        conv => lhs; rhs; rw [pi_eq_sum_univ' y]
        simp only [map_sum,map_smul,smul_eq_mul]
      change dotProduct y b = - f y
      simp only [eval,dotProduct,b,mul_neg,sum_neg_distrib]
    have hi : 0 < lin b p := by
      have e := h (-p) (subset_convexHull ℝ _ (Set.mem_insert _ _))
      rw [map_neg] at e
      exact (l.trans e).trans_eq (expr _).symm
    obtain ⟨a,ha,gt⟩ := test b hi
    have lt := l.trans (h (F a) (subset_convexHull ℝ _
      (Set.mem_insert_of_mem _ (Set.mem_image_of_mem F ha))))
    rw [expr] at gt
    exact (neg_pos.mp gt).not_ge lt.le
  rw [convexHull_insert hn,mem_convexJoin] at hit
  obtain ⟨r,hr,y,hy,a,b,ha,hb,ab,h⟩ := hit
  rw [Set.mem_singleton_iff] at hr
  subst r
  have hs : convexHull ℝ (F '' P) ⊆ {z | 0 < lin w z} := by
    apply convexHull_min _ (convex_halfSpace_gt (lin w).isLinear 0)
    rintro _ ⟨t,ht,rfl⟩
    exact strict t ht
  have py : 0 < lin w y := hs hy
  have by0 : 0 < b := by
    by_contra! h0
    have eb := le_antisymm h0 hb
    rw [eb,add_zero] at ab
    rw [eb,zero_smul,add_zero,ab,one_smul,neg_eq_zero] at h
    exact ne h
  have ay : 0 < a := by
    by_contra! h0
    have ea := le_antisymm h0 ha
    rw [ea,zero_add] at ab
    rw [ea,zero_smul,zero_add,ab,one_smul] at h
    rw [h,map_zero] at py
    exact lt_irrefl _ py
  have eq1 : b • y = a • p := by
    have eq0 := congrArg (fun z => a • p + z) h
    simpa only [smul_neg,← add_assoc,add_neg_cancel,zero_add,add_zero] using eq0
  refine ⟨a/b,div_pos ay by0,?_⟩
  have eq : (a/b) • p = y := by
    rw [div_eq_inv_mul,mul_smul,← eq1,inv_smul_smul₀ by0.ne']
  exact eq.symm ▸ hy

noncomputable def trim (w b : Vec m) : Vec m := fun x => if w x = 0 then 0 else b x
noncomputable def project (w v : Vec m) (g : Fin m) (b : Vec m) :=
  trim w b - b g • v

lemma self (w : Vec m) : trim w w = w := by
  funext x
  by_cases h : w x = 0 <;> simp [trim,h]

lemma adj (w b y : Vec m) : lin b (trim w y) = lin (trim w b) y := by
  change dotProduct (trim w y) b = dotProduct y (trim w b)
  exact sum_congr rfl fun x _ => by by_cases h : w x = 0 <;> simp [trim,h]

lemma shift (w v b : Vec m) (g : Fin m) (y : Vec m) :
    lin (project w v g b) y = lin b (trim w y - lin v y • Pi.single g 1) := by
  rw [map_sub,map_smul,smul_eq_mul,one,adj]
  change dotProduct y (trim w b - b g • v) = dotProduct y (trim w b) - dotProduct y v * b g
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm (b g)]

def TestAll (w v p : Vec m) (g : Fin m) (P : Set (Test m)) :=
  ∀ b : Vec m, b ≠ 0 → b g = 0 → (∀ x, w x = 0 → b x = 0) →
    (0 < dotProduct p b ∨ (dotProduct p b = 0 ∧ dotProduct v b ≤ 0) ∨
      (∃ x, v x = 0 ∧ 0 < b x)) → ∃ t ∈ P, 0 < lin b (d t)

lemma laws {w v p : Vec m} {g : Fin m} {P : Set (Test m)}
    (gw : 0 < w g) (gv : v g = 1) (zero : ∀ x, w x = 0 → v x = 0)
    (off : ∃ x, x ≠ g ∧ 0 < w x) (hp : ∀ x, 0 < p x)
    (strict : ∀ t ∈ P, 0 < lin w (d t))
    (tie : ∀ t ∈ P, lin v (d t) = 0) (test : TestAll w v p g P) :
    let F := fun t => trim w (d t)
    (∃ c : ℝ, 0 < c ∧ c • (trim w p - dotProduct p v • Pi.single g 1) ∈ convexHull ℝ (F '' P)) ∧
    (∀ x, 0 < w x → v x = 0 → ∃ c : ℝ, 0 < c ∧ c • Pi.single x (1:ℝ) ∈ convexHull ℝ (F '' P)) ∧
    ∀ y : Vec m, (∀ t ∈ P, lin y (F t) = 0) → trim w y = y g • v := by
  intro F
  have st (t) (ht : t ∈ P) : 0 < lin w (F t) := by
    unfold F
    rw [adj,self]
    exact strict t ht
  have on (b : Vec m) (t) (ht : t ∈ P) : lin (project w v g b) (d t) = lin b (F t) := by
    rw [shift,tie t ht,zero_smul,sub_zero]
  have pg (b : Vec m) : project w v g b g = 0 := by simp [project,trim,gv,gw.ne']
  have pz (b : Vec m) (x) (h : w x = 0) : project w v g b x = 0 := by
    simp [project,trim,h,zero x h]
  refine ⟨?_,?_,?_⟩
  · have ne : trim w p - dotProduct p v • Pi.single g 1 ≠ 0 := by
      obtain ⟨x,xg,hx⟩ := off
      intro eq
      have h := congrFun eq x
      simp [trim,hx.ne',xg] at h
      exact (hp x).ne' h
    apply ray F w _ ne st
    intro b hb
    have pos : 0 < dotProduct p (project w v g b) := by
      change 0 < lin (project w v g b) p
      rw [shift]
      exact hb
    have nb : project w v g b ≠ 0 := fun e => by simp [e] at pos
    obtain ⟨t,ht,h⟩ := test _ nb (pg b) (pz b) (.inl pos)
    exact ⟨t,ht,(on b t ht) ▸ h⟩
  · intro x hx zx
    have ne : Pi.single x (1:ℝ) ≠ (0 : Vec m) := by
      intro eq
      simpa using congrFun eq x
    apply ray F w _ ne st
    intro b hb
    rw [one] at hb
    have px : 0 < project w v g b x := by simpa [project,trim,zx,hx.ne'] using hb
    have nb : project w v g b ≠ 0 := fun e => by simp [e] at px
    obtain ⟨t,ht,h⟩ := test _ nb (pg b) (pz b) (.inr (.inr ⟨x,zx,px⟩))
    exact ⟨t,ht,(on b t ht) ▸ h⟩
  intro y h
  apply sub_eq_zero.mp
  change project w v g y = 0
  by_contra nz
  let b := project w v g y
  have all (t) (ht : t ∈ P) : lin b (d t) = 0 := (on y t ht).trans (h _ ht)
  by_cases sign : 0 < dotProduct p b ∨ dotProduct p b = 0 ∧ dotProduct v b ≤ 0
  · obtain ⟨t,ht,a⟩ := test b nz (pg y) (pz y) (sign.imp_right Or.inl)
    exact a.ne' (all _ ht)
  have neg : 0 < dotProduct p (-b) ∨ (dotProduct p (-b) = 0 ∧ dotProduct v (-b) ≤ 0) := by
    rw [dotProduct_neg,dotProduct_neg]
    by_cases h : dotProduct p b < 0
    · exact Or.inl (neg_pos.mpr h)
    have eq := le_antisymm (le_of_not_gt fun a => sign (.inl a)) (le_of_not_gt h)
    exact Or.inr ⟨neg_eq_zero.mpr eq,neg_nonpos.mpr (le_of_not_ge fun a => sign (.inr ⟨eq,a⟩))⟩
  obtain ⟨t,ht,a⟩ := test (-b) (neg_ne_zero.mpr nz) (by simp [b,pg])
    (fun x z => by simp [b,pz _ x z]) (neg.imp_right Or.inl)
  have eq : lin (-b) (d t) = -lin b (d t) := dotProduct_neg (d t) b
  rw [eq,all t ht,neg_zero] at a
  exact lt_irrefl _ a
end EfxBoundaryWeights

open EfxBoundaryWeights EfxMargin Finset

theorem efx_column_boundary_lottery {n m : ℕ} (u : Fin n → Fin m → ℝ) (g : Fin m)
    (hu : ∀ i x, 0 ≤ u i x) (ug : ∀ i, 0 < u i g) (no : ¬ ∃ σ, is_efx_goods u σ)
    (hd : ∀ z : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ z i x) → ∀ i, ∃ σ : Fin m → Fin n,
      bundle_of σ i = {g} ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
        additive_valuation (z j) ((bundle_of σ k).erase x) ≤ additive_valuation (z j) (bundle_of σ j))
    (p : Fin n → Fin m → ℝ) (hp : ∀ i x, 0 < p i x) :
    ∃ w v : Fin n → Fin m → ℝ,
      (∀ i x, 0 ≤ w i x) ∧ (∀ i, 0 < w i g) ∧ (¬ ∃ σ, is_efx_goods w σ) ∧
      (∀ i x, 0 ≤ v i x) ∧ (∀ i, v i g = 1) ∧
      (∀ i A B, additive_valuation (v i) A < additive_valuation (v i) B →
        additive_valuation (w i) A < additive_valuation (w i) B) ∧
      ∀ i, let label := fun (σ : Fin m → Fin n) =>
        is_efx_goods v σ ∧ ∀ k, k ≠ i → ∀ j, k ≠ j → ∀ x ∈ bundle_of σ j,
          additive_valuation (w k) ((bundle_of σ j).erase x) ≤ additive_valuation (w k) (bundle_of σ k)
      let cut := fun (b : Fin m → ℝ) x => if w i x = 0 then 0 else b x
      let F := fun t : Finset (Fin m) × Finset (Fin m) =>
        cut ((∑ x ∈ t.1, Pi.single x (1:ℝ)) - ∑ x ∈ t.2, Pi.single x (1:ℝ))
      (∃ σ, label σ ∧ σ g = i) ∧
      ∀ P : Set (Finset (Fin m) × Finset (Fin m)),
        (∀ t ∈ P, additive_valuation (w i) t.2 < additive_valuation (w i) t.1 ∧
          additive_valuation (v i) t.2 = additive_valuation (v i) t.1) →
        (∀ σ, label σ → ∃ j x, i ≠ j ∧ x ∈ bundle_of σ j ∧
          ((bundle_of σ j).erase x, bundle_of σ i) ∈ P) →
        (∃ c : ℝ, 0 < c ∧ c • (cut (p i) - dotProduct (p i) (v i) • Pi.single g 1) ∈ convexHull ℝ (F '' P)) ∧
        (∀ x, 0 < w i x → v i x = 0 →
          ∃ c : ℝ, 0 < c ∧ c • Pi.single x (1:ℝ) ∈ convexHull ℝ (F '' P)) ∧
        (∀ y : Fin m → ℝ, (∀ t ∈ P, dotProduct (F t) y = 0) → cut y = y g • v i) := by
  obtain ⟨w,v,nn,gw,nw,_,nv,gv,keep,all⟩ := efx_column_boundary_ties u g hu ug no hd p hp
  refine ⟨w,v,nn,gw,nw,nv,gv,keep,?_⟩
  intro i label cut F
  obtain ⟨holds,_,ask⟩ := all i
  refine ⟨holds,?_⟩
  intro P prices cover
  have z (x) (hx : w i x = 0) : v i x = 0 := by
    by_contra bad
    have a : additive_valuation (v i) ∅ < additive_valuation (v i) {x} := by
      simpa [additive_valuation] using lt_of_le_of_ne (nv i x) (Ne.symm bad)
    have h := keep i _ _ a
    simp [additive_valuation,hx] at h
  have off : ∃ x, x ≠ g ∧ 0 < w i x := by
    obtain ⟨σ,yes,sg⟩ := holds
    obtain ⟨j,x,ij,hx,h⟩ := cover σ yes
    have lt := (prices _ h).1
    by_contra! none
    have zero : additive_valuation (w i) ((bundle_of σ j).erase x) = 0 := by
      apply sum_eq_zero
      intro y hy
      have yj : σ y = j := (mem_filter.mp (mem_erase.mp hy).2).2
      have yg : y ≠ g := fun e => ij (sg.symm.trans ((congrArg σ e.symm).trans yj))
      exact le_antisymm (none _ yg) (nn i y)
    exact lt.not_ge (zero.trans_le (sum_nonneg fun _ _ => nn _ _))
  refine laws (gw i) (gv i) z off (hp i) ?_ ?_ ?_
  · intro t ht
    rw [gain]
    exact sub_pos.mpr (prices _ ht).1
  · intro t ht
    rw [gain]
    exact sub_eq_zero.mpr (prices _ ht).2.symm
  intro b nb bg bz sign
  obtain ⟨σ,l,h⟩ := ask b nb bg bz sign
  obtain ⟨j,x,ij,hx,hit⟩ := cover σ l
  refine ⟨_,hit,?_⟩
  rw [gain]
  exact sub_pos.mpr (h j x ij hx (sub_pos.mpr (prices _ hit).1)).2
