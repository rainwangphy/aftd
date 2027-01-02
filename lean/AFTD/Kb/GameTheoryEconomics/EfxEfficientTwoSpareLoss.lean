import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeTwoSparePairLoss
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_efficient_two_spare_loss

Topic: fair_division   Node: ef2103cadb42

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. The starting matrix is from efx_three_two_spare_pair_loss. Experiment 102752 checks Pareto efficiency in the three-agent core.

For every n≥3 there is a positive additive instance with 2n+2 goods and a partial assignment of pairs that is Pareto efficient for this shape. Every singleton and the entire pool of two unassigned goods are worth strictly below 1000 to every agent. All assigned pairs pay their holders strictly above 1000 and all deletion comparisons are strict. Only agent 0 envies agent 1. Every complete EFX assignment pays someone strictly below 1000.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace EfxDoubleLoss
open Finset

abbrev row := EfxTwoExtra.v
abbrev seat := EfxTwoExtra.X
abbrev score := EfxTwoExtra.payval

lemma amt : ∀ i, 1000 < score i (seat i) := by decide

lemma rowBound : ∀ i x, 0 < row i x ∧ row i x < 1000 := by decide

lemma seatSize : ∀ i, (seat i).card = 2 := by decide

lemma splitOld : ∀ i j, i ≠ j → ∀ x ∈ seat i, x ∉ seat j := by decide

lemma noBonus : ∀ i, (4 : Fin 8) ∉ seat i ∧ (5 : Fin 8) ∉ seat i := by decide

lemma coreCover : ∀ x : Fin 8, x = 4 ∨ x = 5 ∨ ∃ i, x ∈ seat i := by decide

lemma coreEnvy : ∀ i j, score i (seat i) < score i (seat j) ↔
    i.val = 0 ∧ j.val = 1 := by decide

lemma rigidCore (Y : Fin 3 → Finset (Fin 8)) (dis : is_partial_allocation Y)
    (paid : ∀ i, 1000 ≤ score i (Y i)) (sz : ∀ i, (Y i).card = 2) :
    ∀ i, seat i ⊆ Y i := by
  have must (i : Fin 3) (x : Fin 8) (D : Finset (Fin 8))
      (low : score i (univ \ insert x D) < 1000) (hs : Disjoint D (Y i)) : x ∈ Y i := by
    by_contra h
    have sub : Y i ⊆ univ \ insert x D := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro he
      rcases mem_insert.mp he with rfl|hd
      · exact h hy
      exact disjoint_left.mp hs hd hy
    exact low.not_ge ((paid i).trans (sum_le_sum_of_subset sub))
  have out (i j : Fin 3) (ne : i ≠ j) {x} (h : x ∈ Y i) : x ∉ Y j :=
    disjoint_left.mp (dis i j ne) h
  have core : (3 : Fin 8) ∈ Y 2 ∧ (0 ∈ Y 2 ∨ 2 ∈ Y 2) := by
    have small : ∀ x y : Fin 8, 1000 ≤ score 2 {x,y} →
        3 ∈ ({x,y} : Finset (Fin 8)) ∧ (0 ∈ ({x,y} : Finset (Fin 8)) ∨ 2 ∈ ({x,y} : Finset (Fin 8))) := by decide
    obtain ⟨x,y,_,e⟩ := card_eq_two.mp (sz 2)
    rw [e]
    exact small x y (e ▸ paid 2)
  have s : Disjoint ({3} : Finset (Fin 8)) (Y 1) := by simp [out 2 1 (by decide) core.1]
  have a := must 1 6 _ (by decide) s
  have b := must 1 7 _ (by decide) s
  have c := must 0 0 {6} (by decide) (by simp [out 1 0 (by decide) a])
  have d := core.2.resolve_left (out 0 2 (by decide) c)
  have e := must 0 1 {2,6,7} (by decide) (by
    simp [out 2 0 (by decide) d, out 1 0 (by decide) a, out 1 0 (by decide) b])
  intro i
  fin_cases i <;> simp [seat,EfxTwoExtra.X,insert_subset_iff,singleton_subset_iff]
  · exact ⟨c,e⟩
  · exact ⟨a,b⟩
  · exact ⟨d,core.1⟩

section Core
variable {n : ℕ} {f : Fin 3 → Fin n} {σ : Fin 8 → Fin n} {i : Fin 3}

def Safe (f : Fin 3 → Fin n) (σ : Fin 8 → Fin n) (i : Fin 3) :=
  ∀ j, i ≠ j → ∀ x ∈ bundle_of σ (f j),
    score i ((bundle_of σ (f j)).erase x) ≤ score i (bundle_of σ (f i))

lemma upper (T : Finset (Fin 8)) (avoid : ∀ g ∈ T, σ g ≠ f i) :
    score i (bundle_of σ (f i)) ≤ score i (univ \ T) := by
  apply sum_le_sum_of_subset
  exact fun g h => mem_sdiff.mpr ⟨mem_univ _,fun t => avoid g t (mem_filter.mp h).2⟩

lemma cost {p : ℕ} (h : p ≤ score i (bundle_of σ (f i))) (T : Finset (Fin 8))
    (low : score i (univ \ T) < p) : ¬ (∀ g ∈ T, σ g ≠ f i) :=
  fun e => low.not_ge (h.trans (upper T e))

lemma object (h : Safe f σ i) (j : Fin 3) (ne : i ≠ j) (x : Fin 8) (T Z : Finset (Fin 8))
    (no : x ∉ Z) (win : score i (univ \ T) < score i Z) :
    (∀ g ∈ T, σ g ≠ f i) → σ x = f j → (∀ g ∈ Z, σ g = f j) → False := by
  intro t e z
  have zx : Z ⊆ (bundle_of σ (f j)).erase x := by
    intro g hg
    exact mem_erase.mpr ⟨fun v => no (v ▸ hg), mem_filter.mpr ⟨mem_univ _,z g hg⟩⟩
  have b : score i Z ≤ score i ((bundle_of σ (f j)).erase x) := sum_le_sum_of_subset zx
  exact win.not_ge ((b.trans (h j ne x (mem_filter.mpr ⟨mem_univ _,e⟩))).trans (upper T t))

lemma forbid (inj : Function.Injective f)
    (pay : ∀ i, 1000 ≤ score i (bundle_of σ (f i)))
    (p : 1190 ≤ score 1 (bundle_of σ (f 1))) (q : 1240 ≤ score 2 (bundle_of σ (f 2)))
    (free : σ 4 ≠ f 1 ∧ σ 4 ≠ f 2 ∨ σ 5 ≠ f 1 ∧ σ 5 ≠ f 2) : False := by
  have h0 := cost (pay 0) {0,6} (by decide)
  have h1 := cost (pay 0) {0,7} (by decide)
  have h2 := cost p {4,6,7} (by decide)
  have h3 := cost p {5,6,7} (by decide)
  have h4 := cost p {3,4,5} (by decide)
  have h5 := cost q {0,3} (by decide)
  have h6 := cost q {0,4,5} (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6
  have ne01 : f 0 ≠ f 1 := inj.ne (by decide)
  have ne12 : f 1 ≠ f 2 := inj.ne (by decide)
  have ne02 : f 0 ≠ f 2 := inj.ne (by decide)
  grind (splits := 40) only

lemma impossible (inj : Function.Injective f) (sat : ∀ i, Safe f σ i)
    (pay : ∀ i, 1000 ≤ score i (bundle_of σ (f i)))
    (g : σ 4 = f 0 ∨ σ 4 = f 1 ∨ σ 4 = f 2)
    (h : σ 5 = f 0 ∨ σ 5 = f 1 ∨ σ 5 = f 2) : False := by
  have h0 := cost (pay 0) {0,6} (by decide)
  have h1 := cost (pay 0) {0,7} (by decide)
  have h2 := cost (pay 1) {3,6} (by decide)
  have h3 := cost (pay 1) {3,7} (by decide)
  have h4 := cost (pay 2) {0,3} (by decide)
  have h5 := cost (pay 2) {0,2,4} (by decide)
  have h6 := cost (pay 2) {0,2,5} (by decide)
  have h7 := cost (pay 2) {2,3,4} (by decide)
  have h8 := cost (pay 2) {2,3,5} (by decide)
  have h9 := cost (pay 2) {3,4,5} (by decide)
  have h10 := cost (pay 0) {1,2,6,7} (by decide)
  have h11 := cost (pay 1) {4,5,6,7} (by decide)
  have h12 := object (sat 1) 2 (by decide) 5 {3,4,5} {3,4} (by decide) (by decide)
  have h13 := object (sat 1) 2 (by decide) 2 {2,3,4,5} {3,4} (by decide) (by decide)
  have h14 := object (sat 1) 2 (by decide) 2 {2,3,4,5} {3,5} (by decide) (by decide)
  have h15 := object (sat 2) 0 (by decide) 1 {0,1,4,5} {0,4,5} (by decide) (by decide)
  have h16 := object (sat 0) 2 (by decide) 4 {0,2,3,4,5} {0,2} (by decide) (by decide)
  have h17 := object (sat 0) 2 (by decide) 5 {0,2,3,4,5} {0,2} (by decide) (by decide)
  have h18 := object (sat 0) 1 (by decide) 4 {2,3,4,6,7} {6,7} (by decide) (by decide)
  have h19 := object (sat 0) 1 (by decide) 5 {2,3,5,6,7} {6,7} (by decide) (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have ne01 : f 0 ≠ f 1 := inj.ne (by decide)
  have ne12 : f 1 ≠ f 2 := inj.ne (by decide)
  have ne02 : f 0 ≠ f 2 := inj.ne (by decide)
  grind (splits := 40) only

end Core
abbrev Agent (t : ℕ) := Fin (3 + t)
abbrev Item (t : ℕ) := Fin (8 + (t+t))
abbrev orig (t : ℕ) (i : Fin 3) : Agent t := Fin.castAdd t i
abbrev aux {t : ℕ} (i : Fin t) : Agent t := Fin.natAdd 3 i
abbrev core (t : ℕ) (x : Fin 8) : Item t := Fin.castAdd (t+t) x
abbrev left {t : ℕ} (i : Fin t) : Item t := Fin.natAdd 8 (Fin.castAdd t i)
abbrev right {t : ℕ} (i : Fin t) : Item t := Fin.natAdd 8 (Fin.natAdd t i)

noncomputable def crumb (t : ℕ) := ((8 + (t+t) : ℕ) : ℝ)⁻¹

lemma crumb_pos (t : ℕ) : 0 < crumb t := by unfold crumb; positivity

lemma crumb_le (t : ℕ) : crumb t ≤ 1 := by
  unfold crumb
  apply inv_le_one_of_one_le₀
  exact_mod_cast (show 1 ≤ 8+(t+t) by omega)

lemma crumb_total (t : ℕ) : ∑ _ : Item t, crumb t = 1 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, crumb, mul_inv_cancel₀]
  positivity

def lift (t : ℕ) (S : Finset (Fin 8)) := S.image (core t)
def X (t : ℕ) : Agent t → Finset (Item t) := Fin.addCases
  (fun i => lift t (seat i)) (fun i => {left i, right i})
noncomputable def U (t : ℕ) : Agent t → Item t → ℝ := Fin.addCases
  (fun i => Fin.addCases (fun x => (row i x : ℝ))
    (Fin.addCases (fun _ : Fin t => 990) (fun _ : Fin t => 1)))
  (fun i x => if x = left i ∨ x = right i then 600 else crumb t)

variable {t : ℕ}

lemma agentCases (i : Agent t) :
    (∃ j, i = orig t j) ∨ (∃ j, i = aux j) := by
  refine Fin.addCases (fun j => .inl ⟨j,rfl⟩) (fun j => .inr ⟨j,rfl⟩) i

lemma itemCases (x : Item t) :
    (∃ y, x = core t y) ∨ (∃ j, x = left j) ∨ (∃ j, x = right j) := by
  refine Fin.addCases (fun y => .inl ⟨y,rfl⟩) (fun z => .inr ?_) x
  refine Fin.addCases (fun j => .inl ⟨j,rfl⟩) (fun j => .inr ⟨j,rfl⟩) z

lemma coreInj (t : ℕ) : Function.Injective (core t) := by
  intro x y he
  exact Fin.castAdd_inj.mp he

lemma origInj (t : ℕ) : Function.Injective (orig t) := by
  intro x y he
  exact Fin.castAdd_inj.mp he

lemma separate (i : Fin 3) (j : Fin t) : orig t i ≠ aux j := by
  simp only [orig, aux, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma coreLeft (x : Fin 8) (j : Fin t) : core t x ≠ left j := by
  simp only [core, left, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma coreRight (x : Fin 8) (j : Fin t) : core t x ≠ right j := by
  simp only [core, right, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma lr (i j : Fin t) : left i ≠ right j := by
  simp only [left, right, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma leftInj : Function.Injective (@left t) := by
  intro i j he
  simp only [left, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at he ⊢
  omega

lemma rightInj : Function.Injective (@right t) := by
  intro i j he
  simp only [right, Fin.ext_iff, Fin.val_natAdd] at he ⊢
  omega

lemma origX (t : ℕ) (i : Fin 3) : X t (orig t i) = lift t (seat i) := by
  simp only [X,orig,Fin.addCases_left]

lemma auxX (i : Fin t) : X t (aux i) = {left i, right i} := by
  simp only [X,aux,Fin.addCases_right]

lemma origU (t : ℕ) (i : Fin 3) (x : Fin 8) : U t (orig t i) (core t x) = row i x := by
  simp only [U,orig,core,Fin.addCases_left]

lemma leftU (i : Fin 3) (j : Fin t) : U t (orig t i) (left j) = 990 := by
  simp only [U,orig,left,Fin.addCases_left,Fin.addCases_right]

lemma rightU (i : Fin 3) (j : Fin t) : U t (orig t i) (right j) = 1 := by
  simp only [U,orig,right,Fin.addCases_left,Fin.addCases_right]

lemma auxU (i : Fin t) (x : Item t) :
    U t (aux i) x = if x = left i ∨ x = right i then 600 else crumb t := by
  simp only [U,aux,Fin.addCases_right]

lemma liftScore (t : ℕ) (i : Fin 3) (S : Finset (Fin 8)) :
    additive_valuation (U t (orig t i)) (lift t S) = score i S := by
  unfold additive_valuation lift score EfxTwoExtra.payval
  rw [sum_image (coreInj t).injOn, Nat.cast_sum]
  exact sum_congr rfl fun x _ => origU t i x


lemma origPay (t : ℕ) (i : Fin 3) :
    1000 < additive_valuation (U t (orig t i)) (X t (orig t i)) := by
  rw [origX,liftScore]
  exact_mod_cast amt i

lemma auxPay (i : Fin t) : additive_valuation (U t (aux i)) (X t (aux i)) = 1200 := by
  rw [auxX,additive_valuation,sum_pair (lr i i),auxU,auxU,if_pos (.inl rfl),if_pos (.inr rfl)]
  norm_num

lemma bounds (i : Agent t) (x : Item t) : 0 < U t i x ∧ U t i x < 1000 := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases itemCases x with ⟨y,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [origU]
      exact_mod_cast rowBound i y
    · rw [leftU]; norm_num
    · rw [rightU]; norm_num
  rw [auxU]
  split
  · norm_num
  exact ⟨crumb_pos t,(crumb_le t).trans_lt (by norm_num)⟩

lemma paidOld (i : Agent t) : 1000 < additive_valuation (U t i) (X t i) := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact origPay _ _
  rw [auxPay]; norm_num

lemma sizes (i : Agent t) : (X t i).card = 2 := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origX, lift, card_image_of_injective _ (coreInj t), seatSize]
  rw [auxX, card_pair (lr i i)]

lemma spare (i : Agent t) (x : Fin 8) (hx : x = 4 ∨ x = 5) : core t x ∉ X t i := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origX]
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    have he := coreInj t e
    subst y
    rcases hx with rfl|rfl
    · exact (noBonus i).1 hy
    · exact (noBonus i).2 hy
  rw [auxX]
  simp [coreLeft, coreRight]

lemma cover (x : Item t) : x = core t 4 ∨ x = core t 5 ∨ ∃ i, x ∈ X t i := by
  rcases itemCases x with ⟨y,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rcases coreCover y with rfl|rfl|⟨i,h⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr ⟨orig t i, by rw [origX]; exact mem_image_of_mem _ h⟩)
  · exact .inr (.inr ⟨aux j, by rw [auxX]; simp⟩)
  · exact .inr (.inr ⟨aux j, by rw [auxX]; simp⟩)

lemma disjointOld (t : ℕ) : is_partial_allocation (X t) := by
  have mixed (i : Fin 3) (j : Fin t) : Disjoint (X t (orig t i)) (X t (aux j)) := by
    rw [origX, auxX, disjoint_left]
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp [coreLeft,coreRight]
  intro i j ne
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases agentCases j with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [origX,origX,disjoint_left]
    intro x hx hy
    obtain ⟨y,h,rfl⟩ := mem_image.mp hx
    obtain ⟨z,k,e⟩ := mem_image.mp hy
    have ez := coreInj t e
    subst z
    exact splitOld i j (fun e => ne (congrArg (orig t) e)) _ h k
  · exact mixed i j
  · exact (mixed j i).symm
  have ij : i ≠ j := fun e => ne (congrArg aux e)
  rw [auxX,auxX]
  rw [disjoint_left]
  intro x hi hj
  rcases mem_insert.mp hi with rfl|h
  · rcases mem_insert.mp hj with h|h
    · exact ij (leftInj h)
    exact lr i j (mem_singleton.mp h)
  have ex := mem_singleton.mp h
  subst x
  rcases mem_insert.mp hj with h|h
  · exact lr j i h.symm
  exact ij (rightInj (mem_singleton.mp h))

lemma testOld (i j : Agent t) (x : Item t) (hx : x ∈ X t j) :
    additive_valuation (U t i) ((X t j).erase x) < additive_valuation (U t i) (X t i) := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show ((X t j).erase x).card = 1 by
    rw [card_erase_of_mem hx, sizes])
  rw [e, additive_valuation, sum_singleton]
  exact (bounds i y).2.trans (paidOld i)


lemma envyOld (i j : Agent t) :
    additive_valuation (U t i) (X t i) < additive_valuation (U t i) (X t j) ↔
      i.val = 0 ∧ j.val = 1 := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases agentCases j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [origX, origX, liftScore, liftScore, Nat.cast_lt]
      exact coreEnvy i j
    rw [auxX, show additive_valuation (U t (orig t i)) {left j, right j} = 991 by
         rw [additive_valuation, sum_pair (lr j j), leftU, rightU]; norm_num]
    exact iff_of_false (by linarith only [origPay t i]) (by
      simp only [aux, Fin.val_natAdd]; omega)
  have paid : additive_valuation (U t (aux i)) (X t j) ≤ 2*(600:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ X t j, (600:ℝ) := by
        apply sum_le_sum
        intro x _
        rw [auxU]
        split_ifs <;> linarith only [crumb_le t]
      _ = _ := by rw [sum_const, nsmul_eq_mul, sizes]; norm_num
  rw [auxPay]
  exact iff_of_false (by linarith only [paid]) (by simp only [aux, Fin.val_natAdd]; omega)

lemma pool (i : Agent t) : additive_valuation (U t i) {core t 4,core t 5} < 1000 := by
  have ne : (4:Fin 8) ≠ 5 := by decide
  rw [additive_valuation,sum_pair ((coreInj t).ne ne)]
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origU,origU]
    have h : ∀ j, row j 4 + row j 5 < 1000 := by decide
    exact_mod_cast h i
  rw [auxU,auxU]
  simp only [coreLeft,coreRight, or_self, if_false]
  linarith only [crumb_le t]

lemma auxRequired (i : Fin t) (Y : Finset (Item t))
    (paid : 1000 ≤ additive_valuation (U t (aux i)) Y) : X t (aux i) ⊆ Y := by
  have must (x y : Item t) (covers : ∀ z ∈ X t (aux i), z = x ∨ z = y) : x ∈ Y := by
    by_contra h
    let w (z : Item t) := crumb t + if z = y then 600 else 0
    have cheap (z) (hz : z ∈ Y) : U t (aux i) z ≤ w z := by
      rw [auxU]
      unfold w
      split
      next hxy =>
        have eq := (covers z (by simpa [auxX] using hxy)).resolve_left (fun e => h (e ▸ hz))
        rw [if_pos eq]
        linarith only [crumb_pos t]
      split_ifs <;> linarith
    have low : additive_valuation (U t (aux i)) Y ≤ ∑ z, w z :=
      (sum_le_sum cheap).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro z _ _
        unfold w
        split <;> linarith only [crumb_pos t]))
    have base := paid.trans low
    unfold w at base
    rw [sum_add_distrib, crumb_total, sum_ite_eq', if_pos (mem_univ _)] at base
    linarith
  rw [auxX, insert_subset_iff, singleton_subset_iff]
  exact ⟨must _ (right i) (by simp [auxX]), must _ (left i) (by simp [auxX, or_comm])⟩

def extract (Y : Finset (Item t)) := univ.filter fun x : Fin 8 => core t x ∈ Y

lemma extractMem {x : Fin 8} {Y : Finset (Item t)} : x ∈ extract Y ↔ core t x ∈ Y := by
  simp [extract]

lemma unpad (Y : Agent t → Finset (Item t)) (dis : is_partial_allocation Y)
    (paid : ∀ i, 1000 ≤ additive_valuation (U t i) (Y i)) (i : Fin 3) :
    lift t (extract (Y (orig t i))) = Y (orig t i) := by
  have keepAux (j : Fin t) := auxRequired j (Y (aux j)) (paid _)
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨x,h,rfl⟩ := mem_image.mp hy
    exact extractMem.mp h
  intro y hy
  rcases itemCases y with ⟨x,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · exact mem_image_of_mem (core t) (extractMem.mpr hy)
  · exact (disjoint_left.mp (dis _ _ (separate i j)) hy (keepAux j (by simp [auxX]))).elim
  · exact (disjoint_left.mp (dis _ _ (separate i j)) hy (keepAux j (by simp [auxX]))).elim

lemma efficient (t : ℕ) : EfxRound.FullEff (U t) (X t) univ := by
  intro Y p dis _ sz paid
  have pay (i) : 1000 ≤ additive_valuation (U t i) (Y i) := (paidOld i).le.trans (paid i)
  let Z (i : Fin 3) := extract (Y (orig t i))
  have eq (i) : lift t (Z i) = Y (orig t i) := unpad Y dis pay i
  have d : is_partial_allocation Z := by
    intro i j ne
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (dis _ _ ((origInj t).ne ne)) (extractMem.mp x) (extractMem.mp y)
  have ok (i) : 1000 ≤ score i (Z i) := by
    have h := pay (orig t i)
    rw [← eq, liftScore] at h
    exact_mod_cast h
  have len (i) : (Z i).card = 2 := by
    rw [← card_image_of_injective _ (coreInj t)]
    change (lift t (Z i)).card = 2
    rw [eq,sz,sizes]
  have keep (i) : X t i ⊆ Y i := by
    rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [origX, ← eq]
      exact image_subset_image (rigidCore Z d ok len i)
    exact auxRequired i _ (pay _)
  intro i
  have same : X t i = Y i := eq_of_subset_of_card_le (keep i) (by rw [sz,sizes,sizes])
  change additive_valuation (U t i) (Y i) ≤ additive_valuation (U t i) (X t i)
  rw [same]

lemma fail (τ : Item t → Agent t) (ef : is_efx_goods (U t) τ)
    (paid : ∀ i, 1000 ≤ additive_valuation (U t i) (bundle_of τ i)) : False := by
  let f := orig t
  let σ (x : Fin 8) := τ (core t x)
  have dis : is_partial_allocation (bundle_of τ) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have eq (i) : lift t (bundle_of σ (f i)) = bundle_of τ (f i) := by
    have e : bundle_of σ (f i) = extract (bundle_of τ (orig t i)) := by
      ext x
      simp [extractMem, bundle_of, σ, f]
    rw [e]
    exact unpad _ dis paid i
  have pay (i) : 1000 ≤ score i (bundle_of σ (f i)) := by
    have h := paid (f i)
    rw [← eq] at h
    unfold f at h
    rw [liftScore] at h
    exact_mod_cast h
  have mapped (x : Fin 8) (hx : x = 4 ∨ x = 5) :
      σ x = f 0 ∨ σ x = f 1 ∨ σ x = f 2 := by
    rcases agentCases (σ x) with ⟨i,hi⟩|⟨j,hj⟩
    · have ci : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases ci i with rfl|rfl|rfl
      · exact .inl hi
      · exact .inr (.inl hi)
      · exact .inr (.inr hi)
    have hold := auxRequired j _ (paid (aux j))
    rw [auxX, insert_subset_iff, singleton_subset_iff] at hold
    have got : core t x ∈ bundle_of τ (aux j) := mem_filter.mpr ⟨mem_univ _,hj⟩
    have foreign (i : Fin 3) : σ x ≠ f i := fun e => separate i j (e.symm.trans hj)
    have high (i : Fin 3) :
        990 + row i x ≤ score i (bundle_of σ (f i)) := by
      have h := ef (f i) (aux j) (separate _ _) (right j) hold.2
      rw [← eq] at h
      have sub : ({core t x, left j} : Finset (Item t)) ⊆ (bundle_of τ (aux j)).erase (right j) :=
        insert_subset (mem_erase.mpr ⟨coreRight _ _,got⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨lr _ _,hold.1⟩))
      have le : additive_valuation (U t (f i)) {core t x, left j} ≤
          additive_valuation (U t (f i)) (lift t (bundle_of σ (f i))) :=
        (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => (bounds (f i) z).1.le)).trans h
      unfold f at le ⊢
      rw [liftScore,additive_valuation,sum_pair (coreLeft _ _),origU,leftU,add_comm] at le
      exact_mod_cast le
    have p := high 1
    have q := high 2
    rw [show row 1 x = 200 by rcases hx with rfl|rfl <;> decide] at p
    rw [show row 2 x = 250 by rcases hx with rfl|rfl <;> decide] at q
    exfalso
    apply forbid (origInj t) pay p q
    rcases hx with rfl|rfl
    · exact .inl ⟨foreign 1, foreign 2⟩
    · exact .inr ⟨foreign 1, foreign 2⟩
  apply impossible (origInj t) _ pay (mapped 4 (.inl rfl)) (mapped 5 (.inr rfl))
  intro i j ne x hx
  have mem : core t x ∈ bundle_of τ (f j) := by rw [← eq]; exact mem_image_of_mem _ hx
  have h := ef (f i) (f j) ((origInj t).ne ne) _ mem
  have del : (bundle_of τ (f j)).erase (core t x) = lift t ((bundle_of σ (f j)).erase x) := by
    rw [← eq, lift, lift, image_erase (coreInj t)]
  rw [del, ← eq] at h
  unfold f at h
  rw [liftScore, liftScore, Nat.cast_le] at h
  exact h

end EfxDoubleLoss
open EfxDoubleLoss Finset

theorem efx_efficient_two_spare_loss (n : ℕ) (hn : 3 ≤ n) :
    ∃ (u : Fin n → Fin (2*n+2) → ℝ) (X : Fin n → Finset (Fin (2*n+2))) (g h : Fin (2*n+2)),
      (∀ i x, 0 < u i x ∧ u i x < 1000) ∧
      is_partial_allocation X ∧ (∀ i, (X i).card = 2) ∧
      g ≠ h ∧ (∀ i, g ∉ X i ∧ h ∉ X i) ∧ (∀ x, x = g ∨ x = h ∨ ∃ i, x ∈ X i) ∧
      (∀ i, additive_valuation (u i) {g,h} < 1000 ∧ 1000 < additive_valuation (u i) (X i)) ∧
      (∀ i j, ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) <
        additive_valuation (u i) (X i)) ∧
      (∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) ↔
        i.val = 0 ∧ j.val = 1) ∧
      EfxRound.FullEff u X univ ∧
      ∀ σ, is_efx_goods u σ → ∃ i, additive_valuation (u i) (bundle_of σ i) < 1000 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2*(3+t)+2 = 8+(t+t) by omega]
  refine ⟨U t, X t, core t 4, core t 5, bounds, disjointOld t, sizes, (coreInj t).ne (by decide),
    fun i => ⟨spare i 4 (.inl rfl),spare i 5 (.inr rfl)⟩, cover,
    fun i => ⟨pool i, paidOld i⟩, testOld, envyOld, efficient t, ?_⟩
  intro σ h
  by_contra! paid
  exact EfxDoubleLoss.fail σ h paid
