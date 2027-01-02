import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_efficient_one_spare_loss

Topic: fair_division   Node: 8025017974a8

Provenance: original. Related work: OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Experiments 102726 and 102750. One-spare lower bound for efx_efficient_envy_threshold.

For every natural n with 4 ≤ n, there exist u on Fin n by Fin (2*n+1) with real values, a bundle assignment X and one good g. All of these are existentially quantified. The following requirements hold together. For each i and each good x, 0 < u(i,x) < the additive value to i of X(i). X is partial with disjoint bundles, each of cardinality two. For each i, g is outside X(i), and each good is g or in some X(i). Each i strictly prefers X(i) to the singleton {g}. For every i,j including equal indices and every x in X(j), the value to i of X(j) without x is strictly less than her own payment. The payment of i is strictly below her value of X(j) if and only if the zero-based indices (i,j) are (0,1) or (2,3). Every disjoint assignment Y of subsets of these goods paying each agent at least her value for her own X bundle satisfies X(i) ⊆ Y(i) for all i. Also require Pareto efficiency under the multiset of sizes explicitly. For every disjoint partial Y on all the goods and permutation p with |Y(i)|=|X(p(i))| for all i, if each i receives at least her old payment, each i receives at most her old payment. Finally, for every complete allocation σ satisfying is_efx_goods u σ, some i receives strictly less than her value of X(i).
-/

set_option maxHeartbeats 900000
namespace EfxPairLoss
open Finset

def row : Fin 4 → Fin 9 → ℕ :=
  ![![80,20,55,55,1,1,1,1,1],
    ![1,1,50,50,80,1,1,1,30],
    ![1,1,1,1,80,20,55,55,1],
    ![80,1,1,1,1,1,50,50,30]]

def seat : Fin 4 → Finset (Fin 9) := ![{0,1},{2,3},{4,5},{6,7}]

def score (i : Fin 4) (S : Finset (Fin 9)) := ∑ x ∈ S, row i x

lemma amt : ∀ i, score i (seat i) = 100 := by decide

lemma rowBound : ∀ i x, 0 < row i x ∧ row i x < 100 := by decide

lemma seatSize : ∀ i, (seat i).card = 2 := by decide

lemma splitOld : ∀ i j, i ≠ j → ∀ x ∈ seat i, x ∉ seat j := by decide

lemma noBonus : ∀ i, (8 : Fin 9) ∉ seat i := by decide

lemma coreCover : ∀ x : Fin 9, x = 8 ∨ ∃ i, x ∈ seat i := by decide

lemma coreEnvy : ∀ i j, 100 < score i (seat j) ↔
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) := by decide

lemma coreObjection : ∀ i, ∃ j, j ≠ i ∧ ∃ x ∈ insert (8 : Fin 9) (seat i),
    100 < score j ((insert 8 (seat i)).erase x) := by decide

lemma rigidCore (Y : Fin 4 → Finset (Fin 9)) (dis : is_partial_allocation Y)
    (paid : ∀ i, 100 ≤ score i (Y i)) : ∀ i, seat i ⊆ Y i := by
  have must (i : Fin 4) (x : Fin 9) (D : Finset (Fin 9))
      (low : score i (univ \ insert x D) < 100) (hs : Disjoint D (Y i)) : x ∈ Y i := by
    by_contra h
    have sub : Y i ⊆ univ \ insert x D := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro he
      rcases mem_insert.mp he with rfl|hd
      · exact h hy
      exact disjoint_left.mp hs hd hy
    exact low.not_ge ((paid i).trans (sum_le_sum_of_subset sub))
  have out (i j : Fin 4) (ne : i ≠ j) {x} (h : x ∈ Y i) : x ∉ Y j :=
    disjoint_left.mp (dis i j ne) h
  have take0 (h : 0 ∉ Y 0) : 2 ∈ Y 0 ∧ 3 ∈ Y 0 :=
    ⟨must 0 2 {0} (by decide) (by simp [h]), must 0 3 {0} (by decide) (by simp [h])⟩
  have take1 (h : 2 ∈ Y 0 ∧ 3 ∈ Y 0) : 4 ∈ Y 1 ∧ 8 ∈ Y 1 := by
    have t : Disjoint ({2,3} : Finset (Fin 9)) (Y 1) := by
      simp [out 0 1 (by decide) h.1, out 0 1 (by decide) h.2]
    exact ⟨must 1 4 _ (by decide) t, must 1 8 _ (by decide) t⟩
  have take2 (h : 4 ∉ Y 2) : 6 ∈ Y 2 ∧ 7 ∈ Y 2 :=
    ⟨must 2 6 {4} (by decide) (by simp [h]), must 2 7 {4} (by decide) (by simp [h])⟩
  have take3 (h : 6 ∈ Y 2 ∧ 7 ∈ Y 2) : 0 ∈ Y 3 ∧ 8 ∈ Y 3 := by
    have t : Disjoint ({6,7} : Finset (Fin 9)) (Y 3) := by
      simp [out 2 3 (by decide) h.1, out 2 3 (by decide) h.2]
    exact ⟨must 3 0 _ (by decide) t, must 3 8 _ (by decide) t⟩
  have a : 0 ∈ Y 0 := by
    by_contra no
    obtain ⟨b,g⟩ := take1 (take0 no)
    exact out 1 3 (by decide) g (take3 (take2 (out 1 2 (by decide) b))).2
  have c : 4 ∈ Y 2 := by
    by_contra no
    exact out 0 3 (by decide) a (take3 (take2 no)).1
  have s1 : Disjoint ({4} : Finset (Fin 9)) (Y 1) := by simp [out 2 1 (by decide) c]
  have s3 : Disjoint ({0} : Finset (Fin 9)) (Y 3) := by simp [out 0 3 (by decide) a]
  have b := must 1 2 _ (by decide) s1
  have b' := must 1 3 _ (by decide) s1
  have d := must 3 6 _ (by decide) s3
  have d' := must 3 7 _ (by decide) s3
  have a' := must 0 1 {2,3} (by decide) (by simp [out 1 0 (by decide) b, out 1 0 (by decide) b'])
  have c' := must 2 5 {6,7} (by decide) (by simp [out 3 2 (by decide) d, out 3 2 (by decide) d'])
  intro i
  fin_cases i <;> simp [seat, insert_subset_iff, singleton_subset_iff]
  · exact ⟨a,a'⟩
  · exact ⟨b,b'⟩
  · exact ⟨c,c'⟩
  · exact ⟨d,d'⟩

abbrev Agent (t : ℕ) := Fin (4 + t)
abbrev Item (t : ℕ) := Fin (9 + (t+t))
abbrev orig (t : ℕ) (i : Fin 4) : Agent t := Fin.castAdd t i
abbrev aux {t : ℕ} (i : Fin t) : Agent t := Fin.natAdd 4 i
abbrev core (t : ℕ) (x : Fin 9) : Item t := Fin.castAdd (t+t) x
abbrev left {t : ℕ} (i : Fin t) : Item t := Fin.natAdd 9 (Fin.castAdd t i)
abbrev right {t : ℕ} (i : Fin t) : Item t := Fin.natAdd 9 (Fin.natAdd t i)
abbrev bonus (t : ℕ) : Item t := core t 8

def lift (t : ℕ) (S : Finset (Fin 9)) := S.image (core t)
def X (t : ℕ) : Agent t → Finset (Item t) := Fin.addCases
  (fun i => lift t (seat i)) (fun i => {left i, right i})
def U (t : ℕ) : Agent t → Item t → ℝ := Fin.addCases
  (fun i => Fin.addCases (fun x => (row i x : ℝ))
    (Fin.addCases (fun _ : Fin t => 80) (fun _ : Fin t => 1)))
  (fun i x => if x = left i ∨ x = right i then 2*(t:ℝ)+10 else 1)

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

lemma separate (i : Fin 4) (j : Fin t) : orig t i ≠ aux j := by
  simp only [orig, aux, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma coreLeft (x : Fin 9) (j : Fin t) : core t x ≠ left j := by
  simp only [core, left, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma coreRight (x : Fin 9) (j : Fin t) : core t x ≠ right j := by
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

lemma origX (t : ℕ) (i : Fin 4) : X t (orig t i) = lift t (seat i) := by
  simp only [X,orig,Fin.addCases_left]

lemma auxX (i : Fin t) : X t (aux i) = {left i, right i} := by
  simp only [X,aux,Fin.addCases_right]

lemma origU (t : ℕ) (i : Fin 4) (x : Fin 9) : U t (orig t i) (core t x) = row i x := by
  simp only [U,orig,core,Fin.addCases_left]

lemma leftU (i : Fin 4) (j : Fin t) : U t (orig t i) (left j) = 80 := by
  simp only [U,orig,left,Fin.addCases_left,Fin.addCases_right]

lemma rightU (i : Fin 4) (j : Fin t) : U t (orig t i) (right j) = 1 := by
  simp only [U,orig,right,Fin.addCases_left,Fin.addCases_right]

lemma auxU (i : Fin t) (x : Item t) :
    U t (aux i) x = if x = left i ∨ x = right i then 2*(t:ℝ)+10 else 1 := by
  simp only [U,aux,Fin.addCases_right]

lemma liftScore (t : ℕ) (i : Fin 4) (S : Finset (Fin 9)) :
    additive_valuation (U t (orig t i)) (lift t S) = score i S := by
  unfold additive_valuation lift score
  rw [sum_image (coreInj t).injOn, Nat.cast_sum]
  exact sum_congr rfl fun x _ => origU t i x

lemma origPay (t : ℕ) (i : Fin 4) : additive_valuation (U t (orig t i)) (X t (orig t i)) = 100 := by
  rw [origX,liftScore,amt]
  norm_num

lemma auxPay (i : Fin t) : additive_valuation (U t (aux i)) (X t (aux i)) = 2*(2*(t:ℝ)+10) := by
  rw [auxX,additive_valuation,sum_pair (lr i i),auxU,auxU,if_pos (.inl rfl),if_pos (.inr rfl)]
  ring

lemma bounds (i : Agent t) (x : Item t) :
    0 < U t i x ∧ U t i x < additive_valuation (U t i) (X t i) := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origPay]
    rcases itemCases x with ⟨y,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [origU]
      exact_mod_cast rowBound i y
    · rw [leftU]; norm_num
    · rw [rightU]; norm_num
  rw [auxU, auxPay]
  split_ifs <;> constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) t]

lemma sizes (i : Agent t) : (X t i).card = 2 := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origX, lift, card_image_of_injective _ (coreInj t), seatSize]
  rw [auxX, card_pair (lr i i)]

lemma spare (i : Agent t) : bonus t ∉ X t i := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origX]
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact noBonus i ((coreInj t e) ▸ hy)
  rw [auxX]
  simp [bonus, coreLeft, coreRight]

lemma cover (x : Item t) : x = bonus t ∨ ∃ i, x ∈ X t i := by
  rcases itemCases x with ⟨y,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rcases coreCover y with rfl|⟨i,h⟩
    · exact .inl rfl
    exact .inr ⟨orig t i, by rw [origX]; exact mem_image_of_mem _ h⟩
  · exact .inr ⟨aux j, by rw [auxX]; simp⟩
  · exact .inr ⟨aux j, by rw [auxX]; simp⟩

lemma disjointOld (t : ℕ) : is_partial_allocation (X t) := by
  have mixed (i : Fin 4) (j : Fin t) : Disjoint (X t (orig t i)) (X t (aux j)) := by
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
  exact (bounds i y).2

lemma envyOld (i j : Agent t) :
    additive_valuation (U t i) (X t i) < additive_valuation (U t i) (X t j) ↔
      (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) := by
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origPay]
    rcases agentCases j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [origX, liftScore]
      simp only [orig, Fin.val_castAdd]
      exact_mod_cast coreEnvy i j
    rw [auxX, additive_valuation, sum_pair (lr j j), leftU, rightU]
    norm_num [aux, Fin.val_natAdd]
    omega
  have paid : additive_valuation (U t (aux i)) (X t j) ≤ 2*(2*(t:ℝ)+10) := by
    calc
      _ ≤ ∑ _x ∈ X t j, (2*(t:ℝ)+10) := by
        apply sum_le_sum
        intro x _
        rw [auxU]
        split_ifs <;> linarith only [Nat.cast_nonneg (α := ℝ) t]
      _ = _ := by rw [sum_const, nsmul_eq_mul, sizes]; norm_num
  rw [auxPay]
  simp only [aux, Fin.val_natAdd] at *
  exact iff_of_false paid.not_gt (by omega)

lemma auxRequired (i : Fin t) (Y : Finset (Item t))
    (paid : additive_valuation (U t (aux i)) (X t (aux i)) ≤ additive_valuation (U t (aux i)) Y) :
    X t (aux i) ⊆ Y := by
  rw [auxPay] at paid
  have must (x y : Item t) (covers : ∀ z ∈ X t (aux i), z = x ∨ z = y) : x ∈ Y := by
    by_contra h
    let w (z : Item t) := (1:ℝ) + if z = y then 2*(t:ℝ)+10 else 0
    have cheap (z) (hz : z ∈ Y) : U t (aux i) z ≤ w z := by
      rw [auxU]
      unfold w
      split
      next hxy =>
        have eq := (covers z (by simpa [auxX] using hxy)).resolve_left (fun e => h (e ▸ hz))
        rw [if_pos eq]
        linarith
      split_ifs <;> linarith only [Nat.cast_nonneg (α := ℝ) t]
    have low : additive_valuation (U t (aux i)) Y ≤ ∑ z, w z :=
      (sum_le_sum cheap).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro z _ _
        unfold w
        split <;> positivity))
    have base := paid.trans low
    unfold w at base
    rw [sum_add_distrib, sum_const, sum_ite_eq', if_pos (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul] at base
    push_cast at base
    linarith
  rw [auxX, insert_subset_iff, singleton_subset_iff]
  exact ⟨must _ (right i) (by simp [auxX]), must _ (left i) (by simp [auxX, or_comm])⟩

def extract (Y : Finset (Item t)) := univ.filter fun x : Fin 9 => core t x ∈ Y

lemma extractMem {x : Fin 9} {Y : Finset (Item t)} : x ∈ extract Y ↔ core t x ∈ Y := by
  simp [extract]

lemma preserve (Y : Agent t → Finset (Item t)) (dis : is_partial_allocation Y)
    (paid : ∀ i, additive_valuation (U t i) (X t i) ≤ additive_valuation (U t i) (Y i)) :
    ∀ i, X t i ⊆ Y i := by
  have keepAux (j : Fin t) := auxRequired j (Y (aux j)) (paid _)
  let Z (i : Fin 4) := extract (Y (orig t i))
  have eq (i) : lift t (Z i) = Y (orig t i) := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨x,h,rfl⟩ := mem_image.mp hy
      exact extractMem.mp h
    intro y hy
    rcases itemCases y with ⟨x,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · exact mem_image_of_mem (core t) (extractMem.mpr hy)
    · exact (disjoint_left.mp (dis _ _ (separate i j)) hy (keepAux j (by simp [auxX]))).elim
    · exact (disjoint_left.mp (dis _ _ (separate i j)) hy (keepAux j (by simp [auxX]))).elim
  have d : is_partial_allocation Z := by
    intro i j ne
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (dis _ _ ((origInj t).ne ne)) (extractMem.mp x) (extractMem.mp y)
  have ok (i) : 100 ≤ score i (Z i) := by
    have h := paid (orig t i)
    rw [origPay, ← eq, liftScore] at h
    exact_mod_cast h
  intro i
  rcases agentCases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [origX, ← eq]
    exact image_subset_image (rigidCore Z d ok i)
  exact keepAux i

lemma efficient (t : ℕ) : EfxRound.FullEff (U t) (X t) univ := by
  intro Y p dis _ sz paid i
  have keep := preserve Y dis paid i
  have eq : X t i = Y i :=
    eq_of_subset_of_card_le keep (by rw [sz,sizes,sizes])
  change additive_valuation (U t i) (Y i) ≤ additive_valuation (U t i) (X t i)
  rw [eq]

lemma obstacle (j : Agent t) :
    ∃ i, i ≠ j ∧ ∃ x ∈ insert (bonus t) (X t j),
      additive_valuation (U t i) (X t i) <
        additive_valuation (U t i) ((insert (bonus t) (X t j)).erase x) := by
  rcases agentCases j with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨i,ne,x,hx,bad⟩ := coreObjection j
    have eq : insert (bonus t) (X t (orig t j)) = lift t (insert 8 (seat j)) := by
      rw [origX, lift, lift, image_insert]
    have eq' : (lift t (insert 8 (seat j))).erase (core t x) =
        lift t ((insert 8 (seat j)).erase x) := (image_erase (coreInj t) _ x).symm
    refine ⟨orig t i, (origInj t).ne ne, core t x, ?_, ?_⟩
    · rw [eq]
      exact mem_image_of_mem _ hx
    rw [origPay, eq, eq', liftScore]
    exact_mod_cast bad
  refine ⟨orig t 1, separate _ _, right j, ?_, ?_⟩
  · rw [auxX]
    simp
  have eq : (insert (bonus t) {left j, right j} : Finset (Item t)).erase (right j) =
      {bonus t, left j} := by
    have e : bonus t ≠ right j := coreRight _ _
    have f := lr j j
    ext y
    simp only [mem_erase, mem_insert, mem_singleton]
    grind
  rw [origPay, auxX, eq, additive_valuation, sum_pair (coreLeft 8 j), leftU, origU,
    show row 1 8 = 30 by decide]
  norm_num

lemma fail (σ : Item t → Agent t) (ef : is_efx_goods (U t) σ) :
    ∃ i, additive_valuation (U t i) (bundle_of σ i) < additive_valuation (U t i) (X t i) := by
  by_contra! paid
  have dis : is_partial_allocation (bundle_of σ) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have keep := preserve (bundle_of σ) dis paid
  let j := σ (bonus t)
  have own : bonus t ∈ bundle_of σ j := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have sub := insert_subset own (keep j)
  obtain ⟨i,ne,x,hx,bad⟩ := obstacle j
  have eq : X t i = bundle_of σ i := by
    refine Subset.antisymm (keep i) ?_
    intro y hy
    rcases cover y with rfl|⟨k,h⟩
    · exact (disjoint_left.mp (dis _ _ ne) hy own).elim
    by_cases ik : i = k
    · exact ik.symm ▸ h
    exact (disjoint_left.mp (dis _ _ ik) hy (keep k h)).elim
  have test := ef i j ne x (sub hx)
  rw [← eq] at test
  exact bad.not_ge ((sum_le_sum_of_subset_of_nonneg (erase_subset_erase x sub)
    (fun y _ _ => (bounds i y).1.le)).trans test)

end EfxPairLoss
open EfxPairLoss Finset

theorem efx_efficient_one_spare_loss (n : ℕ) (hn : 4 ≤ n) :
    ∃ (u : Fin n → Fin (2*n+1) → ℝ) (X : Fin n → Finset (Fin (2*n+1))) (g : Fin (2*n+1)),
      (∀ i x, 0 < u i x ∧ u i x < additive_valuation (u i) (X i)) ∧
      is_partial_allocation X ∧ (∀ i, (X i).card = 2) ∧
      (∀ i, g ∉ X i) ∧ (∀ x, x = g ∨ ∃ i, x ∈ X i) ∧
      (∀ i, additive_valuation (u i) {g} < additive_valuation (u i) (X i)) ∧
      (∀ i j, ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) <
        additive_valuation (u i) (X i)) ∧
      (∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) ↔
        (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3)) ∧
      (∀ Y, is_partial_allocation Y →
        (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
        ∀ i, X i ⊆ Y i) ∧
      (∀ (Y : Fin n → Finset (Fin (2*n+1))) (p : Equiv.Perm (Fin n)), is_partial_allocation Y →
          (∀ i, Y i ⊆ Finset.univ) → (∀ i, (Y i).card = (X (p i)).card) →
          (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
          ∀ i, additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) ∧
      ∀ σ, is_efx_goods u σ → ∃ i, additive_valuation (u i) (bundle_of σ i) <
        additive_valuation (u i) (X i) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2*(4+t)+1 = 9+(t+t) by omega]
  exact ⟨U t, X t, bonus t, bounds, disjointOld t, sizes, spare, cover,
    fun i => by rw [additive_valuation,sum_singleton]; exact (bounds i _).2,
    testOld, envyOld, preserve, efficient t, fail⟩
