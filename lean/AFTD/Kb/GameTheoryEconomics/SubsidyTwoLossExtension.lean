import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoTokenExtension
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# subsidy_two_loss_extension

Topic: fair_division   Node: 04413e43bb73

Provenance: original. Related work: OP-4525, IN-3421. Two short positions in the monotone goods subsidy problem, arXiv:2612.40813 §6. See state/campaigns/subsidy3421/BOX.md. Uses the two-slot assignment exchange from the earlier two-good extension.

Take n≥2 labels and n agents and three real value matrices V,X,Y, with labels indexing the first coordinate. Let δ be any real function on Fin n. Assume 0 ≤ δ(j) ≤ 1 and V(j,j) = δ(j) for all j. Assume V(j,i) ≤ δ(j) for all j,i, with the first index j fixed in this upper bound. For every j and i also assume V(j,i)−1 ≤ X(j,i) ≤ 0 and V(j,i)−1 ≤ Y(j,i) ≤ 0. Then there exist distinct labels x,y such that the table L given by L(x,i)=X(x,i), L(y,i)=Y(y,i), and L(j,i)=V(j,i) for j distinct from both, admits an envy-free assignment and subsidies in [0,1]. That is, there is a permutation of labels π and a payment s(i) in [0,1] per agent with L(π(j),i)+s(j)≤L(π(i),i)+s(i) for all i,j.
-/

open Finset Function
set_option maxHeartbeats 1200000
namespace SubsidyTwoLoss
variable {n : ℕ}

lemma select (hn : 2 ≤ n) (e : Fin n → ℝ)
    (D A B C : Fin n → Fin n → ℝ)
    (hde : ∀ i j, e j ≤ D i j)
    (htri : ∀ i j k, D i k ≤ D i j - e j + D j k)
    (ha : ∀ i j k, A i k ≤ D i j - e j + A j k)
    (hb : ∀ i j k, B i k ≤ D i j - e j + B j k)
    (haa : ∀ i, A i i ≤ e i)
    (hca : ∀ i j, i ≠ j → C i j ≤ A i i + e j)
    (hcb : ∀ i j, i ≠ j → C i j ≤ B j j + e i)
    (hex : ∀ i j, i ≠ j → min (C i j) (A i i + B j j) ≤ A j i + B i j) :
    ∃ i j, i ≠ j ∧ ∀ b, b ≠ i → b ≠ j →
      C i j ≤ min (D i b + B j j) (D j b + B i j) ∧
      C i j ≤ min (D j b + A i i) (D i b + A j i) := by
  classical
  let active := fun i => ∀ b, e i ≤ D i b
  let F := univ.filter active
  let E := fun i j => ∃ b, b ≠ i ∧ b ≠ j ∧ D j b + B i j < C i j
  let G := fun i j => ∃ b, b ≠ i ∧ b ≠ j ∧ D i b + A j i < C i j
  have hit (i j) (h : i ≠ j)
      (hi : ∀ b, b ≠ i → b ≠ j → e i ≤ D i b)
      (hj : ∀ b, b ≠ i → b ≠ j → e j ≤ D j b)
      (he : ¬ E i j) (hg : ¬ G i j) :
      ∀ b, b ≠ i → b ≠ j →
        C i j ≤ min (D i b + B j j) (D j b + B i j) ∧
        C i j ≤ min (D j b + A i i) (D i b + A j i) := by
    intro b bi bj
    exact ⟨le_min (by linarith only [hcb i j h, hi b bi bj])
      (le_of_not_gt (fun u => he ⟨b,bi,bj,u⟩)),
      le_min (by linarith only [hca i j h, hj b bi bj])
      (le_of_not_gt (fun u => hg ⟨b,bi,bj,u⟩))⟩
  by_contra bad
  have cover (i j) (h : i ≠ j)
      (hi : ∀ b, b ≠ i → b ≠ j → e i ≤ D i b)
      (hj : ∀ b, b ≠ i → b ≠ j → e j ≤ D j b) : E i j ∨ G i j := by
    by_cases u : E i j
    · exact Or.inl u
    exact Or.inr (Classical.byContradiction fun v => bad ⟨i,j,h,hit i j h hi hj u v⟩)
  have ne : F.Nonempty := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image univ e univ_nonempty
    exact ⟨i,mem_filter.mpr ⟨hi,fun b => (hm b (mem_univ _)).trans (hde i b)⟩⟩
  let inc := fun j => F.filter fun i => i ≠ j ∧ E i j
  obtain ⟨j,hj,hmax⟩ := exists_max_image F (fun j => (inc j).card) ne
  have aj : active j := (mem_filter.mp hj).2
  have rem : (univ.erase j).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    omega
  obtain ⟨z,hz,hm⟩ := exists_min_image (univ.erase j) (D j) rem
  have zj : z ≠ j := (mem_erase.mp hz).1
  have hnear (b) (bj : b ≠ j) : D j z ≤ D j b := hm b (mem_erase.mpr ⟨bj,mem_univ _⟩)
  have az' (b) (bj : b ≠ j) : e z ≤ D z b := by
    linarith only [hnear b bj, htri j z b]
  have ejz : E j z := by
    rcases cover j z zj.symm (fun b _ _ => aj b) (fun b bj _ => az' b bj) with h | ⟨b,bj,_,u⟩
    · exact h
    linarith only [hnear b bj, u, hca j z zj.symm, ha j z j]
  have az : active z := by
    intro b
    by_cases bj : b = j
    · subst b
      obtain ⟨v,vj,_,u⟩ := ejz
      linarith only [az' v vj, u, hcb j z zj.symm, hb z j z]
    exact az' b bj
  have ss : inc j ⊂ inc z := by
    constructor
    · intro i hi
      obtain ⟨ifin,ij,⟨b,_,bj,lt⟩⟩ := mem_filter.mp hi
      have ai : active i := (mem_filter.mp ifin).2
      have iz : i ≠ z := by
        intro eq
        subst i
        linarith only [lt,hnear b bj,hcb z j zj,hb j z j]
      refine mem_filter.mpr ⟨ifin,iz,?_⟩
      rcases cover i z iz (fun v _ _ => ai v) (fun v _ _ => az v) with p | ⟨v,_,_,gt⟩
      · exact p
      have crit := hex i j ij
      rcases min_le_iff.mp crit with w | w
      · linarith only [w, ha j z i, hnear b bj, lt, gt, hca i z iz, ai v, haa i]
      · linarith only [w, ha j z i, hnear b bj, lt, gt, hca i z iz, ai v, hcb i j ij]
    · intro back
      have jz : j ∈ inc z := mem_filter.mpr ⟨hj,zj.symm,ejz⟩
      exact (mem_filter.mp (back jz)).2.1 rfl
  exact (not_lt_of_ge (hmax z (mem_filter.mpr ⟨mem_univ _,az⟩))) (card_lt_card ss)
open TokenAssign

lemma cross (M : Mat n) (x y : Fin n) (h : x ≠ y) (u v : Col n) :
    W (update M y u) + W (update M x v) ≤
      max (W (update (update M x u) y v) + W M)
          (W (update M x u) + W (update M y v)) := by
  have z := two (update M x v) x y h (M x) u
  rw [update_idem, update_eq_self, update_idem,
      swap M x y h v u, swap M x y h v (M x), update_eq_self] at z
  rw [add_comm (W M), add_comm (W (update M y v))] at z
  exact z

lemma nonpos (M : Mat n) (h : ∀ j i, M j i ≤ 0) : W M ≤ 0 := by
  obtain ⟨π,hp⟩ := (opt M).2
  rw [hp]
  exact sum_nonpos fun i _ => h i _

lemma repl (M : Mat n) (h : ∀ j i, M j i ≤ 0)
    (v : Col n) (hv : ∀ i, v i ≤ 0) (k : Fin n) : W (update M k v) ≤ 0 := by
  apply nonpos
  intro j i
  by_cases e : j = k
  · simpa [e] using hv i
  simpa [e] using h j i

lemma keep (M X Y : Mat n) (x y : Fin n) (h : x ≠ y)
    (e : Fin n → ℝ) (hx : ∀ j i, M j i ≤ X j i + e j) :
    W (update M y (Y y)) ≤ W (update (update M x (X x)) y (Y y)) + e x := by
  have z := step (update M y (Y y)) x (M x) (X x) (e x) (hx x)
  rw [update_comm h.symm, update_eq_self, update_comm h.symm] at z
  exact z

lemma tri (M V : Mat n) (i j k : Fin n) (h : W M = 0) :
    -W (update M i (V k)) ≤ -W (update M i (M j)) + -W (update M j (V k)) := by
  by_cases p : i = j
  · subst i
    rw [update_eq_self,h]
    linarith
  linarith only [lower M i j p (V k), h]

lemma pair_bound (hn : 2 ≤ n) (M X Y : Mat n) (e : Fin n → ℝ)
    (hm : ∀ j i, M j i ≤ 0) (hz : W M = 0)
    (hx : ∀ j i, M j i ≤ X j i + e j)
    (hy : ∀ j i, M j i ≤ Y j i + e j) :
    ∃ x y : Fin n, x ≠ y ∧
      let K := update (update M x (X x)) y (Y y)
      ∀ b : Fin n, b ≠ x → b ≠ y →
        W (update K x (M b)) ≤ W K + e b ∧ W (update K y (M b)) ≤ W K + e b := by
  let D := fun i j => -W (update M i (M j)) + e j
  let A := fun i j => -W (update M i (X j))
  let B := fun i j => -W (update M i (Y j))
  let C := fun i j => -W (update (update M i (X i)) j (Y j))
  have dd (i j) : e j ≤ D i j := by
    unfold D
    linarith only [repl M hm (M j) (hm j) i]
  have dt (i j k) : D i k ≤ D i j - e j + D j k := by
    unfold D
    linarith only [tri M M i j k hz]
  have at' (i j k) : A i k ≤ D i j - e j + A j k := by
    unfold D A
    linarith only [tri M X i j k hz]
  have bt (i j k) : B i k ≤ D i j - e j + B j k := by
    unfold D B
    linarith only [tri M Y i j k hz]
  have aa (i) : A i i ≤ e i := by
    have z := step M i (M i) (X i) (e i) (hx i)
    rw [update_eq_self,hz] at z
    unfold A
    linarith only [z]
  have ca (i j) (h : i ≠ j) : C i j ≤ A i i + e j := by
    unfold C A
    rw [update_comm h]
    linarith only [keep M Y X j i h.symm e hy]
  have cb (i j) (h : i ≠ j) : C i j ≤ B j j + e i := by
    unfold C B
    linarith only [keep M X Y i j h e hx]
  have ce (i j) (h : i ≠ j) : min (C i j) (A i i + B j j) ≤ A j i + B i j := by
    unfold C A B
    rcases le_max_iff.mp (cross M i j h (X i) (Y j)) with z|z
    · exact min_le_of_left_le (by linarith only [z,hz])
    · exact min_le_of_right_le (by linarith only [z])
  obtain ⟨x,y,h,g⟩ := select hn e D A B C dd dt at' bt aa ca cb ce
  refine ⟨x,y,h,?_⟩
  intro K b bx by'
  obtain ⟨p,q⟩ := g b bx by'
  unfold C B D at p
  unfold C A D at q
  obtain ⟨p₁,p₂⟩ := le_min_iff.mp p
  obtain ⟨q₁,q₂⟩ := le_min_iff.mp q
  unfold K
  rw [update_comm h.symm, update_idem, update_idem]
  constructor
  · rcases le_max_iff.mp (two M x y h (M b) (Y y)) with z|z
    · linarith only [z,p₁,hz]
    · linarith only [z,p₂,hz]
  · rcases le_max_iff.mp (two M x y h (X x) (M b)) with z|z
    · linarith only [z,q₁,hz]
    · linarith only [z,q₂,hz]

lemma restore (K : Mat n) (x y b : Fin n)
    (hz : ∀ j, j ≠ x → j ≠ y → K j j = 0)
    (hm : ∀ j i, K j i ≤ 0)
    (r : ℝ) (hr : 0 ≤ r)
    (hx : W (update K x (K b)) ≤ W K + r)
    (hy : W (update K y (K b)) ≤ W K + r)
    (a : Fin n) (d : Fin n → Fin n) (hd : dup d a b) :
    ∑ i, K (d i) i ≤ W K + r := by
  classical
  by_contra! bad
  let S := univ.filter fun f : Fin n → Fin n =>
    W K + r < (∑ i, K (f i) i) ∧ ∃ c, dup f c b
  let moved := fun f : Fin n → Fin n => univ.filter fun i => f i ≠ i
  have ne : S.Nonempty := ⟨d,mem_filter.mpr ⟨mem_univ _,bad,a,hd⟩⟩
  obtain ⟨f,hf,ht⟩ := exists_min_image S (fun f => (moved f).card) ne
  obtain ⟨bad',c,du⟩ := (mem_filter.mp hf).2
  have cb : c ≠ b := by
    rintro rfl
    have bf := eq_perm f (fun r => add_right_cancel (du r))
    linarith only [by_row K f bf,bad',hr]
  have ub := bound K f c b cb du
  have cx : c ≠ x := fun e => by rw [e] at ub; exact bad'.not_ge (ub.trans hx)
  have cy : c ≠ y := fun e => by rw [e] at ub; exact bad'.not_ge (ub.trans hy)
  have fc : f c ≠ c := by
    intro h
    have q := du (fun i => if i = c then 1 else 0)
    simp only [cb.symm, if_false, if_true] at q
    have u := single_le_sum (s := univ) (f := fun i => if f i = c then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) (mem_univ c)
    rw [if_pos h] at u
    simp only [sum_ite_eq', mem_univ, if_true] at q
    linarith only [q,u]
  let g := update f c c
  have hg : g ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_,f c,?_⟩
    · have e := edit_general (fun u v => K v u) f c c
      unfold g
      linarith only [e,hz c cx cy,hm (f c) c,bad']
    intro t
    have e := edit_general (fun _ => t) f c c
    unfold g
    linarith only [du t,e]
  have ss : moved g ⊂ moved f := by
    constructor
    · intro j hj
      by_cases h : j = c
      · simp [moved,g,h] at hj
      simpa [moved,g,h] using hj
    intro ge
    have gi := ge (show c ∈ moved f from mem_filter.mpr ⟨mem_univ _,fc⟩)
    simp [moved,g] at gi
  exact (card_lt_card ss).not_ge (ht _ hg)

lemma prices (K : Mat n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h : ∀ (a b : Fin n) (d : Fin n → Fin n), dup d a b →
      ∑ i, K (d i) i ≤ W K + (1 - p b)) :
    ∃ (π : Equiv.Perm (Fin n)) (s : Fin n → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
      ∀ i j, (K (π j) i + p (π j)) + s j ≤ (K (π i) i + p (π i)) + s i := by
  apply (subsidy_iff_duplicate_welfare (fun i j => K j i + p j) 1).2
  intro a b d hd
  obtain ⟨π,hπ⟩ := (opt K).2
  refine ⟨π.symm,?_⟩
  have eq : ∑ i, K (π.symm i) i = W K := by
    rw [← Equiv.sum_comp π (fun i => K (π.symm i) i),hπ]
    simp
  rw [sum_add_distrib,sum_add_distrib,eq,Equiv.sum_comp π.symm p]
  linarith only [h a b d hd, hp a, hd p]

end SubsidyTwoLoss

open SubsidyTwoLoss TokenAssign
set_option maxHeartbeats 2500000

theorem subsidy_two_loss_extension {n : ℕ} (hn : 2 ≤ n)
    (V X Y : Fin n → Fin n → ℝ) (δ : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ δ j ∧ δ j ≤ 1)
    (hV : ∀ j i, V j i ≤ δ j) (hd : ∀ j, V j j = δ j)
    (hX : ∀ j i, V j i - 1 ≤ X j i ∧ X j i ≤ 0)
    (hY : ∀ j i, V j i - 1 ≤ Y j i ∧ Y j i ≤ 0) :
    ∃ x y : Fin n, x ≠ y ∧
      let L := Function.update (Function.update V x (X x)) y (Y y)
      ∃ (π : Equiv.Perm (Fin n)) (s : Fin n → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
        ∀ i j, L (π j) i + s j ≤ L (π i) i + s i := by
  classical
  let M := fun j i => V j i - δ j
  let e := fun j => 1 - δ j
  have hm (j i) : M j i ≤ 0 := sub_nonpos.mpr (hV j i)
  have hd' (i) : M i i = 0 := sub_eq_zero.mpr (hd i)
  have hz := TokenAssign.zero M hm hd'
  have hx (j i) : M j i ≤ X j i + e j := by
    unfold M e
    linarith only [(hX j i).1]
  have hy (j i) : M j i ≤ Y j i + e j := by
    unfold M e
    linarith only [(hY j i).1]
  obtain ⟨x,y,h,hb⟩ := pair_bound hn M X Y e hm hz hx hy
  let K := update (update M x (X x)) y (Y y)
  let p := fun j => if j = x ∨ j = y then (0 : ℝ) else δ j
  have pp (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    unfold p
    split
    · norm_num
    · exact hp i
  have kn (j i) : K j i ≤ 0 := by
    by_cases jy : j = y
    · simpa [K,jy] using (hY y i).2
    by_cases jx : j = x
    · simpa [K,jx,h] using (hX x i).2
    simpa [K,jx,jy] using hm j i
  have kd (j) (jx : j ≠ x) (jy : j ≠ y) : K j j = 0 := by
    simpa [K,jx,jy] using hd' j
  have kx : W (update K y (K x)) ≤ W K + 1 := by
    have z := two M x y h (X x) (X x)
    have t := keep M Y X y x h.symm e hy
    rw [update_comm h.symm] at t
    have n := repl M hm (X x) (fun i => (hX x i).2) y
    have l : e y ≤ 1 := sub_le_self _ (hp y).1
    unfold K
    rw [update_of_ne h,update_self,update_idem]
    simp only [add_comm (W (update M y (X x))),max_self] at z
    linarith only [z,hz,t,n,l]
  have ky : W (update K x (K y)) ≤ W K + 1 := by
    have z := two M x y h (Y y) (Y y)
    have t := keep M X Y x y h e hx
    have n := repl M hm (Y y) (fun i => (hY y i).2) x
    have l : e x ≤ 1 := sub_le_self _ (hp x).1
    unfold K
    rw [update_self,update_comm h.symm,update_idem]
    simp only [add_comm (W (update M y (Y y))),max_self] at z
    linarith only [z,hz,t,n,l]
  have good (b) : W (update K x (K b)) ≤ W K + (1 - p b) ∧
      W (update K y (K b)) ≤ W K + (1 - p b) := by
    by_cases bx : b = x
    · subst b
      rw [update_eq_self,show p x = 0 by simp [p],sub_zero]
      exact ⟨by linarith, kx⟩
    by_cases by' : b = y
    · subst b
      rw [update_eq_self,show p y = 0 by simp [p],sub_zero]
      exact ⟨ky,by linarith⟩
    rw [show p b = δ b by simp [p,bx,by'],show K b = M b by simp [K,bx,by']]
    exact hb b bx by'
  have EF := prices K p (fun i => (pp i).1)
    (fun a b => restore K x y b kd kn (1 - p b) (sub_nonneg.mpr (pp b).2)
      (good b).1 (good b).2 a)
  refine ⟨x,y,h,?_⟩
  intro L
  have eq (j i) : L j i = K j i + p j := by
    by_cases jy : j = y
    · simp [L,K,p,jy]
    by_cases jx : j = x
    · simp [L,K,p,jx,h]
    simp [L,K,p,M,jx,jy]
  simpa only [eq] using EF
