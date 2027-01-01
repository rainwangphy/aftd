import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankColorTriples

/-!
# unit_rank_companion_coloring

Topic: social_choice   Node: 7ea82960e412

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Coloring after marking four rows in the transfer argument.

Let T record an n-row table of natural triples, T(i,f) being the sum of the integer-valued function f over row i. Its total equals three copies of ranks 0 through n−1 plus one z and minus one z+1, tested against all f. Four rows S have triples (z,L(i),H(i)). There are a,c in S and natural labels R,B,G for the rows outside S giving their triples for every f. The labels R outside S are injective, and together with L(a) and H(c) are all distinct and avoid z,z+1. Every rank r below n except z occurs either as B outside S or in some marked row i as a companion, so T(i) records (z,r,u) for some u, i differs from c and if i=a then r=H(i).
-/

private lemma unit_rank_third_color (j k : Fin 3) : ∃ v : Fin 3, v ≠ j ∧ v ≠ k := by
  revert j k
  decide

theorem unit_rank_companion_coloring (n z : ℕ) (T : Fin n → (ℕ → ℤ) → ℤ)
    (S : Finset (Fin n)) (sz : S.card = 4) (L H : Fin n → ℕ)
    (inS : ∀ i ∈ S, ∀ f, T i f = f z + f (L i) + f (H i))
    (row : ∀ i, ∃ a b c, ∀ f, T i f = f a + f b + f c)
    (pool : ∀ f, (∑ i, T i f) + f (z+1) = 3 * ∑ r : Fin n, f r.val + f z) :
    ∃ (R B G : Fin n → ℕ) (a c : Fin n), a ∈ S ∧ c ∈ S ∧ L a ≠ H c ∧
      L a ≠ z ∧ H c ≠ z ∧ L a ≠ z+1 ∧ H c ≠ z+1 ∧
      Set.InjOn R (↑Sᶜ) ∧
      (∀ i ∉ S, (∀ f, T i f = f (R i) + f (B i) + f (G i)) ∧
          R i ≠ L a ∧ R i ≠ H c ∧ R i ≠ z ∧ R i ≠ z+1) ∧
      ∀ r : ℕ, r < n → r ≠ z →
        (∃ i ∉ S, B i = r) ∨ ∃ i ∈ S, ∃ u, (∀ f, T i f = f z + f r + f u) ∧
          i ≠ c ∧ (i = a → r = H i) := by
  classical
  let E := S.orderEmbOfFin sz
  let x := E 0
  let Y : Fin 3 → Fin n := fun j => E j.succ
  have xe (i) : x ≠ Y i := E.injective.ne (Fin.succ_ne_zero i).symm
  have ye : Function.Injective Y := fun _ _ h => Fin.succ_injective _ (E.injective h)
  have xin : x ∈ S := S.orderEmbOfFin_mem sz _
  have yin (j) : Y j ∈ S := S.orderEmbOfFin_mem sz _
  have se : S = {x,Y 0,Y 1,Y 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.subset_iff,xin,yin]
    · rw [sz]
      simp [xe,ye.ne (show (0:Fin 3) ≠ 1 by decide),ye.ne (show (0:Fin 3) ≠ 2 by decide),
        ye.ne (show (1:Fin 3) ≠ 2 by decide)]
  choose d e g h using row
  let U (i : Fin n) : Fin 3 → ℕ :=
    if i = x then ![z+1,L x,H x] else
    if i = Y 0 then L ∘ Y else if i = Y 1 then H ∘ Y else
    if i = Y 2 then fun _ => z else ![d i,e i,g i]
  have ux : U x = ![z+1,L x,H x] := if_pos rfl
  have u0 : U (Y 0) = L ∘ Y := by simp [U,(xe 0).symm]
  have u1 : U (Y 1) = H ∘ Y := by simp [U,(xe 1).symm,ye.eq_iff]
  have u2 : U (Y 2) = fun _ => z := by simp [U,(xe 2).symm,ye.eq_iff]
  have out (i) (hi : i ∉ S) (f : ℕ → ℤ) : (∑ v, f (U i v)) = T i f := by
    simp only [se,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [U,hi,h,Fin.sum_univ_three]
  have regular (f : ℕ → ℤ) : (∑ i, ∑ v, f (U i v)) = 3 * ∑ r : Fin n, f r.val := by
    have outside : ∑ i ∈ Sᶜ, ∑ v, f (U i v) = ∑ i ∈ Sᶜ, T i f :=
      Finset.sum_congr rfl (fun i hi => out i (Finset.mem_compl.mp hi) f)
    have special : (∑ i ∈ S, ∑ v, f (U i v)) + f z = (∑ i ∈ S, T i f) + f (z+1) := by
      rw [se]
      simp [xe,ye.eq_iff,ux,u0,u1,u2,Fin.sum_univ_three,inS _ xin,
        inS _ (yin 0),inS _ (yin 1),inS _ (yin 2)]
      <;> ring
    have eq := pool f
    rw [← Finset.sum_add_sum_compl S] at eq ⊢
    rw [outside]
    omega
  obtain ⟨C,P,perm⟩ := unit_rank_color_triples n U regular
  let red := (C x).symm 0
  let a := Y (C (Y 0) red)
  let c := Y (C (Y 1) red)
  obtain ⟨blue,br,nc⟩ := unit_rank_third_color red ((C (Y 0)).symm (C (Y 1) red))
  obtain ⟨green,gr,gb⟩ := unit_rank_third_color red blue
  let R (i) := (P red i).val
  let B (i) := (P blue i).val
  let G (i) := (P green i).val
  have ri : Function.Injective R := fun _ _ h => (P red).injective (Fin.ext h)
  have rx : R x = z+1 := by
    dsimp [R]
    rw [← perm,ux]
    simp [red]
  have rz : R (Y 2) = z := by dsimp [R]; rw [← perm,u2]
  have rl : R (Y 0) = L a := by dsimp [R]; rw [← perm,u0]; rfl
  have rh : R (Y 1) = H c := by dsimp [R]; rw [← perm,u1]; rfl
  refine ⟨R,B,G,a,c,yin _,yin _,?_,?_,?_,?_,?_,ri.injOn,?_,?_⟩
  · rw [← rl,← rh]; exact ri.ne (ye.ne (by decide))
  · rw [← rl,← rz]; exact ri.ne (ye.ne (by decide))
  · rw [← rh,← rz]; exact ri.ne (ye.ne (by decide))
  · rw [← rl,← rx]; exact ri.ne (xe _).symm
  · rw [← rh,← rx]; exact ri.ne (xe _).symm
  · intro i hi
    have ne (j) (hj : j ∈ S) : R i ≠ R j := ri.ne fun e => hi (e.symm ▸ hj)
    refine ⟨?_,by rw [← rl]; exact ne _ (yin _),by rw [← rh]; exact ne _ (yin _),
      by rw [← rz]; exact ne _ (yin _),by rw [← rx]; exact ne _ xin⟩
    intro f
    have co : (Finset.univ : Finset (Fin 3)) = {red,blue,green} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      simp [br.symm,gr.symm,gb.symm]
    rw [← out i hi f,← Equiv.sum_comp (C i) (fun j => f (U i j))]
    simp only [perm]
    rw [co]
    simp [br.symm,gr.symm,gb.symm,R,B,G,add_assoc]
  · intro r hr nr
    obtain ⟨i,hi⟩ := (P blue).surjective ⟨r,hr⟩
    have hbi : B i = r := congrArg Fin.val hi
    by_cases is : i ∈ S
    · right
      have u : U i (C i blue) = r := (perm i blue).trans hbi
      simp only [se,Finset.mem_insert,Finset.mem_singleton] at is
      rcases is with rfl|rfl|rfl|rfl
      · rw [ux] at u
        have nz : C x blue ≠ 0 := fun e => br (by
          change blue = (C x).symm 0
          rw [← e,Equiv.symm_apply_apply])
        have alt : C x blue = 1 ∨ C x blue = 2 := by omega
        rcases alt with o|o
        · rw [o] at u
          change L x = r at u
          refine ⟨x,xin,H x,?_,xe _,fun eq => (xe _ eq).elim⟩
          intro f
          rw [inS _ xin,u]
        · rw [o] at u
          change H x = r at u
          refine ⟨x,xin,L x,?_,xe _,fun eq => (xe _ eq).elim⟩
          intro f
          rw [inS _ xin,u]
          ring
      · rw [u0] at u
        let j := C (Y 0) blue
        change L (Y j) = r at u
        refine ⟨Y j,yin j,H (Y j),?_,?_,?_⟩
        · intro f; rw [inS _ (yin j),u]
        · intro eq
          have := ye eq
          exact nc (by rw [← this]; exact ((C (Y 0)).symm_apply_apply blue).symm)
        · intro eq
          exact (br ((C (Y 0)).injective (ye eq))).elim
      · rw [u1] at u
        let j := C (Y 1) blue
        change H (Y j) = r at u
        refine ⟨Y j,yin j,L (Y j),?_,?_,fun _ => u.symm⟩
        · intro f; rw [inS _ (yin j),u]; ring
        · intro eq
          exact br ((C (Y 1)).injective (ye eq))
      · rw [u2] at u
        exact (nr u.symm).elim
    exact Or.inl ⟨i,is,hbi⟩
