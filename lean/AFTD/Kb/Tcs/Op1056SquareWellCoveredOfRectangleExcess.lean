import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.G

/-!
# op1056_square_well_covered_of_rectangle_excess

Topic: combinatorics   Node: 850cb575fac5

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. If the information projection of a maximal square code misses a word, delete the penultimate and final labels of its at most B information neighbors. Every cell of a remaining s by u rectangle must have a distinct projected word at distance two on a two-coordinate support. Each support contributes at most b(i) times min(s,b(k)) cells.

Let n,s,u be any natural numbers and a any list of n+2 natural alphabet sizes indexed from zero. Put b(i)=a(i)−1 for 0≤i<n, with natural subtraction truncated at zero, and B=sum_{i<n} b(i). Assume a(n)≥B+s, a(n+1)≥B+u, and sum over 0≤i<k<n of b(i)·min(s,b(k)) is strictly less than s·u. Then the square of the Cartesian product of the n+2 complete graphs of sizes a(i) is well-covered.
-/

namespace WCPSchedule

abbrev Edge (n : ℕ) := Fin n × Fin n × ℕ × ℕ

def valid {n s u : ℕ} (b : Fin n → ℕ) (f : Fin s × Fin u → Edge n) : Prop :=
  Function.Injective f ∧
  (∀ z,(f z).1 < (f z).2.1 ∧ (f z).2.2.1 < b (f z).1 ∧ (f z).2.2.2 < b (f z).2.1) ∧
  ∀ z z',z≠z' → (z.1=z'.1 ∨ z.2=z'.2) → (f z).1=(f z').1 → (f z).2.1=(f z').2.1 →
    (f z).2.2.1≠(f z').2.2.1 ∧ (f z).2.2.2≠(f z').2.2.2

end WCPSchedule

theorem op1056_square_rectangle_capacity (n s u : ℕ) (b : Fin n → ℕ)
    (f : Fin s × Fin u → WCPSchedule.Edge n) (good : WCPSchedule.valid b f) :
    s*u ≤ ∑ k,∑ i∈Finset.Iio k,b i*min s (b k) := by
  classical
  obtain ⟨inject,bounds,matching⟩ := good
  let T := (k : Fin n) × (i : Finset.Iio k) × (Fin (b i.val) × Fin (min s (b k)))
  let tag (z : Fin s × Fin u) := if s ≤ b (f z).2.1 then z.1.val else (f z).2.2.2
  have fit (z : Fin s × Fin u) : tag z < min s (b (f z).2.1) := by
    by_cases le : s ≤ b (f z).2.1
    · simpa [tag,le,min_eq_left le] using z.1.isLt
    · simpa [tag,le,min_eq_right (Nat.le_of_not_ge le)] using (bounds z).2.2
  let g (z : Fin s × Fin u) : T := ⟨(f z).2.1,⟨(f z).1,Finset.mem_Iio.mpr (bounds z).1⟩,
    ⟨(f z).2.2.1,(bounds z).2.1⟩,⟨tag z,fit z⟩⟩
  let read (t : T) : Fin n × Fin n × ℕ × ℕ := (t.1,t.2.1.val,t.2.2.1.val,t.2.2.2.val)
  have inj : Function.Injective g := by
    intro x y eq
    have z := congrArg read eq
    have k : (f x).2.1=(f y).2.1 := congrArg (fun t : Fin n × Fin n × ℕ × ℕ => t.1) z
    have i : (f x).1=(f y).1 := congrArg (fun v => v.2.1) z
    have xx : (f x).2.2.1=(f y).2.2.1 := congrArg (fun v => v.2.2.1) z
    have tg : tag x=tag y := congrArg (fun v => v.2.2.2) z
    by_cases le : s ≤ b (f x).2.1
    · have le' : s ≤ b (f y).2.1 := k ▸ le
      have row : x.1=y.1 := Fin.ext (by simpa [tag,le,le'] using tg)
      by_contra ne
      exact (matching x y ne (Or.inl row) i k).1 xx
    · have le' : ¬s ≤ b (f y).2.1 := k ▸ le
      have yy : (f x).2.2.2=(f y).2.2.2 := by simpa [tag,le,le'] using tg
      exact inject (Prod.ext i (Prod.ext k (Prod.ext xx yy)))
  have h := Fintype.card_le_of_injective g inj
  simp only [T,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,Finset.univ_eq_attach] at h
  calc _ ≤ _ := h
       _ = _ := Finset.sum_congr rfl (fun k _ => Finset.sum_attach (Finset.Iio k) (fun i => b i*min s (b k)))

namespace WCPSchedule

private theorem avoid {q l B : ℕ} {ι : Type*} [Fintype ι] (S : Finset ι) (val : ι → Fin q)
    (hs : S.card ≤ B) (budget : B+l ≤ q) :
    ∃ f : Fin l → Fin q,Function.Injective f ∧ ∀ z,∀ i∈S,f z≠val i := by
  classical
  let A := S.image val
  have room : l ≤ Fintype.card (↥(Aᶜ)) := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    have h : A.card ≤ B := Finset.card_image_le.trans hs
    omega
  let f (z : Fin l) := (Fintype.equivFin ↥(Aᶜ)).symm (z.castLE room)
  refine ⟨fun z => (f z).val,?_,?_⟩
  · intro x y eq
    have h := (Fintype.equivFin ↥(Aᶜ)).symm.injective (show f x=f y from Subtype.ext eq)
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card ↥(Aᶜ)) => z.val) h)
  · intro z i hi eq
    exact (Finset.mem_compl.mp (f z).property) (by change (f z).val∈A; change (f z).val=val i at eq; rw [eq]; exact Finset.mem_image_of_mem val hi)

private def rank (c z : ℕ) := if z < c then z else z-1
private theorem rank_inj {c x y : ℕ} (hx : x≠c) (hy : y≠c) (eq : rank c x=rank c y) : x=y := by
  unfold rank at eq; split_ifs at eq <;> omega
private theorem rank_lt {q c x : ℕ} (hc : c < q) (hx : x < q) (ne : x≠c) : rank c x < q-1 := by
  unfold rank; split <;> omega

end WCPSchedule

open WCPSquare WCPSchedule in
theorem op1056_missing_square_fibre_gives_rectangle (n s u m : ℕ) (a : Fin (n+2) → ℕ)
    (first : (∑ i,(info a i-1))+s ≤ check₁ a) (last : (∑ i,(info a i-1))+u ≤ check₂ a)
    (F : Fin m → Word a) (sep : ∀ x y,x≠y → 2 < hammingDist (F x) (F y))
    (cov : ∀ w,∃ z,hammingDist w (F z) ≤ 2)
    (x : Word (info a)) (missing : ∀ z,pre (F z)≠x) :
    ∃ f : Fin s × Fin u → Edge n,valid (fun i => info a i-1) f := by
  classical
  let C (z : Fin m) := pre (F z)
  let v (z : Fin m) := F z (Fin.last n).castSucc
  let w (z : Fin m) := F z (Fin.last (n+1))
  have ci : Function.Injective C := by
    intro i j eq; by_contra ne
    have h := sep _ _ ne
    rw [dist] at h
    change 2 < hammingDist (C i) (C j)+_+_ at h
    rw [eq,hammingDist_self] at h; split_ifs at h <;> omega
  let U := Finset.univ.filter (fun i => hammingDist x (C i)=1)
  have us : U.card ≤ ∑ i,(info a i-1) := by
    simpa using WCPSquare.sphere_card_le (r:=0) (info a) C (fun i j ne => hammingDist_pos.mpr (ci.ne ne)) x
  obtain ⟨g,gi,ga⟩ := WCPSchedule.avoid U v us first
  obtain ⟨h,hi,ha⟩ := WCPSchedule.avoid U w us last
  let Z := Fin s × Fin u
  have choose_row (z : Z) : ∃ d : Fin m,hammingDist x (C d)=2 ∧ g z.1=v d ∧ h z.2=w d := by
    obtain ⟨d,near⟩ := cov (join a x (g z.1) (h z.2))
    rw [dist,pre_join] at near
    simp only [join,Fin.lastCases_castSucc,Fin.lastCases_last] at near
    change hammingDist x (C d)+(if g z.1=v d then 0 else 1)+(if h z.2=w d then 0 else 1) ≤ 2 at near
    have pos := hammingDist_pos.mpr (Ne.symm (missing d))
    change 0 < hammingDist x (C d) at pos
    have nonone : hammingDist x (C d)≠1 := by
      intro one
      have dU : d∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩
      rw [if_neg (ga _ _ dU),if_neg (ha _ _ dU)] at near; omega
    refine ⟨d,?_,?_,?_⟩ <;> split_ifs at near <;> omega
  choose D cd vr wr using choose_row
  have di : Function.Injective D := by
    intro z z' eq; exact Prod.ext (gi ((vr z).trans ((congrArg v eq).trans (vr z').symm)))
      (hi ((wr z).trans ((congrArg w eq).trans (wr z').symm)))
  let Δ (z : Z) := Finset.univ.filter (fun i => x i≠C (D z) i)
  have pair (z : Z) : ∃ i k : Fin n,i < k ∧ Δ z={i,k} := by
    obtain ⟨i,k,ne,e⟩ := Finset.card_eq_two.mp (show (Δ z).card=2 from cd z)
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨i,k,lt,e⟩
    · exact ⟨k,i,lt,by simpa [Finset.pair_comm] using e⟩
  choose i k lt ip using pair
  have different (z : Z) (j : Fin n) (mem : j∈Δ z) : (C (D z) j).val≠(x j).val :=
    fun eq => (Finset.mem_filter.mp mem).2 (Fin.ext eq.symm)
  have at_i (z : Z) : i z∈Δ z := by simp [ip z]
  have at_k (z : Z) : k z∈Δ z := by simp [ip z]
  let code (z : Z) (j : Fin n) := WCPSchedule.rank (x j).val (C (D z) j).val
  let f (z : Z) : Edge n := (i z,k z,code z (i z),code z (k z))
  have recover (z z' : Z) (j : Fin n) (mz : j∈Δ z) (mz' : j∈Δ z') (eq : code z j=code z' j) :
      C (D z) j=C (D z') j := Fin.ext (WCPSchedule.rank_inj (different _ _ mz) (different _ _ mz') eq)
  have agree (z z' : Z) (ii : i z=i z') (kk : k z=k z') (j : Fin n) (out : j≠i z) (out' : j≠k z) :
      C (D z) j=C (D z') j := by
    have h₁ : j∉Δ z := by simp [ip z,out,out']
    have h₂ : j∉Δ z' := by simp [ip z',←ii,←kk,out,out']
    have eq₁ : x j=C (D z) j := by by_contra ne; exact h₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    have eq₂ : x j=C (D z') j := by by_contra ne; exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    exact eq₁.symm.trans eq₂
  have same (z z' : Z) (ii : i z=i z') (kk : k z=k z') (ne : z≠z') (line : z.1=z'.1 ∨ z.2=z'.2) :
      2 ≤ hammingDist (C (D z)) (C (D z')) := by
    have far := sep _ _ (di.ne ne)
    rw [dist] at far
    change 2 < hammingDist (C (D z)) (C (D z'))+(if v _=v _ then 0 else 1)+(if w _=w _ then 0 else 1) at far
    rcases line with e|e
    · rw [←vr,←vr,e,if_pos rfl] at far; split_ifs at far <;> omega
    · rw [←wr,←wr,e,if_pos rfl] at far; split_ifs at far <;> omega
  have few (y y' : Word (info a)) (j : Fin n) (off : ∀ t,t≠j → y t=y' t) : hammingDist y y' ≤ 1 := by
    let L := Finset.univ.filter (fun i => y i≠y' i)
    have sub : L ⊆ {j} := fun i hi => Finset.mem_singleton.mpr <| by
      by_contra ne; exact (Finset.mem_filter.mp hi).2 (off _ ne)
    simpa [L,hammingDist] using Finset.card_le_card sub
  refine ⟨f,?_,?_,?_⟩
  · intro z z' eq
    have ii : i z=i z' := congrArg Prod.fst eq
    have kk : k z=k z' := congrArg (fun e => e.2.1) eq
    have a₁ : code z (i z)=code z' (i z') := congrArg (fun e => e.2.2.1) eq
    have a₂ : code z (k z)=code z' (k z') := congrArg (fun e => e.2.2.2) eq
    apply di; apply ci; funext j
    by_cases is : j=i z
    · subst j; exact recover _ _ _ (at_i _) (by rw [ii]; apply at_i) (by simpa only [ii] using a₁)
    by_cases ks : j=k z
    · subst j; exact recover _ _ _ (at_k _) (by rw [kk]; apply at_k) (by simpa only [kk] using a₂)
    exact agree _ _ ii kk _ is ks
  · intro z
    exact ⟨lt z,WCPSchedule.rank_lt (x _).isLt (C _ _).isLt (different _ _ (at_i _)),
      WCPSchedule.rank_lt (x _).isLt (C _ _).isLt (different _ _ (at_k _))⟩
  · intro z z' ne line ii kk
    change i z=i z' at ii; change k z=k z' at kk
    have far := same _ _ ii kk ne line
    constructor
    · intro eq; change code z (i z)=code z' (i z') at eq
      rw [←ii] at eq
      have e := recover z z' (i z) (at_i z) (by rw [ii]; apply at_i) eq
      apply (not_lt_of_ge far) (show hammingDist (C (D z)) (C (D z')) < 2 from Nat.lt_succ_of_le (few _ _ (k z) ?_))
      intro t tk; by_cases h : t=i z
      · subst t; exact e
      · exact agree _ _ ii kk _ h tk
    · intro eq; change code z (k z)=code z' (k z') at eq
      rw [←kk] at eq
      have e := recover z z' (k z) (at_k z) (by rw [kk]; apply at_k) eq
      apply (not_lt_of_ge far) (show hammingDist (C (D z)) (C (D z')) < 2 from Nat.lt_succ_of_le (few _ _ (i z) ?_))
      intro t ti; by_cases h : t=k z
      · subst t; exact e
      · exact agree _ _ ii kk _ ti h

open WCPSquare

theorem op1056_square_well_covered_of_rectangle_excess (n s u : ℕ) (a : Fin (n+2) → ℕ)
    (first : (∑ i,(info a i-1))+s ≤ check₁ a) (last : (∑ i,(info a i-1))+u ≤ check₂ a)
    (excess : (∑ k : Fin n,∑ i∈Finset.Iio k,(info a i-1)*min s (info a k-1)) < s*u) :
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  intro X Y mx my
  have count (Z : Finset (Word a)) (mz : Maximal (fun T : Finset (Word a) =>
      (simple_graph_power (cartesian_product_complete_graphs a) 2).IsIndepSet (T : Set _)) Z) :
      Z.card=Fintype.card (Word (info a)) := by
    obtain ⟨F,sep,cov⟩ := (op1056_indexed_code_iff_maximal_size _ Z.card 2 a).mpr ⟨Z,rfl,mz⟩
    let C (i : Fin Z.card) := pre (F i)
    have inj : Function.Injective C := by
      intro i j eq; by_contra ne
      have h := sep _ _ ne
      rw [dist] at h; change 2 < hammingDist (C i) (C j)+_+_ at h
      rw [eq,hammingDist_self] at h; split_ifs at h <;> omega
    have sur : Function.Surjective C := by
      intro x; by_contra! no
      obtain ⟨f,hf⟩ := op1056_missing_square_fibre_gives_rectangle n s u _ a first last F sep cov x no
      exact excess.not_ge (op1056_square_rectangle_capacity n s u _ f hf)
    simpa using Fintype.card_congr (Equiv.ofBijective C ⟨inj,sur⟩)
  exact (count X mx).trans (count Y my).symm
