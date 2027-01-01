import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankAugmentSet
import AFTD.Kb.GameTheoryEconomics.UnitRankColorTriples
import AFTD.Kb.GameTheoryEconomics.UnitRankCompanionColoring

/-!
# unit_triple_score_transfer

Topic: social_choice   Node: d5becfc8fe35

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Exchange for exact score realization with three voters. The voters are allowed to change completely and no pairwise constraints are imposed here. The 12-row obstruction in experiment 99221 precludes applying the same dynamic rule to arbitrary two-slot precursors.

For any three permutations P on Fin n and two indices x,y for which the sum of the three zero-based ranks at x exceeds that at y, there exist three permutations Q whose sum at x is one less, whose sum at y is one greater and whose sum elsewhere is unchanged.
-/

namespace AFTDTripleLift
open Finset

private abbrev Row := (ℕ → ℤ) → ℤ
private abbrev Grid (n : ℕ) := Fin n → Row
private def tri (a b c : ℕ) : Row := fun f => f a + f b + f c
private def Fits (r : Row) (k : ℕ) := ∀ j, 0 < r (fun u => if u = j then 1 else 0) → j ≤ k
private def Occ (r : Row) (j : ℕ) := 0 < r (fun u => if u = j then 1 else 0)
private def wt (r : Row) := r (fun j => (j:ℤ))

private lemma occTri (a b c j : ℕ) : Occ (tri a b c) j ↔ a = j ∨ b = j ∨ c = j := by
  simp only [Occ,tri]; split_ifs <;> omega

private lemma fitsTri (a b c k : ℕ) : Fits (tri a b c) k ↔ a ≤ k ∧ b ≤ k ∧ c ≤ k := by
  change (∀ j, Occ (tri a b c) j → j ≤ k) ↔ _
  simp only [occTri]
  constructor
  · intro h
    exact ⟨h a (by simp),h b (by simp),h c (by simp)⟩
  · rintro ⟨ha,hb,hc⟩ j e
    omega

private lemma fitMono {r : Row} {u v : ℕ} (h : Fits r u) (e : u ≤ v) : Fits r v :=
  fun t ht => (h t ht).trans e

private lemma takeRank {r : Row} {t : ℕ} (h : ∃ a b c, r = tri a b c) (ht : Occ r t) :
    ∃ a b, r = tri t a b ∧ a ≤ b := by
  have aux (a b : ℕ) : ∃ u v, tri t a b = tri t u v ∧ u ≤ v := by
    rcases le_total a b with e|e
    · exact ⟨a,b,rfl,e⟩
    · exact ⟨b,a,by funext f; unfold tri; ring,e⟩
  obtain ⟨a,b,c,rfl⟩ := h
  rcases (occTri _ _ _ _).mp ht with ea|eb|ec
  · rw [ea]; exact aux _ _
  · rw [show tri a b c = tri b a c by funext f; unfold tri; ring,eb]
    exact aux _ _
  · rw [show tri a b c = tri c a b by funext f; unfold tri; ring,ec]
    exact aux _ _

variable {n : ℕ}

private structure Base (n : ℕ) where
  tab : Grid n
  goal : Fin n

private def Free (U : Base n) (i : Fin n) (p : ℕ) := Fits (U.tab i) p ∧ i ≠ U.goal

private def Fixed (U : Base n) (T : Grid n) (p : ℕ) (i : Fin n) : Prop :=
  U.tab i = T i ∨ Free U i p ∧ Fits (T i) p

private structure Active (U : Base n) (s : Fin n → ℤ) (p : ℕ) (T : Grid n) (x : Fin n) : Prop where
  rows (i : Fin n) : ∃ a b c, T i = tri a b c
  pool (f : ℕ → ℤ) : ∑ i, T i f = 3 * ∑ r : Fin n, f r.val
  sum (i : Fin n) : wt (T i) = s i + if i = x then 1 else 0
  rest (i : Fin n) : i ≠ x → Fixed U T p i
  focus (k : ℕ) : p ≤ k → Fits (T x) k → Fits (U.tab x) k

private def Closed (U : Base n) (s : Fin n → ℤ) (p : ℕ) :=
  ∀ T x, Active U s p T x → Fits (T x) p ∧ x ≠ U.goal

private def Hit (U : Base n) (s : Fin n → ℤ) (p r : ℕ) :=
  ∃ T x, Active U s p T x ∧ Occ (T x) r

private structure Defect (U : Base n) (s : Fin n → ℤ) (p z : ℕ) (T : Grid n) : Prop where
  rows (i : Fin n) : ∃ a b c, T i = tri a b c
  pool (f : ℕ → ℤ) : (∑ i, T i f) + f (z+1) = 3 * ∑ r : Fin n, f r.val + f z
  sum (i : Fin n) : wt (T i) = s i
  fixed (i : Fin n) : Fixed U T p i

variable {U : Base n} {T : Grid n} {s : Fin n → ℤ} {p z : ℕ} {x : Fin n}

private lemma Active.mono (a : Active U s p T x) {q} (h : p ≤ q) : Active U s q T x := by
  refine ⟨a.rows,a.pool,a.sum,?_,fun k e => a.focus k (h.trans e)⟩
  intro i ne
  exact (a.rest i ne).imp_right fun b => ⟨⟨fitMono b.1.1 h,b.1.2⟩,fitMono b.2 h⟩

private lemma sum_override (T : Grid n) (x : Fin n) (r : Row) (f : ℕ → ℤ) :
    (∑ i, (if i = x then r else T i) f) = (∑ i, T i f) + r f - T x f := by
  have h (i) : (if i = x then r else T i) f = T i f + (if i = x then r f - T x f else 0) := by
    by_cases e : i = x <;> simp [e]
  simp [h,sum_add_distrib,add_sub_assoc]

private lemma toDefect (a : Active U s p T x) (cl : Closed U s p)
    {u v} (e : T x = tri (z+1) u v) :
    Defect U s p z (fun i => if i = x then tri z u v else T i) := by
  obtain ⟨low,ne⟩ := cl T x a
  have hU : Free U x p := ⟨a.focus p le_rfl low,ne⟩
  rw [e,fitsTri] at low
  constructor
  · intro i
    split
    · exact ⟨_,_,_,rfl⟩
    · exact a.rows _
  · intro f
    rw [sum_override,a.pool,e]
    unfold tri
    ring
  · intro i
    have h := a.sum i
    by_cases hix : i = x
    · subst i
      simp only [if_true,e,wt,tri,Nat.cast_add,Nat.cast_one] at h ⊢
      omega
    · simpa [hix] using h
  · intro i
    by_cases hix : i = x
    · subst i
      exact Or.inr ⟨hU,by simp only [if_true,fitsTri]; omega⟩
    · simpa [Fixed,hix] using a.rest i hix

private lemma activate (a : Defect U s p z T) {u v} (e : T x = tri z u v) :
    Active U s p (fun i => if i = x then tri (z+1) u v else T i) x := by
  constructor
  · intro i
    split
    · exact ⟨_,_,_,rfl⟩
    · exact a.rows _
  · intro f
    rw [sum_override,e]
    have h := a.pool f
    unfold tri
    omega
  · intro i
    have h := a.sum i
    by_cases hix : i = x
    · subst i
      simp only [if_true,e,wt,tri,Nat.cast_add,Nat.cast_one] at h ⊢
      omega
    · simpa [hix] using h
  · intro i hi
    simpa [Fixed,hi] using a.fixed i
  · intro k hk h
    simp only [if_true,fitsTri] at h
    rcases a.fixed x with eq|l
    · rw [eq,e,fitsTri]; omega
    · exact fitMono l.1.1 hk

private lemma specialRows (a : Defect U s p z T) (no : ¬ Hit U s p z) (zn : z < n) :
    ∃ (S : Finset (Fin n)) (L H : Fin n → ℕ), S.card = 4 ∧
      ∀ i ∈ S, T i = tri z (L i) (H i) := by
  classical
  let S := univ.filter fun i => Occ (T i) z
  have find (i : Fin n) : ∃ u v, i ∈ S → T i = tri z u v := by
    by_cases hi : i ∈ S
    · obtain ⟨a,b,e,_⟩ := takeRank (a.rows i) (mem_filter.mp hi).2
      exact ⟨a,b,fun _ => e⟩
    exact ⟨0,0,fun j => (hi j).elim⟩
  choose L H good using find
  refine ⟨S,L,H,?_,good⟩
  let f (t : ℕ) : ℤ := if t = z then 1 else 0
  have one (i : Fin n) : T i f = if i ∈ S then 1 else 0 := by
    split
    · rename_i hi
      have ne : ¬ Occ (tri (z+1) (L i) (H i)) z := by
        intro bad
        exact no ⟨_,i,activate a (good i hi),by simpa using bad⟩
      rw [occTri] at ne
      rw [good i hi]
      simp [tri,f,show L i ≠ z by omega,show H i ≠ z by omega]
    · rename_i hi
      have non : ¬ Occ (T i) z := fun o => hi (mem_filter.mpr ⟨mem_univ _,o⟩)
      obtain ⟨a,b,c,e⟩ := a.rows i
      rw [e,occTri] at non
      rw [e]
      simp [tri,f,show a ≠ z by omega,show b ≠ z by omega,show c ≠ z by omega]
  have sumf : (∑ r : Fin n, f r.val) = 1 := by
    have hf (r : Fin n) : f r.val = if r = ⟨z,zn⟩ then 1 else 0 := by
      simp [f,Fin.ext_iff]
    simp [hf]
  have eq := a.pool f
  simp only [one,sum_boole,sumf,show f (z+1) = 0 by simp [f],show f z = 1 by simp [f],
    show univ.filter (fun i => i ∈ S) = S by ext; simp] at eq
  omega

private lemma lowSpecial (a : Defect U s p z T) (cl : Closed U s p)
    {i u v} (e : T i = tri z u v) : Free U i p ∧ z+1 ≤ p ∧ u ≤ p ∧ v ≤ p := by
  have b := activate a e
  obtain ⟨h,ne⟩ := cl _ _ b
  exact ⟨⟨b.focus p le_rfl h,ne⟩,by simpa only [if_true,fitsTri] using h⟩

private lemma allSpecialLow (a : Defect U s p z T) (cl : Closed U s p)
    (i : Fin n) (h : Occ (T i) z) : Free U i p := by
  obtain ⟨u,v,e,_⟩ := takeRank (a.rows i) h
  exact (lowSpecial a cl e).1

private structure PartialShift (U : Base n) (s : Fin n → ℤ) (p z d r : ℕ)
    (W : Grid n) : Prop where
  rows (i : Fin n) : ∃ a b c, W i = tri a b c
  pool (f : ℕ → ℤ) : (∑ i, W i f) + f (z+1) + f r + f (d-1) =
      3 * ∑ j : Fin n, f j.val + f z + f (r-1) + f d
  sum (i : Fin n) : wt (W i) = s i
  fixed (i : Fin n) : Fixed U W p i

private lemma ordinaryShift (a : Defect U s p z T)
    (R B G : Fin n → ℕ) (V : Finset (Fin n)) (d r : ℕ)
    (hV : ∀ i ∈ V, T i = tri (R i) (B i) (G i) ∧ Free U i p ∧ 0 < R i ∧ B i + 1 ≤ p)
    (eq : ∀ f : ℕ → ℤ, f d + ∑ i ∈ V, f (R i) = f r + ∑ i ∈ V, f (B i + 1)) :
    ∃ W, PartialShift U s p z d r W ∧ ∀ i ∉ V, W i = T i := by
  let W (i) := if i ∈ V then tri (R i-1) (B i+1) (G i) else T i
  refine ⟨W,?_,fun i h => if_neg h⟩
  constructor
  · intro i
    unfold W
    split
    · exact ⟨_,_,_,rfl⟩
    · exact a.rows i
  · intro f
    have localEq (i) : W i f = T i f +
        (if i ∈ V then (f (R i-1) - f (R i) + (f (B i+1) - f (B i))) else 0) := by
      by_cases ih : i ∈ V
      · simp only [W,if_pos ih,(hV i ih).1,tri]
        ring
      · simp [W,ih]
    have q := eq (fun k => f (k-1))
    simp only [Nat.add_sub_cancel] at q
    have t := eq f
    have y := a.pool f
    simp only [localEq,sum_add_distrib,← sum_filter,sum_sub_distrib]
    rw [show univ.filter (fun i => i ∈ V) = V by ext; simp]
    omega
  · intro i
    have h := a.sum i
    by_cases ih : i ∈ V
    · obtain ⟨e,_,pos,_⟩ := hV i ih
      simp only [W,if_pos ih,e,wt,tri,Nat.cast_sub pos,Nat.cast_add,Nat.cast_one] at h ⊢
      omega
    · simpa [W,ih] using h
  · intro i
    by_cases ih : i ∈ V
    · obtain ⟨e,l,_,bound⟩ := hV i ih
      have ht : Fits (T i) p := (a.fixed i).elim (fun e => e ▸ l.1) And.right
      rw [e,fitsTri] at ht
      exact Or.inr ⟨l,by simp only [W,if_pos ih,fitsTri]; omega⟩
    · simpa [Fixed,W,ih] using a.fixed i

variable {W : Grid n} {d r : ℕ}

private lemma closeCycle (b : PartialShift U s p z d r W) (dp : 0 < d) (rp : 0 < r)
    (uf : Free U x p) (zp : z ≤ p) (du : d ≤ p) (ru : r ≤ p)
    (e : W x = tri z d (r-1)) :
    Defect U s p z (fun i => if i = x then tri z (d-1) r else W i) := by
  constructor
  · intro i
    split
    · exact ⟨_,_,_,rfl⟩
    · exact b.rows _
  · intro f
    rw [sum_override,e]
    have := b.pool f
    unfold tri
    omega
  · intro i
    have h := b.sum i
    by_cases hix : i = x
    · subst i
      simp only [if_true,e,wt,tri,Nat.cast_sub dp,Nat.cast_sub rp,Nat.cast_one] at h ⊢
      omega
    · simpa [hix] using h
  · intro i
    by_cases hix : i = x
    · subst i
      exact Or.inr ⟨uf,by simp only [if_true,fitsTri]; omega⟩
    · simpa [Fixed,hix] using b.fixed i

private lemma openPath (b : PartialShift U s p z d r W) (dp : 0 < d) (rp : 0 < r)
    {u v w : ℕ} {y : Fin n} (xy : x ≠ y) (uf : Free U x p)
    (zp : z+1 ≤ p) (du : d ≤ p) (up : u ≤ p) (e : W x = tri z d u)
    (endE : W y = tri (r-1) v w) (cl : Closed U s p) (no : ¬ Hit U s p z) :
    Free U y p ∧ v ≠ z ∧ w ≠ z := by
  let A (i) := if i = x then tri (z+1) (d-1) u else W i
  let M (i) := if i = y then tri r v w else A i
  have am : Active U s p M y := by
    constructor
    · intro i
      unfold M A
      split
      · exact ⟨_,_,_,rfl⟩
      split
      · exact ⟨_,_,_,rfl⟩
      · exact b.rows _
    · intro f
      unfold M
      rw [sum_override,show A y = W y from if_neg xy.symm,endE]
      unfold A
      rw [sum_override,e]
      have := b.pool f
      unfold tri
      omega
    · intro i
      have h := b.sum i
      by_cases hy : i = y
      · subst i
        simp only [M,if_true,endE,wt,tri,Nat.cast_sub rp,Nat.cast_one] at h ⊢
        omega
      by_cases hx : i = x
      · subst i
        simp only [M,A,if_true,if_neg hy,e,wt,tri,Nat.cast_sub dp,Nat.cast_add,Nat.cast_one] at h ⊢
        omega
      simpa [M,A,hy,hx] using h
    · intro i hy
      by_cases hx : i = x
      · subst i
        exact Or.inr ⟨uf,by simp only [M,A,if_neg xy,if_true,fitsTri]; omega⟩
      simpa [Fixed,M,A,hy,hx] using b.fixed i
    · intro k hk h
      simp only [M,if_true,fitsTri] at h
      rcases b.fixed y with eq|l
      · rw [eq,endE,fitsTri]; omega
      · exact fitMono l.1.1 hk
  have nh : ¬ Occ (M y) z := fun h => no ⟨M,y,am,h⟩
  simp only [M,if_true,occTri] at nh
  obtain ⟨low,ne⟩ := cl M y am
  exact ⟨⟨am.focus p le_rfl low,ne⟩,by omega⟩

private def Marked (U : Base n) (s : Fin n → ℤ) (p z : ℕ) (S : Finset (Fin n))
    (t : ℕ) := ∃ (T : Grid n) (L H : Fin n → ℕ), Defect U s p z T ∧
       (∀ i ∈ S, T i = tri z (L i) (H i)) ∧ (∑ i ∈ S, L i) = t

private lemma reduceMark (b : PartialShift U s p z d r W) (dp : 0 < d) (rp : 0 < r)
    (uf : Free U x p) (zp : z ≤ p) (du : d ≤ p) (ru : r ≤ p)
    (S : Finset (Fin n)) (L H : Fin n → ℕ) (xs : x ∈ S)
    (hx : L x = d) (hy : H x = r-1)
    (mark : ∀ i ∈ S, W i = tri z (L i) (H i)) :
    ∃ t < ∑ i ∈ S, L i, Marked U s p z S t := by
  let A i := if i = x then d-1 else L i
  let C i := if i = x then r else H i
  have eq := mark x xs
  rw [hx,hy] at eq
  refine ⟨∑ i ∈ S, A i,?_,_,A,C,closeCycle b dp rp uf zp du ru eq,?_,rfl⟩
  · apply sum_lt_sum
    · intro i _
      unfold A
      split
      · subst i; omega
      · exact le_rfl
    · exact ⟨x,xs,by simp only [A,if_true]; omega⟩
  · intro i hi
    by_cases e : i = x
    · simp [A,C,e]
    · simp [A,C,e,mark i hi]

set_option maxHeartbeats 2400000 in
private lemma noGap (cl : Closed U s p) (pn : p < n)
    (hit : Hit U s p (z+1)) : Hit U s p z := by
  classical
  by_contra no
  obtain ⟨S,sz,ex⟩ : ∃ S : Finset (Fin n), S.card = 4 ∧ ∃ t, Marked U s p z S t := by
    obtain ⟨T,x,a,h⟩ := hit
    have zn : z < n := by have := (cl T x a).1 _ h; omega
    obtain ⟨l,h,e,_⟩ := takeRank (a.rows x) h
    have b := toDefect a cl e
    obtain ⟨S,L,H,sz,sp⟩ := specialRows b no zn
    exact ⟨S,sz,_,_,L,H,b,sp,rfl⟩
  obtain ⟨T,L,H,a,sp,mi⟩ := Nat.find_spec ex
  have mark (i) (hi : i ∈ S) (f) : T i f = f z + f (L i) + f (H i) := by rw [sp i hi]; rfl
  have rows (i) : ∃ a b c, ∀ f, T i f = f a + f b + f c := by
    obtain ⟨u,v,w,h⟩ := a.rows i
    exact ⟨u,v,w,fun f => by rw [h]; rfl⟩
  obtain ⟨R,B,G,l,h,ls,hs,lh,lz,hz,lz',hz',ir,reg,ends⟩ :=
    unit_rank_companion_coloring n z T S sz L H mark rows a.pool
  let O := univ.filter fun i => i ∉ S ∧ Free U i p
  have om (i) (hi : i ∈ O) := (mem_filter.mp hi).2
  have regO (i) (hi : i ∈ O) : T i = tri (R i) (B i) (G i) ∧ R i ≤ p := by
    have e : T i = tri (R i) (B i) (G i) := funext (reg i (om i hi).1).1
    refine ⟨e,?_⟩
    have l := (om i hi).2
    have t : Fits (T i) p := (a.fixed i).elim (fun eq => eq ▸ l.1) And.right
    rw [e,fitsTri] at t
    exact t.1
  obtain ⟨d,r,V,source,sub,dp,rp,last,stop,inside,balance⟩ :=
    unit_rank_augment_set n O R B (fun i hi j hj =>
      ir (mem_compl.mpr (om i hi).1) (mem_compl.mpr (om j hj).1))
      (L l) (H h) lh (fun i hi => by
        have e := reg i (om i hi).1
        exact ⟨e.2.1,e.2.2.1⟩)
  obtain ⟨x,u,xs,tx,src⟩ : ∃ x u, x ∈ S ∧ T x = tri z d u ∧
      ((x = l ∧ d = L l) ∨ x = h) := by
    rcases source with q|q
    · exact ⟨l,H l,ls,q.symm ▸ sp l ls,Or.inl ⟨rfl,q⟩⟩
    · refine ⟨h,L h,hs,?_,Or.inr rfl⟩
      rw [sp h hs,q]
      funext f
      unfold tri
      ring
  obtain ⟨uf,zp,du,up⟩ := lowSpecial a cl tx
  have bound (j) (e : j = d ∨ ∃ i ∈ V, R i = j) : j ≤ p ∧ j ≠ z+1 := by
    rcases e with rfl|⟨i,ih,rfl⟩
    · exact ⟨du,fun h => source.elim (fun e => lz' (e.symm.trans h)) (fun e => hz' (e.symm.trans h))⟩
    · exact ⟨(regO i (sub ih)).2,(reg i (om i (sub ih)).1).2.2.2.2⟩
  obtain ⟨ru,rnz⟩ := bound r last
  obtain ⟨W,b,keep⟩ := ordinaryShift a R B G V d r (fun i hi =>
    ⟨(regO i (sub hi)).1,(om i (sub hi)).2,(inside i hi).1,(bound _ (inside i hi).2).1⟩) balance
  have wk (i) (hi : i ∈ S) : W i = T i := keep i (fun h => (om i (sub h)).1 hi)
  have wx := (wk x xs).trans tx
  have ws (i) (hi : i ∈ S) := (wk i hi).trans (sp i hi)
  rcases ends (r-1) (by omega) (by omega) with ⟨j,js,endJ⟩|⟨j,js,w,tj,jh,jl⟩
  · have non : j ∉ O := fun h => stop j h (by omega)
    have eq : W j = tri (r-1) (R j) (G j) := by
      rw [keep j (fun h => non (sub h))]
      funext f
      rw [(reg j js).1 f,endJ]
      unfold tri
      ring
    have f := (openPath b dp rp (show x ≠ j from fun e => js (e ▸ xs)) uf zp du up wx eq cl no).1
    exact non (mem_filter.mpr ⟨mem_univ _,js,f⟩)
  · by_cases e : x = j
    · subst j
      obtain ⟨xl,dl⟩ := src.resolve_right jh
      have xl' : L x = d := by rw [xl,dl]
      obtain ⟨t,lt,possible⟩ := reduceMark b dp rp uf (by omega) du ru S L H xs xl' (jl xl).symm ws
      exact Nat.find_min ex (mi ▸ lt) possible
    · have eq : W j = tri (r-1) z w := by
        rw [wk j js]
        funext f
        rw [tj f]
        unfold tri
        ring
      exact (openPath b dp rp e uf zp du up wx eq cl no).2.1 rfl

private lemma decomposeGrid (a : Active U s p T x) :
    ∃ Q : Fin 3 → Equiv.Perm (Fin n), ∀ i f, T i f = ∑ v, f (Q v i).val := by
  choose l m h e using a.rows
  let D (i) : Fin 3 → ℕ := ![l i,m i,h i]
  have eq (i) (f : ℕ → ℤ) : (∑ v, f (D i v)) = T i f := by
    rw [e i,Fin.sum_univ_three]; rfl
  have reg (f : ℕ → ℤ) : (∑ i, ∑ v, f (D i v)) = 3 * ∑ r : Fin n, f r.val := by
    simp_rw [eq]
    exact a.pool f
  obtain ⟨C,Q,b⟩ := unit_rank_color_triples n D reg
  refine ⟨Q,fun i f => ?_⟩
  rw [← eq,← Equiv.sum_comp (C i) (fun j => f (D i j))]
  simp only [b]

private lemma topBound (a : Active U s p T x) : Fits (T x) (n-1) := by
  obtain ⟨Q,h⟩ := decomposeGrid a
  intro t ht
  by_contra! high
  rw [h] at ht
  simp only [show ∀ v, (Q v x).val ≠ t by intro; omega,if_false,sum_const_zero,lt_self_iff_false] at ht

private lemma lowHit (cl : Closed U s p) (pn : p < n)
    (a : Active U s 0 U.tab x) (least : ∀ k < p, ¬ Closed U s k) :
    ∀ k ≤ p, Hit U s p k := by
  have top : Hit U s p p := by
    by_cases ep : p = 0
    · subst p
      obtain ⟨u,v,w,h⟩ := a.rows x
      have low := (cl _ _ a).1
      rw [h,fitsTri] at low
      exact ⟨_,_,a,by rw [h,occTri]; omega⟩
    have nh := least (p-1) (by omega)
    unfold Closed at nh
    push Not at nh
    obtain ⟨T,j,b,bad⟩ := nh
    have c := b.mono (show p-1 ≤ p by omega)
    obtain ⟨fit,ne⟩ := cl _ _ c
    have high : ¬ Fits (T j) (p-1) := fun h => ne (bad h)
    unfold Fits at high
    push Not at high
    obtain ⟨t,ht,lo⟩ := high
    have := fit t ht
    exact ⟨_,_,c,by rwa [show p = t by omega]⟩
  intro k hk
  exact Nat.decreasingInduction (motive := fun j _ => Hit U s p j)
    (fun _ _ ih => noGap cl pn ih) top hk

private lemma frozenGoal (cl : Closed U s p) (pn : p < n)
    (a : Active U s 0 U.tab x) (least : ∀ k < p, ¬ Closed U s k) :
    wt (U.tab x) ≤ wt (U.tab U.goal) := by
  have hi (z) (hz : Occ (U.tab U.goal) z) : p ≤ z := by
    by_contra! h
    obtain ⟨T,j,b,e⟩ := lowHit cl pn a least (z+1) h
    obtain ⟨u,v,hj,_⟩ := takeRank (b.rows j) e
    have d := toDefect b cl hj
    have fixed := (d.fixed U.goal).resolve_right (fun h => h.1.2 rfl)
    rw [fixed] at hz
    exact (allSpecialLow d cl _ hz).2 rfl
  have low := (cl _ _ (a.mono (Nat.zero_le p))).1
  obtain ⟨u,v,w,e⟩ := a.rows x
  obtain ⟨u',v',w',g⟩ := a.rows U.goal
  rw [e,fitsTri] at low
  have := hi u' (by rw [g,occTri]; simp)
  have := hi v' (by rw [g,occTri]; simp)
  have := hi w' (by rw [g,occTri]; simp)
  rw [e,g]
  simp only [wt,tri]
  omega

private lemma findRecipient (a : Active U s 0 U.tab x)
    (lt : wt (U.tab U.goal) < wt (U.tab x)) :
    ∃ k T, Active U s k T U.goal := by
  classical
  by_contra! bad
  have cl : Closed U s (n-1) := by
    intro T j b
    exact ⟨topBound b,fun e => bad (n-1) T (e ▸ b)⟩
  have ex : ∃ k, Closed U s k := ⟨_,cl⟩
  have pn : Nat.find ex < n := by
    have := Nat.find_min' ex cl
    have := x.isLt
    omega
  exact lt.not_ge (frozenGoal (Nat.find_spec ex) pn a (fun _ h => Nat.find_min ex h))

end AFTDTripleLift
open AFTDTripleLift

theorem unit_triple_score_transfer (n : ℕ) (P : Fin 3 → Equiv.Perm (Fin n)) (x y : Fin n)
    (h : (∑ v, (P v y).val) < (∑ v, (P v x).val)) :
    ∃ Q : Fin 3 → Equiv.Perm (Fin n), ∀ i,
      (∑ v, (Q v i).val) + (if i = x then 1 else 0) =
      (∑ v, (P v i).val) + (if i = y then 1 else 0) := by
  let U : Base n := ⟨fun i f => ∑ v, f (P v i).val,y⟩
  let s (i) := AFTDTripleLift.wt (U.tab i) - if i = x then 1 else 0
  have a : Active U s 0 U.tab x := by
    constructor
    · intro i
      refine ⟨(P 0 i).val,(P 1 i).val,(P 2 i).val,?_⟩
      funext f
      exact Fin.sum_univ_three (fun v => f (P v i).val)
    · intro f
      change (∑ i, ∑ v, f (P v i).val) = _
      rw [Finset.sum_comm]
      have t (v) : ∑ i, f (P v i).val = ∑ r : Fin n, f r.val :=
        Equiv.sum_comp (P v) (fun r => f r.val)
      simp [t]
    · intro i
      exact (sub_add_cancel _ _).symm
    · exact fun _ _ => Or.inl rfl
    · exact fun _ _ h => h
  have sw (i) : AFTDTripleLift.wt (U.tab i) = ↑(∑ v, (P v i).val) := by
    simp [U,AFTDTripleLift.wt]
  have lt : AFTDTripleLift.wt (U.tab U.goal) < AFTDTripleLift.wt (U.tab x) := by
    rw [sw,sw]; exact Int.ofNat_lt.mpr h
  obtain ⟨k,T,b⟩ := findRecipient a lt
  obtain ⟨Q,dec⟩ := decomposeGrid b
  refine ⟨Q,fun i => ?_⟩
  have eq := b.sum i
  have wtT : AFTDTripleLift.wt (T i) = ↑(∑ v, (Q v i).val) := by
    unfold AFTDTripleLift.wt; rw [dec]; simp
  change AFTDTripleLift.wt (T i) = (AFTDTripleLift.wt (U.tab i) - if i = x then 1 else 0) + if i = y then 1 else 0 at eq
  rw [wtT,sw] at eq
  split_ifs at * <;> omega
