import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_tiling_of_four_link_repair

Topic: graphs   Node: ab50ce50417c

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. This strengthens the distant-row extension method of IN-3375. See the directed link calculations 91564, 91569, 91572, 91598 and 91622.

Match opposite Boolean entries vertically in each column of an m by n matrix with half-true rows and columns. This is an involution of the rows in each column. Direct a link at each match from the true to the false row. The discrepancy at ordered rows a,b is the count a→b minus the reverse count. For an alternating rectangle on rows i,k and columns p,q with the vertical matches i,k made in both columns, suppose the initial discrepancy is that of a directed four-cycle on rows, allowing repeated vertices, in either direction. More precisely it is the signed edge sum of u→v, v→w, w→z, z→u for some rows u,v,w,z, or its negative. The repair property at m,n says that, for every such input, a finite sequence of moves including possibly no moves reaches zero discrepancy on every pair. A move selects two opposite-sign rows at any one column, matches them to each other and their former partners together (if already paired, does nothing), and leaves everything else unchanged. It must preserve the two matches i,k in p,q. After each move the sum of all positive discrepancies must be at most six. For fixed dimensions with a positive number of columns, the repair property implies tiling of all balanced matrices of those dimensions by alternating rectangles, encoded by the commuting partner involutions.
-/

namespace LinkSquare
open DistantSwitch Finset
variable {m n : ℕ}

def Vertical (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) : Prop :=
  ∀ i p, r (r i p) p = i ∧ A (r i p) p ≠ A i p

def sign (b : Bool) : ℤ := if b then 1 else -1

def unit (x y : Fin m) : ℤ := if x = y then 1 else 0

def edge (x y a b : Fin m) : ℤ :=
  unit a x * unit b y - unit a y * unit b x

def line (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) (a b : Fin m)
    (p : Fin n) := sign (A a p) * unit b (r a p)

def gap (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) (a b : Fin m) :=
  ∑ p, line A r a b p

def Square (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) : Prop :=
  ∃ u v w z : Fin m, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ a b,
    gap A r a b = e * (edge u v a b + edge w z a b - edge u z a b - edge w v a b)

def patchColumn (r : Fin m → Fin n → Fin m) (i k : Fin m) (p : Fin n) (x : Fin m) (y : Fin n) :=
  if y = p then
    if x = i then k else if x = k then i else if x = r i p then r k p
    else if x = r k p then r i p else r x p
  else r x y

def cost (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m) :=
  ∑ a, ∑ b, (gap A r a b).toNat

def Repair (m n : ℕ) : Prop :=
  ∀ A : Fin m → Fin n → Bool, Regular A → ∀ i k p q, Alt A i k p q →
    ∀ r, Vertical A r → r i p = k → r i q = k → Square A r →
    ∃ s, Relation.ReflTransGen
      (fun g h => (∃ a b t, A a t ≠ A b t ∧ h = patchColumn g a b t) ∧
        h i p = k ∧ h i q = k ∧ cost A h ≤ 6) r s ∧ (∀ a b, gap A s a b = 0)

variable {A : Fin m → Fin n → Bool} {r : Fin m → Fin n → Fin m}
    {i k : Fin m} {p q : Fin n}

lemma sign_ne {x y : Bool} (h : x ≠ y) : sign x = -sign y := by
  cases x <;> cases y <;> simp_all [sign]

lemma vertical_change (v : Vertical A r) (h : A i p ≠ A k p) :
    Vertical A (patchColumn r i k p) := by
  intro x y
  by_cases e : y = p
  · subst y
    have hi := v i p
    have hk := v k p
    have hx := v x p
    have ik : i ≠ k := by grind
    have ui : r i p ≠ i := by grind
    have vk : r k p ≠ k := by grind
    have uv : r i p ≠ r k p := by grind
    by_cases x1 : x = i
    · subst x
      simp [patchColumn,ik.symm,h.symm]
    by_cases x2 : x = k
    · subst x
      simp [patchColumn,ik.symm,h]
    by_cases x3 : x = r i p
    · subst x
      have vi : r k p ≠ i := by grind
      rw [show patchColumn r i k p (r i p) p = r k p by simp [patchColumn,ui,x2]]
      simp only [patchColumn,if_true,if_neg vi,if_neg vk,if_neg uv.symm]
      simp [Bool.eq_not_iff.mpr hk.2,Bool.eq_not_iff.mpr hi.2,h.symm]
    by_cases x4 : x = r k p
    · subst x
      have uk : r i p ≠ k := by grind
      rw [show patchColumn r i k p (r k p) p = r i p by simp [patchColumn,x1,vk,uv.symm]]
      simp only [patchColumn,if_true,if_neg ui,if_neg uk]
      simp [Bool.eq_not_iff.mpr hk.2,Bool.eq_not_iff.mpr hi.2,h]
    have y1 : r x p ≠ i := by grind
    have y2 : r x p ≠ k := by grind
    have y3 : r x p ≠ r i p := by grind
    have y4 : r x p ≠ r k p := by grind
    simp only [patchColumn,if_true,if_neg x1,if_neg x2,if_neg x3,if_neg x4,if_neg y1,if_neg y2,
      if_neg y3,if_neg y4]
    exact hx
  · simp only [patchColumn,if_neg e]
    exact v x y

lemma balanced (c : Fin m → Fin n → Fin n) (ok : ∀ i j, Good A r c i j)
    (a b : Fin m) : gap A r a b = 0 := by
  have e : Function.Involutive (c a) := fun j => (ok a j).2.1
  have eq : (∑ j, line A r a b (c a j)) = ∑ j, line A r a b j :=
    Equiv.sum_comp (e.toPerm (c a)) (line A r a b)
  have f (j) : line A r a b (c a j) = -line A r a b j := by
    simp only [line,(ok a j).2.2.1,sign_ne (ok a j).2.2.2.2.2,neg_mul]
  simp_rw [f,sum_neg_distrib] at eq
  unfold gap
  omega

lemma delta (v : Vertical A r) (h : A i p ≠ A k p) (a b : Fin m) :
    gap A (patchColumn r i k p) a b = gap A r a b + sign (A i p) *
      (edge i k a b + edge (r k p) (r i p) a b - edge i (r i p) a b - edge (r k p) k a b) := by
  have hi := v i p
  have hk := v k p
  have ik : i ≠ k := by grind
  rw [← sub_eq_iff_eq_add']
  unfold gap
  rw [← sum_sub_distrib,sum_eq_single_of_mem p (mem_univ _)]
  · have ss := sign_ne h.symm
    have si := sign_ne hi.2
    have sk := sign_ne hk.2
    have ii : r i p ≠ i := by grind
    have kk : r k p ≠ k := by grind
    have uv : r i p ≠ r k p := by grind
    by_cases e : r i p = k
    · have e' : r k p = i := by grind
      have same : patchColumn r i k p a p = r a p := by
        simp only [patchColumn,if_true,e,e']
        split_ifs <;> grind
      simp only [line,same,e,e']
      ring
    have e' : r k p ≠ i := by grind
    have uu (x : Fin m) : unit x x = 1 := if_pos rfl
    have un (x y : Fin m) (h : x ≠ y) : unit x y = 0 := if_neg h
    by_cases a1 : a = i
    · subst a
      simp only [line,patchColumn,edge,if_true,uu,un _ _ ik,un _ _ ii.symm,un _ _ e'.symm]
      ring
    by_cases a2 : a = k
    · subst a
      simp only [line,patchColumn,edge,if_true,if_neg ik.symm,uu,un _ _ ik.symm,un _ _ kk.symm,
        un _ _ (Ne.symm e),ss]
      ring
    by_cases a3 : a = r i p
    · subst a
      simp only [line,patchColumn,edge,if_true,if_neg ii,if_neg e,uu,un _ _ ii,un _ _ e,un _ _ uv,si,hi.1]
      ring
    by_cases a4 : a = r k p
    · subst a
      simp only [line,patchColumn,edge,if_true,if_neg e',if_neg kk,if_neg uv.symm,uu,un _ _ e',
        un _ _ kk,un _ _ uv.symm,sk,ss,hk.1]
      ring
    simp only [line,patchColumn,edge,if_true,if_neg a1,if_neg a2,if_neg a3,if_neg a4,
      un _ _ a1,un _ _ a2,un _ _ a3,un _ _ a4]
    ring
  · intro t _ ne
    simp [line,patchColumn,ne]

lemma pin (c : Fin m → Fin n → Fin n) (ok : ∀ i j, Good A r c i j)
    (h : Alt A i k p q) (anchor : c i p = q ∨ r i p = k) :
    ∃ g, Vertical A g ∧ g i p = k ∧ g i q = k ∧ Square A g := by
  have v : Vertical A r := fun a b => ⟨(ok a b).1,(ok a b).2.2.2.2.1⟩
  have w := vertical_change v h.1
  have pq := h.ne.2.1
  refine ⟨_,vertical_change w h.2.1,by simp [patchColumn,pq],by simp [patchColumn],?_⟩
  have pm : sign (A i p) = 1 ∨ sign (A i p) = -1 := by cases A i p <;> simp [sign]
  rcases anchor with same|same
  · have e : r i q = r i p := by rw [← same,(ok i p).2.2.1]
    refine ⟨r k p,r i p,r k q,k,sign (A i p),pm,fun a b => ?_⟩
    rw [delta w h.2.1,delta v h.1,balanced c ok,sign_ne h.2.2.symm]
    simp only [patchColumn,if_neg pq.symm,e]
    ring
  · have e : r k p = i := by rw [← same,(v i p).1]
    refine ⟨i,k,r k q,r i q,sign (A i q),by rw [sign_ne h.2.2.symm]; omega,fun a b => ?_⟩
    rw [delta w h.2.1,delta v h.1,balanced c ok]
    simp only [patchColumn,if_neg pq.symm,same,e]
    ring

def sectionRows (r : Fin m → Fin n → Fin m) (a b : Fin m) : Finset (Fin n) :=
  univ.filter fun t => r a t = b

lemma mate {D : Finset (Fin n)} (f : Fin n → Bool)
    (bal : (∑ y ∈ D, sign (f y)) = 0)
    (goal : Prop) (choose : goal → p ∈ D ∧ q ∈ D ∧ f p ≠ f q) :
    ∃ c : Fin n → Fin n, (∀ x ∈ D, c x ∈ D ∧ c (c x) = x ∧ f (c x) ≠ f x) ∧
      (goal → c p = q) := by
  classical
  have h : half univ (fun y : ↥D => f y) := by
    have eq : ∑ y : ↥D, sign (f y) = 0 := by
      rw [Finset.sum_coe_sort D (fun y => sign (f y))]
      exact bal
    have s (y : ↥D) : sign (f y) = 2 * (if f y = true then (1 : ℤ) else 0) - 1 := by
      cases f y <;> decide
    simp_rw [s] at eq
    rw [sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul] at eq
    simp only [half]
    omega
  let e := Fintype.equivFin ↥D
  have hh : half univ (fun j => f (e.symm j)) := by
    have bij : (univ.filter (fun j => f (e.symm j) = true)).card =
        (univ.filter (fun y : ↥D => f y = true)).card := by
      refine card_bij (fun y _ => e.symm y) ?_ (fun _ _ _ _ hf => e.symm.injective hf) ?_
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
      · intro y hy
        exact ⟨e y, by simpa using hy,e.symm_apply_apply _⟩
    unfold half at h ⊢
    rw [bij,h]
    simp
  obtain ⟨g,gg⟩ := oppositePair hh
  let u (x : ↥D) := e.symm (g (e x))
  have uu (x) : u (u x) = x := by simp [u,(gg (e x)).1]
  have fu (x) : f (u x) ≠ f x := by simpa [u] using (gg (e x)).2
  let c (x) := if hx : x ∈ D then (u ⟨x,hx⟩).val else x
  have ok (x) (hx : x ∈ D) : c x ∈ D ∧ c (c x) = x ∧ f (c x) ≠ f x := by
    have out := (u ⟨x,hx⟩).property
    refine ⟨by simpa only [c,dif_pos hx] using out,?_,?_⟩
    · simp [c,hx,out,uu]
    · simpa only [c,dif_pos hx] using fu ⟨x,hx⟩
  by_cases hp : goal
  · obtain ⟨mp,hq,hne⟩ := choose hp
    have eq : f q = f (c p) := by
      rw [Bool.eq_not_iff.mpr hne.symm,Bool.eq_not_iff.mpr (ok p mp).2.2]
    let v := Equiv.swap (c p) q
    have vx (x) (hx : x ∈ D) : v x ∈ D ∧ f (v x) = f x := by
      by_cases xp : x = c p
      · subst x; simp [v,hq,eq]
      by_cases xq : x = q
      · subst x; simp [v,(ok p mp).1,eq]
      simp [v,Equiv.swap_apply_of_ne_of_ne xp xq,hx]
    refine ⟨fun x => v (c (v x)),?_,?_⟩
    · intro x hx
      have hx' := vx x hx
      obtain ⟨h1,h2,h3⟩ := ok (v x) hx'.1
      refine ⟨(vx _ h1).1,?_,?_⟩
      · have vv (y) : v (v y) = y := by simp [v]
        change v (c (v (v (c (v x))))) = x
        rw [vv,h2,vv]
      · rw [(vx _ h1).2,← hx'.2]
        exact h3
    · have np : p ≠ c p := by intro e; exact (ok p mp).2.2 (congrArg f e.symm)
      have nq : p ≠ q := by intro e; exact hne (congrArg f e)
      intro _
      change v (c (v p)) = q
      rw [show v p = p from Equiv.swap_apply_of_ne_of_ne np nq]
      exact Equiv.swap_apply_left _ _
  · exact ⟨c,ok,by simp [hp]⟩

lemma complete (v : Vertical A r) (h : Alt A i k p q) (rp : r i p = k) (rq : r i q = k)
    (clean : ∀ a b, gap A r a b = 0) :
    ∃ c, (∀ x y, Good A r c x y) ∧ c i p = q := by
  classical
  let K (a b : Fin m) := (a = i ∧ b = k) ∨ (a = k ∧ b = i)
  have members (a b : Fin m) (hk : K a b) :
      p ∈ sectionRows r a b ∧ q ∈ sectionRows r a b ∧ A a p ≠ A a q := by
    rcases hk with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b
    · simp [sectionRows,rp,rq,h.2.2]
    · have e : r k p = i := by rw [← rp,(v i p).1]
      have f : r k q = i := by rw [← rq,(v i q).1]
      simp [sectionRows,e,f,h.ne.2.2]
  have bal (a b) : (∑ y ∈ sectionRows r a b, sign (A a y)) = 0 := by
    have z := clean a b
    unfold gap line unit at z
    rw [show sectionRows r a b = univ.filter (fun t => r a t = b) from rfl,sum_filter]
    simpa only [mul_ite,mul_one,mul_zero,eq_comm] using z
  choose f hf hp using fun a b => mate (A a) (bal a b) (K a b) (members a b)
  let c (a : Fin m) (y : Fin n) := f (min a (r a y)) (max a (r a y)) y
  have inspect (a y) :
      r a (c a y) = r a y ∧ c a (c a y) = y ∧ A a (c a y) ≠ A a y := by
    let b := r a y
    have e : r b y = a := (v a y).1
    rcases le_total a b with g|g
    · have cy : c a y = f a b y := by
        change f (min a b) (max a b) y = _
        rw [min_eq_left g,max_eq_right g]
      obtain ⟨hm,inv,out⟩ := hf a b y (by simp [sectionRows,b])
      have hr : r a (c a y) = b := by rw [cy]; exact (mem_filter.mp hm).2
      refine ⟨hr,?_,by rw [cy]; exact out⟩
      change f (min a (r a (c a y))) (max a (r a (c a y))) (c a y) = y
      rw [hr,min_eq_left g,max_eq_right g,cy,inv]
    · have cy : c a y = f b a y := by
        change f (min a b) (max a b) y = _
        rw [min_eq_right g,max_eq_left g]
      obtain ⟨hm,inv,out⟩ := hf b a y (by simp [sectionRows,e])
      have hb : r b (c a y) = a := by rw [cy]; exact (mem_filter.mp hm).2
      have hr : r a (c a y) = b := by
        have h1 := (v b (c a y)).1
        rw [hb] at h1
        exact h1
      refine ⟨hr,?_,?_⟩
      · change f (min a (r a (c a y))) (max a (r a (c a y))) (c a y) = y
        rw [hr,min_eq_right g,max_eq_left g,cy,inv]
      · have h1 := (v b (c a y)).2
        have h2 := (v b y).2
        rw [hb] at h1
        rw [e] at h2
        rw [Bool.eq_not_iff.mpr h1,Bool.eq_not_iff.mpr h2,cy]
        simpa using out
  refine ⟨c,fun a y => ?_,?_⟩
  · obtain ⟨hr,hc,ne⟩ := inspect a y
    refine ⟨(v a y).1,hc,hr,?_,(v a y).2,ne⟩
    simp only [c,(v a y).1,min_comm (r a y) a,max_comm (r a y) a]
  · unfold c
    rw [rp]
    rcases le_total i k with g|g
    · rw [min_eq_left g,max_eq_right g]
      exact hp i k (Or.inl ⟨rfl,rfl⟩)
    · rw [min_eq_right g,max_eq_left g]
      exact hp k i (Or.inr ⟨rfl,rfl⟩)


lemma extension (H : Repair m n) : DistantSwitch.Overlap m n := by
  intro A reg r c ok i k p q _ alt anchor
  obtain ⟨g,v,ip,iq,sq⟩ := pin c ok alt anchor
  obtain ⟨s,reach,clean⟩ := H A reg i k p q alt g v ip iq sq
  have final : Vertical A s ∧ s i p = k ∧ s i q = k := by
    clear clean
    induction reach with
    | refl => exact ⟨v,ip,iq⟩
    | tail _ move ih =>
      obtain ⟨⟨a,b,t,ne,e⟩,pp,qq,_⟩ := move
      exact ⟨by rw [e]; exact vertical_change ih.1 ne,pp,qq⟩
  obtain ⟨t,valid,pp⟩ := complete final.1 alt final.2.1 final.2.2 clean
  exact ⟨s,t,valid,final.2.1,pp⟩

end LinkSquare

theorem bipartite_tiling_of_four_link_repair {m n : ℕ} (hn : 0 < n) (H : LinkSquare.Repair m n)
    (A : Fin m → Fin n → Bool) (reg : DistantSwitch.Regular A) : DistantSwitch.Tiles A := bipartite_tiling_of_overlapping_extensions hn (LinkSquare.extension H) A reg
