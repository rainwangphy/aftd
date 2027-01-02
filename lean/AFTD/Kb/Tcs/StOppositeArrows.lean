import AFTD.Prelude
import AFTD.Kb.Tcs.StDonorSplice
import AFTD.Kb.Tcs.StOrderedCutGain

/-!
# st_opposite_arrows

Topic: graphs   Node: c7de4976451d

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiment 104556.

Let D,f be a Good selection on positions zero through N. Suppose x+3 ≤ y and y+2 ≤ N and that the triples of positions starting at x and at y are both untouched by D. Let a,b,c be distinct labels and g a labeling of the cut ends avoiding c. Equality of old labels f on those ends is exactly equality of g after identifying a with b. Then a Good selection is possible using only old cuts relabeled by g and cuts within the two additional triples labeled (a,c,b) and (b,c,a), respectively.
-/

open STJoin STSplice Finset
open scoped Classical

namespace STSwitch

abbrev Bit := ZMod 2

lemma doubled : ∀ a : Bit, a+a = 0 := by decide
lemma diff : ∀ a b : Bit, a-b = b+a := by decide

variable {N x y i j : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β} {g : ℕ → α}
  {a b c : α}

-- Delete a matched edge and two ordinary spine edges.
structure Hole (N x y i j : ℕ) (D : ℕ → ℕ → Prop) (f : ℕ → β) (g : ℕ → α) : Prop where
  good : Good N D f
  gap : x+3 ≤ y
  last : y+2 ≤ N
  fx : ∀ u, Hit D u → u < x ∨ x+2 < u
  fy : ∀ u, Hit D u → u < y ∨ y+2 < u
  hi : Hit D i
  hj : Hit D j
  ne : i ≠ j
  split : ∀ u v, Hit D u → Hit D v → (f u = f v ↔
    g u = g v ∨ (u=i ∧ v=j) ∨ (u=j ∧ v=i))

structure Quiet (N x y : ℕ) (D : ℕ → ℕ → Prop) (g : ℕ → α) (w : ℕ → Bit) : Prop where
  zero : w 0 = 0
  stay : ∀ t < N, ¬ D t (t+1) → t ≠ x → t ≠ y → w t = w (t+1)
  pair : ∀ u v, Hit D u → Hit D v → g u = g v → w u = w v

lemma rigid (h : Hole N x y i j D f g) {w : ℕ → Bit} (q : Quiet N x y D g w)
    (r : w i = w j) (s : w x = w (x+1)) (t : w y = w (y+1)) :
    ∀ u ≤ N, w u = 0 := by
  refine h.good.connected {u | w u = 0} q.zero ?_ ?_
  · intro u hu nd
    have e : w u = w (u+1) := by
      by_cases d : u = x
      · rw [d]; exact s
      by_cases d' : u = y
      · rw [d']; exact t
      exact q.stay u hu nd d d'
    exact iff_of_eq (congrArg (fun z => z = 0) e)
  · intro u wu hu v hv eq
    change w u = 0 at wu
    change w v = 0
    rcases (h.split u v hu hv).mp eq with m|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (q.pair u v hu hv m).symm.trans wu
    · exact r.symm.trans wu
    · exact r.trans wu

lemma balance (h : Hole N x y i j D f g) {w : ℕ → Bit} (q : Quiet N x y D g w) :
    w N = w i + w j + (w x + w (x+1)) + (w y + w (y+1)) := by
  let C := (range N).filter fun u => D u (u+1)
  let H := C ∪ C.image Nat.succ
  have cm (t : ℕ) : t ∈ C ↔ D t (t+1) := by
    simp only [C,mem_filter,mem_range]
    exact ⟨fun h => h.2,fun e => ⟨(h.good.edge e).2.1,e⟩⟩
  have hm (u : ℕ) : u ∈ H ↔ Hit D u := by
    simp only [H, mem_union, mem_image, cm]
    constructor
    · rintro (m|⟨v,m,rfl⟩)
      · exact ⟨_,m⟩
      · exact ⟨_,h.good.sym m⟩
    · rintro ⟨v,m⟩
      rcases (h.good.edge m).2.2 with e|e
      · subst v; exact .inl m
      · subst u; exact .inr ⟨v,h.good.sym m,rfl⟩
  have dis : Disjoint C (C.image Nat.succ) := by
    refine disjoint_left.mpr ?_
    intro u hu h'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h'
    have := h.good.single ((cm _).mp hu) (h.good.sym ((cm _).mp hv))
    omega
  have matching : (∑ u ∈ H, w u) = w i + w j := by
    have im : ∀ u ∈ H, f u ∈ H.image f := fun _ m => mem_image_of_mem _ m
    rw [← sum_fiberwise_of_maps_to im, sum_eq_single_of_mem (f i) (im i ((hm i).mpr h.hi))]
    · have e : {u ∈ H | f u = f i} = {i,j} := by
        have e' : {u | Hit D u ∧ f u = f i} = ({i,j} : Set ℕ) := by
          symm
          refine Set.eq_of_subset_of_ncard_le ?_ ?_ ?_
          · intro u hu
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl|rfl
            · exact ⟨h.hi,rfl⟩
            · exact ⟨h.hj,(h.split _ _ h.hj h.hi).mpr (.inr (.inr ⟨rfl,rfl⟩))⟩
          · rw [h.good.twice i h.hi,Set.ncard_pair h.ne]
          · exact Set.finite_of_ncard_ne_zero (by rw [h.good.twice i h.hi]; decide)
        ext u
        have m := Set.ext_iff.mp e' u
        simpa only [mem_filter,hm,mem_insert,mem_singleton,Set.mem_ofPred_eq,
          Set.mem_insert_iff,Set.mem_singleton_iff] using m
      rw [e,sum_pair h.ne]
    · intro z hz ne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      have zu := (hm u).mp hu
      have card : {v ∈ H | f v = f u}.card = 2 := by
        rw [← Set.ncard_coe_finset]
        convert h.good.twice u zu using 2
        ext v
        simp [hm]
      have con (v) (hv : v ∈ H.filter fun t => f t = f u) : w v = w u := by
        obtain ⟨m,e⟩ := mem_filter.mp hv
        have zv := (hm _).mp m
        rcases (h.split _ _ zv zu).mp e with l|⟨_,rfl⟩|⟨_,rfl⟩
        · exact q.pair _ _ zv zu l
        · exact False.elim (ne ((h.split _ _ h.hj h.hi).mpr (.inr (.inr ⟨rfl,rfl⟩))))
        · exact False.elim (ne rfl)
      rw [sum_congr rfl con, sum_const,card,two_nsmul,doubled]
  have moves : (∑ t ∈ C, (w t + w (t+1))) = w i + w j := by
    rw [sum_add_distrib,← matching, show H = C ∪ C.image Nat.succ from rfl,
      sum_union dis,sum_image Nat.succ_injective.injOn]
  have eq (t) (ht : t ∈ range N) :
      w (t+1) - w t =
        (if D t (t+1) then w t + w (t+1) else 0) +
        (if t=x then w x + w (x+1) else 0) + (if t=y then w y + w (y+1) else 0) := by
    rw [diff]
    have gap := h.gap
    by_cases e : D t (t+1)
    · have xx := h.fx t ⟨_,e⟩
      have := h.fy t ⟨_,e⟩
      rw [if_pos e,if_neg (show t ≠ x by omega),if_neg (show t ≠ y by omega),add_zero,add_zero]
    rw [if_neg e]
    by_cases m : t = x
    · subst t; simp [show x ≠ y by omega]
    by_cases l : t = y
    · subst t; simp [show y ≠ x by omega]
    rw [if_neg m,if_neg l,q.stay t (mem_range.mp ht) e m l,doubled,zero_add,zero_add]
  have hh := sum_congr (s₁ := range N) rfl (fun t ht => eq t ht)
  have gap := h.gap
  have last := h.last
  rw [sum_range_sub,q.zero,sub_zero,sum_add_distrib,sum_add_distrib,
    ← sum_filter,moves] at hh
  simpa [show x < N by omega,show y < N by omega] using hh



def Left (N x y i j : ℕ) (D : ℕ → ℕ → Prop) (g : ℕ → α) : Prop :=
  ∀ w : ℕ → Bit, Quiet N x y D g w → w x = w i → w y = w j →
    w (x+1) = w (y+1) → ∀ u ≤ N, w u = 0

def Right (N x y i j : ℕ) (D : ℕ → ℕ → Prop) (g : ℕ → α) : Prop :=
  ∀ w : ℕ → Bit, Quiet N x y D g w → w (x+1) = w j → w (y+1) = w i →
    w x = w y → ∀ u ≤ N, w u = 0

-- Each row of the table describes one coloring on six exposed ends.
-- Equality of mismatch patterns follows by checking the binary product sum.
lemma table : ∀ p q r s t u : Bit,
    p*s + q*t + (p*u + r*t) + (q*u + r*s) = 0 →
    (p=q ∧ p=r) ∨ (s=t ∧ s=u) ∨
      (p+s=q+t ∧ p+u=r+t ∧ q+u=r+s) := by decide

lemma either_way (h : Hole N x y i j D f g) :
    Left N x y i j D g ∨ Right N x y i j D g := by
  by_cases l : Left N x y i j D g
  · exact .inl l
  right
  intro v bq bj bi by' z hz
  by_contra bn
  apply l
  intro w aq ai aj ay u hu
  by_contra an
  have cz : ∀ p q r : Bit, p+q+(p+r)+(q+r) = 0 := by decide
  have aw := balance h aq
  rw [ai,aj,ay,cz] at aw
  have dv : ∀ p q r : Bit, p+q+(r+q)+(r+p) = 0 := by decide
  have bv := balance h bq
  rw [bj,bi,by',dv] at bv
  have pq : Quiet N x y D g (fun t => w t * v t) := by
    refine ⟨by simp [aq.zero],?_,?_⟩
    · intro t ht nd nx ny
      rw [aq.stay t ht nd nx ny,bq.stay t ht nd nx ny]
    · intro s t hs ht e
      rw [aq.pair s t hs ht e,bq.pair s t hs ht e]
  have pp := balance h pq
  rw [aw,zero_mul,ai,aj,ay,bj,bi,by'] at pp
  rcases table _ _ _ _ _ _ pp.symm with ⟨e,r⟩|⟨e,r⟩|⟨d,n,m⟩
  · apply an
    exact rigid h aq e (by rw [ai,ay,r]) (by rw [aj,←e,r]) u hu
  · apply bn
    exact rigid h bq e (by rw [by',bj,←e,r]) (by rw [bi,r]) z hz
  · have sq : Quiet N x y D g (fun t => w t + v t) := by
      refine ⟨by simp [aq.zero,bq.zero],?_,?_⟩
      · intro t ht nd nx ny
        rw [aq.stay t ht nd nx ny,bq.stay t ht nd nx ny]
      · intro s t hs ht e
        rw [aq.pair s t hs ht e,bq.pair s t hs ht e]
    have eq := rigid h sq d (by rw [ai,ay,bj,by']; exact n) (by rw [aj,bi]; exact m)
    have agree (p) (hp : p ≤ N) : w p = v p := by
      exact (show ∀ a b : Bit, a+b=0 → a=b by decide) _ _ (eq _ hp)
    have gap := h.gap
    have last := h.last
    obtain ⟨k,hk⟩ := h.hi
    have ii := (h.good.edge hk).1
    have r : w i = w j := by
      rw [←ai,←aj,agree x (by omega),agree y (by omega),by']
    have s : w y = w (y+1) := by
      rw [aj,←r,agree i ii,agree (y+1) (by omega),bi]
    exact an (rigid h aq r (by rw [ay,←s,ai,aj,r]) s u hu)

end STSwitch


open STJoin STSplice
open scoped Classical
namespace STSwitch

variable {N x y i j : ℕ} {α β : Type} {D : ℕ → ℕ → Prop} {f : ℕ → β} {g : ℕ → α}
  {a b c : α}

structure Split (N x y i j : ℕ) (D : ℕ → ℕ → Prop) (f : ℕ → β) (g : ℕ → α)
    (a b c : α) : Prop extends Hole N x y i j D f g where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  fresh : ∀ u, Hit D u → g u ≠ c
  ai : ∀ u, Hit D u → (g u = a ↔ u = i)
  bj : ∀ u, Hit D u → (g u = b ↔ u = j)

def pad (l r t v : ℕ) (a b c : α) (g : ℕ → α) (u : ℕ) :=
  if u=l then a else if u=r then b else if u=t ∨ u=v then c else g u

def site (x y m n k : ℕ) : ℕ :=
  if k=x+1 ∧ m=x+1 then x else if k=y+1 ∧ n=y+1 then y else k

lemma finish (h : Split N x y i j D f g a b c)
    (m n l r t v : ℕ) (mx : m=x ∨ m=x+1) (ny : n=y ∨ n=y+1)
    (pos : ∀ u, Span m n u ↔ u=l ∨ u=r ∨ u=t ∨ u=v)
    (distinct : l ≠ r ∧ l ≠ t ∧ l ≠ v ∧ r ≠ t ∧ r ≠ v ∧ t ≠ v)
    (path : ∀ w : ℕ → Bit, Quiet N x y D g w →
      w (site x y m n l) = w i → w (site x y m n r) = w j →
      w (site x y m n t) = w (site x y m n v) → ∀ u ≤ N, w u = 0) :
    Good N (addCuts D m n) (pad l r t v a b c g) := by
  have gap := h.gap
  have last := h.last
  let F := pad l r t v a b c g
  obtain ⟨lr,lt',lv,rt,rv,tv⟩ := distinct
  have old {u} (hu : Hit D u) : ¬ Span m n u := by
    have a₁ := h.fx u hu
    have a₂ := h.fy u hu
    unfold Span; omega
  have prior {u} (hu : Hit D u) : F u = g u := by
    have z := mt (pos u).mpr (old hu)
    unfold F pad
    split_ifs <;> first | rfl | omega
  have il := (pos l).mpr (by omega)
  have ir := (pos r).mpr (by omega)
  have it := (pos t).mpr (by omega)
  have iv := (pos v).mpr (by omega)
  have el : F l = a := by simp [F,pad]
  have er : F r = b := by simp [F,pad,lr.symm]
  have et : F t = c := by simp [F,pad,lt'.symm,rt.symm]
  have ev : F v = c := by simp [F,pad,lv.symm,rv.symm]
  refine ⟨?_,?_,?_,⟨m,m+1,.inr (by omega)⟩,?_,?_⟩
  · intro u z hu
    exact hu.elim (fun e => .inl (h.good.sym e)) (fun e => .inr (Or.symm e))
  · intro u z hu
    exact hu.elim h.good.edge (by omega)
  · rintro u z w (p|p) (q|q)
    · exact h.good.single p q
    · have nx := h.fx _ ⟨_,p⟩
      have ny' := h.fy _ ⟨_,p⟩
      omega
    · have nx := h.fx _ ⟨_,q⟩
      have ny' := h.fy _ ⟨_,q⟩
      omega
    · omega
  · intro u hu
    let T (z : α) := {w | Hit (addCuts D m n) w ∧ F w = z}
    have parts (z) (w) : w ∈ T z ↔ (Hit D w ∧ g w = z) ∨
        (w=l ∧ a=z) ∨ (w=r ∧ b=z) ∨ ((w=t ∨ w=v) ∧ c=z) := by
      simp only [T,Set.mem_ofPred_eq,hit_iff,pos]
      constructor
      · rintro ⟨p|(e|e|e|e),q⟩
        · exact .inl ⟨p,(prior p).symm.trans q⟩
        · exact .inr (.inl ⟨e,by rw [←el,←e,q]⟩)
        · exact .inr (.inr (.inl ⟨e,by rw [←er,←e,q]⟩))
        · exact .inr (.inr (.inr ⟨.inl e,by rw [←et,←e,q]⟩))
        · exact .inr (.inr (.inr ⟨.inr e,by rw [←ev,←e,q]⟩))
      · rintro (⟨p,q⟩|⟨e,q⟩|⟨e,q⟩|⟨e|e,q⟩)
        · exact ⟨.inl p,(prior p).trans q⟩
        · exact ⟨.inr (by omega),by rw [e,el,q]⟩
        · exact ⟨.inr (by omega),by rw [e,er,q]⟩
        · exact ⟨.inr (by omega),by rw [e,et,q]⟩
        · exact ⟨.inr (by omega),by rw [e,ev,q]⟩
    let z := F u
    change (T z).ncard = 2
    by_cases za : z = a
    · have s : T a = {i,l} := by
        ext w
        have eq : (Hit D w ∧ g w = a) ↔ w=i :=
          ⟨fun p => (h.ai w p.1).mp p.2, by intro e; subst w; exact ⟨h.hi,(h.ai _ h.hi).mpr rfl⟩⟩
        simp [parts,eq,h.ab.symm,h.ac.symm]
      rw [za,s,Set.ncard_pair (show i ≠ l from fun e => old h.hi (e.symm ▸ il))]
    by_cases zb : z = b
    · have s : T b = {j,r} := by
        ext w
        have eq : (Hit D w ∧ g w = b) ↔ w=j :=
          ⟨fun p => (h.bj w p.1).mp p.2, by intro e; subst w; exact ⟨h.hj,(h.bj _ h.hj).mpr rfl⟩⟩
        simp [parts,eq,h.ab,h.bc.symm]
      rw [zb,s,Set.ncard_pair (show j ≠ r from fun e => old h.hj (e.symm ▸ ir))]
    by_cases zc : z = c
    · have s : T c = {t,v} := by
        ext w
        have no : ¬ (Hit D w ∧ g w = c) := fun p => h.fresh w p.1 p.2
        simp [parts,no,h.ac,h.bc]
      rw [zc,s,Set.ncard_pair tv]
    have rest (w) : w ∈ T z ↔ Hit D w ∧ g w = z := by
      rw [parts]
      simp [Ne.symm za,Ne.symm zb,Ne.symm zc]
    obtain ⟨pu,qu⟩ := (rest _).mp ⟨hu,rfl⟩
    have ne : u ≠ i := fun e => za (qu.symm.trans ((h.ai u pu).mpr e))
    have ne' : u ≠ j := fun e => zb (qu.symm.trans ((h.bj u pu).mpr e))
    have s : T z = {w | Hit D w ∧ f w = f u} := by
      ext w
      rw [rest, Set.mem_ofPred_eq]
      refine and_congr_right fun p => ?_
      rw [h.split w u p pu,qu]
      simp [ne,ne']
    rw [s,h.good.twice u pu]


  · intro A az step join
    let d : ℕ → ℕ := fun k => if k=x+1 then x+2 else if k=y+1 then y+2 else k
    let w : ℕ → Bit := fun k => if d k ∈ A then 0 else 1
    have we (u z) (e : d u ∈ A ↔ d z ∈ A) : w u = w z := by
      unfold w; simp only [e]
    have out (k) (e : k ≠ x+1) (e' : k ≠ y+1) : d k = k := by simp [d,e,e']
    have free {k} (p : Hit D k) : d k = k :=
      out _ (by have := h.fx k p; omega) (by have := h.fy k p; omega)
    have pass {p q} (hp : Hit D p ∨ Span m n p) (hq : Hit D q ∨ Span m n q)
        (e : F p = F q) : p ∈ A ↔ q ∈ A :=
      ⟨fun z => join p z ((hit_iff _).mpr hp) q ((hit_iff _).mpr hq) e,
       fun z => join q z ((hit_iff _).mpr hq) p ((hit_iff _).mpr hp) e.symm⟩
    have localStep (k) (s : k=x ∨ k=x+1 ∨ k=y ∨ k=y+1) (o : k ≠ m) (o' : k ≠ n) :
        k ∈ A ↔ k+1 ∈ A := by
      apply step k (by omega)
      rintro (p|p)
      · have a₁ := h.fx _ ⟨_,p⟩
        have a₂ := h.fy _ ⟨_,p⟩
        omega
      · omega
    have read (k) : d (site x y m n k) ∈ A ↔ k ∈ A := by
      by_cases ex : k = x+1
      · subst k
        rcases mx with e|e
        · rw [show site x y m n (x+1) = x+1 by unfold site; split_ifs <;> omega,
              show d (x+1) = x+2 by simp [d]]
          exact (localStep _ (by omega) (by omega) (by omega)).symm
        · rw [show site x y m n (x+1) = x by simp [site,e],out x (by omega) (by omega)]
          exact localStep _ (by omega) (by omega) (by omega)
      by_cases ey : k = y+1
      · subst k
        rcases ny with e|e
        · rw [show site x y m n (y+1) = y+1 by unfold site; split_ifs <;> omega,
              show d (y+1) = y+2 by unfold d; split_ifs <;> omega]
          exact (localStep _ (by omega) (by omega) (by omega)).symm
        · rw [show site x y m n (y+1) = y by unfold site; split_ifs <;> omega,
              out y (by omega) (by omega)]
          exact localStep _ (by omega) (by omega) (by omega)
      rw [show site x y m n k = k by simp [site,ex,ey],out _ ex ey]
    have quiet : Quiet N x y D g w := by
      refine ⟨by simp [w,d,az],?_,?_⟩
      · intro k hk nd kx ky
        apply we
        rw [out (k+1) (by omega) (by omega)]
        by_cases e : k = x+1 ∨ k = y+1
        · rw [show d k = k+1 by unfold d; split_ifs <;> omega]
        rw [out k (by omega) (by omega)]
        apply step k hk
        exact fun e' => e'.elim nd (by omega)
      · intro k q pk pq e
        apply we
        rw [free pk,free pq]
        exact pass (.inl pk) (.inl pq) (by rw [prior pk,prior pq,e])
    have done : ∀ k ≤ N, w k = 0 := by
      apply path w quiet
      · apply we
        rw [read,free h.hi]
        exact pass (.inr il) (.inl h.hi) (by rw [el,prior h.hi,(h.ai _ h.hi).mpr rfl])
      · apply we
        rw [read,free h.hj]
        exact pass (.inr ir) (.inl h.hj) (by rw [er,prior h.hj,(h.bj _ h.hj).mpr rfl])
      · apply we
        rw [read,read]
        exact pass (.inr it) (.inr iv) (by rw [et,ev])
    intro k hk
    apply (read k).mp
    have e := done (site x y m n k) (by unfold site; split_ifs <;> omega)
    by_contra bad
    simp [w,bad] at e

end STSwitch

open STJoin STSplice STSwitch
open scoped Classical

theorem st_opposite_arrows {N x y : ℕ} {α β : Type} {D : ℕ → ℕ → Prop}
    {f : ℕ → β} {g : ℕ → α} {a b c : α}
    (ok : Good N D f) (sep : x+3 ≤ y) (bound : y+2 ≤ N)
    (fx : ∀ u, Hit D u → u < x ∨ x+2 < u)
    (fy : ∀ u, Hit D u → u < y ∨ y+2 < u)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fresh : ∀ u, Hit D u → g u ≠ c)
    (eqv : ∀ u v, Hit D u → Hit D v → (f u = f v ↔ g u = g v ∨
      (g u = a ∧ g v = b) ∨ (g u = b ∧ g v = a))) :
    ∃ (E : ℕ → ℕ → Prop) (h : ℕ → α), Good N E h ∧ ∀ u, E u (u+1) →
      (D u (u+1) ∧ h u = g u ∧ h (u+1) = g (u+1)) ∨
      (u = x ∧ h u = a ∧ h (u+1) = c) ∨ (u = x+1 ∧ h u = c ∧ h (u+1) = b) ∨
      (u = y ∧ h u = b ∧ h (u+1) = c) ∨ (u = y+1 ∧ h u = c ∧ h (u+1) = a) := by
  by_cases both : ∃ i j, Hit D i ∧ Hit D j ∧ g i = a ∧ g j = b
  · obtain ⟨i,j,hi,hj,gi,gj⟩ := both
    have ij : i ≠ j := fun e => ab (gi.symm.trans ((congrArg g e).trans gj))
    have ijf := (eqv j i hj hi).mpr (.inr (.inr ⟨gj,gi⟩))
    have pair : {w | Hit D w ∧ f w = f i} = {i,j} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ ?_
      · intro w hw
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with e|e
        · subst w; exact ⟨hi,rfl⟩
        · subst w; exact ⟨hj,ijf⟩
      · rw [ok.twice i hi,Set.ncard_pair ij]
      · exact Set.finite_of_ncard_ne_zero (by rw [ok.twice i hi]; decide)
    have uniq (w) (hw : Hit D w) (e : g w = a ∨ g w = b) : w=i ∨ w=j := by
      have m : w ∈ {u | Hit D u ∧ f u = f i} := by
        refine ⟨hw,(eqv w i hw hi).mpr ?_⟩
        exact e.elim (fun d => .inl (d.trans gi.symm)) (fun d => .inr (.inr ⟨d,gi⟩))
      rw [pair] at m
      simpa using m
    have aw (w) (hw : Hit D w) : g w = a ↔ w=i :=
      ⟨fun e => (uniq _ hw (.inl e)).resolve_right (fun d => ab (e.symm.trans ((congrArg g d).trans gj))),
       fun e => (congrArg g e).trans gi⟩
    have bw (w) (hw : Hit D w) : g w = b ↔ w=j :=
      ⟨fun e => (uniq _ hw (.inr e)).resolve_left (fun d => ab.symm (e.symm.trans ((congrArg g d).trans gi))),
       fun e => (congrArg g e).trans gj⟩
    have split : Split N x y i j D f g a b c := by
      refine ⟨⟨ok,sep,bound,fx,fy,hi,hj,ij,?_⟩,ab,ac,bc,fresh,aw,bw⟩
      intro u v hu hv
      rw [eqv _ _ hu hv,aw _ hu,bw _ hv,bw _ hu,aw _ hv]
    rcases either_way split.toHole with l|r
    · let F := pad x y (x+1) (y+1) a b c g
      have prior {u} (p : Hit D u) : F u = g u := by
        have ex := fx _ p
        have ey := fy _ p
        unfold F pad
        split_ifs <;> first | rfl | omega
      refine ⟨addCuts D x y,F,finish split x y x y (x+1) (y+1) (.inl rfl) (.inl rfl)
        (by intro u; unfold Span; omega) (by omega) ?_,?_⟩
      · simpa [site,Left] using l
      rintro u (d|⟨e|e,_⟩|e)
      · exact .inl ⟨d,prior ⟨_,d⟩,prior ⟨_,ok.sym d⟩⟩
      · refine .inr (.inl ⟨e,?_,?_⟩) <;> subst u <;> unfold F pad <;>
          split_ifs <;> first | rfl | omega
      · refine .inr (.inr (.inr (.inl ⟨e,?_,?_⟩))) <;> subst u <;> unfold F pad <;>
          split_ifs <;> first | rfl | omega
      · omega
    · let F := pad (y+2) (x+2) (x+1) (y+1) a b c g
      have prior {u} (p : Hit D u) : F u = g u := by
        have ex := fx _ p
        have ey := fy _ p
        unfold F pad
        split_ifs <;> first | rfl | omega
      refine ⟨addCuts D (x+1) (y+1),F,finish split (x+1) (y+1) (y+2) (x+2) (x+1) (y+1)
        (.inr rfl) (.inr rfl) (by intro u; unfold Span; omega) (by omega) ?_,?_⟩
      · intro w q
        rw [show site x y (x+1) (y+1) (y+2) = y+2 by unfold site; split_ifs <;> omega,
            show site x y (x+1) (y+1) (x+2) = x+2 by unfold site; split_ifs <;> omega,
            show site x y (x+1) (y+1) (x+1) = x by simp [site],
            show site x y (x+1) (y+1) (y+1) = y by unfold site; split_ifs <;> omega]
        have en (u) (e : u=x+1 ∨ u=y+1) : w u = w (u+1) := by
          refine q.stay u (by omega) ?_ (by omega) (by omega)
          intro d
          have ex := fx u ⟨_,d⟩
          have ey := fy u ⟨_,d⟩
          omega
        rw [← en (y+1) (.inr rfl),← en (x+1) (.inl rfl)]
        exact fun a' b' => r w q b' a'
      rintro u (d|⟨e|e,_⟩|e)
      · exact .inl ⟨d,prior ⟨_,d⟩,prior ⟨_,ok.sym d⟩⟩
      · refine .inr (.inr (.inl ⟨e,?_,?_⟩)) <;> subst u <;> unfold F pad <;>
          split_ifs <;> first | rfl | omega
      · refine .inr (.inr (.inr (.inr ⟨e,?_,?_⟩))) <;> subst u <;> unfold F pad <;>
          split_ifs <;> first | rfl | omega
      · omega
  have eg {u v} (hu : Hit D u) (hv : Hit D v) : f u = f v ↔ g u = g v := by
    rw [eqv _ _ hu hv]
    exact or_iff_left (fun h => both (h.elim (fun e => ⟨u,v,hu,hv,e⟩)
      (fun e => ⟨v,u,hv,hu,e.2,e.1⟩)))
  refine ⟨D,g,⟨ok.sym,ok.edge,ok.single,ok.used,?_,?_⟩,fun _ h => Or.inl ⟨h,rfl,rfl⟩⟩
  · intro u hu
    have h : {w | Hit D w ∧ g w = g u} = {w | Hit D w ∧ f w = f u} := by
      ext w
      exact and_congr_right (fun hw => (eg hw hu).symm)
    rw [h,ok.twice u hu]
  · intro A start step join
    exact ok.connected A start step (fun i m hi j hj e => join i m hi j hj ((eg hi hj).mp e))
