import AFTD.Prelude
import AFTD.Kb.Tcs.FlatBinaryResidueClose
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# flat_binary_six_clique

Topic: quantum   Node: 03ff38473a4b

Provenance: helper lemma. OP-4076. Structural step in the six-qubit case for signed flat probes. Uses the binary negative-norm congruence and the previously established compression criterion for the energy gap.

For a negative Walsh eigenfunction with eigenvalue −64, value −7 at zero and all other values zero or one, assume no projected star occurs and each selected commuting triple admits at least two selected points in a nonzero orthogonal coset of its span. Two positions of value one have identical closed neighborhoods in the selected-sum graph precisely when they coincide or their sum is selected.
-/

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

lemma four (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) {a b : G} (ha : f a=1)
    (hb : f b=1) (hba : f (b+a)=1) (ab : χ a b=1)
    (c : G) (ac : χ a c=1) (bc : χ b c=1)
    (h0 : c≠0) (h1 : c≠a) (h2 : c≠b) (h3 : c≠b+a)
    (mass : 2 ≤ f c + f (c+a) + (f (c+b) + f (c+b+a))) :
    f c=1 ∧ f (c+a)=1 ∧ f (c+b)=1 ∧ f (c+b+a)=1 := by
  have t := lt _ h0
  have u := lt (c+a) (by simpa)
  have v := lt (c+b) (by simpa)
  have w := lt (c+b+a) (by rw [add_assoc];simpa)
  have cb := h2.symm
  have cba := h3.symm
  have ca := h1.symm
  have h' : f (a+b)=1 := by rwa [add_comm]
  have i : f c=1 → f (c+a)=1 → f (c+b)=1 ∧ f (c+b+a)=1 := by
    intro e e'
    rw [add_comm c b]
    exact shared h lt ns ha hb e hba e' ab ac bc cb cba
  have j : f c=1 → f (c+b)=1 → f (c+a)=1 ∧ f (c+b+a)=1 := by
    intro e e'
    rw [add_right_comm c b a,add_comm c a]
    exact shared h lt ns hb ha e h' e' ((cs b a).trans ab) bc ac ca
      (by rwa [add_comm a b])
  have k : f c=1 → f (c+b+a)=1 → f (c+a)=1 ∧ f (c+b)=1 := by
    intro e e'
    have g := shared h lt ns hba ha e (by rwa [add_comm b a,dup]) (by rwa [← add_assoc])
      (by rw [cl,diag,mul_one,cs,ab]) (by rw [cl,bc,ac,mul_one]) ac ca (by rwa [add_comm b a,dup])
    rwa [add_comm a c,show c+a+(b+a)=c+b by rw [add_add_add_comm,two,add_zero]] at g
  have p : f (c+a)=1 → f (c+b+a)=1 → f c=1 := by
    intro e e'
    have g := shared h lt ns hb ha e h' (by rwa [add_right_comm c a b])
      ((cs b a).trans ab) (by rw [cr,bc,cs,ab,one_mul]) (by rw [cr,ac,diag,mul_one])
      (by intro z; apply h0; exact add_right_cancel (by rw [← z,zero_add] : c+a=0+a))
      (by rw [add_comm a b];exact fun z => cb (add_right_cancel z))
    rw [add_comm c a,dup] at g
    exact g.1
  have q : f (c+b)=1 → f (c+b+a)=1 → f c=1 := by
    intro e e'
    have g := shared h lt ns ha hb e hba e' ab (by rw [cr,ac,ab,mul_one])
      (by rw [cr,bc,diag,mul_one]) (by intro z; apply h0; exact add_right_cancel (by rw [← z,zero_add] : c+b=0+b)) (by rw [add_comm b a]; exact fun z => ca (add_right_cancel z))
    rw [add_comm c b,dup] at g
    exact g.1
  have r : f (c+a)=1 → f (c+b)=1 → f c=1 := by
    intro e e'
    have g := shared h lt ns hba ha e (by rwa [add_comm b a,dup])
      (by rwa [add_add_add_comm,two,add_zero]) (by rw [cl,diag,mul_one,cs,ab])
      (by rw [cl,cr,cr,ac,bc,diag,cs b a,ab,one_mul,one_mul])
      (by rw [cr,ac,diag,mul_one]) (by intro z; apply h0; exact add_right_cancel (by rw [← z,zero_add] : c+a=0+a)) (by rw [add_comm b a,dup]; intro z; apply cba; rw [z,dup'])
    rw [add_comm c a,dup] at g
    exact g.1
  omega

def GoodLines (f : G → ℤ) : Prop := ∀ a b, f a=1 → f b=1 → f (b+a)=1 → χ a b=1 →
    ∃ c, χ a c=1 ∧ χ b c=1 ∧ c≠0 ∧ c≠a ∧ c≠b ∧ c≠b+a ∧
      2 ≤ f c + f (c+a) + (f (c+b) + f (c+b+a))

lemma complete (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) (rich : GoodLines f) {a b : G}
    (ha : f a=1) (hb : f b=1) (hba : f (b+a)=1) (ab : χ a b=1) :
    ∃ c, χ a c=1 ∧ χ b c=1 ∧ c≠0 ∧ c≠a ∧ c≠b ∧ c≠b+a ∧
      f c=1 ∧ f (c+a)=1 ∧ f (c+b)=1 ∧ f (c+b+a)=1 := by
  obtain ⟨c,ac,bc,h0,ca,cb,d,mass⟩ := rich a b ha hb hba ab
  exact ⟨c,ac,bc,h0,ca,cb,d,four h lt ns ha hb hba ab c ac bc h0 ca cb d mass⟩

end
end ProbeSpace

open Finset
namespace ProbeSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {n t : ℤ} {f : G → ℤ}

lemma exhaust6 (h : Net 64 7 f) (lt : Thin f) {a b c : G}
    (ha : f a=1) (hb : f b=1) (hba : f (b+a)=1)
    (cn : c≠0) (ca : c≠a) (cb : c≠b) (cba : c≠b+a)
    (hc : f c=1) (hca : f (c+a)=1) (hcb : f (c+b)=1) (hcba : f (c+b+a)=1)
    {x : G} (hx : f x=1) (hxa : f (x+a)=1) :
    x=b ∨ x=b+a ∨ x=c ∨ x=c+a ∨ x=c+b ∨ x=c+b+a := by
  have h0 := h.2.1
  have ne (u : G) (p : f u=1) : u≠0 := by intro e;rw [e] at p;omega
  have an := ne _ ha
  have bn := ne _ hb
  have ban := ne _ hba
  let s : Finset G := {b,b+a,c,c+a,c+b,c+b+a}
  have swap (x y : G) : x=y+a ↔ x+a=y :=
    ⟨fun e => by rw [e,dup'],fun e => by rw [← e,dup']⟩
  have j1 : c+a≠b := fun e => cba ((swap c b).mpr e)
  have j2 : c+b+a≠b := by
    rw [add_right_comm c b a]
    simpa using ca
  have j3 : c+b+a≠b+a := by simpa using cn
  have j4 : c+b+a≠c := by rw [add_assoc]; simpa using ban
  have j5 : c+b≠c+a := by simpa using (diffs h ha hba).2
  have j6 : b≠b+a := by simpa [eq_comm] using an
  have j7 : c+b≠b+a := by rw [add_comm b a];simpa using ca
  have k : s.card=6 := by
    simp [s,card_insert_of_notMem,j6,Ne.symm cb,Ne.symm j1,Ne.symm j2,Ne.symm j3,
      Ne.symm j4,Ne.symm j5,Ne.symm j7,Ne.symm cba,Ne.symm cn,Ne.symm bn,
      cb,bn,an,cn,ca,cba,Ne.symm an]
  let g := fun i => pile f 7 i * pile f 7 (a+i)
  have eq : ∑ i, g i = 6 := by
    rw [show ∑ i, g i = _ from hits h lt a an,ha]
    decide
  have v (y : G) (p : f y=1) (q : f (y+a)=1) : g y=1 := by
    unfold g
    rw [add_comm a y,pile_off (ne _ p),pile_off (ne _ q),p,q,one_mul]
  by_contra! hn
  have m : x ∉ s := by simpa [s] using hn
  have u : ∑ i ∈ insert x s, g i ≤ ∑ i, g i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (pile_nonneg h _) (pile_nonneg h _)
  have w (i : G) (hi : i∈s) : g i=1 := by
    simp only [s,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> apply v <;>
      simp only [dup',hb,hba,hc,hca,hcb,hcba]
  rw [eq,sum_insert m,v x hx hxa,sum_congr rfl w,sum_const,k] at u
  norm_num at u

lemma coverage (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) (rich : GoodLines f)
    {a b : G} (ha : f a=1) (hb : f b=1) (hba : f (b+a)=1) :
    χ a b=1 ∧ ∀ x, f x=1 → f (x+a)=1 → b≠x → f (x+b)=1 := by
  have an := (diffs h ha hba).1
  obtain ⟨v,hv⟩ := away an
  obtain ⟨u,_,p⟩ := touch_double h lt ha hv
  have ort : χ a (u:G)=1 := (near u).1
  obtain ⟨hu,hua⟩ := down_eq h lt ha hv p
  obtain ⟨c,ac,_,cn,ca,cu,cua,hc,hca,hcu,hcua⟩ := complete h lt ns rich ha hu hua ort
  have cs' : χ a b=1 := by
    rcases exhaust6 h lt ha hu hua cn ca cu cua hc hca hcu hcua hb hba with z|z|z|z|z|z <;>
      simp only [z,cr,ort,ac,diag,one_mul]
  refine ⟨cs',fun x hx hxa ne => ?_⟩
  obtain ⟨d,_,_,dn,da,db,dba,hd,hda,hdb,hdba⟩ := complete h lt ns rich ha hb hba cs'
  rcases exhaust6 h lt ha hb hba dn da db dba hd hda hdb hdba hx hxa with z|z|z|z|z|z
  · exact False.elim (ne z.symm)
  · rw [z,add_right_comm b,two,zero_add,ha]
  · rwa [z]
  · rwa [z,add_right_comm d a b]
  · rwa [z,dup']
  · rwa [z,add_right_comm _ a b,dup']

def hood (f : G → ℤ) (a : G) : Finset G := univ.filter (fun b => f b=1 ∧ (a=b ∨ f (b+a)=1))
lemma clique (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) (rich : GoodLines f)
    {a b : G} (ha : f a=1) (hb : f b=1) :
    hood f a=hood f b ↔ a=b ∨ f (b+a)=1 := by
  constructor
  · intro e
    have u : b∈hood f b := by simp [hood,hb]
    rw [← e] at u
    exact (mem_filter.mp u).2.2
  rintro (rfl|hba)
  · rfl
  have le (x y : G) (hx : f x=1) (hy : f y=1) (hyx : f (y+x)=1) :
      hood f x ⊆ hood f y := by
    intro u hu
    obtain ⟨l,s⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _,l,?_⟩
    by_cases t : y=u
    · exact Or.inl t
    apply Or.inr
    rcases s with rfl|r
    · rwa [add_comm]
    exact (coverage h lt ns rich hx hy hyx).2 u l r t
  exact Subset.antisymm (le a b ha hb hba) (le b a hb ha (by rwa [add_comm]))

end
end ProbeSpace

open ProbeSpace in
theorem flat_binary_six_clique {G : Type} [AddCommGroup G] [Polar G] [Fintype G] {f : G → ℤ}
    (h : Net 64 7 f) (lt : Thin f) (ns : ¬HasStar f) (rich : GoodLines f)
    {a b : G} (ha : f a=1) (hb : f b=1) :
    hood f a=hood f b ↔ a=b ∨ f (b+a)=1 := by
  exact clique h lt ns rich ha hb
