import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# binomial_shear_common_complement

Topic: graphs   Node: 5e92b51279f3

Provenance: helper lemma. OP-4398. IN-3355. Common-complement step in the cell construction, for arbitrary additive subgroups transported by binomial shifts, including four-symbol level sets in characteristic two.

In positive prime characteristic let a family of additive subgroups of words in V be obtained from the subgroup at zero by binomial shifts. There is one additive subgroup D of V complementary to every member. Every word of V differs from a member of D by a member of the chosen subgroup, and their intersection is trivial.
-/

namespace WGFlag
open WGCoarse
variable {F : Type*} [Field F] {n : ℕ}

def levelSpace (H : AddSubgroup (Fin (n+1) → F)) (i : Fin (n+1)) : AddSubgroup F where
  carrier := {a | ∃ x ∈ H, (∀ j, j < i → x j=0) ∧ x i=a}
  zero_mem' := ⟨0,H.zero_mem,by simp,rfl⟩
  add_mem' := by
    rintro a b ⟨x,hx,ex,rfl⟩ ⟨y,hy,ey,rfl⟩
    exact ⟨x+y,H.add_mem hx hy,fun j hj => by simp [ex j hj,ey j hj],rfl⟩
  neg_mem' := by
    rintro a ⟨x,hx,ex,rfl⟩
    exact ⟨-x,H.neg_mem hx,fun j hj => by simp [ex j hj],rfl⟩

lemma prior (x : Fin (n+1) → F) (b : F) (i : Fin (n+1)) (low : ∀ j, j < i → x j=0) :
    shear n b x i=x i := by
  have diag : Fin.ofNat (n+1) i.val = i := by
    apply Fin.ext
    simp only [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
  change (∑ k ∈ Finset.range (i.val+1),
    x (Fin.ofNat (n+1) k) * b ^ (i.val-k) * (i.val.choose k : F)) = x i
  rw [Finset.sum_range_succ,diag]
  have z : (∑ k ∈ Finset.range i.val,
      x (Fin.ofNat (n+1) k) * b ^ (i.val-k) * (i.val.choose k : F))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have lt := Finset.mem_range.mp hk
    have h : (Fin.ofNat (n+1) k).val < i.val := by
      simpa only [Fin.ofNat,Nat.mod_eq_of_lt (lt.trans i.isLt)] using lt
    rw [low _ h,zero_mul,zero_mul]
  rw [z]
  simp

lemma choose_complement (p : ℕ) [Fact p.Prime] [CharP F p] (A : AddSubgroup F) :
    ∃ B : AddSubgroup F, (∀ x : F, ∃ u ∈ A, x-u ∈ B) ∧
      ∀ x : F, x ∈ A → x ∈ B → x=0 := by
  let := ZMod.algebra F p
  obtain ⟨B,hB⟩ := (AddSubgroup.toZModSubmodule p A).exists_isCompl
  refine ⟨B.toAddSubgroup,?_,fun x ha hb => Submodule.disjoint_def.mp hB.disjoint x ha hb⟩
  intro x
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp
    (show x ∈ AddSubgroup.toZModSubmodule p A ⊔ B by rw [hB.sup_eq_top]; exact Submodule.mem_top)
  exact ⟨a,ha,by rw [← he,add_sub_cancel_left]; exact hb⟩

end WGFlag

open WGFlag WGCoarse in
theorem binomial_shear_common_complement {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] {n : ℕ} (V : AddSubgroup (Fin (n+1) → F))
    (H : F → AddSubgroup (Fin (n+1) → F))
    (sub : ∀ b, H b ≤ V)
    (transport : ∀ b x, x ∈ H b ↔ ∃ y ∈ H 0, shear n b y=x) :
    ∃ D : AddSubgroup (Fin (n+1) → F), D ≤ V ∧
      (∀ b, ∀ z ∈ V, ∃ d : D, d.val-z ∈ H b) ∧
      (∀ b, ∀ d : D, d.val ∈ H b → d=0) := by
  choose B split uniq using fun i => choose_complement p (levelSpace (H 0) i)
  let D : AddSubgroup (Fin (n+1) → F) :=
    { carrier := {x | x ∈ V ∧ ∀ i, x i ∈ B i}
      zero_mem' := ⟨V.zero_mem,fun i => (B i).zero_mem⟩
      add_mem' := fun hx hy => ⟨V.add_mem hx.1 hy.1,fun i => (B i).add_mem (hx.2 i) (hy.2 i)⟩
      neg_mem' := fun hx => ⟨V.neg_mem hx.1,fun i => (B i).neg_mem (hx.2 i)⟩ }
  refine ⟨D,fun _ h => h.1,?_,?_⟩
  · intro b z hz
    have lift (k : ℕ) (hk : k ≤ n+1) : ∃ x ∈ V, x-z ∈ H b ∧
        ∀ i : Fin (n+1), i.val < k → x i ∈ B i := by
      induction k with
      | zero => exact ⟨z,hz,by simp,by simp⟩
      | succ k ih =>
        obtain ⟨x,hx,ex,old⟩ := ih (by omega)
        let i : Fin (n+1) := ⟨k,hk⟩
        obtain ⟨a,⟨y,hy,low,ey⟩,ha⟩ := split i (x i)
        have mem : shear n b y ∈ H b := (transport b _).mpr ⟨y,hy,rfl⟩
        refine ⟨x-shear n b y,V.sub_mem hx (sub b mem),?_,?_⟩
        · rw [sub_right_comm]
          exact (H b).sub_mem ex mem
        intro j hj
        rw [Pi.sub_apply]
        by_cases h : j.val=k
        · rw [show j=i from Fin.ext h,prior y b i low,ey]
          exact ha
        have lt : j < i := show j.val < k by omega
        rw [prior y b j (fun t ht => low t (ht.trans lt)),low j lt,sub_zero]
        exact old _ lt
    obtain ⟨x,hx,ex,all⟩ := lift (n+1) le_rfl
    exact ⟨⟨x,hx,fun i => all _ i.isLt⟩,ex⟩
  · intro b d hd
    obtain ⟨y,hy,he⟩ := (transport b _).mp hd
    have yz : y=0 := by
      funext i
      induction i using Fin.strong_induction_on with
      | h i ih =>
        have eq : shear n b y i=y i := prior y b i ih
        apply uniq i (y i) ⟨y,hy,ih,rfl⟩
        rw [← eq,he]
        exact d.property.2 i
    apply Subtype.ext
    rw [← he,yz,map_zero]
    rfl
