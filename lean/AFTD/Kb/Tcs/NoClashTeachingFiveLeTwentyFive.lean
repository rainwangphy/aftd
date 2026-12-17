import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingOmittedCodeBound
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.F

/-!
# no_clash_teaching_five_le_twenty_five

Topic: learning   Node: 376b13ddd877

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. On five coordinates, four mutually separated omissions balance every bit, so they doubly cover every other word within radius two. Apply the equality case of the omitted code bound. See arXiv:2205.02792 Open Problem 2 on MNC(n,d).

For binary words H on n coordinates, a no-clash teaching map T assigns each word at most p coordinates, such that any two words differ somewhere on the union of their assigned sets. If n=5 and p=2, then H contains at most 25 words.
-/

open Finset StablePuncture
namespace FiveTeach
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X} {p : ℕ}
def bit (a b : Bool) : ℕ := if a=b then 0 else 1
lemma dist (a b : Word X) : hammingDist a b = ∑ i,bit (a i) (b i) := by
  simp [hammingDist,bit,card_filter,ite_not]

lemma triangle (a b c : Word X) (u : 3 ≤ hammingDist a b)
    (v : 3 ≤ hammingDist a c) (w : 3 ≤ hammingDist b c) :
    10 ≤ hammingDist a b + hammingDist a c + hammingDist b c := by
  have e : hammingDist a b + hammingDist a c + hammingDist b c =
      2 * ∑ i, if a i=b i ∧ a i=c i then 0 else 1 := by
    rw [dist,dist,dist,←sum_add_distrib,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    cases a i <;> cases b i <;> cases c i <;> decide
  omega

def cuts (a b c d : Bool) : ℕ :=
  bit a b + bit a c + bit a d + bit b c + bit b d + bit c d

lemma four (n : Fintype.card X = 5) (a b c d : Word X)
    (ab : 3 ≤ hammingDist a b) (ac : 3 ≤ hammingDist a c) (ad : 3 ≤ hammingDist a d)
    (bc : 3 ≤ hammingDist b c) (bd : 3 ≤ hammingDist b d) (cd : 3 ≤ hammingDist c d) :
    ∀ i, cuts (a i) (b i) (c i) (d i)=4 := by
  have t := triangle a b c ab ac bc
  have u := triangle a b d ab ad bd
  have v := triangle a c d ac ad cd
  have w := triangle b c d bc bd cd
  have bound (i : X) (_ : i∈(univ : Finset X)) : cuts (a i) (b i) (c i) (d i) ≤ 4 := by
    cases a i <;> cases b i <;> cases c i <;> cases d i <;> decide
  intro i
  refine (sum_eq_sum_iff_of_le bound).mp (le_antisymm (sum_le_sum bound) ?_) i (mem_univ i)
  simp_rw [cuts,sum_add_distrib,←dist]
  rw [sum_const,card_univ,n,smul_eq_mul]
  omega

lemma crowded (n : Fintype.card X=5) (C : Finset (Word X))
    (s : ∀ x∈C, ∀ y∈C, x≠y → 3 ≤ hammingDist x y) (l : 4 ≤ C.card)
    (z : Word X) (hz : z∉C) :
    ∃ x∈C, ∃ y∈C, x≠y ∧ hammingDist z x ≤ 2 ∧ hammingDist z y ≤ 2 := by
  by_contra h
  let F := C.filter (fun x => hammingDist z x ≤ 2)
  have f : F.card≤1 := by
    refine card_le_one.mpr ?_
    intro x a y b
    obtain ⟨m,r⟩ := mem_filter.mp a
    obtain ⟨u,w⟩ := mem_filter.mp b
    by_contra ne
    exact h ⟨x,m,y,u,ne,r,w⟩
  have k : 2 < (C \ F).card := by rw [card_sdiff_of_subset (show F ⊆ C from filter_subset _ _)];omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp k
  have r (x : Word X) (m : x∈C \ F) : x∈C ∧ 3 ≤ hammingDist x z := by
    obtain ⟨u,w⟩ := mem_sdiff.mp m
    rw [hammingDist_comm]
    exact ⟨u,not_lt.mp (fun j => w (mem_filter.mpr ⟨u,Nat.le_of_lt_succ j⟩))⟩
  obtain ⟨ma,az⟩ := r a ha
  obtain ⟨mb,bz⟩ := r b hb
  obtain ⟨mc,cz⟩ := r c hc
  have v : ∃ d∈C, d∉({a,b,c} : Finset _) := by
    by_contra! u
    have j := card_le_card (show C⊆{a,b,c} from fun _ m => u _ m)
    rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at j
    omega
  obtain ⟨d,md,nd⟩ := v
  have j := s _ ma _ mb ab
  have k := s _ ma _ mc ac
  have y := s _ mb _ mc bc
  have q := four n a b c z j k az y bz cz
  have e := four n a b c d j k (s _ ma _ md (by rintro rfl; simp at nd)) y
    (s _ mb _ md (by rintro rfl; simp at nd)) (s _ mc _ md (by rintro rfl; simp at nd))
  have t : z=d := by
    funext i
    have unique : ∀ a b c d e : Bool, cuts a b c d=4 → cuts a b c e=4 → d=e := by decide
    exact unique _ _ _ _ _ (q i) (e i)
  exact hz (t.symm ▸ md)

lemma limit (n : Fintype.card X=5) (C : Finset (Word X))
    (s : ∀ x∈C, ∀ y∈C, x≠y → 3 ≤ hammingDist x y) : C.card ≤ 4 := by
  by_contra! big
  obtain ⟨z,m⟩ := card_pos.mp (show 0<C.card by omega)
  have l : 4≤(C.erase z).card := by rw [card_erase_of_mem m];omega
  obtain ⟨x,u,_,_,_,h,_⟩ := crowded n (C.erase z)
    (fun x i y j => s x (mem_of_mem_erase i) y (mem_of_mem_erase j)) l z (notMem_erase _ _)
  have := s _ m _ (mem_of_mem_erase u) (mem_erase.mp u).1.symm
  omega
end
end FiveTeach

theorem no_clash_teaching_five_le_twenty_five {X : Type*} [Fintype X] (n : Fintype.card X=5)
    (H : Set (X → Bool)) (T : (X → Bool) → Finset X)
    (ht : ∀ h ∈ H, (T h).card ≤ 2)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    H.ncard ≤ 25 := by
  classical
  obtain ⟨C,_,s,h,e⟩ := no_clash_teaching_omitted_code_bound H T 2 ht hn
  have lc := FiveTeach.limit n C s
  have eq : H.ncard + Hᶜ.ncard = 32 := by
    rw [←Set.ncard_union_eq (disjoint_compl_right) (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_bool, n]
    rfl
  rw [n] at h e
  by_contra! big
  have lo : 4 ≤ C.card := by omega
  have sub : Hᶜ ⊆ (C : Set (X → Bool)) :=
    fun z m => e (by omega) (fun w v _ => FiveTeach.crowded n C s lo w v) _ m
  have l := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at l
  omega
