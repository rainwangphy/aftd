import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.NoClashTeachingTwoQuadraticBound
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.F

/-!
# stable_compression_two_small_domain_maximum

Topic: learning   Node: 95f5bf16c525

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. The ordinary teaching upper bound applies to every stable learner by arXiv:2612.23478 Lemma 39. Enumerate saturated pair profiles and search for a class supporting every projected map. A single table on seven coordinates is checked by kernel reduction for consistency and equality of the prediction and the retained set on each one-step deletion. Restrict the resulting learner to nested coordinate subsets with distinct representatives.

Among binary classes on n coordinates admitting a stable learner of size two, the maximum number of words for n=3,4,5,6,7 is respectively 8, 16, 25, 37 and 51. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace SevenRows

def vals : Fin 51 → ℕ := ![0,101,123,2,97,127,118,8,105,102,24,121,6,91,39,4,62,83,10,67,26,89,36,58,1,100,122,87,44,71,60,32,95,3,96,126,81,65,119,40,54,9,104,73,103,56,38,25,120,7,90]
def row (i : Fin 51) (x : Fin 7) := (vals i).testBit x.val
def digit (x : Fin 7) (b : Bool) := 3^x.val*(if b then 2 else 1)
abbrev Data := Finset (Fin 7 × Bool)
def index (S : Data) := ∑ e∈S,digit e.1 e.2
def bits (x : ℕ) (i : Fin 7) := x.testBit i.val
def out (x : ℕ) (i : Fin 7) := x.testBit (7+i.val)

-- A labeled sample has seven ternary digits, zero if absent, one for false, two for true.
-- At slot j the bottom seven bits of the 14-bit record mark the retained examples.
-- The next seven bits are the prediction. Slots for unrealizable samples may be zero.
def table : ℕ := 0x3f85fd13f4400000000003f85fd13f44f60fd42f50bc91f143c50f247c50f143d83f50bd42f247c50f143c91f143c50eea3b09eea00000000000eea3b09eea00000000000000000000000000000000eea3b09eea00000000000eea3b09eea3f85fd13f4400000000003f85fd13f44f60fd42f50bc91f143c50f247c50f143d83f50bd42f247c50f143c91f143c50000000000000000000000000000000000000000000d227448d123489d12344800000000003489d123448d227448d1233b0cc473b0ca0f242c90b3b0cc473b000000000003085c113044c217044c1133b0cc473b0ca0f242c90b3b0cc473b0cec3311cec3283c90b242cec3311cec00000000000c217044c113085c113044cec3311cec3283c90b242cec3311cec3f85fd13f4400000000003f85fd13f44f60fd42f50b489d123448d227448d123d83f50bd42d227448d123489d123448eea3b09eea3283c90b242eea3b09eea00000000000c217044c113085c113044eea3b09eea3283c90b242eea3b09eea3f85fd13f44ca0f242c90bf85fd13f44f60fd42f50b085c113044c217044c113d83f50bd42ca0f242c90b3c1c183060be90000be900000000000be90000be92da1b582d60b288000b28ada1b582d60b686d60b582ca20002ca2b686d60b582b8c0002b8c00000000002b8c0002b8ca628000a62a8980002898a260000a26298a000298aa260000a2628980002898be90000be900000000000be90000be92da1b582d60b288000b28ada1b582d60b686d60b582ca20002ca2b686d60b5800000000000000000000000000000000000000000024b000024b092c000092c0000000000092c000092c24b000024b08e500008e5000000000008e500008e52192000219282a000082a20a800020a88648000864a0a800020a882a000082a239400023940000000000239400023948648000864a4b000024b092c000092c2192000219292c000092c24b000024b0be90000be900000000000be90000be92da1b582d60b288000b28ada1b582d60b686d60b582ca20002ca2b686d60b582b8c0002b8c00000000002b8c0002b8ca628000a62a0a800020a882a000082a298a000298a82a000082a20a800020a8be90000be900000000000be90000be92da1b582d60b288000b28ada1b582d60b686d60b582ca20002ca2b686d60b583f85fd13f4400000000003f85fd13f44f60fd42f50bc91f143c50f247c50f143d83f50bd42f247c50f143c91f143c50ae33b09ae300000000000ae33b09ae3298a000298aa260000a2628980002898a62bb09a62a8980002898a263b09a263f85fd13f4400000000003f85fd13f44f60fd42f50bc91f143c50f247c50f143d83f50bd42f247c50f143c91f143c50000000000000000000000000000000000000000000d227448d123489d12344800000000003489d123448d227448d122394cc46394ca0f242c90a394cc463948648000864b085c113044c217044c112192cc46192ca0f242c90b3c1cc460488e533118e53283c90b2428e533118e521920002192c217044c113085c113044864b311864b283c90b242cf073118543f85fd13f4400000000003f85fd13f44f60fd42f50b489d123448d227448d123d83f50bd42d227448d123489d123448ae33b09ae33283c90b242ae33b09ae3298a000298ac217044c113085c113044a62bb09a62b283c90b242cf07b098123f85fd13f44ca0f242c90bf85fd13f44f60fd42f50b085c113044c217044c113d83f50bd42ca0f242c90b3c189060400001f067c180007851e140001e1478500007489d220001c3070c000070c1c300001d22748800070c1c300001c3070c00006d21b48000000000000006d21b48000000000000000000000000000000000006d21b48000000000000006d21b480001f067c180007851e140001e1478500007489d220001c3070c000070c1c300001d22748800070c1c300001c3070c00000000000000160c5830000583160c0000000000000050a1428000142850a00000000000000142850a000050a14284f053504d4000048892224f053504d4000000000000001024409000040910244f053504d4000048892224f053504d413c14d41350000122248893c14d41350000000000000004091024000102440913c14d41350000122248893c14d413500001f067c18000583160c000160c58300007489d22000142850a000050a14280001d22748800050a1428000142850a13c16d21b48000122248893c16d21b48000000000000004091024000102440913c16d21b48000122248893c16d21b484f05f067c1800048892224f05e4479100007489d220001024409000040910244f05d22748800048892224f05d60758000000000000000000000000000000000000d123448cd03044cd03340c1133400003448d123340c113340cd03044cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d123448cd03044cd03340c1133400003448d123340c113340cd03044cd000000000000000000000000000000000000142850a132040913204c810244c8000050a14284c810244c8132040913203e00c843e0000020608183e00c843e0071010507100c2000c0c2071010507103e00c843e0030800303083e00c843e00f803210f8000008182060f803210f801c404141c4030800303081c404141c40f803210f800c2000c0c20f803210f800000000000000000000000000000000000050a14284c810244c813204091320000142850a132040913204c810244c80f803210f8000008182060f803210f801c404141c4030800303081c404141c40f803210f800c2000c0c20f803210f803e00c843e0000020608183e00c843e0071010507100c2000c0c2071010507103e00c843e0030800303083e00c843e00001f067c180007851e140001e1478500003448d123340c113340cd03044cd00000d123448cd03044cd03340c1133400006d21b48000000000000006d21b48000000000000000000000000000000000006d21b48000000000000006d21b480001f067c180007851e140001e1478500003448d123340c113340cd03044cd00000d123448cd03044cd03340c1133400000000000000160c5830000583160c000050a14284c810244c813204091320000142850a132040913204c810244c84f053504d4000008182064f053504d401c404141c4030800303081c404141c44f053504d400c2000c0c24f053504d413c14d41350000020608193c14d41350071010507100c2000c0c2071010507113c14d41350030800303093c14d413500001f067c18000583160c000160c5830000142850a132040913204c810244c8000050a14284c810244c8132040913213c16d21b48000020608193c16d21b48071010507100c2000c0c2071010507113c16d21b48030800303093c16d21b484f05f067c1800008182064f05e4479101c404141c4030800303081c404141c44f041035f080c2000c0c24f046410103f857c19f060001e147853f857851e14f60dd22748bc9170c1c30f245c3070c3d837489d22f245c3070c3c9170c1c30eea3b09eea00000000000eea3b09eea00000000000000000000000000000000eea3b09eea00000000000eea3b09eea3f857c19f060001e147853f857851e14f60dd22748bc9170c1c30f245c3070c3d837489d22f245c3070c3c9170c1c3000000000000000583160c000160c58300000000000d22542850a348950a14280000000000348950a1428d22542850a33b0cc473b0ca0d222488b3b0cc473b0000000000030854091024c21502440933b0cc473b0ca0d222488b3b0cc473b0cec3311cec32834889222cec3311cec00000000000c21502440930854091024cec3311cec32834889222cec3311cec3f857c19f06000160c5833f85583160cf60dd22748b48950a1428d22542850a3d837489d22d22542850a348950a1428eea3b09eea32834889222eea3b09eea00000000000c21502440930854091024eea3b09eea32834889222eea3b09eea3f857c19f06ca0d222488bf854c853a4f60dd22748b0854091024c2150244093d837489d22ca0d22248899a14c85020be90000be900000000000be90000be92da13448d12b288c11b28ada13046cb0b684d12344aca23046ca2b684c11b2c2b8c0002b8c00000000002b8c0002b8ca628000a62a8980002898a260000a26298a000298aa260000a2628980002898be90000be900000000000be90000be92da13448d12b288c11b28ada13046cb0b684d12344aca23046ca2b684c11b2c00000000000000000000000000000000000050a142a4b010264b092c040992c0000142850a92c040992c24b010264b08e503218e5000008182068e503218e52192041619282a000382a20a804160a88648321864a0a8000e0a882a032182a23940c863940000206081a3940c863948648105864a4b0000e4b092c010592c21920c8619292c000392c24b00c864b0be90000be900000000000be90000be92da1142850ab288409b28ada11024428b68450a142aca21026ca2b68440910a2b8c0c86b8c0000206081ab8c0c86b8ca628105a62a0a8000e0a882a010582a298a0c8698a82a000382a20a80c860a8be90321be900000818206be90321be92da10414da2b288003b28ada104140a4b684321368aca2000eca2b6843210083f857c19f060001e147853f857851e14f60cd12344bc913047c98f244c11f263d833448d12f244c11f263c913047c98ae33b09ae300000000000ae33b09ae3298a000298aa260000a2628980002898a62bb09a62a8980002898a263b09a263f857c19f060001e147853f857851e14f60cd12344bc913047892f244c112453d833448d12f244c11e24bc91304481000000000000000583160c000160c5830000142850ad224409104b4891024518000050a142b4891024412d2244091462394cc46394ca0c206081a394cc463948648105864b085000c00ac2141050262192cc46192ca0c0030029391cc440988e533118e5328308182068e533118e521920416192c214003104b0850415194864b311864b283000c4124e473110043f857c19f06000160c5833f85583160cf60c50a142b489102448cd2244091233d83142850ad224409382b4891024408ae33b09ae332830818206ae33b09ae3298a041698ac214003002b085041498ca62bb09a62b283000c00a0227b090023f857c19f06ca0c206081bf851c14204f60c105741b085000d806c2141050013d83040c102ca0c00300080810004000
def ans (j : ℕ) := (table >>> (14*j)) % 16384
def tag (S : Data) := ans (index S)
def keep (S : Data) := S.filter (fun e => bits (tag S) e.1)
def read7 (f : Fin 7 → ℕ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6
lemma all7 (f : Fin 7 → ℕ) : ∑ i,f i=read7 f := by simp [Fin.sum_univ_succ,read7,add_assoc]

def ind (i : Fin 51) (p : Fin 7 → Bool) :=
  read7 (fun x => if p x then digit x (row i x) else 0)
abbrev Verified (i : Fin 51) (p : Fin 7 → Bool) :=
  (read7 (fun x => if bits (ans (ind i p)) x then 1 else 0) ≤ 2) ∧
    ∀ x : Fin 7, p x=true → out (ans (ind i p)) x = row i x ∧
      (bits (ans (ind i p)) x=false →
        ans (ind i p - digit x (row i x)) = ans (ind i p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cert (i : Fin 51) (p : Fin 7 → Bool) : Verified i p := by
  have test : ∀ (i : Fin 51) (a b c d e f g : Bool), Verified i ![a,b,c,d,e,f,g] := by
    intro j
    fin_cases j <;> decide +kernel
  have h : p= ![p 0,p 1,p 2,p 3,p 4,p 5,p 6] := by funext x;fin_cases x <;> rfl
  rw [h]
  apply test

def mems (S : Data) (i : Fin 51) (x : Fin 7) := decide ((x,row i x)∈S)
lemma index_eq {S : Data} {i : Fin 51} (h : ∀ e∈S, row i e.1=e.2) :
    index S=ind i (mems S i) := by
  unfold index ind
  rw [←all7,←sum_filter]
  apply sum_bij (fun e _ => e.1)
  · intro e m
    simp [mems,h e m,m]
  · intro e m f n a
    exact Prod.ext a ((h _ m).symm.trans ((congrArg (row i) a).trans (h _ n)))
  · intro x hx
    exact ⟨(x,row i x),of_decide_eq_true (mem_filter.mp hx).2,rfl⟩
  intro e m
  rw [h e m]

lemma one {S : Data} {i : Fin 51} (h : ∀ e∈S, row i e.1=e.2) :
    (keep S).card ≤ 2 ∧ ∀ e∈S, out (tag S) e.1=e.2 ∧
      (e∉keep S → tag (S.erase e)=tag S) := by
  have v := cert i (mems S i)
  unfold Verified at v
  rw [←index_eq h] at v
  constructor
  · have l : (univ.filter (fun x : Fin 7 => bits (tag S) x)).card≤2 := by
      rw [card_filter,all7]
      exact v.1
    refine le_trans ?_ l
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e m;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    intro e m g n a
    exact Prod.ext a ((h _ (mem_filter.mp m).1).symm.trans ((congrArg (row i) a).trans
      (h _ (mem_filter.mp n).1)))
  intro e m
  have w : mems S i e.1=true := by simp [mems,h e m,m]
  obtain ⟨a,b⟩ := v.2 e.1 w
  refine ⟨a.trans (h _ m),fun n => ?_⟩
  have z : bits (tag S) e.1=false :=
    Bool.eq_false_iff.mpr (fun j => n (mem_filter.mpr ⟨m,j⟩))
  have r : index (S.erase e)=index S-digit e.1 (row i e.1) := by
    rw [h _ m]
    have l := add_sum_erase S (fun e => digit e.1 e.2) m
    unfold index
    omega
  rw [tag,r]
  exact b z

lemma same {S : Data} {i : Fin 51} (h : ∀ e∈S, row i e.1=e.2)
    {R : Data} (a : keep S ⊆ R) (b : R ⊆ S) : tag R=tag S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases t : S ⊆ R
    · rw [Subset.antisymm t b]
    obtain ⟨e,m,n⟩ := not_subset.mp t
    have j := (one h).2 _ m
    have eq := j.2 (fun k => n (a k))
    have c : keep (S.erase e) ⊆ R := by
      unfold keep
      rw [eq]
      exact fun z l => a (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp l).1,(mem_filter.mp l).2⟩)
    have l : R⊆S.erase e := fun z u => mem_erase.mpr ⟨fun hz => n (hz ▸ u),b u⟩
    exact (ih (S.erase e) (erase_ssubset m) (fun z u => h _ (mem_of_mem_erase u)) c l).trans eq

set_option maxRecDepth 8192 in
lemma inj : Function.Injective row := by
  have r : ∀ i j, i≠j → ∃ x, row i x≠row j x := by decide +kernel
  intro i j a
  by_contra n
  obtain ⟨x,b⟩ := r i j n
  exact b (congrFun a x)
lemma good : has_stable_sample_compression (Set.range row) 2 := by
  refine ⟨fun S => out (tag S),?_⟩
  rintro S ⟨_,⟨i,rfl⟩,h⟩
  exact ⟨fun e m => ((one h).2 _ m).1,keep S,filter_subset _ _,(one h).1,
    fun R a b => congrArg out (same h a b)⟩
end SevenRows
open Finset
namespace SevenRows
open scoped Classical
noncomputable section
lemma pullback {X Y : Type*} {H : Set (X → Bool)} {k : ℕ}
    (stable : has_stable_sample_compression H k) (f : Y → X) (K : Set (Y → Bool))
    (incl : ∀ g∈K,∃ h∈H,h ∘ f=g) : has_stable_sample_compression K k := by
  obtain ⟨A,a⟩ := stable
  let F := fun y : Y × Bool => (f y.1,y.2)
  refine ⟨fun S => A (S.image F) ∘ f,?_⟩
  rintro S ⟨g,m,b⟩
  obtain ⟨h,r,rfl⟩ := incl g m
  have w : is_realizable_sample H (S.image F) := by
    refine ⟨h,r,?_⟩
    intro e he
    obtain ⟨y,u,rfl⟩ := mem_image.mp he
    exact b _ u
  obtain ⟨c,C,i,l,t⟩ := a _ w
  have p (z : C) : ∃ y∈S, F y=z.val := mem_image.mp (i z.property)
  choose B hb he using p
  refine ⟨fun y u => c _ (mem_image_of_mem F u), univ.image B,?_,?_,?_⟩
  · intro y u
    obtain ⟨z,_,rfl⟩ := mem_image.mp u
    exact hb _
  · exact card_image_le.trans (by simpa using l)
  intro R q j
  have s : C⊆R.image F := by
    intro z u
    exact mem_image.mpr ⟨B ⟨z,u⟩,q (mem_image_of_mem _ (mem_univ _)),he _⟩
  exact congrArg (fun a => a ∘ f) (t _ s (image_subset_image j))

def six : Fin 37 → Fin 51 := ![4,5,6,7,8,9,10,11,12,14,15,18,20,21,23,24,27,29,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
def five : Fin 25 → Fin 51 := ![18,20,21,23,24,27,29,31,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
def pick6 : Fin 6 → Fin 7 := ![0,1,3,4,5,6]
def pick5 : Fin 5 → Fin 7 := ![1,3,4,5,6]

lemma minor {n m : ℕ} (h : has_stable_sample_compression (Set.range row) 2)
    (r : Fin m → Fin 51) (f : Fin n → Fin 7)
    (d : ∀ i j,i≠j → ∃ x,row (r i) (f x)≠row (r j) (f x)) :
    ∃ K : Set (Fin n → Bool),K.ncard=m ∧ has_stable_sample_compression K 2 := by
  let v := fun i => row (r i) ∘ f
  have j : Function.Injective v := by
    intro a b e
    by_contra n
    obtain ⟨x,w⟩ := d a b n
    exact w (congrFun e x)
  refine ⟨Set.range v,?_,pullback h f _ ?_⟩
  · rw [Set.ncard_range_of_injective j,Nat.card_eq_fintype_card,Fintype.card_fin]
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨r i,rfl⟩,rfl⟩

set_option maxRecDepth 8192 in
lemma six_ok : ∀ i j,i≠j → ∃ x,row (six i) (pick6 x)≠row (six j) (pick6 x) := by decide +kernel
set_option maxRecDepth 8192 in
lemma five_ok : ∀ i j,i≠j → ∃ x,row (five i) (pick5 x)≠row (five j) (pick5 x) := by decide +kernel

lemma full (n : ℕ) (h : n≤4) :
    ∃ K : Set (Fin n → Bool),K.ncard=2^n ∧ has_stable_sample_compression K 2 := by
  refine ⟨Set.univ,?_, stable_compression_of_domain_card_le_two_mul _ 2 (by simpa using h)⟩
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
end
end SevenRows

theorem stable_compression_two_small_domain_maximum (n : ℕ) (l : 3≤n) (u : n≤7) :
    IsGreatest {m : ℕ | ∃ H : Set (Fin n → Bool), H.ncard=m ∧ has_stable_sample_compression H 2}
      ((9*n^2-4*n)/8) := by
  classical
  constructor
  · change ∃ H : Set (Fin n → Bool),H.ncard=(9*n^2-4*n)/8 ∧ has_stable_sample_compression H 2
    interval_cases n
    · exact SevenRows.full 3 (by decide)
    · exact SevenRows.full 4 (by decide)
    · exact SevenRows.minor SevenRows.good SevenRows.five SevenRows.pick5 SevenRows.five_ok
    · exact SevenRows.minor SevenRows.good SevenRows.six SevenRows.pick6 SevenRows.six_ok
    exact ⟨Set.range SevenRows.row,by
      rw [Set.ncard_range_of_injective SevenRows.inj,Nat.card_eq_fintype_card,Fintype.card_fin]
      rfl, SevenRows.good⟩
  rintro _ ⟨H,rfl,s⟩
  obtain ⟨T,hT,hN⟩ := trace_no_clash_teaching_of_stable_compression H _ s univ
  let r : (Fin n → Bool) → (↥(univ : Finset (Fin n)) → Bool) := (univ : Finset (Fin n)).restrict
  have a : 8*H.ncard + 4*Fintype.card (Fin n) ≤ 9*(Fintype.card (Fin n))^2 := by
    refine no_clash_teaching_two_quadratic_bound H (fun h => (T (r h)).image Subtype.val)
      (by simpa using l) (fun h hh => card_image_le.trans (hT _ ⟨h, hh, rfl⟩)) ?_
    intro g hg h hh hne
    have hr : r g ≠ r h := fun he => hne (funext fun x => congrFun he ⟨x, mem_univ x⟩)
    obtain ⟨x,hx,hd⟩ := hN _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ hr
    exact ⟨x.val,hx.imp (mem_image_of_mem _) (mem_image_of_mem _),hd⟩
  rw [Fintype.card_fin] at a
  omega
