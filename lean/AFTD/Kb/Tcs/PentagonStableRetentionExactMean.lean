import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionTraceTeachingPentagonGap
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# pentagon_stable_retention_exact_mean

Topic: learning   Node: 1962547cbbad

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Match the lower bound from the incompatibility graph in stable_compression_trace_teaching_pentagon_gap even if the number retained is averaged over finitely many equally likely rules. On one block, rotate and reflect a single prediction table, checking the cost separately on each realizable sample. On p blocks use the same one of the ten choices in every block. The lower bound follows by summing the graph count over choices and exchanging one block with a fresh test.

Let p be any natural number. On the product of p copies of the six words on five coordinates given by the five edges of a pentagon and the all-ones word, ten binary prediction maps suffice with total retained count at most 12p on each realizable sample. Conversely, for any naturals m and w, if m maps suffice with total count at most w on every sample then 6pm ≤ 5w. Precisely, PentagonMix.bound (Fin p) m w means that there exist m prediction maps, indexed by Fin m, taking a labeled sample to a total binary labeling on Fin p × Fin 5. For every realizable sample S there must exist m corresponding subsets of S whose cardinalities sum to at most w. For each map, its prediction extends S and stays unchanged on every sample between its subset and S. Predictions need not belong to the class.
-/

open Finset
namespace PentagonMix
open PentagonGap
abbrev Seed := Fin 10
def tables : Seed → ℕ := ![
  0x9f0009f000000009f0009f000000000086198002188615f0015f002188613f863180000000000000000000000000000000c40044511001110000000111001110c4004449f0009f000000009f0009f0000000031862180c498a6053000530c618860318621800000000001304c0002ec38000000000000000000000000000000001304c0002ec38006198600000000006198680c0080c000000080c0080e0349b03000000020349a030002ea38001304c0002ea3a030020300000002030020380c2e80c001304c80c2e80d1f0009f0004c1309f0b89f0000000000260d8000982611f0015f0004c1311f0b91f00186618000000000126618530005344400445110011114d2614d11001110c5264449f0b89f0004c1309f0b89f14c0014c31260980c498260530b8530c44c130310b800,
  0x11f0011f000000009f0011f000000000066198001986611f0011f0003c5711f0f11f00000000000000000000000000000014400146130021300000000510005184c0084e9f0029f000000009f0029f00000000512e0d184cb884e13002131443c146130f21300000000008320c0020c830000000000000000000000000000000008320c0020c8300011986000000000041b0608c0020c000000020c0020c231184600000000234190600046118008320c0020c830830008300000000830008308c46118008320c08e0c8311f0011f0003c3711f0f11f000000000066198000b86611f0011f0003c5711f0f11f00046118000000000106418830008314400144830008308d06518510005108d06418bf118c60003c3709f0f09f08c0020c512e05108cb820c23118461443c144230f000,
  0x11f0021f000000011f0011f000000000026098000982611f0011f0005c1711f8f11f0000000000000000000000000000000c40044711001910000000031001110c4004469f0021f000000029f0029f0000000031260980c4982625f0021f0c45c172318f21f0000000000c330c0030cc3000000000000000000000000000000000c324c0030cc30000988700000000000988710c0080c000000080c0080e0309a03000000020309a030002621c009324c0022621e030020300000002030020310c2610c009324c80c2680d1f0011f0005c1711f4f11f000000000026098000982611f0011f0005c1711f4f11f0002621c00000000002621c43000430c400444310011110c2610d11001114c42644487098870005c170870988710c0010c31260980c49826043098430c45c1703109800,
  0x21f0021f000000021f0021f00000000000e059000386651f0021f000381661f0e21f000000000000000000000000000000c4400c471100311000000031100151c4400c461f0021f000000021f0021f00000000590e059a6438a661f0021f164381661f0e21f00000000002308c0030c230000000000000000000000000000000008320c0022c830001190600000000004190620c0020c000000020c0020c274190600000000274190600046118002320c0008ca30830008300000000830008309c46118008320c09e0c8313f0015f0008c2313f2318c00000000000e059000386651f0011f000381653f0e11f00106118000000000106418830008354400545830008309d06119510015109d0641827118460008c230272308c20c0020c590e05920c3820c271184616438164270e000,
  0x21f0021f000000003f0021f00000000008e099002382661f0021f002389661f8e21f000000000000000000000000000000444004451100111000000011100111444004461f0021f000000021f0021f00000000998e099264b82661f0021f1e6389661f8e21f00000000001304c0010e438000000000000000000000000000000001304c0010e438002188600000000000988610c0010c000000080c0080e2309843000000030309a0300026218001304c00026218430020300000002030020310c2690c001304c80c2680d3f0010e0004c1303f4390e00000000002e099000b82653f0010e0006c1313f4390e00026218000000000026218430004344400445110011110c2610d110011144426444bf218860004c1303f2188610c0010c992e099264b826463098431e44c1303f09800,
  0x3f0025f000000003f0029f000000000046118001184603f0025f002384603f46318000000000000000000000000000000144001449300093000000005100051c4c00c4e1f0021f000000003f0021f00000000510e05124c3824c3f0025f144781443f0e21f00000000002320c0020c230000000000000000000000000000000008320c0020c830004190600000000004190688c00a0c000000088c00a0e2341b060000000223419060004e138008320c0020c232230028300000002830028388c4e138008320c88e0c8303f0004e0008c2303f2308c000000000046118000384603f0004e001184603f4e1180010641800000000010641893000931440014493000934cd0641851000514cd064183f1384e0008c2303f2308c24c0024c510e05124c3824c3f1384e144381443f0e000,
  0x3f0025f000000003f0021c000000000026098000982605f0005f0021c8703f8721c0000000000000000000000000000001c400545130011300000000710015144c0044c3f0025f000000003f0021c0000000071260d82cc982603f0025f1c61c8703f8721c00000000004304c0010c430000000000000000000000000000000001304c0010c430002188600000000002188680c0080c000000080c0080e0309a03000000020309a0300066218001304c0008621a030020300000002030020380e2680c001304c80c2680c3f0015f0004c4303f4310c000000000026098000982603f0005f0004c4303f4310c0008621800000000002621913001131c400545130011344c2644d510015144c2644c3f218c60004c1303f2988634c0034c71260982cc982603f0985f1c44c1303f09800,
  0x5f0005f00000000bf0009c000000000046118000384605f0005f000384613f46118000000000000000000000000000000844008461100211000000021100051844008445f0005f00000000bf0009c00000000710e211844388445f0005f84438946310e21100000000008320c0020c830000000000000000000000000000000008320c0020c830001990700000000004990720c0020c000000020c0020d07199070000000107499070006691c008320c0022c830830008300000000830008389c6691c008320c89e0c8303f0005f0009c2703f2709c00000000000e118000384605f0005f000384603f461180006641c00000000012641c830008314400144830008341d2641c510005141d2641c5f1985f0009c270bf2709c20c0020cd10e05120c3820c5f1985f144381443f0e000,
  0x5f0005f00000000bf0029f000000000086098000988605f0005f002188603986218000000000000000000000000000000444004451100111000000011100111444004449f0005f000000009f0009f0000000039260980e4988605f0005f0e618860398621800000000004310c0010c430000000000000000000000000000000004304c0010c4300009a07000000000009a0730c0030c0000000a0c00a0e0709a07000000020709a070002681c001304c0002681cc30028300000002830028381c2681c001304c81c2681c5f0005f000cc430bf4318c000000000026098000982605f0005f0010c530394310c0002661c00000000002661cc3000c344400445910011151c2651d1100111444264445f0985f0006c130bf0989f30c0030c39260980e4982605f0985f0e44c1303909800,
  0x9f0005f000000009f0009f00000000000e119000384655f0005f00038465190e119000000000000000000000000000000844001461100211000000005100051844008449f0009f000000009f0009f00000000510e051844388465f0005f84438846110e2110000000000330cc0020e838000000000000000000000000000000009324c0020e838004190600000000004190608c0020c000000008c0020c23419060000000023419060020e838003324c0020e838230008300000000830008308e0e838009324c08e0e8389f0009f000cc3309f2b89f00000000000e119000384655f0015f00078465190e11900106418000000000106418c30018314400144230008308d06418510005108d064189f1b89f000cc3309f2b89f08c0020c510e05128c3820c631b85f14438144230e000]

def digit (x : Axis) (b : Bool) := 3^x.val*(if b then 2 else 1)
def index (S : Data) := ∑ e∈S,digit e.1 e.2
def ans (j : Seed) (d : ℕ) := (tables j >>> (10*d)) % 1024
def bits (t : ℕ) (x : Axis) := t.testBit (5+x.val)
def tag (j : Seed) (S : Data) := ans j (index S)
def keep (j : Seed) (S : Data) := S.filter (fun e => bits (tag j S) e.1)
def out (j : Seed) (S : Data) (x : Axis) := (tag j S % 32).testBit x.val
def read5 (f : Axis → ℕ) := f 0+f 1+f 2+f 3+f 4
lemma all5 (f : Axis → ℕ) : ∑ i,f i=read5 f := by simp [Axis,Fin.sum_univ_succ,read5,add_assoc]
def read10 (f : Seed → ℕ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9
lemma all10 (f : Seed → ℕ) : ∑ i,f i=read10 f := by simp [Seed,Fin.sum_univ_succ,read10,add_assoc]

def ind (i : Fin 6) (p : Axis → Bool) := read5 (fun x => if p x then digit x (row i x) else 0)
def mems (S : Data) (i : Fin 6) (x : Axis) := decide ((x,row i x)∈S)

lemma index_eq {S : Data} {i : Fin 6} (h : ∀ e∈S, row i e.1=e.2) :
    index S=ind i (mems S i) := by
  unfold index ind
  rw [←all5,←sum_filter]
  apply sum_bij (fun e _ => e.1)
  · intro e m
    simp [mems,h e m,m]
  · intro e m f n a
    exact Prod.ext a ((h _ m).symm.trans ((congrArg (row i) a).trans (h _ n)))
  · intro x hx
    exact ⟨(x,row i x),of_decide_eq_true (mem_filter.mp hx).2,rfl⟩
  intro e m
  rw [h e m]

abbrev pass (i : Fin 6) (p : Axis → Bool) :=
  (read10 (fun j => read5 (fun x => if bits (ans j (ind i p)) x then 1 else 0)) ≤ 12) ∧
  ∀ j : Seed, (∀ x : Axis, p x=true → (ans j (ind i p) % 32).testBit x.val = row i x) ∧
    ∀ (a b c d e : Bool), (∀ x : Axis, (![a,b,c,d,e] : Axis → Bool) x=true → p x=true) →
      (∀ x : Axis, p x=true → bits (ans j (ind i p)) x=true →
        (![a,b,c,d,e] : Axis → Bool) x=true) →
      ans j (ind i ![a,b,c,d,e]) % 32 = ans j (ind i p) % 32

lemma vector (p : Axis → Bool) : p= ![p 0,p 1,p 2,p 3,p 4] := by
  funext i;fin_cases i <;> rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma passed (i : Fin 6) (p : Axis → Bool) : pass i p := by
  have t : ∀ (j : Fin 6) (a b c d e : Bool),pass j ![a,b,c,d,e] := by
    intro j
    fin_cases j <;> decide +kernel
  rw [vector p];apply t

lemma price {S : Data} {i : Fin 6} (h : ∀ e∈S,row i e.1=e.2) :
    ∑ j : Seed, (keep j S).card ≤ 12 := by
  have v := (passed i (mems S i)).1
  rw [←index_eq h,←all10] at v
  refine le_trans (sum_le_sum ?_) v
  intro j _
  rw [←all5,←card_filter]
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro e m;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  intro e m g n a
  exact Prod.ext a ((h _ (mem_filter.mp m).1).symm.trans ((congrArg (row i) a).trans
      (h _ (mem_filter.mp n).1)))

lemma agree {S : Data} {i : Fin 6} (h : ∀ e∈S,row i e.1=e.2)
    (j : Seed) (e : Lit) (m : e∈S) : out j S e.1=e.2 := by
  have v := ((passed i (mems S i)).2 j).1
  rw [←index_eq h] at v
  exact (v e.1 (by simp [mems,h e m,m])).trans (h e m)

lemma same {S R : Data} {i : Fin 6} (h : ∀ e∈S,row i e.1=e.2)
    (j : Seed) (l : keep j S⊆R) (u : R⊆S) : out j R=out j S := by
  have t := ((passed i (mems S i)).2 j).2
  have a (q : Axis → Bool) (b : ∀ x,q x=true → mems S i x=true)
      (c : ∀ x,mems S i x=true → bits (ans j (ind i (mems S i))) x=true → q x=true) :
      ans j (ind i q) % 32=ans j (ind i (mems S i)) % 32 := by
    rw [vector q] at b c ⊢
    exact t _ _ _ _ _ b c
  have w := a (mems R i) (fun _ m => decide_eq_true (u (of_decide_eq_true m)))
    (fun x m d => decide_eq_true (l (mem_filter.mpr ⟨of_decide_eq_true m,by
      rw [←index_eq h] at d;exact d⟩)))
  rw [←index_eq h,←index_eq (S:=R) (i:=i) (fun _ m => h _ (u m))] at w
  funext x
  unfold out tag
  rw [w]
end PentagonMix

open Finset
namespace PentagonMix
open PentagonGap
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

def bound (I : Type) (m w : ℕ) :=
  ∃ A : Fin m → Test I → I × Axis → Bool,
    ∀ S,is_realizable_sample (big I) S →
      ∃ C : Fin m → Test I, (∑ j,(C j).card) ≤ w ∧
        ∀ j, C j ⊆ S ∧ (∀ e∈S,A j S e.1=e.2) ∧
          ∀ R,C j ⊆ R → R ⊆ S → A j R=A j S

lemma lower (m w : ℕ) (h : bound I m w) : 6*Fintype.card I*m ≤ 5*w := by
  obtain ⟨A,h⟩ := h
  choose C a b using fun q : Trial I => h _ (legal q)
  let price (q : Trial I) (i : I) := ∑ j,(piece (C q j) i).card
  have l (q : Trial I) : ∑ i,price q i ≤ w := by
    unfold price
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (a q)
    intro j _
    exact (card_eq_sum_card_fiberwise (s:=C q j) (t:=univ) (f:=fun x => x.1.1)
      (fun _ _ => mem_univ _)).ge
  have d (q : Trial I) (i : I) : m*30 ≤ ∑ s,price (Function.update q i s) i := by
    unfold price
    rw [sum_comm]
    have t (j : Fin m) := local_cost q i (A j) (fun q => C q j) (fun q => (b q j).1)
      (fun q => (b q j).2.1) (fun q => (b q j).2.2)
    simpa using sum_le_sum (s:=univ) (fun j _ => t j)
  have k (i : I) : Fintype.card (Trial I) * (m*30) ≤ 25 * ∑ q : Trial I,price q i := by
    rw [←resample i (fun q => price q i)]
    simpa using sum_le_sum (s:=univ) (fun q _ => d q i)
  have u := sum_le_sum (s:=univ) (fun i _ => k i)
  rw [←mul_sum,←mul_sum,←mul_sum,sum_comm] at u
  simp only [sum_const,card_univ,smul_eq_mul] at u
  have t : (∑ q : Trial I,∑ i,price q i) ≤ Fintype.card (Trial I)*w := by
    simpa using sum_le_sum (s:=univ) (fun q _ => l q)
  have v := u.trans (Nat.mul_le_mul_left _ t)
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card (Trial I) by
    have : Nonempty (Trial I) := ⟨fun _ => 0⟩
    exact Fintype.card_pos)
  nlinarith only [v]

def put (i : I) (e : Lit) : Point I := ((i,e.1),e.2)
def part (S : Test I) (i : I) : Data := univ.filter fun e => put i e∈S
lemma part_mem {S : Test I} {i : I} {e : Lit} : e∈part S i ↔ put i e∈S := by simp [part]
def cert (S : Test I) (j : Seed) : Test I :=
  univ.biUnion (fun i => (keep j (part S i)).image (put i))

lemma upper (I : Type) [Fintype I] : bound I 10 (12*Fintype.card I) := by
  refine ⟨fun j S x => out j (part S x.1) x.2,?_⟩
  rintro S ⟨h,y,u⟩
  have ex (i : I) : ∃ a : Fin 6, ∀ e∈part S i,row a e.1=e.2 := by
    obtain ⟨a,d⟩ := y i
    exact ⟨a,fun e m => (congrFun d e.1).trans (u (put i e) (part_mem.mp m))⟩
  choose z v using ex
  refine ⟨cert S,?_,?_⟩
  · have l (j : Seed) : (cert S j).card ≤ ∑ i,(keep j (part S i)).card :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)
    refine le_trans (sum_le_sum (fun j _ => l j)) ?_
    rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => price (v i))
  intro j
  refine ⟨?_,?_,?_⟩
  · intro e m
    obtain ⟨i,_,d⟩ := mem_biUnion.mp m
    obtain ⟨x,a,rfl⟩ := mem_image.mp d
    exact part_mem.mp (mem_filter.mp a).1
  · rintro ⟨⟨i,x⟩,l⟩ a
    exact agree (v i) j (x,l) (part_mem.mpr a)
  intro R l b
  funext x
  have q : keep j (part S x.1) ⊆ part R x.1 :=
    fun _ g => part_mem.mpr (l (mem_biUnion.mpr ⟨x.1,mem_univ _,mem_image_of_mem _ g⟩))
  exact congrFun (same (v x.1) j q (fun _ m => part_mem.mpr (b (part_mem.mp m)))) x.2
end
end PentagonMix

open PentagonMix in

theorem pentagon_stable_retention_exact_mean (p : ℕ) :
    bound (Fin p) 10 (12*p) ∧
      ∀ m w : ℕ,bound (Fin p) m w → 6*p*m≤5*w := by
  refine ⟨by simpa using upper (Fin p),fun m w a => ?_⟩
  simpa using lower m w a
