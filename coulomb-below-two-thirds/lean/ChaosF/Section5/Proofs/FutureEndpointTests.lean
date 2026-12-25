module
public import ChaosF.Section5.Proofs.FutureExteriorStep
public import ChaosF.Section5.Proofs.FutureTestedEndpoint
public import ChaosF.Section5.Proofs.FutureInternalFamily
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

/-- Exact exterior endpoint event. -/
def FutureExteriorAt {N : ℕ} (E : Env) (T A Cl C : ℝ) (ml k : ℕ) (t₀ r : ℝ) (w : Config N) : Prop :=
  let U := 20*logScale N^2
  let J := futureVisitMask E t₀ (2*scTau N) (A*r) U (scd N/scH N) U
  
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^k*likelihoodScale N ∧
          (∀ i,∑ j∈Oᶜ.erase i,J (w i) (w j)≤C*logScale N^k) ∧
        ∀ I : Step N,I.Inner → I.InTime T → I.b=t₀ → ∀ Z : ℝ→Config N,∀ back,
          I.ref E Z back I.b=w → ∀ δ : ℝ,∀ m₁ : ℕ,∀ S₀ S : Finset (Fin N),
          I.IsContactList E Z δ (Cl*logScale N^ml) m₁ S₀ → S⊆S₀ → Disjoint S O →
          ∀ s : Fin N→ℝ,(∑ i∈S₀,s i^2)≤Cl*logScale N^ml*scH N →
          scH N^2*(∑ i∈S,∑ j∈S.erase i,J (w i) (w j)*
            (∑ l∈S₀.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)*(s i+s l)))≤
          C*logScale N^k*(scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*((N:ℝ)*scTau N*r^2)*scH N)
            +scH N*likelihoodScale N*(charge N/scd N^2))

/-- Exact internal endpoint event. -/
def FutureInternalAt {N : ℕ} (E : Env) (C : ℝ) (K n : ℕ) (t₀ r : ℝ) (w : Config N) : Prop :=
  let m := (N:ℝ)*scTau N*r^2
  let M := C*logScale N^20*S4.aStep N*(scH N*m+r)
  let s := S4.aStep N*(scH N*m+r)/likelihoodScale N
  ∀ p : FutureBinIdx K,FutureBinValid N K p →
          FutureTupleBudget futureQuadSupport (fun q=>futureBinFirst E N K t₀ r p q w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinFirst E N K t₀ r p q w then 1 else 0) (M/s) n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>futureBinWedge E N K t₀ r p q w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinWedge E N K t₀ r p q w then 1 else 0) (M/s) n 4

theorem future_good_inter {N : ℕ} {μ : Measure (Config N)} {a : ℝ} (hN : 2≤N)
    {G H : Set (Config N)} (hG : SampleGood (a+2) 1 μ G) (hH : SampleGood (a+2) 1 μ H) :
    SampleGood (a+1) 1 μ (G∩H) := by
  have hp : 1≤likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter,one_mul]
  calc
    _ ≤ μ Gᶜ+μ Hᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N))+ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) := by
      simpa only [one_mul] using add_le_add hG.2 hH.2
    _ ≤ _ := confidence_two (show (a+1)+1≤a+2 by ring_nf; exact le_rfl) hp

/-- Both sets of endpoint events are tested on the actual forward
and backward reference arrays at every (possibly shortened) step.
All scale and bin constants precede the reference environment. -/
theorem future_endpoint_tests (T pad Cf cf A a Cl : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf)
    (hA : 1≤A) (ha : 0<a) (hCl : 0≤Cl) (ml : ℕ) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∃ k mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∃ K n : ℕ, (K:ℝ)≤35*logScale N^2 ∧ (n:ℝ)≤(a+6)*likelihoodScale N ∧
      (∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x) ∧
      ∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 → A*r≤scH N →
      Tested (N := N) E a mt (fun Z te=>E.Solution Z ∧ te∈obsMesh T N ∧
        ∀ j<nSteps (innerLen T N) te,∀ (back : Bool),
          let l := innerLen T N
          let s := startOf l j
          let t := endOf l te j
          let w := fun i=>E.φ t (if back then t else s) (Z (if back then t else s) i)
          FutureExteriorAt E T A Cl D ml k t r w ∧ FutureInternalAt E C K n t (A*r) w) := by
  classical
  obtain ⟨D,hD,k,Ne,hExt⟩ := future_exterior_step_event T pad Cf cf A (a+2) Cl hp hT hcf hA (by linarith) hCl ml
  obtain ⟨C,hC,Ni,hInt⟩ := future_internal_family T pad Cf cf (a+2) hp hT hcf (by linarith)
  obtain ⟨mt,Nt,hTest⟩ := future_tested_endpoint T pad Cf cf a hT
  refine ⟨C,D,hC,hD,k,mt,max Nt (max Ne Ni),?_⟩
  intro E hE hET N hN h2
  obtain ⟨K,n,_,hK,_,hn,hCover,hI⟩ := hInt E hE hET N (by omega) h2
  refine ⟨K,n,hK,by simpa only [show a+2+4=a+6 by ring] using hn,hCover,?_⟩
  intro r hr hm hAr
  let P := fun (t : ℝ) (w : Config N)=>FutureExteriorAt E T A Cl D ml k t r w ∧ FutureInternalAt E C K n t (A*r) w
  have hP : ∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f t N) G ∧ ∀ w∈G,P t w := by
    intro t ht
    obtain ⟨G,hG,hPG⟩ := hExt E hE hET N (by omega) h2 t ht r hr hm
    obtain ⟨H,hH,hPH⟩ := hI t ht (A*r) (mul_pos (zero_lt_one.trans_le hA) hr) hAr
    exact ⟨G∩H,future_good_inter h2 hG hH,fun w hw=>⟨hPG w hw.1,hPH w hw.2⟩⟩
  obtain ⟨F,G,hF,hG,hpass⟩ := hTest E hE hET N (by omega) h2 P hP
  refine ⟨F,G,hF,hG,?_⟩
  intro te hte Z hZ h
  exact ⟨hZ,by simpa only [hET] using hte,hpass te hte Z hZ h⟩

end ChaosF.Proofs
