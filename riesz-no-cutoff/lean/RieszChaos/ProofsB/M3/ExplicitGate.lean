module
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000 in
/-- Conditional version of MidCertificateEventual that records the threshold,
the valid physical scales and the actual guarded observables. -/
theorem mthree_explicit_gate {α T : ℝ} {f : ℝ → Phase → ℝ}
    {K : Set ℝ} {sc : ℝ → MidScales} {χ : ℝ → ℝ}
    {S : (N : ℕ) → ℝ → Config N → Config N} {δ : ℝ}
    (P Z : ℝ → (N : ℕ) → ConfigObservable N) (W : ℝ → (N : ℕ) → ℝ → Config N → ℝ)
    (hsc : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, MidPhysicalScales (sc z) N)
    (hfixed : ∀ᶠ N : ℕ in atTop,∀ z∈K,MidPhysicalFixed α T f χ (sc z) (S N) (P z N) (Z z N) (W z N))
    (hB : ∀ z∈K,∀ N s,s∈Icc (0:ℝ) T →
      let B := fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X
      Measurable B ∧ Integrable B (productLaw f s N) ∧ Integrable (fun X=>B X^2) (productLaw f s N))
    (hP : UniformShellTimeStarBound K T (fun z N s=>configL1Norm f s (P z N s))
      (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d))
    (hZ : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (Z z N s)) (fun z N=>(sc z).L N*midU (sc z) N))
    (hB2 : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s
      (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X)) (fun z N=>midSourceB (sc z) N))
    (hW : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (W z N s)) (fun z N=>midTNormScale (sc z) N))
    (hPt : ∀ a : ℝ,0<a → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
        (productLaw f s N).real {X | midCutoffLam δ N/2 < |P z N s X|} ≤ C*(N:ℝ)^(-a))
    (hR : UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (P z N) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+W z N s X)+
        configL1Norm f s (fun X=>particleTransportDerivative T (S N) (Z z N) s X-W z N s X))
      (fun z N=>midRawResidualScale (sc z) N)) :
    ∃ N₀ : ℕ, (∀ N ≥ N₀, ∀ z ∈ K, MidPhysicalScales (sc z) N) ∧
      ∃ raw : MidRawCertificate α T f K sc χ S δ,
        raw.P = (fun z N => if N₀ ≤ N then P z N else fun _ _ => 0) ∧
        raw.Z = (fun z N => if N₀ ≤ N then Z z N else fun _ _ => 0) := by
  obtain ⟨N₀,hall⟩ := eventually_atTop.mp (hsc.and hfixed)
  have H₀ := fun N (hn : N₀ ≤ N) => (hall N hn).2
  let P' (z : ℝ) (N : ℕ) : ConfigObservable N := if N₀ ≤ N then P z N else fun _ _=>0
  let Z' (z : ℝ) (N : ℕ) : ConfigObservable N := if N₀ ≤ N then Z z N else fun _ _=>0
  let W' (z : ℝ) (N : ℕ) : ℝ → Config N → ℝ := if N₀ ≤ N then W z N else fun _ _=>0
  have Hfixed (z : ℝ) (hz : z∈K) (N : ℕ) : MidPhysicalFixed α T f χ (sc z) (S N) (P' z N) (Z' z N) (W' z N) := by
    by_cases h : N₀ ≤ N
    · simpa only [P',Z',W',if_pos h] using H₀ N h z hz
    · simpa only [P',Z',W',if_neg h] using (mid_physical_zero_fixed (N:=N) (S:=S N) (sc z) (fun s hs=>(hB z hz N s hs).2.1))
  have HP' : UniformShellTimeStarBound K T (fun z N s=>configL1Norm f s (P' z N s)) (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
    intro η hη
    obtain ⟨C,hC,H⟩ := hP η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop N₀] with N hh hn z hz s hs
    simpa only [P',if_pos hn] using hh z hz s hs
  have HZ' : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (Z' z N s)) (fun z N=>(sc z).L N*midU (sc z) N) := by
    intro η hη
    obtain ⟨C,hC,H⟩ := hZ η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop N₀] with N hh hn z hz s hs
    simpa only [Z',if_pos hn] using hh z hz s hs
  have HW' : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (W' z N s)) (fun z N=>midTNormScale (sc z) N) := by
    intro η hη
    obtain ⟨C,hC,H⟩ := hW η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop N₀] with N hh hn z hz s hs
    simpa only [W',if_pos hn] using hh z hz s hs
  have HPT' (a : ℝ) (ha : 0<a) : ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (productLaw f s N).real {X | midCutoffLam δ N/2 < |P' z N s X|} ≤ C*(N:ℝ)^(-a) := by
    obtain ⟨C,hC,H⟩ := hPt a ha
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop N₀] with N hh hn z hz s hs
    simpa only [P',if_pos hn] using hh z hz s hs
  have HR' : UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (P' z N) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+W' z N s X)+
        configL1Norm f s (fun X=>particleTransportDerivative T (S N) (Z' z N) s X-W' z N s X))
      (fun z N=>midRawResidualScale (sc z) N) := by
    intro η hη
    obtain ⟨C,hC,H⟩ := hR η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop N₀] with N hh hn z hz s hs
    simpa only [P',Z',W',if_pos hn] using hh z hz s hs
  refine ⟨N₀, fun N hn => (hall N hn).1, {
    P := P', Z := Z', W := W'
    symP := fun z hz N=>(Hfixed z hz N).symP
    symZ := fun z hz N=>(Hfixed z hz N).symZ
    measP := fun z hz N=>(Hfixed z hz N).measP
    measZ := fun z hz N=>(Hfixed z hz N).measZ
    tdP := fun z hz N=>(Hfixed z hz N).tdP
    tdZ := fun z hz N=>(Hfixed z hz N).tdZ
    intP := fun z hz N=>(Hfixed z hz N).intP
    intZ := fun z hz N=>(Hfixed z hz N).intZ
    intZ2 := fun z hz N=>(Hfixed z hz N).intZ2
    measB := fun z hz N s hs=>(hB z hz N s hs).1.aestronglyMeasurable
    measW := fun z hz N=>(Hfixed z hz N).measW
    intB2 := fun z hz N s hs=>(hB z hz N s hs).2.2
    intW2 := fun z hz N=>(Hfixed z hz N).intW2
    intE₁ := fun z hz N=>(Hfixed z hz N).intE₁
    intE₂ := fun z hz N=>(Hfixed z hz N).intE₂
    Pfirst := HP', Zsecond := HZ', Bsecond := hB2, Wsecond := HW'
    Ptail := HPT', rawResidual := HR' }, rfl, rfl⟩
end RieszChaos.ProofsB
