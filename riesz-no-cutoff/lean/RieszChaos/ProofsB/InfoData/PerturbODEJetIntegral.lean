module
public import RieszChaos.ProofsB.InfoData.PerturbDensityJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

/-- Generic dominated derivative formula for a parameter-dependent
integral against any measure. -/
theorem w1_parametric_integral_jets {P G V : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [MeasurableSpace V] (μ : Measure V) {U : Set P} (hU : IsOpen U)
    {n : ℕ} {F : P→V→G}
    (hF : ∀ᵐ v ∂μ,ContDiffOn ℝ n (fun p=>F p v) U)
    (hmeas : ∀ j≤n,∀ p∈U,AEStronglyMeasurable (fun v=>iteratedFDeriv ℝ j (fun q=>F q v) p) μ)
    (hbd : ∀ j≤n,∃ g : V→ℝ,Integrable g μ ∧
      ∀ᵐ v ∂μ,∀ p∈U,‖iteratedFDeriv ℝ j (fun q=>F q v) p‖≤g v) :
    ContDiffOn ℝ n (fun p=>∫ v,F p v ∂μ) U ∧
      ∀ j≤n,∀ p∈U,iteratedFDeriv ℝ j (fun p=>∫ v,F p v ∂μ) p=
        ∫ v,iteratedFDeriv ℝ j (fun q=>F q v) p ∂μ := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v ∂μ,∀ i,i≤n→∀ x∈U,
      ‖ftaylorSeriesWithin ℝ (fun q=>F q v) U x i‖≤g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i≤n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [ftaylor_eq_iteratedFDeriv hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h=>absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n:ℕ∞ω) (fun p=>∫ v,F p v ∂μ)
      (fun p i=>∫ v,ftaylorSeriesWithin ℝ (fun q=>F q v) U p i ∂μ) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound:=g) hU
    · intro x hx i hi
      have hi' : i≤n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v=>?_)
      exact (ftaylor_eq_iteratedFDeriv hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi=>hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  refine ⟨hT.contDiffOn,fun j hj p hp=>?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=j) (by exact_mod_cast hj) hU.uniqueDiffOn hp
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=fun p=>∫ v,F p v ∂μ) j hU hp
  rw [←e1,←h1]
  exact integral_congr_ae (ae_of_all _ fun v=>ftaylor_eq_iteratedFDeriv hU _ hp j)

/-- Exact differentiated backward integral formula. The absolute
top-jet estimate is obtained before taking any supremum over the
terminal phase point. -/
theorem w1_backward_jet_integral_le {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {n : ℕ} {a b : ℝ} (hab : a≤b)
    (I : E→F) (Φ : E→F) (G : ℝ→E→F)
    (hI : ContDiffOn ℝ n I s)
    (hEq : EqOn Φ (fun x=>I x-∫ r in a..b,G r x) s)
    (hreg : ∀ᵐ r ∂(volume.restrict (Ioc a b)),ContDiffOn ℝ n (G r) s)
    (hmeas : ∀ j≤n,∀ x∈s,AEStronglyMeasurable (fun r=>iteratedFDeriv ℝ j (G r) x) (volume.restrict (Ioc a b)))
    (hbd : ∀ j≤n,∃ H : ℝ→ℝ,IntegrableOn H (Ioc a b) ∧
      ∀ᵐ r ∂(volume.restrict (Ioc a b)),∀ x∈s,‖iteratedFDeriv ℝ j (G r) x‖≤H r) :
    ContDiffOn ℝ n Φ s ∧
      ∀ j≤n,∀ x∈s,∀ H : ℝ→ℝ,IntegrableOn H (Ioc a b) →
        (∀ᵐ r ∂(volume.restrict (Ioc a b)),‖iteratedFDeriv ℝ j (G r) x‖≤H r) →
        ‖iteratedFDeriv ℝ j Φ x‖≤‖iteratedFDeriv ℝ j I x‖+∫ r in a..b,H r := by
  obtain ⟨hG,hformula⟩ := w1_parametric_integral_jets (volume.restrict (Ioc a b)) hs
    (n:=n) (F:=fun x r=>G r x) hreg hmeas hbd
  let J := fun x=>∫ r in a..b,G r x
  have he : J=fun x=>∫ r in Ioc a b,G r x := by funext x; exact intervalIntegral.integral_of_le hab
  have hJ : ContDiffOn ℝ n J s := he ▸ hG
  have hΦ : ContDiffOn ℝ n Φ s := (hI.sub hJ).congr hEq
  refine ⟨hΦ,?_⟩
  intro j hj x hx H hH hHb
  rw [←iteratedFDerivWithin_of_isOpen j hs hx,iteratedFDerivWithin_congr hEq hx,
    iteratedFDerivWithin_of_isOpen j hs hx]
  have hId : ContDiffAt ℝ (j:ℕ) I x := (hI.of_le (by exact_mod_cast hj)).contDiffAt (hs.mem_nhds hx)
  have hJd : ContDiffAt ℝ (j:ℕ) J x := (hJ.of_le (by exact_mod_cast hj)).contDiffAt (hs.mem_nhds hx)
  change ‖iteratedFDeriv ℝ j (I-J) x‖≤_
  rw [iteratedFDeriv_sub_apply hId hJd,he,hformula j hj x hx]
  refine (norm_sub_le _ _).trans (add_le_add_right ((norm_integral_le_integral_norm _).trans ?_) _)
  rw [intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hH hHb

end RieszChaos.ProofsB
