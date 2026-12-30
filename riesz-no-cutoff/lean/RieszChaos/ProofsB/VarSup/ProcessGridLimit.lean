module

public import RieszChaos.ProofsB.VarSup.ProcessCriteria

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- Finite spectral truncations approximate all the likelihood coordinates on
a fixed time grid simultaneously in probability. -/
theorem varSup_process_grid_limit (P : VarSupExperiment hf) {m : ℕ}
    {φ : Fin m → ProcessTest f T}
    {Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hY : VarSupProcessValues P φ Y)
    {d : ℕ} (g : Fin d → processTimeInterval T)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    letI := P.W.mΩ
    ∀ᶠ k in atTop, P.W.μ {z | ∃ i,
      ε < dist ((fun j => P.W.W (adjointTestClass P.D (φ j) (g i)) z),
        varSupProcPolynomial P (g i) k (fun x => P.W.W x z)) (Y z (g i))} ≤ δ := by
  let _ := P.W.mΩ
  let B (k : ℕ) (i : Fin d) : Set P.W.Ω := {z | ε ≤ dist
    (varSupProcPolynomial P (g i) k (fun x => P.W.W x z)) (P.logL (g i) z)}
  have hB (i : Fin d) : Tendsto (fun k => P.W.μ (B k i)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (varSup_process_polynomial_limit P (g i)) ε hε
  have hsum : Tendsto (fun k => ∑ i : Fin d, P.W.μ (B k i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hB i)
  have hgrid : ∀ᵐ z ∂P.W.μ, ∀ i : Fin d,
      Y z (g i) = ((fun j => P.W.W (adjointTestClass P.D (φ j) (g i)) z),
        P.logL (g i) z) :=
    ae_all_iff.mpr (fun i => hY (g i))
  filter_upwards [hsum.eventually_lt_const hδ] with k hk
  have hsub : {z | ∃ i, ε < dist
      ((fun j => P.W.W (adjointTestClass P.D (φ j) (g i)) z),
        varSupProcPolynomial P (g i) k (fun x => P.W.W x z)) (Y z (g i))}
      ≤ᵐ[P.W.μ] ⋃ i, B k i := by
    filter_upwards [hgrid] with z hz
    rintro ⟨i, hi⟩
    rw [hz i, dist_prod_same_left] at hi
    exact mem_iUnion.mpr ⟨i, hi.le⟩
  exact (measure_mono_ae hsub).trans ((measure_iUnion_le (B k)).trans
    ((tsum_fintype (fun i => P.W.μ (B k i))).le.trans hk.le))

end RieszChaos.ProofsB
