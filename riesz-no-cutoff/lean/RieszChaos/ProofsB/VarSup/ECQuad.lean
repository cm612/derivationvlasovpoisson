module

public import RieszChaos.ProofsB.EcWDiscPath
public import RieszChaos.ProofsB.EcWPath

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The discarded quadratic pair average at a fixed terminal time is jointly
measurable in the clamped starting time and the particle configuration. -/
theorem varSup_ec_quad_disc {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    Measurable (fun p : ℝ × Config N =>
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N (ecwCl t p.1) t) p.2) := by
  have htT0 := ht.2.trans hT
  obtain ⟨hI₁, hI₂⟩ := ecw_I_meas D N ht.1.le htT0 D.base.limiting D.base.cutoff
    (hTpos.trans_le hT) hN
  let F (p : ℝ × Config N) :=
    pairKernelAverage (fun z z' : Phase =>
      ecwI1 D N t (ecwCl t p.1, z, z') + ecwI2 D N t (ecwCl t p.1, z, z')) p.2
  have hF : Measurable F := by
    have hterm (i j : Fin N) : Measurable (fun p : ℝ × Config N => if i < j then
        ecwI1 D N t (ecwCl t p.1, p.2 i, p.2 j) + ecwI2 D N t (ecwCl t p.1, p.2 i, p.2 j)
        else 0) := by
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        have hq : Measurable (fun p : ℝ × Config N => (ecwCl t p.1, p.2 i, p.2 j)) :=
          ((ecwCl_cont t).measurable.comp measurable_fst).prodMk
            (((measurable_pi_apply i).comp measurable_snd).prodMk
              ((measurable_pi_apply j).comp measurable_snd))
        exact (hI₁.add hI₂).comp hq
      · simp only [ite_eq_right hij]
        exact measurable_const
    unfold F pairKernelAverage
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => hterm i j)
  have hEq : F = fun p : ℝ × Config N =>
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N (ecwCl t p.1) t) p.2 :=
    funext fun p => ecw_pair_disc_eq D D.base.limiting (ecwCl_mem ht.1.le le_rfl p.1) htT0 p.2
  exact hEq ▸ hF

/-- The truncated quadratic pair average at a fixed terminal time is jointly
continuous in the clamped starting time and the particle configuration. -/
theorem varSup_ec_quad_trunc {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (_hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    Continuous (fun p : ℝ × Config N =>
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N (ecwCl t p.1) t) p.2) := by
  have hK := ecw_truncQuad_joint D hT hN ⟨ht.1.le, ht.2⟩
  have hterm (i j : Fin N) : Continuous (fun p : ℝ × Config N => if i < j then
      exactCoulombBackwardTruncatedQuadraticKernel D N (ecwCl t p.1) t (p.2 i) (p.2 j)
      else 0) := by
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      let q (p : ℝ × Config N) : ℝ × Phase × Phase := (ecwCl t p.1, p.2 i, p.2 j)
      have hq : Continuous q := ((ecwCl_cont t).comp continuous_fst).prodMk
        (((continuous_apply i).comp continuous_snd).prodMk
          ((continuous_apply j).comp continuous_snd))
      exact hK.comp_continuous hq fun p => ⟨ecwCl_mem ht.1.le ht.2 p.1, mem_univ _, mem_univ _⟩
    · simp only [ite_eq_right hij]
      exact continuous_const
  unfold pairKernelAverage
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hterm i j)

end RieszChaos.ProofsB
