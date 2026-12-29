module

public import RieszChaos.ProofsB.VarSup.ProcessQuadLimit
public import RieszChaos.ProofsB.VarSup.ProcessQuadCompare
public import RieszChaos.ProofsB.VarSup.ProcessDiagLimit

/-! # Fixed-time stopped comparison with the spectral polynomial (TeX 605–639) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- Separate the missing diagonal, the centred pair approximation and
the error from transport. The scalar term is compared deterministically. -/
theorem varSup_quad_point (P : VarSupExperiment hf)
    {Q : ℕ → VarSupQuadratic (vlasovMeasure f 0) T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (ha : VarSupQuadApprox f Q X) (hq : VarSupQuadLimit P Q) :
    VarSupStoppedPoint P X := by
  intro M hM t ε hε δ hδ
  have he : 0 < ε / 4 := by positivity
  have hd := ENNReal.half_pos hδ.ne'
  have hd' := ENNReal.half_pos hd.ne'
  obtain ⟨η,hη,hcmp⟩ := varSup_quad_compare P t he hd'
  filter_upwards [varSup_quad_choose P ha hq hM t he hη hd] with k hk
  obtain ⟨r,hc,hK,hA⟩ := hk
  filter_upwards [hA,varSup_process_diag_limit P t k he hd'] with n hn hdiag
  have hpair := hcmp (Q r) k hK n
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hn ((measure_union_le _ _).trans (add_le_add hpair hdiag))).trans ?_))
  · rintro z ⟨hz,hbad⟩
    by_contra h
    have h₁ : |varSupQuadPath (Q r) z t - (X n z t).2| ≤ ε / 4 :=
      le_of_not_gt fun h' => h (Or.inl ⟨t,hz,h'⟩)
    have h₂ : |pairKernelAverage ((Q r).K t) z -
        pairKernelAverage (varSupProcKernel P t k) z| ≤ ε / 4 :=
      le_of_not_gt fun h' => h (Or.inr (Or.inl h'))
    have h₃ : |varSupProcPolynomial P t k (fun x => varSupProcSum x z) -
        (pairKernelAverage (varSupProcKernel P t k) z +
          RieszChaos.m (A_t P.D.Ufam t))| ≤ ε / 4 :=
      le_of_not_gt fun h' => h (Or.inr (Or.inr h'))
    unfold varSupQuadPath at h₁
    apply hbad.not_ge
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp hc]
  · rw [ENNReal.add_halves,ENNReal.add_halves]

end RieszChaos.ProofsB
