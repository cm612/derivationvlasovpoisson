module

public import RieszChaos.ProofsB.Mid.MidActualImpulseRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Crude fixed-cutoff uniform bounds on actual weighted impulse and
velocity derivative. Used solely to establish analytic legitimacy of
IBP and Fubini, never as an asymptotic projection rate. -/
theorem mid_impulse_uniform {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ w : ℝ→ℝ,
      Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ p z : Phase,
      let F (p z : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s p z
      ‖F p z‖≤2*L*c^(-α) ∧
      ‖fderiv ℝ (fun v : Pos=>F (p.1,v) z) p.2‖≤C*L*(c^(-(1+α))+ν⁻¹*c^(-α)) := by
  obtain ⟨C,hC,H⟩ := mid_centered_derivative_uniform hα hbase hframe hχ
  refine ⟨C,hC,?_⟩
  intro s hs L hL hL1 c B ν hc hcB hν w hw hwb p z F
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have hv : τ.real univ=L := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 L)) univ).toReal=L
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL.le]
  have hnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ→E) {M : ℝ}
      (hM : ∀ u∈Ioc 0 L,‖K u‖≤M) : ‖∫ u in (0:ℝ)..L,K u‖ ≤ L*M := by
    rw [intervalIntegral.integral_of_le hL.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have H := integral_mono_of_nonneg (μ:=τ) (ae_of_all _ fun _=>norm_nonneg _) (integrable_const M) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hM u hu)
    rw [integral_const,smul_eq_mul,hv] at H
    exact H
  constructor
  · unfold F
    refine (hnorm (E:=Pos) (fun u=>w u • centredKernel α f χ B c ν Φ (s+u) s p z) (M:=2*c^(-α)) (fun u hu=>?_)).trans_eq (by ring)
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans ?_
    exact (norm_sub_le _ _).trans ((add_le_add
      (norm_rawKernel_le_cpow (by linarith) hχ (hc.trans_le hcB) hc hν hcB Φ _ _ _ _)
      (norm_centring_le_cpow (by linarith) hbase hframe hχ (hc.trans_le hcB) hc hν hcB (by exact ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩) hs' p)).trans_eq (by ring))
  · unfold F
    rw [(mid_actual_impulse_velocity_derivative hα hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb p.1 p.2 z).fderiv]
    refine (hnorm (E:=Pos→L[ℝ] Pos) (fun u=>w u • fderiv ℝ (fun v : Pos=>centredKernel α f χ B c ν Φ (s+u) s (p.1,v) z) p.2)
       (M:=C*(c^(-(1+α))+ν⁻¹*c^(-α))) (fun u hu=>?_)).trans_eq (by ring)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans
      (H s hs u hu.1.le (hu.2.trans hL1) c B ν hc hcB hν p.1 p.2 z)

end RieszChaos.ProofsB
