module
public import ChaosF.Section7.Proofs.SignedIncrNormalizedKernel
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ContDiff

/-- The truncated-force difference and both of its offset derivatives
retain the small displacement factor. The entire interpolation only
uses one inverse-cube weight at the coarse position. -/
theorem signed_incr_trunc_difference_jets {Bs : ℕ → ℝ} {KR : Pos → Pos}
    (R B L V : ℝ) (h : IsTrunc Bs R KR) (hR : 0<R)
    (hB : 0≤B) (hL : 1≤L) (hV : 0≤V)
    (S : Set Pos) (hS : IsOpen S) (X : Pos) (Y Q : Pos → Pos)
    (hY : ContDiff ℝ 2 Y) (hQ : ContDiff ℝ 2 Q)
    (hclose : ∀ θ∈Icc (0:ℝ) 1, ∀ x∈S, ‖Y x+θ • Q x-X‖ ≤ B*R)
    (hMap : ∀ θ∈Icc (0:ℝ) 1, ∀ x∈S, ∀ j : ℕ, 1≤j → j≤2 →
      ‖iteratedFDeriv ℝ j (fun x => R⁻¹ • (Y x+θ • Q x)) x‖ ≤ L^j)
    (hDisp : ∀ x∈S, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j Q x‖ ≤ V)
    (hMeas : ∀ x∈S, ∀ j ≤ (2:ℕ),
      AEStronglyMeasurable (fun θ : ℝ => iteratedFDeriv ℝ j
        (fun y => fderiv ℝ KR (Y y+θ • Q y) (Q y)) x) (volume.restrict (Icc (0:ℝ) 1))) :
    let W := ((R+‖X‖)^3)⁻¹
    let C := 2*(max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3))*(1+B)^3*L^2
    ContDiffOn ℝ 2 (fun y => KR (Y y+Q y)-KR (Y y)) S ∧
      ∀ x∈S, ∀ j ≤ (2:ℕ),
        ‖iteratedFDeriv ℝ j (fun y => KR (Y y+Q y)-KR (Y y)) x‖ ≤ C*2^j*V*W := by
  let I := Icc (0:ℝ) 1
  let μ := volume.restrict I
  let W := ((R+‖X‖)^3)⁻¹
  let A := max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3)
  let C := 2*A*(1+B)^3*L^2
  let G := fun (x : Pos) (θ : ℝ) => fderiv ℝ KR (Y x+θ • Q x) (Q x)
  let P := fun x θ j => iteratedFDeriv ℝ j (G · θ) x
  have hKR : ContDiff ℝ 2 (fderiv ℝ KR) := h.smooth.fderiv_right (by norm_num)
  have hGs (θ : ℝ) : ContDiff ℝ 2 (G · θ) :=
    (hKR.comp (hY.add (hQ.const_smul θ))).clm_apply hQ
  have hbounds : ∀ᵐ θ ∂μ, ∀ x∈S, ∀ j ≤ (2:ℕ), ‖P x θ j‖ ≤ (C*2^j*V)*W := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    intro x hx j hj
    let M := fun x => R⁻¹ • (Y x+θ • Q x)
    let K := fun z : Pos => fderiv ℝ KR (R • z)
    have hM : ContDiff ℝ 2 M := (hY.add (hQ.const_smul θ)).const_smul _
    have hMx (y : Pos) : R • M y = Y y+θ • Q y := by unfold M; rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have hb := signed_incr_normalized_kernel_jet R B h hR hB X (M x) (hMx x ▸ hclose θ hθ x hx)
    have hh := signed_incr_kernel_eval_jets K M Q x hb.1 hM hQ (A*(1+B)^3*W) L V
      (by unfold A W; positivity) hL hV hb.2 (hMap θ hθ x hx) (hDisp x hx) j hj
    simp only [K,hMx] at hh
    exact hh.trans_eq (by unfold C; ring)
  have hInt : Integrable (fun _ : ℝ => W) μ := integrableOn_const measure_Icc_lt_top.ne
  have hG := signed_incr_weighted_spatial_jets μ S hS 2 G P (fun j => C*2^j*V) (fun _ => W)
    hInt hMeas hbounds (Filter.Eventually.of_forall (fun θ => (hGs θ).ftaylorSeries.hasFTaylorSeriesUpToOn S))
  have hEq : (fun x => ∫ θ,G x θ ∂μ) = fun x => KR (Y x+Q x)-KR (Y x) := by
    funext x
    change (∫ θ in Icc (0:ℝ) 1,G x θ) = _
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    have hd (θ : ℝ) : HasDerivAt (fun v : ℝ => KR (Y x+v • Q x)) (G x θ) θ := by
      have hpath : HasDerivAt (fun v : ℝ => Y x+v • Q x) (Q x) θ := by
        simpa only [id_eq,one_smul] using ((hasDerivAt_id θ).smul_const (Q x)).const_add (Y x)
      exact (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hpath
    have hc : Continuous (G x) := hKR.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)) |>.clm_apply continuous_const
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ => hd θ) (hc.intervalIntegrable 0 1)
  rw [hEq] at hG
  have hVol : μ.real univ=1 := by simp [Measure.real,μ,I,Real.volume_Icc]
  refine ⟨hG.1,fun x hx j hj => ((hG.2 x hx j hj).2).trans_eq ?_⟩
  rw [integral_const,hVol,one_smul]

end ChaosF.S7
