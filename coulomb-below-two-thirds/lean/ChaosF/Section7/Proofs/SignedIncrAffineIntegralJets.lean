module

public import ChaosF.Section7.Proofs.SignedIncrAffineRowKernel
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet
public import ChaosF.Section7.Proofs.SignedIncrMeasurableJets
public import ChaosF.Section5.Proofs.LagReferenceBounds

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory ChaosF.Proofs
open scoped ContDiff

/-- For the affine selector integral, centre each time slice at zero
before differentiating. This gives its zeroth derivative the same
integrable majorant as the positive derivatives, without putting
the weaker uncentred tail into their budget. -/
theorem signed_incr_affine_integral_jets (φ : ℝ → ℝ) (hφ : RadialCutoff φ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rf rv v : ℝ), 1 ≤ rf → 1 ≤ rv → v ∈ Icc (0:ℝ) 1 →
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (X : ℝ → Pos) (hX : Measurable X)
      (q : ℝ) (hq : |q| ≤ 1) (d : Pos),
      (∀ x ∈ ball (0:Pos) 3, ‖q • x+d‖ ≤ B) →
      let K := signedIncrNormalizedRow φ rf rv v
      let G := fun x : Pos => ∫ t,K (q • x+(X t+d)) ∂μ
      ContDiffOn ℝ 2 G (ball (0:Pos) 3) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        ‖iteratedFDeriv ℝ j G x‖ ≤ C*(∫ t, (1+‖X t‖)^(-(3:ℝ)) ∂μ) := by
  obtain ⟨C,hC,hKj⟩ := signed_incr_normalized_row_jets φ hφ B hB
  refine ⟨3*C,by positivity,?_⟩
  intro rf rv v hrf hrv hv μ hμ X hX q hq d hclose
  let K := signedIncrNormalizedRow φ rf rv v
  let S := ball (0:Pos) 3
  let L : Pos →L[ℝ] Pos := q • ContinuousLinearMap.id ℝ Pos
  let Z := fun (t : ℝ) (x : Pos) => L x+(X t+d)
  let W := fun t => (1+‖X t‖)^(-(3:ℝ))
  let F := fun (x : Pos) (t : ℝ) => K (Z t x)-K (Z t 0)
  have hK : ContDiff ℝ 2 K := (hKj rf rv v hrf hrv hv).1
  have hL : ‖L‖ ≤ 1 := by
    unfold L
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans hq
  have hWm : Measurable W := (measurable_const.add hX.norm).pow_const _
  have hW₀ (t : ℝ) : 0 ≤ W t := by unfold W; positivity
  have hW₁ (t : ℝ) : W t ≤ 1 := by
    unfold W
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (X t)]) (by norm_num)
  have hW : Integrable W μ := (integrable_const 1).mono' hWm.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hW₀ t)]; exact hW₁ t)
  have hKc (t : ℝ) : ContDiff ℝ 2 (K ∘ Z t) := hK.comp (L.contDiff.add contDiff_const)
  have hF (t : ℝ) : ContDiff ℝ 2 (F · t) := (hKc t).sub contDiff_const
  have hFm (x : Pos) : Measurable (F x) := by
    have hZ (z : Pos) : Measurable (fun t => Z t z) := measurable_const.add (hX.add measurable_const)
    exact (hK.continuous.measurable.comp (hZ x)).sub (hK.continuous.measurable.comp (hZ 0))
  have hK' (t : ℝ) (x : Pos) (hx : x ∈ S) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (K ∘ Z t) x‖ ≤ C*W t := by
    have hnear : ‖Z t x-X t‖ ≤ B := by
      change ‖L x+(X t+d)-X t‖ ≤ B
      rw [show L x+(X t+d)-X t=q • x+d by change q • x+(X t+d)-X t=_; abel]
      exact hclose x hx
    have hh := norm_iteratedFDeriv_affine_le K L (X t+d) j
      (hK.of_le (by exact_mod_cast hj')) x
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg L) hL)).trans ((hKj rf rv v hrf hrv hv).2 _ _ hnear j hj hj'))
  have hFb (t : ℝ) (x : Pos) (hx : x ∈ S) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (F · t) x‖ ≤ (3*C)*W t := by
    by_cases hj₀ : j=0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      have h₀ : (0:Pos) ∈ S := mem_ball_self (by norm_num)
      have hKd (z : Pos) (hz : z ∈ S) : ‖fderiv ℝ (K ∘ Z t) z‖ ≤ C*W t := by
        have hh := hK' t z hz 1 (by norm_num) (by norm_num)
        simpa only [norm_iteratedFDeriv_one] using hh
      have hh := (convex_ball (0:Pos) 3).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => ((hKc t).differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
        hKd h₀ hx
      have hx₀ : ‖x‖ ≤ 3 := (by simpa [S,mem_ball,dist_zero_right] using hx : ‖x‖<3).le
      change ‖K (Z t x)-K (Z t 0)‖ ≤ _
      exact hh.trans ((mul_le_mul_of_nonneg_left (by simpa using hx₀)
        (mul_nonneg hC (hW₀ t))).trans_eq (by ring))
    · have hj' : 1 ≤ j := by omega
      change ‖iteratedFDeriv ℝ j (fun z => (K ∘ Z t) z-K (Z t 0)) x‖ ≤ _
      rw [iteratedFDeriv_sub_const_apply hj']
      exact (hK' t x hx j hj' hj).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hW₀ t))
  have hT : ∀ t, HasFTaylorSeriesUpToOn 2 (F · t) (ftaylorSeries ℝ (F · t)) S := by
    intro t
    exact (hF t).ftaylorSeries.hasFTaylorSeriesUpToOn S
  obtain ⟨hGc,hGd⟩ := signed_incr_weighted_spatial_jets μ S isOpen_ball 2 F
    (fun x t => ftaylorSeries ℝ (F · t) x) (fun _ => 3*C) W hW
    (fun x _ j hj => (signed_incr_spatial_jet_measurable (fun t x => F x t) hFm hF x j hj).aestronglyMeasurable)
    (ae_of_all _ hFb) (ae_of_all _ hT)
  have hKi (x : Pos) : Integrable (fun t => K (Z t x)) μ := by
    have hm : Measurable (fun t => K (Z t x)) := hK.continuous.measurable.comp
      (measurable_const.add (hX.add measurable_const))
    refine (integrable_const 2).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    let z := Z t x
    have hφ₁ := hφ.range (‖z‖/rf)
    have hφ₂ := hφ.range (‖z‖/rv)
    have hp : 0 ≤ φ (‖z‖/rf)+(1-φ (‖z‖/rf))*φ (‖z‖/rv)*v ∧
        φ (‖z‖/rf)+(1-φ (‖z‖/rf))*φ (‖z‖/rv)*v ≤ 1 := by
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hφ₁.2) (mul_nonneg hφ₂.1 hv.1)],?_⟩
      have hh : φ (‖z‖/rv)*v ≤ 1 := mul_le_one₀ hφ₂.2 hv.1 hv.2
      calc
        _ = φ (‖z‖/rf)+(1-φ (‖z‖/rf))*(φ (‖z‖/rv)*v) := by ring
        _ ≤ φ (‖z‖/rf)+(1-φ (‖z‖/rf))*1 := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hφ₁.2))
        _ = _ := by ring
    have hbase : 1 ≤ 1+‖z‖^2 := by linarith [sq_nonneg ‖z‖]
    have h0 : 0 ≤ (1+‖z‖^2)^(-(3/2:ℝ)) := by positivity
    have h1 : 0 ≤ (1+‖z‖^2)^(-(1:ℝ)) := by positivity
    change ‖K z‖ ≤ 2
    unfold K signedIncrNormalizedRow
    rw [Real.norm_of_nonneg (add_nonneg h0 (mul_nonneg hp.1 h1))]
    exact (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num))
      (mul_le_one₀ hp.2 h1 (Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)))).trans_eq (by norm_num)
  let c := ∫ t,K (Z t 0) ∂μ
  have heq : (fun x => ∫ t, K (Z t x) ∂μ) = fun x => (∫ t,F x t ∂μ)+c := by
    funext x
    have hh := integral_sub (hKi x) (hKi 0)
    exact (sub_add_cancel _ _).symm.trans (congrArg (·+c) hh.symm)
  change ContDiffOn ℝ 2 (fun x => ∫ t,K (Z t x) ∂μ) S ∧
    ∀ x ∈ S,∀ j : ℕ,1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun x => ∫ t,K (Z t x) ∂μ) x‖ ≤ 3*C*(∫ t,W t ∂μ)
  rw [heq]
  refine ⟨hGc.add contDiffOn_const,fun x hx j hj hj' => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun z => (∫ t,F z t ∂μ)+c) x‖ ≤ _
  rw [iteratedFDeriv_add_const_apply hj]
  exact (hGd x hx j hj').2

end ChaosF.S7
