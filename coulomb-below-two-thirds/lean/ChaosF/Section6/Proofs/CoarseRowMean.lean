module
public import ChaosF.Section6.Proofs.CoarseRowMomentBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_row_point_bound (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    ENNReal.ofReal (coarseRow F N s z z') ≤
      ENNReal.ofReal (gz 4 N)*ENNReal.ofReal (coarseB F N s z z')+
      ENNReal.ofReal (coarseCrow F N s z z')+
      ENNReal.ofReal (gz 3 N/scRf N)*ENNReal.ofReal (coarseC F N s z z') := by
  let a := gz 4 N*coarseB F N s z z'
  let b := coarseCrow F N s z z'
  let c := gz 3 N/scRf N*coarseC F N s z z'
  have ha : 0 ≤ a := mul_nonneg (by unfold gz; positivity) (coarseB_nonneg _ _ _ _ _)
  have hb : 0 ≤ b := by unfold b coarseCrow gz; positivity
  have hc : 0 ≤ c := mul_nonneg (by unfold gz scRf powScale; positivity) (coarseC_nonneg _ _ _ _ _)
  have he : coarseRow F N s z z' = (min 1 a+b+min 1 c)/3 := by
    unfold coarseRow a b c
    rw [show gz 3 N*coarseC F N s z z'/scRf N = gz 3 N/scRf N*coarseC F N s z z' by ring]
  have hsum : 0 ≤ min 1 a+b+min 1 c := add_nonneg (add_nonneg (le_min zero_le_one ha) hb) (le_min zero_le_one hc)
  have hh : coarseRow F N s z z' ≤ a+b+c := by
    rw [he]
    exact (div_le_self hsum (by norm_num)).trans (add_le_add (add_le_add (min_le_right _ _) le_rfl) (min_le_right _ _))
  refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
  rw [ENNReal.ofReal_add (add_nonneg ha hb) hc,ENNReal.ofReal_add ha hb]
  unfold a b c
  rw [ENNReal.ofReal_mul (by unfold gz; positivity),ENNReal.ofReal_mul (by unfold gz scRf powScale; positivity)]

private theorem lintegral_three {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f b c cr : α → ℝ≥0∞) (X Y : ℝ≥0∞) (hX : X ≠ ∞) (hY : Y ≠ ∞)
    (hb : Measurable b) (hcr : Measurable cr)
    (h : ∀ z, f z ≤ X*b z+cr z+Y*c z) :
    ∫⁻ z, f z ∂μ ≤ X*(∫⁻ z, b z ∂μ)+(∫⁻ z, cr z ∂μ)+Y*(∫⁻ z, c z ∂μ) := by
  have hm : Measurable (fun z => X*b z) := measurable_const.mul hb
  calc
    _ ≤ ∫⁻ z, X*b z+cr z+Y*c z ∂μ := lintegral_mono h
    _ = _ := by rw [lintegral_add_left (show Measurable (fun z => X*b z+cr z) from hm.add hcr) _,lintegral_add_left hm _,
      lintegral_const_mul' _ _ hX,lintegral_const_mul' _ _ hY]

private theorem row_fiber_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → α → β) (h : Measurable (Function.uncurry f)) (z : α) :
    Measurable (f z) := h.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 750000 in
theorem coarse_row_lintegral_bound {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (μ : Measure Phase) (z : Phase) :
    (∫⁻ z', ENNReal.ofReal (coarseRow F N s z z') ∂μ) ≤
      ENNReal.ofReal (gz 4 N)*(∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ)+
      (∫⁻ z', ENNReal.ofReal (coarseCrow F N s z z') ∂μ)+
      ENNReal.ofReal (gz 3 N/scRf N)*(∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ) := by
  have hbm := (coarseBC_meas s P Bs T pad Cf cf h hpad).1
  have hb0 := row_fiber_meas (coarseB F N s) hbm z
  have hb := ENNReal.measurable_ofReal.comp hb0
  have hcrm := (coarseRow_meas s P Bs T pad Cf cf h hpad).2
  have hcr0 := row_fiber_meas (coarseCrow F N s) hcrm z
  have hcr := ENNReal.measurable_ofReal.comp hcr0
  exact lintegral_three μ _ _ _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hb hcr (coarse_row_point_bound F N s z)


private theorem row_scalar (X Y Z Q L tau R A B C M V : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hQ : 0 ≤ Q) (hL : 1 ≤ L)
    (htau : 0 ≤ tau) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (ha : A*tau^2 ≤ 1) (hb : B*tau^2*M/R ≤ 1)
    (hc : B*tau^2*V/R ≤ 1) (hd : C*tau^2 ≤ 1) :
    ENNReal.ofReal A*ENNReal.ofReal (X*Q*tau^2*L)+ENNReal.ofReal (Z*L*C*Q*tau^2)+
      ENNReal.ofReal (B/R)*ENNReal.ofReal (Y*Q*tau^2*(M+V)) ≤
      ENNReal.ofReal ((X+2*Y+Z)*Q*L) := by
  have hL0 : 0 ≤ L := by linarith
  rw [←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul (div_nonneg hB hR.le),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ X*Q*L by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ Z*Q*L by positivity)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add hb hc) (show 0 ≤ Y*Q by positivity)
  have h4 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*Y*Q by positivity)
  calc
    _ = (X*Q*L)*(A*tau^2)+(Z*Q*L)*(C*tau^2)+(Y*Q)*(B*tau^2*M/R+B*tau^2*V/R) := by ring
    _ ≤ (X*Q*L)*1+(Z*Q*L)*1+Y*Q*(1+1) := add_le_add (add_le_add h1 h2) h3
    _ = X*Q*L+Z*Q*L+2*Y*Q := by ring
    _ ≤ X*Q*L+Z*Q*L+2*Y*Q*L := add_le_add le_rfl (by simpa only [mul_one] using h4)
    _ = _ := by ring

set_option maxHeartbeats 750000 in
theorem coarse_row_mean_bounds {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    let B₀ := 32*K*coarseMassK Cf cf+1
    let C₀ := 64*K*coarseMassK Cf cf+32768*K*Cf*RepulsiveChaos.spatialBallConstant^2
    let D₀ := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
    (N:ℝ)* (∫ z', coarseRow F N s z z' ∂μ) ≤ (B₀+2*C₀+D₀)*logScale N := by
  dsimp only
  obtain ⟨hR,hR1,hτ,hτ1,hY,hYv,hq,hbsc,hcsc,hcvsc,h4sc,hlog1,hlogR⟩ := coarse_scale_bounds N h.two
  let R := scRf N
  let τ := scTau N
  let q := charge N
  let L := logScale N
  let B₀ := 32*K*coarseMassK Cf cf+1
  let C₀ := 64*K*coarseMassK Cf cf+32768*K*Cf*RepulsiveChaos.spatialBallConstant^2
  let D₀ := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hL : 0 ≤ L := zero_le_one.trans hlog1
  have hB0 : 0 ≤ B₀ := by unfold B₀; positivity
  have hC0 : 0 ≤ C₀ := by unfold C₀; positivity
  have hD0 : 0 ≤ D₀ := by unfold D₀; positivity
  have hY0 : 0 ≤ scYf N := by unfold scYf powScale; positivity
  have hYv0 : 0 ≤ scYv N := by unfold scYv powScale; positivity
  have hUv0 : 0 ≤ scUv N := by unfold scUv powScale; positivity
  have hq0 : 0 ≤ q := by unfold q charge; positivity
  have hgz (k : ℝ) : 0 ≤ gz k N := by unfold gz; positivity
  have hgg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
  obtain ⟨hb,hc,hcr⟩ := coarse_row_moment_bounds s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ z
  change (∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ) ≤ ENNReal.ofReal (B₀*q*τ^2*L) at hb
  change (∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ) ≤ ENNReal.ofReal (C₀*q*τ^2*(scYf N+scYv N*scUv N^3)) at hc
  change (∫⁻ z', ENNReal.ofReal (coarseCrow F N s z z') ∂μ) ≤ ENNReal.ofReal (D₀*L*gz 16 N*q*τ^2*gg N^3) at hcr
  have hrowM := row_fiber_meas (coarseRow F N s) (coarseRow_meas s P Bs T pad Cf cf h hpad).1 z
  have hInt : Integrable (coarseRow F N s z) μ := Integrable.of_bound hrowM.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z' => by rw [Real.norm_of_nonneg (coarseRow_nonneg F N s z z')]; exact coarseRow_le_one F N s z z')
  have hrow : ∫⁻ z', ENNReal.ofReal (coarseRow F N s z z') ∂μ ≤ ENNReal.ofReal ((B₀+2*C₀+D₀)*q*L) := by
    let X := ENNReal.ofReal (gz 4 N)
    let Y := ENNReal.ofReal (gz 3 N/R)
    have hYsc : 0 ≤ gz 3 N/R := div_nonneg (hgz 3) hR.le
    calc
      _ ≤ X*(∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ)+
          (∫⁻ z', ENNReal.ofReal (coarseCrow F N s z z') ∂μ)+Y*(∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ) :=
        coarse_row_lintegral_bound s P Bs T pad Cf cf h hpad μ z
      _ ≤ X*ENNReal.ofReal (B₀*q*τ^2*L)+ENNReal.ofReal (D₀*L*gz 16 N*q*τ^2*gg N^3)+Y*ENNReal.ofReal (C₀*q*τ^2*(scYf N+scYv N*scUv N^3)) := add_le_add (add_le_add (mul_le_mul_right hb _) hcr) (mul_le_mul_right hc _)
      _ ≤ _ := by
        have hD : gz 16 N*gg N^3*τ^2 ≤ 1 := by convert h4sc using 1 <;> ring
        have hc' : D₀*L*gz 16 N*q*τ^2*gg N^3 = D₀*L*(gz 16 N*gg N^3)*q*τ^2 := by ring
        rw [hc']
        exact row_scalar B₀ C₀ D₀ q L τ R (gz 4 N) (gz 3 N) (gz 16 N*gg N^3)
          (scYf N) (scYv N*scUv N^3) hB0 hC0 hD0 hq0 hlog1 hτ.le hR
          (hgz 4) (hgz 3) (mul_nonneg (hgz 16) (pow_nonneg hgg 3)) hY0 (mul_nonneg hYv0 (pow_nonneg hUv0 3)) hbsc hcsc hcvsc hD

  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrow
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun z' => coarseRow_nonneg F N s z z'),
    ENNReal.toReal_ofReal (integral_nonneg fun z' => coarseRow_nonneg F N s z z'),ENNReal.toReal_ofReal (by positivity)] at hreal
  calc
    _ ≤ (N:ℝ)*((B₀+2*C₀+D₀)*q*L) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by rw [show (N:ℝ)*((B₀+2*C₀+D₀)*q*L)=(B₀+2*C₀+D₀)*((N:ℝ)*q)*L by ring,hq,mul_one]
end ChaosF.Proofs
