module

public import ChaosF.Section7.Proofs.SignedIncrFineSpatial

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- Move the offset density into the spatial weight before taking the
absolute moment. The score needs a bound only on the support of the
gated increment. -/
theorem signed_incr_absolute_weighted_inner
    (p u : Pos → ℝ) (D W : Pos → Pos)
    (hp : Measurable p) (hu : Measurable u) (hD : Measurable D) (hW : Measurable W)
    (hp₀ : ∀ x, 0≤p x) (hu₀ : ∀ x, 0≤u x) (A M : ℝ) (hM : 0≤M)
    (hWb : ∀ x, u x ≠ 0 → D x ≠ 0 → ‖W x‖ ≤ M)
    (hInt : Integrable (fun x => (p x*u x)*‖D x‖) volume)
    (hI : (∫ x, (p x*u x)*‖D x‖) ≤ A) :
    let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
    let G := fun x => u x*inner ℝ (D x) (W x)
    Integrable G μ ∧ (∫ x, |G x| ∂μ) ≤ M*A := by
  let d := fun x => ENNReal.ofReal (p x)
  let μ := (volume : Measure Pos).withDensity d
  let G := fun x => u x*inner ℝ (D x) (W x)
  have hdm : Measurable d := hp.ennreal_ofReal
  have hdf : ∀ᵐ x ∂(volume : Measure Pos), d x < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hd : ∀ x, (d x).toReal=p x := fun x => ENNReal.toReal_ofReal (hp₀ x)
  have hG : Measurable G := hu.mul (hD.inner hW)
  have hpt (x : Pos) : p x*|G x| ≤ M*((p x*u x)*‖D x‖) := by
    dsimp [G]
    by_cases hx : u x=0
    · simp [hx]
    by_cases hd : D x=0
    · simp [hd]
    rw [abs_mul,abs_of_nonneg (hu₀ x)]
    calc
      _ = (p x*u x)*|inner ℝ (D x) (W x)| := by ring
      _ ≤ (p x*u x)*(‖D x‖*M) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hWb x hx hd) (norm_nonneg _))) (mul_nonneg (hp₀ x) (hu₀ x))
      _ = _ := by ring
  have hBound := hInt.const_mul M
  have hLi : Integrable (fun x => p x*G x) volume := by
    refine hBound.mono' (hp.mul hG).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp₀ x)]
    exact hpt x
  have hGi : Integrable G μ := by
    apply (integrable_withDensity_iff hdm hdf).2
    simpa only [hd,smul_eq_mul,mul_comm] using hLi
  refine ⟨hGi,?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hdm hdf]
  simp only [hd,smul_eq_mul]
  have hpabs : Integrable (fun x => p x*|G x|) volume := by
    convert hLi.abs using 1
    funext x
    change p x*|G x| = |p x*G x|
    conv_rhs => rw [abs_mul,abs_of_nonneg (hp₀ x)]
  exact (integral_mono_ae hpabs hBound (ae_of_all _ hpt)).trans (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI hM)


/-- Specialize the weighted conditional moment to the actual fine
force, retaining the score and the original conditional offset law. -/
theorem signed_incr_fine_weighted_offset (Bs : ℕ → ℝ) :
    ∃ C C₀ C₁ : ℝ, 0<C ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ {F : Pred} {N : ℕ},
      Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (Y Q W : Pos → Pos) (p u : Pos → ℝ) (R B V M : ℝ),
      0<R → 0≤B → 0≤V → 0≤M →
      Measurable Y → Measurable Q → Measurable W → Measurable p → Measurable u →
      (∀ x, 0≤p x ∧ p x≤B) → (∀ x, 1<‖x‖ → p x=0) →
      (∀ x, 0≤u x ∧ u x≤1) →
      (∀ x ∈ Metric.ball (0:Pos) 3, ‖Q x‖ ≤ V) →
      (∀ x ∈ Metric.ball (0:Pos) 3, DifferentiableAt ℝ Y x) →
      (∀ x ∈ Metric.ball (0:Pos) 3, DifferentiableAt ℝ Q x) →
      (∀ x ∈ Metric.ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ Metric.ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ R/8) → ‖Q 0‖ ≤ R/8 →
      let D := fineK F.E F.Kt N
      let Δ := fun x => D (Y x+Q x)-D (Y x)
      let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
      let G := fun x => u x*inner ℝ (Δ x) (W x)
      (∀ x, 1 < ‖x‖ ∨ u x = 0 ∨ Δ x = 0 ∨ ‖W x‖ ≤ M) →
      Integrable G μ ∧ (∫ x, |G x| ∂μ) ≤
        M*(V*(C*B*R^(-(3:ℝ))*(C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)))) := by
  obtain ⟨C,C₀,C₁,hC,hC₀,hC₁,hh⟩ := signed_incr_fine_absolute_spatial Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N hζ hε hρ hs Y Q W p u R B V M hR hB hV hM hYm hQm hWm hp hu hpb hps hub hQV
    hY hQ hY₁ hQ₁ hQ₀
  dsimp only
  intro hW
  let D := fineK F.E F.Kt N
  let Δ := fun x => D (Y x+Q x)-D (Y x)
  let U := (Metric.closedBall (0:Pos) 1).indicator u
  have hUm : Measurable U := hu.indicator Metric.isClosed_closedBall.measurableSet
  have hU (x : Pos) : 0≤U x ∧ U x≤1 := by
    by_cases hx : x∈Metric.closedBall (0:Pos) 1
    · simpa only [U,indicator_of_mem hx] using hub x
    · simp [U,indicator_of_notMem hx]
  have hD : Measurable D :=
    ((ChaosF.Proofs.pi_core_continuous hζ hε).sub hs.smooth.continuous).measurable
  have hΔ : Measurable Δ := (hD.comp (hYm.add hQm)).sub (hD.comp hYm)
  obtain ⟨hI,hbnd⟩ := hh hζ hε hρ hs Y Q (fun x => p x*U x) R B V hR hB hV hYm hQm
    (hp.mul hUm) (fun x => mul_nonneg (hpb x).1 (hU x).1)
    (fun x => (mul_le_of_le_one_right (hpb x).1 (hU x).2).trans (hpb x).2)
    (fun x hx => by rw [hps x hx,zero_mul]) hQV hY hQ hY₁ hQ₁ hQ₀
  let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
  have hUb (x : Pos) (hxu : U x≠0) (hxΔ : Δ x≠0) : ‖W x‖≤M := by
    have hx : x∈Metric.closedBall (0:Pos) 1 := by
      by_contra hn
      exact hxu (indicator_of_notMem hn _)
    have hsmall : ‖x‖≤1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have hxu' : u x≠0 := by simpa only [U,indicator_of_mem hx] using hxu
    exact ((hW x).resolve_left (not_lt_of_ge hsmall)).resolve_left hxu' |>.resolve_left hxΔ
  have hi := signed_incr_absolute_weighted_inner p U Δ W hp hUm hΔ hWm
    (fun x => (hpb x).1) (fun x => (hU x).1) _ M hM hUb hI hbnd
  have hμ₀ : μ (Metric.closedBall (0:Pos) 1)ᶜ = 0 := by
    rw [show μ=(volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x)) from rfl,
      withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    have he : ∀ x∈(Metric.closedBall (0:Pos) 1)ᶜ, ENNReal.ofReal (p x)=0 := by
      intro x hx
      rw [hps x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx),ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl he,lintegral_zero]
  have hμ : ∀ᵐ x ∂μ, x∈Metric.closedBall (0:Pos) 1 := by
    simpa only [mem_compl_iff,not_not] using (measure_eq_zero_iff_ae_notMem.mp hμ₀)
  have hcongr : (fun x => U x*inner ℝ (Δ x) (W x)) =ᵐ[μ]
      fun x => u x*inner ℝ (Δ x) (W x) := by
    filter_upwards [hμ] with x hx
    rw [show U x=u x from indicator_of_mem hx _]
  dsimp only at hi ⊢
  exact ⟨hi.1.congr hcongr,(integral_congr_ae (hcongr.fun_comp abs).symm).trans_le hi.2⟩

end ChaosF.S7
