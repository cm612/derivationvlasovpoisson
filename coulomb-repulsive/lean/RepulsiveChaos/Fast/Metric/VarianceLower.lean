module
public import RepulsiveChaos.Fast.Metric.Probability

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem softmax_variance_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R u : ℝ}, 0 < R → 0 < u →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ (h ξ ζ : Space d),
        ξ ∈ levelSet φ center z R u → ζ ∈ levelSet φ center z R u →
        c*(inner ℝ (ξ-ζ) h)^2 ≤ softmaxVar φ center R u z h := by
  obtain ⟨c₀,hc₀,hmass⟩ := softmax_mass_lower hd
  refine ⟨c₀^2/4,by positivity,?_⟩
  intro φ hφ center R u hR hu z hz h ξ ζ hξ hζ
  let U := levelSet φ center z R u
  let f (ξ : Space d) := inner ℝ ξ h
  obtain ⟨hconv,hU⟩ := metric_levelSet_convex_compact hφ center hR.le hz u
  have hUne : U.Nonempty := ⟨ξ,hξ⟩
  have hf : Continuous f := continuous_id.inner (𝕜:=ℝ) continuous_const
  obtain ⟨x,hx,hmax⟩ := hU.exists_isMaxOn hUne hf.continuousOn
  obtain ⟨y,hy,hmin⟩ := hU.exists_isMinOn hUne hf.continuousOn
  let K₁ := AffineMap.homothety x (1/4:ℝ) '' U
  let K₂ := AffineMap.homothety y (1/4:ℝ) '' U
  have hsub (v : Space d) (hv : v ∈ U) : AffineMap.homothety v (1/4:ℝ) '' U ⊆ U := by
    rintro _ ⟨w,hw,rfl⟩
    rw [metric_homothety_combo]
    exact hconv hv hw (by norm_num) (by norm_num) (by norm_num)
  have hmeas (v : Space d) : MeasurableSet (AffineMap.homothety v (1/4:ℝ) '' U) :=
    (hU.image (by
      show Continuous (fun w : Space d => AffineMap.homothety v (1/4:ℝ) w)
      simp_rw [metric_homothety_combo]
      fun_prop)).measurableSet
  have hsize (v : Space d) : ENNReal.ofReal (((1:ℝ)/4)^d)*volume U =
      volume (AffineMap.homothety v (1/4:ℝ) '' U) :=
    (metric_homothety_volume v _ (by norm_num) U).symm
  have hmass1 := hmass hφ center hR hu hz (hmeas x) (hsub x hx) (hsize x).le
  have hmass2 := hmass hφ center hR hu hz (hmeas y) (hsub y hy) (hsize y).le
  let ν := softmaxProbability φ center R u z
  letI : IsProbabilityMeasure ν := softmaxProbability_isProbability hd hφ center hR hu z
  have hmass1' : c₀ ≤ ν.real K₁ := by
    rw [softmaxProbability_set hd hφ center hR hu z (hmeas x) ((hsub x hx).trans (softmax_levelSet_subset φ center z R u))]
    exact hmass1
  have hmass2' : c₀ ≤ ν.real K₂ := by
    rw [softmaxProbability_set hd hφ center hR hu z (hmeas y) ((hsub y hy).trans (softmax_levelSet_subset φ center z R u))]
    exact hmass2
  let α := (3/4:ℝ)*f x+(1/4:ℝ)*f y
  let β := (3/4:ℝ)*f y+(1/4:ℝ)*f x
  have hαβ : β ≤ α := by
    unfold α β
    have hh : f y ≤ f x := hmax hy
    linarith only [hh]
  have hα (v : Space d) (hv : v ∈ K₁) : α ≤ f v := by
    obtain ⟨w,hw,rfl⟩ := hv
    unfold α f
    rw [metric_homothety_combo,inner_add_left,inner_smul_left,inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hh := hmin hw
    dsimp [f] at hh
    linarith
  have hβ (v : Space d) (hv : v ∈ K₂) : f v ≤ β := by
    obtain ⟨w,hw,rfl⟩ := hv
    unfold β f
    rw [metric_homothety_combo,inner_add_left,inner_smul_left,inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hh := hmax hw
    dsimp [f] at hh
    linarith
  have hvar := variance_two_cluster ν (softmaxProbability_inner_memLp hd hφ center hR hu z h)
    (hmeas x) (hmeas y) hαβ hα hβ
  rw [softmaxProbability_var hd hφ center hR hu z h] at hvar
  have hwidth : |inner ℝ (ξ-ζ) h| ≤ f x-f y := by
    rw [inner_sub_left]
    apply abs_le.mpr
    have h1 := hmax hξ
    have h2 := hmin hξ
    have h3 := hmax hζ
    have h4 := hmin hζ
    dsimp [f] at *
    exact ⟨by linarith,by linarith⟩
  have hsq : (inner ℝ (ξ-ζ) h)^2 ≤ (f x-f y)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hwidth 2
    simpa [sq_abs] using hh
  calc
    _ ≤ c₀^2/4*(f x-f y)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c₀^2*(α-β)^2 := by unfold α β; ring
    _ ≤ ν.real K₁*ν.real K₂*(α-β)^2 :=
      mul_le_mul_of_nonneg_right (by simpa [pow_two] using mul_le_mul hmass1' hmass2' hc₀.le (measureReal_nonneg : 0 ≤ ν.real K₁))
        (sq_nonneg _)
    _ ≤ _ := hvar

end RepulsiveChaos
