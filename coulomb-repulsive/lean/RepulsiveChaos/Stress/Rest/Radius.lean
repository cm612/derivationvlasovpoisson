module
public import RepulsiveChaos.Stress.Rest.Extension
public import RepulsiveChaos.Stress.Setting
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- A2. The physical relative radius has the indicated derivative on the entire
scaled prefix (including one-sided endpoint derivatives). -/
theorem scaledR_c1_extension {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ τ ∈ Icc 0 (H * s), g τ = scaledR a H τ i j) ∧
      (∀ τ ∈ Icc 0 (H * s), deriv g τ = inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) ∧
      ∀ τ, |deriv g τ| ≤ 2 * (p.N : ℝ) ^ p.D / H := by
  obtain ⟨k, -, hH1, -⟩ := hH
  have hH0 : 0 < H := by linarith
  have ht : 0 ≤ H*s := mul_nonneg hH0.le hs.1
  have hm := map_time_mem hH1 hs
  let S := Icc (0:ℝ) (H*s)
  let X : ℝ → Pos := fun τ => relX a (τ/H) i j
  let W : ℝ → Pos := fun τ => scaledW a H τ i j
  have hX (τ : ℝ) (hτ : τ ∈ S) : HasDerivWithinAt X (W τ) S τ := by
    have hdiv : HasDerivWithinAt (fun u : ℝ => u/H) (1/H) S τ :=
      ((hasDerivAt_id' τ).div_const H).hasDerivWithinAt
    have hxi := (ha.pos_ode i (τ/H) (hm hτ)).scomp τ hdiv hm
    have hxj := (ha.pos_ode j (τ/H) (hm hτ)).scomp τ hdiv hm
    have hfun : X = ((fun u : ℝ => a.x u i) ∘ (fun u : ℝ => u/H)) -
        ((fun u : ℝ => a.x u j) ∘ (fun u : ℝ => u/H)) := rfl
    have hder : W τ = (1/H) • a.v (τ/H) i - (1/H) • a.v (τ/H) j := by
      simp only [W,scaledW,scaledV,one_div]
    rw [hfun,hder]
    exact hxi.sub hxj
  have hRpos (τ : ℝ) (hτ : τ ∈ S) : 0 < ‖X τ‖ := ha.distinct _ (hm hτ) i j hij
  have hR (τ : ℝ) (hτ : τ ∈ S) :
      HasDerivWithinAt (fun u => scaledR a H u i j)
        (inner ℝ (scaledN a H τ i j) (W τ)) S τ := by
    have h := (hX τ hτ).norm_sq.sqrt (pow_ne_zero _ (hRpos τ hτ).ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    have he : 2 * inner ℝ (X τ) (W τ) / (2 * ‖X τ‖) =
        inner ℝ (scaledN a H τ i j) (W τ) := by
      change _ = inner ℝ ((‖X τ‖)⁻¹ • X τ) (W τ)
      rw [real_inner_smul_left]
      field_simp [(hRpos τ hτ).ne']
    rw [he] at h
    exact h
  have hNi := scaledN_cont ha hH1 hs hij
  have hWi : ContinuousOn W S := by
    unfold W scaledW scaledV S
    exact ((continuousOn_time (ha.continuous_v i) hH1 hs).const_smul H⁻¹).sub
      ((continuousOn_time (ha.continuous_v j) hH1 hs).const_smul H⁻¹)
  have hcont : ContinuousOn (fun τ => inner ℝ (scaledN a H τ i j) (W τ)) S :=
    hNi.inner hWi
  have hbound (τ : ℝ) (hτ : τ ∈ S) : |inner ℝ (scaledN a H τ i j) (W τ)| ≤
      2 * (p.N:ℝ)^p.D / H := by
    have hn : ‖scaledN a H τ i j‖ = 1 := by
      change ‖(‖X τ‖)⁻¹ • X τ‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hRpos τ hτ).ne']
    have hvi := ha.polyBound _ (hm hτ) i j
    have hvj := ha.polyBound _ (hm hτ) j i
    have hk0 : 0 ≤ (p.k:ℝ) := by positivity
    have hT0 := ha.valid.2.2.1
    have hi' : ‖a.v (τ/H) i‖ ≤ (p.N:ℝ)^p.D := by
      have := norm_nonneg (relX a (τ/H) i j)
      unfold relR at hvi
      linarith
    have hj' : ‖a.v (τ/H) j‖ ≤ (p.N:ℝ)^p.D := by
      have := norm_nonneg (relX a (τ/H) j i)
      unfold relR at hvj
      linarith
    have hw : ‖W τ‖ ≤ 2 * (p.N:ℝ)^p.D / H := by
      change ‖H⁻¹ • a.v (τ/H) i - H⁻¹ • a.v (τ/H) j‖ ≤ _
      calc
        _ ≤ ‖H⁻¹ • a.v (τ/H) i‖ + ‖H⁻¹ • a.v (τ/H) j‖ := norm_sub_le _ _
        _ = H⁻¹ * (‖a.v (τ/H) i‖ + ‖a.v (τ/H) j‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hH0.le)]
          ring
        _ ≤ H⁻¹ * (2 * (p.N:ℝ)^p.D) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hH0.le)
        _ = _ := by rw [div_eq_mul_inv, mul_comm]
    calc
      _ ≤ ‖scaledN a H τ i j‖ * ‖W τ‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by simpa [hn] using hw
  exact c1_extension ht hR hcont hbound

/-- A3. Only the right endpoint in DeepExcursion depends on the horizon. -/
theorem retained_horizon {n : ℕ} (a : StressPaths n) {H s t rho : ℝ} (hH : 0 < H) (hst : s ≤ t) (i j : Fin n)
    (e : ℝ × ℝ) :
    (retainedExcursion a H s rho i j e → retainedExcursion a H t rho i j e) ∧
    (retainedExcursion a H t rho i j e → e.2 ≤ H * s → retainedExcursion a H s rho i j e) := by
  unfold retainedExcursion DeepExcursion
  constructor
  · rintro ⟨⟨h1,h2,h3,h4,h5,h6,h7⟩,h8,h9⟩
    exact ⟨⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_left hst hH.le),h4,h5,h6,h7⟩,h8,h9⟩
  · rintro ⟨⟨h1,h2,_,h4,h5,h6,h7⟩,h8,h9⟩ h3
    exact ⟨⟨h1,h2,h3,h4,h5,h6,h7⟩,h8,h9⟩

end RepulsiveChaos.StressRest
