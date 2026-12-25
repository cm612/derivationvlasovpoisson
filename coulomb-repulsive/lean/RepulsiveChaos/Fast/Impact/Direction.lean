module
public import RepulsiveChaos.Fast.Impact.SpeedGeometry
public import RepulsiveChaos.Fast.Impact.CrossNorm

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Vector AC calculus from scalar coordinate FTC and a.e. vector differentiability. -/
theorem fast_vector_ac_ftc {m : ℕ} {g : ℝ → Space m} {α β : ℝ} (hab : α ≤ β)
    (hg : AbsolutelyContinuousOnInterval g α β)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc α β)), DifferentiableAt ℝ g t) :
    IntegrableOn (deriv g) (Icc α β) ∧ (∫ t in Icc α β, deriv g t) = g β-g α := by
  let G (k : Fin m) (t : ℝ) := g t k
  let p (k : Fin m) := (EuclideanSpace.proj k : Space m →L[ℝ] ℝ)
  have hG (k : Fin m) : AbsolutelyContinuousOnInterval (G k) α β :=
    (p k).lipschitz.comp_absolutelyContinuousOnInterval hg
  have hGi (k : Fin m) : IntegrableOn (deriv (G k)) (Icc α β) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (hG k).intervalIntegrable_deriv
  have hcoords (k : Fin m) : ∀ᵐ t ∂(volume.restrict (Icc α β)), deriv (G k) t = deriv g t k := by
    filter_upwards [hd] with t ht
    exact ((p k).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  let V (t : ℝ) : Space m := ∑ k, deriv (G k) t • EuclideanSpace.single k 1
  have hV : IntegrableOn V (Icc α β) := by
    unfold V
    apply integrable_finsetSum
    intro k _
    exact (hGi k).smul_const _
  have he : V =ᵐ[volume.restrict (Icc α β)] deriv g := by
    have hh : ∀ᵐ t ∂(volume.restrict (Icc α β)), ∀ k : Fin m, deriv (G k) t = deriv g t k :=
      ae_all_iff.2 hcoords
    filter_upwards [hh] with t ht
    ext k
    classical
    simp [V,ht,Pi.single_apply]
  have hint : IntegrableOn (deriv g) (Icc α β) := hV.congr_fun_ae he
  refine ⟨hint,?_⟩
  ext k
  have hi := (p k).integral_comp_comm hint
  change (∫ t in Icc α β, deriv g t k) = (∫ t in Icc α β, deriv g t) k at hi
  rw [← hi]
  have hc : (∫ t in Icc α β, deriv g t k) = ∫ t in Icc α β, deriv (G k) t :=
    by
      apply integral_congr_ae
      filter_upwards [hcoords k] with t ht
      exact ht.symm
  rw [hc]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,(hG k).integral_deriv_eq_sub]
  rfl

theorem fast_normalize_contDiffOn : ContDiffOn ℝ 1 (fun x : Pos => ‖x‖⁻¹ • x) ({0}ᶜ : Set Pos) := by
  have hn : ContDiffOn ℝ 1 (fun x : Pos => ‖x‖) ({0}ᶜ : Set Pos) := by
    intro x hx
    exact (contDiffAt_norm ℝ (by simpa using hx : x ≠ 0)).contDiffWithinAt
  have hi := hn.inv (fun x hx => norm_ne_zero_iff.mpr (by simpa using hx))
  exact hi.smul contDiffOn_id

theorem fastDirection_regularity_core {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hC : 1 ≤ C)
    (i j : Fin n) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    AbsolutelyContinuousOnInterval (fun τ => fastDirection a H τ i j) e.1 e.2 ∧
    (∀ τ ∈ Icc e.1 e.2, ‖fastDirection a H τ i j‖ = 1) ∧
    (∀ᵐ τ ∂(volume.restrict (Icc e.1 e.2)), DifferentiableAt ℝ (fun u => fastDirection a H u i j) τ) := by
  have hlt := he.1.2.1
  have ht0 := he.1.1
  have ht2 := he.1.2.2.1
  have hpos (τ : ℝ) (ht : τ ∈ Icc e.1 e.2) : 0 < ‖scaledW a H τ i j‖ :=
    (show 0 < 1/(C*(e.2-e.1)) by positivity).trans_le (hv τ ht)
  let G (τ : ℝ) := scaledAccel p a H τ i-scaledAccel p a H τ j
  have hG : IntervalIntegrable G volume e.1 e.2 := by
    refine ((fast_scaledAccel_intervalIntegrable p a ha hH hs i).sub
      (fast_scaledAccel_intervalIntegrable p a ha hH hs j)).mono_set ?_
    rw [uIcc_of_le hlt.le,uIcc_of_le (mul_nonneg hH.le hs.1)]
    exact retained_time_mem he
  have hrepr (τ : ℝ) (ht : τ ∈ Icc e.1 e.2) :
      scaledW a H τ i j = scaledW a H e.1 i j + ∫ u in e.1..τ, G u := by
    have hh := scaledW_integral_repr p a ha H s hH hs i j ht0 ht.1 (ht.2.trans ht2)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1] at hh
    change scaledW a H τ i j-scaledW a H e.1 i j = ∫ u in e.1..τ,G u at hh
    rw [← hh]
    abel
  have hWAC := StressChord.ac_of_integral_repr hlt.le hG hrepr
  have hWAE := StressChord.hasDerivAt_ae_of_integral_repr hG hrepr
  refine ⟨StressChord.ac_comp_contDiffOn isOpen_compl_singleton fast_normalize_contDiffOn hlt.le hWAC
    (fun τ ht => by simpa using (norm_pos_iff.mp (hpos τ ht))),?_,?_⟩
  · intro τ ht
    unfold fastDirection
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hpos τ ht).le),inv_mul_cancel₀ (hpos τ ht).ne']
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=e.1) (b:=e.2)),
      ae_restrict_of_ae hWAE] with t ht hder
    have hW := hder ht
    have hN := (fast_normalize_contDiffOn (scaledW a H t i j) (by simpa using norm_pos_iff.mp (hpos t (Ioo_subset_Icc_self ht)))).contDiffAt
      (isOpen_compl_singleton.mem_nhds (by simpa using norm_pos_iff.mp (hpos t (Ioo_subset_Icc_self ht))))
    change DifferentiableAt ℝ ((fun x : Pos => ‖x‖⁻¹ • x) ∘ fun u => scaledW a H u i j) t
    exact (hN.differentiableAt (by norm_num)).comp t hW.differentiableAt

/-- P4.3: normalized velocity is AC with integrable total variation. -/
theorem fastDirection_regular {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    AbsolutelyContinuousOnInterval (fun τ => fastDirection a H τ i j) e.1 e.2 ∧
    (∀ τ ∈ Icc e.1 e.2, ‖fastDirection a H τ i j‖ = 1) ∧
    IntegrableOn (fun τ => ‖deriv (fun u => fastDirection a H u i j) τ‖) (Icc e.1 e.2) ∧
    ‖fastDirection a H e.2 i j - fastDirection a H e.1 i j‖ ≤
      ∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  obtain ⟨hac,hn,hae⟩ := fastDirection_regularity_core p a ha H s rho C hH hs hC i j e he hv
  obtain ⟨hint,hftc⟩ := fast_vector_ac_ftc he.1.2.1.le hac hae
  exact ⟨hac,hn,hint.norm,by rw [← hftc]; exact norm_integral_le_integral_norm _⟩

end RepulsiveChaos
