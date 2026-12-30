module

public import RieszChaos.ProofsB.Cut.TriActual

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Chart comparison with a velocity majorant and a product of spatial
kernels. The velocity measure may retain frozen marks. -/
theorem cut_tri_chart_product {Ω V X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure V) (ρ : Measure X) [SFinite ρ]
    (Y : Ω → V × X) (hY : Measurable Y) (J : V → ℝ≥0∞) (K : X → ℝ≥0∞)
    (hJ : Measurable J) (hK : Measurable K) {q a : ℝ≥0∞}
    (hchart : μ.map Y ≤ q • ν.prod ρ) {F : Ω → ℝ≥0∞}
    (hF : ∀ᵐ z ∂μ, F z ≤ a * (J (Y z).1 * K (Y z).2)) :
    ∫⁻ z, F z ∂μ ≤ a * q * ((∫⁻ v, J v ∂ν) * ∫⁻ x, K x ∂ρ) := by
  have hJK : Measurable (fun p : V × X => J p.1 * K p.2) :=
    (hJ.comp measurable_fst).mul (hK.comp measurable_snd)
  calc
    _ ≤ ∫⁻ z, a * (J (Y z).1 * K (Y z).2) ∂μ := lintegral_mono_ae hF
    _ = a * ∫⁻ p, J p.1 * K p.2 ∂μ.map Y := by
      change (∫⁻ z, a * ((fun p : V × X => J p.1 * K p.2) ∘ Y) z ∂μ) = _
      rw [lintegral_const_mul _ (hJK.comp hY), lintegral_map hJK hY]
      rfl
    _ ≤ a * ∫⁻ p, J p.1 * K p.2 ∂(q • ν.prod ρ) :=
      mul_le_mul' le_rfl (lintegral_mono' hchart le_rfl)
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mul hJ.aemeasurable hK.aemeasurable]
      ac_rfl

/-- Both two-prediction configurations use the same two spatial kernel
factors. The retained velocity majorant encodes the active switch
and the deterministic triangle constraint. -/
theorem cut_tri_two_predicted_chart {V : Type*} [MeasurableSpace V]
    (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k a b : Fin N) (u v : ℝ)
    (μ : Measure (Config N)) (ν : Measure V) (vel : Config N → V) (hvel : Measurable vel)
    (J : V → ℝ≥0∞) (hJ : Measurable J) (q : ℝ≥0∞)
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 2 * signRstar D.row N ≤ M)
    (hu : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ M)
    (hv : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i k i v Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i k k v Z)‖ ≤ M)
    (hsym : ∀ t ∈ ({u,v} : Set ℝ), ∀ z z',
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ C * phaseDist z z')
    (hJbound : ∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → cut_raw D n N s i k v Z ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z a) (Z b)) ≤ J (vel Z))
    (hchart : μ.map (fun Z => (vel Z, cut_tree_position D n N s i j u Z,
      cut_tree_position D n N s i k v Z)) ≤ q • ν.prod ((volume : Measure Pos).prod volume)) :
    let d : ℝ := D.row.d
    let A := ENNReal.ofReal (2 * C * M * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) *
      signRstar D.row N ^ (1+d))
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| *
      switchS D.row N (Z a) (Z b)) ∂μ) ≤ (q * ∫⁻ w, J w ∂ν) * A ^ 2 := by
  intro d A
  let R := signRstar D.row N
  let K := cut_tree_radial R d
  let Y := fun Z => (vel Z, cut_tree_position D n N s i j u Z, cut_tree_position D n N s i k v Z)
  have hPos (x y : Fin N) (t : ℝ) : Measurable (cut_tree_position D n N s x y t) := by
    have hm : Measurable (fun Z : Config N => (t, (s, Z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hz (l : Fin N) := (cut_meas_predictedPath (α := D.α) D.hχ D.row
      D.flow.measurable n N x y l).comp hm
    exact (measurable_fst.comp (hz x)).sub (measurable_fst.comp (hz y))
  have hY : Measurable Y := hvel.prodMk ((hPos i j u).prodMk (hPos i k v))
  have hK : Measurable K := (measurable_norm.pow_const _).ennreal_ofReal.indicator
    Metric.isOpen_ball.measurableSet
  have hKprod : Measurable (fun p : Pos × Pos => K p.1 * K p.2) :=
    (hK.comp measurable_fst).mul (hK.comp measurable_snd)
  have hW : 0 ≤ 2 * C * M := by
    have hM0 : 0 ≤ M := (mul_nonneg (by norm_num) (signRstar_pos D.row hN).le).trans hM
    positivity
  have hf : ∀ᵐ Z ∂μ,
      ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| *
        switchS D.row N (Z a) (Z b)) ≤
        ENNReal.ofReal (2 * C * M)^2 * (J (Y Z).1 * (K (Y Z).2.1 * K (Y Z).2.2)) := by
    filter_upwards [hu, hv, hJbound] with Z hZu hZv hZ
    by_cases h₀ : cut_raw D n N s i j u Z = 0
    · simp [h₀]
    by_cases h₁ : cut_raw D n N s i k v Z = 0
    · simp [h₁]
    rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ENNReal.ofReal_mul (abs_nonneg _)]
    calc
      _ ≤ ((ENNReal.ofReal (2 * C * M) * K (Y Z).2.1) *
         (ENNReal.ofReal (2 * C * M) * K (Y Z).2.2)) * J (Y Z).1 :=
        mul_le_mul' (mul_le_mul'
          (cut_tree_raw_radial D n N s i j u Z hN hR hM hC hZu (hsym u (by simp)))
          (cut_tree_raw_radial D n N s i k v Z hN hR hM hC hZv (hsym v (by simp)))) (hZ h₀ h₁)
      _ = _ := by rw [pow_two]; ac_rfl
  refine (cut_tri_chart_product μ ν _ Y hY J _ hJ hKprod hchart hf).trans_eq ?_
  rw [lintegral_prod_mul hK.aemeasurable hK.aemeasurable,
    cut_tree_radial_integral (signRstar_pos D.row hN) (row_d_nonneg_of_isSignScaleRow D.hrow)]
  dsimp [A]
  rw [show 2 * C * M * (4 * Real.pi * (2 : ℝ) ^ (1 + d) / (1 + d)) * signRstar D.row N ^ (1+d) =
    (2 * C * M) * ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * R ^ (1+d)) by
      dsimp [R]; ring, ENNReal.ofReal_mul hW, pow_two, pow_two]
  dsimp [R, d]
  ac_rfl

end RieszChaos.ProofsB
