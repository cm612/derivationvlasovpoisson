module

public import RieszChaos.ProofsB.Cut.TreeIncident

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Integrate an envelope on the actual incident chart. -/
theorem cut_tree_radial_pair_chart (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k l : Fin N)
    (u v : ℝ) (μ : Measure (Config N)) (hN : 1 ≤ N)
    {A Q : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (h₀ : ∀ᵐ Z ∂μ, ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal A *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z))
    (h₁ : ∀ᵐ Z ∂μ, ENNReal.ofReal |cut_raw D n N s k l v Z| ≤ ENNReal.ofReal A *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s k l v Z))
    (hchart : μ.map (fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)) ≤
      ENNReal.ofReal Q • (volume : Measure Pos).prod volume) :
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s k l v Z|) ∂μ) ≤
      ENNReal.ofReal (Q * (A * (4 * Real.pi * (2 : ℝ) ^ (1+(D.row.d : ℝ)) /
        (1+(D.row.d : ℝ))))^2 * (signRstar D.row N ^ (1+(D.row.d : ℝ))) ^ 2) := by
  let R := signRstar D.row N
  let d : ℝ := D.row.d
  let K := cut_tree_radial R d
  let Y := fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)
  let B := 4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)
  have hY : Measurable Y := (cut_chart_Y_meas D n N s i j u).prodMk
    (cut_chart_Y_meas D n N s k l v)
  have hK : Measurable K :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hk : Measurable (fun p : Pos × Pos => K p.1 * K p.2) :=
    (hK.comp measurable_fst).mul (hK.comp measurable_snd)
  have hRpos : 0 < R := signRstar_pos D.row hN
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hB : 0 ≤ B := by dsimp [B]; positivity [Real.pi_pos]
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal A ^ 2 * (K (Y Z).1 * K (Y Z).2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h₀, h₁] with Z h₀ h₁
      rw [ENNReal.ofReal_mul (abs_nonneg _), pow_two, mul_mul_mul_comm]
      exact mul_le_mul' h₀ h₁
    _ = ENNReal.ofReal A ^ 2 * ∫⁻ p, K p.1 * K p.2 ∂μ.map Y := by
      have hm : Measurable (fun Z => K (Y Z).1 * K (Y Z).2) := hk.comp hY
      rw [lintegral_const_mul _ hm, lintegral_map hk hY]
    _ ≤ ENNReal.ofReal A ^ 2 * ∫⁻ p, K p.1 * K p.2 ∂(ENNReal.ofReal Q • (volume : Measure Pos).prod volume) := by
      gcongr
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mul hK.aemeasurable hK.aemeasurable]
      change ENNReal.ofReal A ^ 2 * (ENNReal.ofReal Q * ((∫⁻ y, cut_tree_radial R d y ∂volume) *
        (∫⁻ y, cut_tree_radial R d y ∂volume))) = ENNReal.ofReal (Q * (A * B)^2 * (R ^ (1+d))^2)
      have hrad : (∫⁻ y, cut_tree_radial R d y ∂volume) = ENNReal.ofReal (B * R ^ (1+d)) :=
        cut_tree_radial_integral hRpos hd
      rw [hrad, ENNReal.ofReal_mul hB,
        ENNReal.ofReal_mul (mul_nonneg hQ (sq_nonneg (A * B))), ENNReal.ofReal_mul hQ,
        pow_two, pow_two, pow_two,
        ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA,
        ENNReal.ofReal_mul (Real.rpow_nonneg hRpos.le _)]
      ac_rfl

/-- Integrate an incident radial estimate over two independent offsets. -/
theorem cut_tree_radial_pair_time (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k l : Fin N) (μ : Measure (Config N)) [SFinite μ] (hN : 1 ≤ N)
    {A Q : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q) :
    let h := signH D.row N
    let d : ℝ := D.row.d
    let R := signRstar D.row N
    let L := cut_raw D n N s
    (∀ a b, (a = i ∧ b = j) ∨ (a = k ∧ b = l) → ∀ t ∈ Icc 0 h,
      ∀ᵐ Z ∂μ, ENNReal.ofReal |L a b t Z| ≤ ENNReal.ofReal A *
        cut_tree_radial R d (cut_tree_position D n N s a b t Z)) →
    (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h,
      μ.map (fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)) ≤
        ENNReal.ofReal Q • (volume : Measure Pos).prod volume) →
    ∀ w₀ w₁ : ℝ → ℝ, (∀ t ∈ Icc 0 h, |w₀ t| ≤ 1) → (∀ t ∈ Icc 0 h, |w₁ t| ≤ 1) →
      Integrable (fun p : Config N × (Fin 2 → ℝ) =>
        (w₀ (p.2 0) * L i j (p.2 0) p.1) * (w₁ (p.2 1) * L k l (p.2 1) p.1))
        (μ.prod (cut_timeLaw h 2)) →
      let X := fun Z => (∫ u in (0 : ℝ)..h, w₀ u * L i j u Z) *
        (∫ v in (0 : ℝ)..h, w₁ v * L k l v Z)
      Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤
        Q * (A * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2 * (h * R ^ (1+d))^2 := by
  intro h d R L hrad hchart w₀ w₁ hw₀ hw₁ hi X
  let F : Fin 2 → ℝ → Config N → ℝ := ![L i j, L k l]
  let w : Fin 2 → ℝ → ℝ := ![w₀, w₁]
  let K := Q * (A * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2
  let B := K * (R ^ (1+d))^2
  have hB : 0 ≤ B := by dsimp [B, K]; positivity
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hw (a : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 h) : |w a t| ≤ 1 := by
    fin_cases a
    · exact hw₀ t ht
    · exact hw₁ t ht
  have hfixed (u v : ℝ) (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) :
      |∫ Z, L i j u Z * L k l v Z ∂μ| ≤ B := by
    have hm := cut_tree_radial_pair_chart D n N s i j k l u v μ hN hA hQ
      (hrad i j (Or.inl ⟨rfl,rfl⟩) u hu) (hrad k l (Or.inr ⟨rfl,rfl⟩) v hv) (hchart u hu v hv)
    calc
      _ ≤ (∫⁻ Z, ENNReal.ofReal (|L i j u Z| * |L k l v Z|) ∂μ).toReal := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          norm_integral_le_lintegral_norm (μ := μ) (fun Z => L i j u Z * L k l v Z)
      _ ≤ _ := by
        have hm' : (∫⁻ Z, ENNReal.ofReal (|L i j u Z| * |L k l v Z|) ∂μ) ≤
            ENNReal.ofReal B := hm
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans_eq (ENNReal.toReal_ofReal hB)
  have H := cut_sign_time_conditional hh F w hw
    (by simpa [Fin.prod_univ_two, F, w] using hi)
    (C := B) (fun t ht => by simpa [Fin.prod_univ_two, F] using hfixed (t 0) (t 1) (ht 0) (ht 1))
  have he : X = fun Z => ∏ a, ∫ t in Ioc 0 h, w a t * F a t Z := by
    funext Z
    simp [X, F, w, Fin.prod_univ_two, intervalIntegral.integral_of_le hh]
  rw [he]
  refine ⟨H.1, H.2.trans_eq ?_⟩
  dsimp [B, K]
  ring

end RieszChaos.ProofsB
