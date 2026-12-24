module
public import RepulsiveChaos.Long.ChordLength
public import RepulsiveChaos.Long.Chord.Assemble

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Finset Filter Topology
open scoped ENNReal
open Classical

/-- Pointwise weight bounds for the label weight `A (1-|y|) (1+r)^{-3}`. -/
theorem weight_le_const {A y r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ENNReal.ofReal (A*(1-|y|)*(1+r)^(-3:ℝ)) ≤ ENNReal.ofReal A := by
  apply ENNReal.ofReal_le_ofReal
  have h3 : 0 ≤ (1+r)^(-3:ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : (1+r)^(-3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  by_cases hy : |y| ≤ 1
  · have h1 : 1 - |y| ≤ 1 := by linarith [abs_nonneg y]
    have h0 : 0 ≤ 1 - |y| := by linarith
    nlinarith [mul_nonneg hA h0, mul_le_mul_of_nonneg_left h2 (mul_nonneg hA h0)]
  · have hn : A*(1-|y|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (by linarith [not_le.1 hy])
    have : A*(1-|y|)*(1+r)^(-3:ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn h3
    linarith

theorem weight_le_w {A y r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ENNReal.ofReal (A*(1-|y|)*(1+r)^(-3:ℝ)) ≤ ENNReal.ofReal (A*(1-|y|)) := by
  by_cases hy : |y| ≤ 1
  · apply ENNReal.ofReal_le_ofReal
    have h3 : 0 ≤ (1+r)^(-3:ℝ) := Real.rpow_nonneg (by linarith) _
    have h2 : (1+r)^(-3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h0 : 0 ≤ A*(1-|y|) := mul_nonneg hA (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  · have hn : A*(1-|y|)*(1+r)^(-3:ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hA (by linarith [not_le.1 hy]))
        (Real.rpow_nonneg (by linarith) _)
    rw [ENNReal.ofReal_of_nonpos hn]
    exact bot_le

theorem weight_zero_outside {A y r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hy : y ∉ Icc (-1:ℝ) 1) :
    ENNReal.ofReal (A*(1-|y|)*(1+r)^(-3:ℝ)) = 0 := by
  have h1 : ¬ |y| ≤ 1 := fun hc => hy (abs_le.1 hc)
  apply ENNReal.ofReal_of_nonpos
  have h3 : 0 ≤ (1+r)^(-3:ℝ) := Real.rpow_nonneg (by linarith) _
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hA (by linarith [not_le.1 h1])) h3

/-- Chain rule for an affine reparametrisation (no differentiability hypothesis needed). -/
theorem deriv_affine_gen (g : ℝ → ℝ) (t h y : ℝ) :
    deriv (fun y' => g (t + h*y')) y = h * deriv g (t + h*y) := by
  have h1 := deriv_comp_mul_left (f := fun z => g (t + z)) (c := h) (x := y)
  have h2 : deriv (fun z => g (t + z)) (h*y) = deriv g (t + h*y) := by
    have := deriv_comp_add_const (f := g) (a := t) (x := h*y)
    simpa [add_comm] using this
  simp only [smul_eq_mul] at h1
  rw [h2] at h1
  exact h1

/-- Second derivative under an affine reparametrisation. -/
theorem deriv_deriv_affine_gen (g : ℝ → ℝ) (t h y : ℝ) :
    deriv (deriv (fun y' => g (t + h*y'))) y = h*h * deriv (deriv g) (t + h*y) := by
  have e1 : deriv (fun y' => g (t + h*y')) = fun y' => h * deriv g (t + h*y') :=
    funext fun y' => deriv_affine_gen g t h y'
  rw [e1, deriv_const_mul_field']
  show h * deriv (fun y' => deriv g (t + h*y')) y = _
  rw [deriv_affine_gen (deriv g) t h y]
  ring

set_option maxHeartbeats 4000000 in
/-- G5: length of chords, using the actual all-label repulsive force and
the tent negative budget. -/
theorem long_chord_lower (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    negativeTentBudget p a full H s rho →
    ∀ i j e, i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa := by
  -- radial and force constants (uniform over the family)
  obtain ⟨cr, Cr, hcr, hCr, hrad⟩ := radial_repulsion_lower sigma hσ hσ'
  obtain ⟨CF, hCF, hforce⟩ := full_relative_force (1/4) (by norm_num)
  have hκ : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  set κ := obsKappa with hκdef
  set α := κ / 16 with hαdef
  have hα : 0 < α := by positivity
  have hσ1 : sigma < 1 := by linarith
  set C₃ := (8 + 4/cr)/(1-(1/2:ℝ)^(sigma/2)) with hC₃def
  have hhalf : (1/2:ℝ)^(sigma/2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hC₃ : 0 < C₃ := div_pos (by positivity) (by linarith)
  set ε := κ * √α / (16 * C₃) with hεdef
  have hε : 0 < ε := by positivity
  set c := ε ^ (2/sigma) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos hε _
  have hcε : c ^ (sigma/2) = ε := by
    rw [hcdef, ← Real.rpow_mul hε.le]
    have h21 : 2/sigma * (sigma/2) = (1:ℝ) := by field_simp
    rw [h21, Real.rpow_one]
  -- eventual conditions on L = logScale N
  have hT1 : Tendsto (fun L : ℝ => Cr * L⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul Cr
  have hT2 : Tendsto (fun L : ℝ => c * ((L ^ (-8:ℝ)) ^ sigma⁻¹) + CF * L⁻¹) atTop (𝓝 0) := by
    have e1 : (fun L : ℝ => c * ((L ^ (-8:ℝ)) ^ sigma⁻¹)) =ᶠ[atTop]
        fun L => c * L ^ (-(8/sigma)) := by
      filter_upwards [eventually_ge_atTop 0] with L hL
      rw [← Real.rpow_mul hL]
      congr 2
      ring
    have h1 : Tendsto (fun L : ℝ => c * L ^ (-(8/sigma))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : (0:ℝ) < 8/sigma)).const_mul c
    have h2 : Tendsto (fun L : ℝ => CF * L⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul CF
    have h3 := (h1.congr' e1.symm).add h2
    simpa using h3
  have hev : ∀ᶠ L in atTop, 1 ≤ L ∧ Cr * L⁻¹ ≤ 1/2 ∧
      c * ((L ^ (-8:ℝ)) ^ sigma⁻¹) + CF * L⁻¹ ≤ κ/256 := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      hT1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hT2.eventually (gt_mem_nhds (by positivity : (0:ℝ) < κ/256))] with L h1 h2 h3
    exact ⟨h1, h2.le, h3.le⟩
  have hLt : Tendsto (fun N : ℕ => logScale N) atTop atTop := by
    unfold logScale
    exact Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hLt.eventually hev)
  refine ⟨c, hc, N₀, fun {n} p a hfix hN ha full hfull H s rho hSp hs hrho hbud i j e hij he hl hcl t ht => ?_⟩
  obtain ⟨-, -, hpσ, -⟩ := hfix
  obtain ⟨hL1, hLC, hρδ⟩ := hN₀ p.N hN
  have hηpos : 0 < tentEta p := tentEta_pos ha
  have hη_eq : tentEta p = (logScale p.N) ^ (-8:ℝ) := rfl
  have hnl : negativeLimit p = (logScale p.N)⁻¹ := rfl
  have hH : 0 < H := by
    obtain ⟨jj, -, hH1, -⟩ := hSp
    linarith
  have hk : (0:ℝ) < p.k := by
    have h1 := ha.count
    have h2 := i.pos
    exact_mod_cast (show 0 < p.k by omega)
  have hh : 0 < tentHeight p a H s t i :=
    lt_of_lt_of_le (Real.sqrt_pos.2 (div_pos hηpos (mul_pos hk (ell_pos ha H hH))))
      ((tent_height_facts p a ha H s hSp hs i).2 t).1
  have hE := (hcl.2 t ht).1
  have hbase0 : Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i) ⊆ Ioo 0 (H*s) :=
    base_of_cell hh hE
  have hbase : Icc (t - tentHeight p a H s t i) (t + tentHeight p a H s t i) ⊆ Icc 0 (H*s) :=
    hbase0.trans Ioo_subset_Icc_self
  have hbudT := tent_budget_affine p a full H s rho hbud i j e hij he hl t ht hh
  set h := tentHeight p a H s t i with hhdef
  have hhne : h ≠ 0 := hh.ne'
  choose Xf hXc hXv using fun k : Fin n =>
    chord_C2_extension p a ha full hfull H s t h hH hs hh hbase0 i k
  have hτI : ∀ y ∈ Icc (-1:ℝ) 1, t + h*y ∈ Icc 0 (H*s) := fun y hy =>
    hbase ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hτT : ∀ y ∈ Icc (-1:ℝ) 1, (t + h*y)/H ∈ Icc 0 p.T := fun y hy =>
    div_mem_T hH hs (hτI y hy)
  have E1 : ∀ k, ∀ y ∈ Icc (-1:ℝ) 1, ‖Xf k y‖ = scaledR a H (t + h*y) i k := by
    intro k y hy
    rw [(hXv k y hy).1, scaledR_eq_full full hfull H (t + h*y) (hτT y hy) i k]
  have hpos : ∀ k, i ≠ k → ∀ y ∈ Icc (-1:ℝ) 1, 0 < ‖Xf k y‖ := by
    intro k hik y hy
    rw [E1 k y hy]
    exact scaledR_pos_full full hfull H _ (hτT y hy) hik
  have hcont : ∀ k, Continuous (fun y => ‖Xf k y‖) := fun k => (hXc k).continuous.norm
  have hMc : ContinuousOn (fun y => prefixFullM p a full H s (t + h*y) i) (Icc (-1:ℝ) 1) := by
    have h2 : ContinuousOn (fun y : ℝ => t + h*y) (Icc (-1:ℝ) 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    exact (prefixFullM_continuousOn p a full hfull H s hH hs i).comp h2 (fun y hy => hτI y hy)
  have hM0 : ∀ y, 0 ≤ prefixFullM p a full H s (t + h*y) i := fun y =>
    prefixFullM_nonneg p a full H s _ i
  -- names with defining equations (generalised for rewriting)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ell p H * h^2 / tentEta p := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]; exact div_pos (mul_pos (ell_pos ha H hH) (pow_pos hh 2)) hηpos
  obtain ⟨N, hN'⟩ : ∃ N : Fin n → ℝ → ℝ, ∀ k y, N k y =
      ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) := ⟨_, fun _ _ => rfl⟩
  have hNeq : ∀ k, N k = fun y => ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) :=
    fun k => funext fun y => hN' k y
  have hNmeas : ∀ k, Measurable (N k) := fun k => by
    rw [hNeq k]
    exact rank_measurable i (fun j y => ‖Xf j y‖) (fun j => hcont j) k
  obtain ⟨W, hW⟩ : ∃ W : Fin n → ℝ → ENNReal, ∀ k y, W k y =
      if k = i then 0 else ENNReal.ofReal (A*(1-|y|)*(1+‖Xf k y‖)^(-3:ℝ)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ENNReal, ∀ y, w y = ENNReal.ofReal (A*(1-|y|)) :=
    ⟨_, fun _ => rfl⟩
  have hwm : Measurable w := by
    have : w = fun y => ENNReal.ofReal (A*(1-|y|)) := funext hw
    rw [this]
    exact Measurable.ennreal_ofReal (by fun_prop)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = α * tentEta p / (ell p H * h^2) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]; exact div_nonneg (mul_nonneg hα.le hηpos.le) (mul_nonneg (ell_pos ha H hH).le (sq_nonneg _))
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n → ENNReal, ∀ k, Q k =
      ∫⁻ y, {y | k ≠ i ∧ N k y < m}.indicator w y := ⟨_, fun _ => rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = C₃ * (observationRadius p c)^(sigma/2) / √(α * tentEta p) :=
    ⟨_, rfl⟩
  have hρ_formula : observationRadius p c = c * (tentEta p)^(sigma⁻¹) := by
    unfold observationRadius; rw [hpσ]
  have hρpos : 0 < observationRadius p c := by
    rw [hρ_formula]; exact mul_pos hc (Real.rpow_pos_of_pos hηpos _)
  have hρ0 : 0 ≤ observationRadius p c := hρpos.le
  have hδ0 : 0 ≤ CF * negativeLimit p := by
    rw [hnl]; exact mul_nonneg hCF.le (inv_nonneg.2 (by linarith))
  have hκ1 : κ ≤ 1 := by rw [hκdef]; unfold obsKappa longTheta; norm_num
  have hρδ' : observationRadius p c + CF * negativeLimit p ≤ κ/256 := by
    rw [hρ_formula, hnl, hη_eq]; exact hρδ
  have hsm : observationRadius p c + CF * negativeLimit p ≤ 1/8 := by linarith
  have hsη : 0 < √(tentEta p) := Real.sqrt_pos.2 hηpos
  have hsα : 0 < √α := Real.sqrt_pos.2 hα
  have hρ_rpow : (observationRadius p c)^(sigma/2) = c^(sigma/2) * √(tentEta p) := by
    rw [hρ_formula, Real.mul_rpow hc.le (Real.rpow_nonneg hηpos.le _),
      ← Real.rpow_mul hηpos.le, Real.sqrt_eq_rpow]
    have h1 : sigma⁻¹ * (sigma/2) = 1/2 := by field_simp
    rw [h1]
  have hDval : Dv = C₃ * ε / √α := by
    rw [hDv, hρ_rpow, hcε, Real.sqrt_mul hα.le]
    field_simp
  have hfin_real : 4 * Dv + 2 * α + 128 * (observationRadius p c + CF * negativeLimit p) ≤ κ := by
    have h4 : 4 * (C₃ * ε / √α) = κ/4 := by
      rw [hεdef]; field_simp; ring
    rw [hDval, h4, hαdef]
    linarith
  set ρ := observationRadius p c with hρdef
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n), ∀ k, k ∈ G ↔
      (k ≠ i ∧ ∀ y ∈ Icc (-1:ℝ) 1, ‖Xf k y‖ ≤ 1/4) :=
    ⟨univ.filter (fun k => k ≠ i ∧ ∀ y ∈ Icc (-1:ℝ) 1, ‖Xf k y‖ ≤ 1/4), fun k => by simp⟩
  have hlink : ∀ k y, ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ)) =
      ENNReal.ofReal (A*(1-|y|)*(1+‖Xf k y‖)^(-3:ℝ)) := by
    intro k y
    by_cases hy : y ∈ Icc (-1:ℝ) 1
    · rw [E1 k y hy]
    · rw [weight_zero_outside hA0.le (scaledR_nonneg a H _ i k) hy,
        weight_zero_outside hA0.le (norm_nonneg _) hy]
  -- pointwise split for a non-trivial label
  have hsplit : ∀ k, k ≠ i → ∀ y,
      ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator
        (fun y => ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) y ≤
      ({y | y ∈ Ioo (-1:ℝ) 1 ∧ ‖Xf k y‖ ≤ ρ ∧ α*tentEta p ≤ ell p H * h^2 *
          ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ)}).indicator
        (fun _ => ENNReal.ofReal A) y +
      ({y | k ≠ i ∧ ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m}).indicator
        (fun y => ENNReal.ofReal (A*(1-|y|))) y := by
    intro k hk y
    simp only [hlink k]
    by_cases hy : y ∈ Ioo (-1:ℝ) 1
    · have hyI := Ioo_subset_Icc_self hy
      simp only [Set.indicator_apply, Set.mem_setOf_eq, ← E1 k y hyI]
      by_cases h1 : ‖Xf k y‖ ≤ ρ
      · by_cases h2 : α*tentEta p ≤ ell p H * h^2 *
            ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ)
        · rw [if_pos h1, if_pos (⟨hy, h1, h2⟩ : y ∈ Ioo (-1:ℝ) 1 ∧ ‖Xf k y‖ ≤ ρ ∧
              α*tentEta p ≤ ell p H * h^2 *
                ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ))]
          exact le_add_right (weight_le_const hA0.le (norm_nonneg _))
        · have hNlt : ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m := by
            rw [hm, lt_div_iff₀ (mul_pos (ell_pos ha H hH) (pow_pos hh 2))]
            linarith [not_le.1 h2]
          rw [if_pos h1, if_neg (fun hT => h2 hT.2.2), if_pos (⟨hk, hNlt⟩ : k ≠ i ∧
            ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m)]
          exact le_add_left (weight_le_w hA0.le (norm_nonneg _))
      · rw [if_neg h1]
        simp
    · have hy1 : 1 ≤ |y| := by
        by_contra hc
        push_neg at hc
        exact hy ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
      have h0 : ENNReal.ofReal (A*(1-|y|)*(1+‖Xf k y‖)^(-3:ℝ)) = 0 :=
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hA0.le (by linarith))
          (Real.rpow_nonneg (by positivity) _))
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      by_cases h1 : scaledR a H (t+h*y) i k ≤ ρ
      · rw [if_pos h1, h0]
        simp
      · rw [if_neg h1]
        simp
  have hne1 : ell p H * h^2 ≠ 0 := (mul_pos (ell_pos ha H hH) (pow_pos hh 2)).ne'
  have hηne : tentEta p ≠ 0 := hηpos.ne'
  have hell0 : ell p H ≠ 0 := (ell_pos ha H hH).ne'
  have hDv0 : 0 ≤ Dv := by
    rw [hDval]; exact div_nonneg (mul_nonneg hC₃.le hε.le) hsα.le
  have hXne : ∀ k, k ≠ i → ∀ y ∈ Icc (-1:ℝ) 1, Xf k y ≠ 0 := fun k hk y hy =>
    norm_ne_zero_iff.mp (hpos k hk.symm y hy).ne'
  have hMc' : ContinuousOn (fun y => ell p H * h^2 * prefixFullM p a full H s (t+h*y) i)
      (Icc (-1:ℝ) 1) := continuousOn_const.mul hMc
  have hM0' : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ ell p H * h^2 * prefixFullM p a full H s (t+h*y) i :=
    fun y _ => mul_nonneg (mul_nonneg (ell_pos ha H hH).le (sq_nonneg _)) (hM0 y)
  have hbd_r : ∀ k, k ≠ i → ∀ y ∈ Icc (-1:ℝ) 1, ‖Xf k y‖ ≤ 1/4 →
      ‖deriv (deriv (Xf k)) y‖ ≤ CF * (ell p H * h^2 * prefixFullM p a full H s (t+h*y) i) := by
    intro k hk y hy hr
    have hb := chord_accel_bound p a ha full hfull H s t h hH hs hh hbase0 i k CF
      (fun H' s' τ' h1 h2 h3 i' j' h4 => hforce p a ha full hfull H' s' τ' h1 h2 h3 i' j' h4)
      hSp y hy (by rw [← E1 k y hy]; exact hr)
    rw [(hXv k y hy).2]
    exact le_trans hb (le_of_eq (by ring))
  have hsmall : ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (Cr * (ell p H * h^2) * prefixFullM p a full H s (t+h*y) i)
      ≤ 1/2 := by
    calc ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (Cr * (ell p H * h^2) * prefixFullM p a full H s (t+h*y) i)
        = Cr * ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (ell p H * h^2 * prefixFullM p a full H s (t+h*y) i) := by
          rw [← integral_const_mul]
          congr 1
          funext y
          ring
      _ ≤ Cr * negativeLimit p := mul_le_mul_of_nonneg_left hbudT hCr.le
      _ ≤ 1/2 := hLC
  have hwm : Measurable (fun y : ℝ => ENNReal.ofReal (A*(1-|y|))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  have hk_bound : ∀ k : Fin n,
      ∫⁻ y, ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator
        (fun y => if k = i then 0 else
          ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) y ≤
      (if k ∈ G then ENNReal.ofReal (A*Dv) +
          ∫⁻ y, ({y | k ≠ i ∧ ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m}).indicator
            (fun y => ENNReal.ofReal (A*(1-|y|))) y
        else 0) +
      ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) *
        ∫⁻ y, (if k = i then 0 else
          ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) := by
    intro k
    by_cases hki : k = i
    · simp [hki]
    · simp only [if_neg hki]
      by_cases hkG : k ∈ G
      · rw [if_pos hkG]
        have hkG' := (hG k).1 hkG
        have hTm : MeasurableSet {y : ℝ | y ∈ Ioo (-1:ℝ) 1 ∧ ‖Xf k y‖ ≤ ρ ∧
            α*tentEta p ≤ ell p H * h^2 * ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ)} :=
          measurableSet_Ioo.inter ((measurableSet_le (hcont k).measurable measurable_const).inter
            (measurableSet_le measurable_const
              (measurable_const.mul (rank_measurable i (fun j y => ‖Xf j y‖) (fun j => hcont j) k))))
        have hvolT : volume {y : ℝ | y ∈ Ioo (-1:ℝ) 1 ∧ ‖Xf k y‖ ≤ ρ ∧
            α*tentEta p ≤ ell p H * h^2 * ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ)}
            ≤ ENNReal.ofReal Dv := by
          rw [hDv]
          exact label_good_volume sigma cr Cr (ell p H * h^2) (tentEta p) α ρ hσ hσ1 hcr
            (mul_pos (ell_pos ha H hH) (pow_pos hh 2)) hηpos hα hρpos hCr.le
            (fun y => ‖Xf k y‖) (fun y => prefixFullM p a full H s (t+h*y) i)
            (fun y => ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ))
            (fun y hy => hpos k (Ne.symm hki) y hy)
            (fun y hy => norm_C2_facts (hXc k) (hXne k hki y hy))
            hMc (fun y _ => hM0 y) hsmall (fun y _ => Nat.cast_nonneg _)
            (measurableSet_le measurable_const
              (measurable_const.mul (rank_measurable i (fun j y => ‖Xf j y‖) (fun j => hcont j) k)))
            (by
              intro y hy
              have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
              have hτI : t + h*y ∈ Icc (t-h) (t+h) := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
              have hτ := hbase0 hτI
              have hr_le : scaledR a H (t+h*y) i k ≤ 1/4 := by
                rw [← E1 k y hyI]; exact hkG'.2 y hyI
              have hrad' := hrad p a hpσ ha full hfull H s (t+h*y) hSp hs hτ i k (Ne.symm hki) hr_le
              rw [hpσ] at hrad'
              have hev : (fun y' => ‖Xf k y'‖) =ᶠ[nhds y] (fun y' => scaledR a H (t+h*y') i k) := by
                filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy'
                exact E1 k y' (Ioo_subset_Icc_self hy')
              have hder : deriv (deriv (fun y' => ‖Xf k y'‖)) y =
                  h*h * deriv (deriv (fun u => scaledR a H u i k)) (t+h*y) := by
                rw [hev.deriv.deriv_eq]
                exact deriv_deriv_affine_gen (fun u => scaledR a H u i k) t h y
              have hfc : (univ.filter (fun j => j ≠ i ∧ scaledR a H (t+h*y) i j ≤ scaledR a H (t+h*y) i k))
                  = univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖) :=
                Finset.filter_congr (fun j _ => by rw [E1 j y hyI, E1 k y hyI])
              have hnr : (nearRanks a H (t+h*y) i k : ℝ) =
                  ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) := by
                unfold nearRanks
                rw [hfc]
              rw [hnr, ← E1 k y hyI] at hrad'
              rw [hder]
              have key := mul_le_mul_of_nonneg_left hrad' (mul_self_nonneg h)
              have e1 : h*h*(cr*(ell p H)*((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) *
                  (‖Xf k y‖)^(1-sigma) - Cr*(ell p H)*prefixFullM p a full H s (t+h*y) i*‖Xf k y‖)
                  = cr*(ell p H * h^2)*((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) *
                    (‖Xf k y‖)^(1-sigma) - Cr*(ell p H * h^2)*prefixFullM p a full H s (t+h*y) i*‖Xf k y‖ := by
                ring
              show _ ≤ _
              linarith [key, e1])
        have hvolT' := hvolT
        have hTint : ∫⁻ y, ({y : ℝ | y ∈ Ioo (-1:ℝ) 1 ∧ ‖Xf k y‖ ≤ ρ ∧
            α*tentEta p ≤ ell p H * h^2 * ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ)}).indicator
            (fun _ => ENNReal.ofReal A) y ≤ ENNReal.ofReal (A*Dv) := by
          rw [lintegral_indicator_const hTm, ENNReal.ofReal_mul hA0.le]
          gcongr
        refine le_trans (lintegral_mono (fun y => hsplit k hki y)) ?_
        rw [lintegral_add_left (Measurable.indicator (measurable_const (a := ENNReal.ofReal A)) hTm)]
        exact le_trans (add_le_add hTint le_rfl) le_self_add
      · rw [if_neg hkG, zero_add]
        have hout : ∃ y ∈ Ioo (-1:ℝ) 1, 1/4 < ‖Xf k y‖ := by
          have hc : ¬ ∀ y ∈ Icc (-1:ℝ) 1, ‖Xf k y‖ ≤ 1/4 := fun hc => hkG ((hG k).2 ⟨hki, hc⟩)
          push_neg at hc
          obtain ⟨y0, hy0, hy0'⟩ := hc
          exact exists_interior_gt (hcont k) hy0 hy0'
        have hint := hint_of_bound (hXc k) hMc' hM0' hCF.le (hbd_r k hki) hbudT
        have hLv := leave_label (hXc k) hA0.le hρ0 hδ0 hsm hint hout
        calc _ ≤ ∫⁻ y, ({y | ‖Xf k y‖ ≤ ρ}).indicator
              (fun y => ENNReal.ofReal (A*(1-|y|)*(1+‖Xf k y‖)^(-3:ℝ))) y := by
              apply lintegral_mono
              intro y
              by_cases hy : y ∈ Icc (-1:ℝ) 1
              · simp only [Set.indicator_apply, Set.mem_setOf_eq, ← E1 k y hy]
                exact le_rfl
              · simp only [Set.indicator_apply, Set.mem_setOf_eq]
                rw [weight_zero_outside hA0.le (scaledR_nonneg a H (t+h*y) i k) hy,
                  weight_zero_outside hA0.le (norm_nonneg (Xf k y)) hy]
                split_ifs <;> simp
          _ ≤ ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) *
              ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*(1+‖Xf k y‖)^(-3:ℝ)) := hLv
          _ = ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) *
              ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ)) := by
              congr 1
              apply lintegral_congr
              intro y
              rw [hlink k y]
  have hobs : observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ ρ} ≤
      ∑ k, ∫⁻ y, ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator
        (fun y => if k = i then 0 else
          ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) y := by
    rw [hA]
    exact obs_le_sum p a ha H s t hSp hH hs i hh hbase ρ
  have hmassN : ∑ k, ∫⁻ y, (if k = i then 0 else
      ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) ≤ 1 := by
    rw [hA]
    exact obs_mass_le_one p a ha H s t hSp hH hs i hh hbase
  have hsmallQ : ∑ k, ∫⁻ y, ({y | k ≠ i ∧
      ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m}).indicator
      (fun y => ENNReal.ofReal (A*(1-|y|))) y ≤ ENNReal.ofReal (2*α) := by
    have hmeas : ∀ l : Fin n, MeasurableSet {y : ℝ | l ≠ i ∧
        ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf l y‖)).card : ℝ) < m} := fun l =>
      (MeasurableSet.const _).inter
        (measurableSet_lt (rank_measurable i (fun j y => ‖Xf j y‖) (fun j => hcont j) l)
          measurable_const)
    have hsr := small_rank_lintegral i (fun y j => ‖Xf j y‖) hm0
      (fun y => ENNReal.ofReal (A*(1-|y|))) hwm hmeas
    have hwint : ∫⁻ y, ENNReal.ofReal (A*(1-|y|)) ≤ ENNReal.ofReal (2*A) := by
      calc ∫⁻ y, ENNReal.ofReal (A*(1-|y|))
          ≤ ∫⁻ y, (Icc (-1:ℝ) 1).indicator (fun _ => ENNReal.ofReal A) y := by
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ Icc (-1:ℝ) 1
            · rw [Set.indicator_of_mem hy]
              apply ENNReal.ofReal_le_ofReal
              have h1 : 1 - |y| ≤ 1 := by linarith [abs_nonneg y]
              nlinarith [mul_nonneg hA0.le (abs_nonneg y)]
            · rw [Set.indicator_of_notMem hy]
              have hy1 : 1 < |y| := by
                by_contra hc
                push_neg at hc
                exact hy ⟨(abs_le.1 hc).1, (abs_le.1 hc).2⟩
              exact le_of_eq (ENNReal.ofReal_of_nonpos
                (mul_nonpos_of_nonneg_of_nonpos hA0.le (by linarith)))
        _ = ENNReal.ofReal A * volume (Icc (-1:ℝ) 1) :=
            lintegral_indicator_const measurableSet_Icc _
        _ = ENNReal.ofReal (2*A) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul hA0.le]
            congr 1
            ring
    calc _ ≤ ENNReal.ofReal m * ∫⁻ y, ENNReal.ofReal (A*(1-|y|)) := hsr
      _ ≤ ENNReal.ofReal m * ENNReal.ofReal (2*A) := by gcongr
      _ = ENNReal.ofReal (2*α) := by
          rw [← ENNReal.ofReal_mul hm0]
          congr 1
          rw [hm, hA]
          field_simp
  have hGc : (G.card : ℝ) ≤ 4 / A := by
    apply card_le_of_mass G (fun k y => if k = i then 0 else
        ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) hA0
    · intro k hkG y hy
      have hkG' := (hG k).1 hkG
      have hyI : y ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp only [if_neg hkG'.1]
      rw [← E1 k y hyI]
      apply ENNReal.ofReal_le_ofReal
      have hw := weight_factor_ge (norm_nonneg (Xf k y)) (hkG'.2 y hyI)
      have h1 : (1/2:ℝ) ≤ 1 - |y| := by
        have : |y| ≤ 1/2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        linarith
      have hprod := mul_le_mul h1 hw (by norm_num) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hprod hA0.le]
    · exact hmassN
  have hcardE : ∑ k ∈ G, ENNReal.ofReal (A*Dv) ≤ ENNReal.ofReal (4*Dv) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc (G.card : ℝ) * (A*Dv) ≤ 4/A * (A*Dv) :=
          mul_le_mul_of_nonneg_right hGc (mul_nonneg hA0.le hDv0)
      _ = 4*Dv := by field_simp
  have hP1 : ∑ k, (if k ∈ G then ENNReal.ofReal (A*Dv) +
      ∫⁻ y, ({y | k ≠ i ∧ ((univ.filter (fun j => j ≠ i ∧ ‖Xf j y‖ ≤ ‖Xf k y‖)).card : ℝ) < m}).indicator
        (fun y => ENNReal.ofReal (A*(1-|y|))) y else 0) ≤
      ENNReal.ofReal (4*Dv) + ENNReal.ofReal (2*α) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
    exact add_le_add hcardE (le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ G)) hsmallQ)
  refine le_trans hobs (le_trans (Finset.sum_le_sum (fun k _ => hk_bound k)) ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hP2 : ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) *
      ∑ k, ∫⁻ y, (if k = i then 0 else
        ENNReal.ofReal (A*(1-|y|)*(1+scaledR a H (t+h*y) i k)^(-3:ℝ))) ≤
      ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) := by
    calc _ ≤ ENNReal.ofReal (128*(ρ + CF*negativeLimit p)) * 1 := by gcongr
      _ = _ := mul_one _
  have h1 : 0 ≤ 4*Dv := by linarith
  have h2 : 0 ≤ 2*α := by linarith
  have h3 : 0 ≤ 4*Dv + 2*α := by linarith
  have h4 : 0 ≤ 128*(ρ + CF*negativeLimit p) :=
    mul_nonneg (by norm_num) (add_nonneg hρ0 hδ0)
  refine le_trans (add_le_add hP1 hP2) ?_
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h3 h4]
  exact ENNReal.ofReal_le_ofReal hfin_real


end RepulsiveChaos
