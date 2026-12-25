module
public import RepulsiveChaos.Long.ChordLower
public import RepulsiveChaos.Long.End.Occupation

/-! # The rows below `ρ = L^{-18/σ}` on a short tent (`sel:local`)

The tent lemma `tent_chord` applied on a tent with `ℓh² ≤ η = L^{-8}` under the integrated exterior
occupation. All variables are dimensionless (length `ε`, time `ε/U`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Finset Filter Topology
open scoped ENNReal
open Classical

/-- Change of variables `u = t + h y` for a nonnegative weight on a tent. -/
theorem tent_lintegral {A h t : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Icc (t-h) (t+h))) (hf0 : ∀ u, 0 ≤ f u) :
    ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*f (t+h*y)) =
      ENNReal.ofReal (A / h^2 * ∫ u in (t-h)..(t+h), (h-|t-u|) * f u) := by
  have hle : t - h ≤ t + h := by linarith
  set F : ℝ → ℝ := fun u => (h-|t-u|) * f u with hF
  have hFi : IntervalIntegrable F volume (t-h) (t+h) := by
    have hfi : IntervalIntegrable f volume (t-h) (t+h) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hf
    exact hfi.continuousOn_mul (by fun_prop)
  have hG : IntervalIntegrable (fun y => F (t + h*y)) volume (-1) 1 := by
    have h1 := (hFi.comp_add_left t).comp_mul_left (c := h)
    have e1 : (t - h - t) / h = -1 := by field_simp; ring
    have e2 : (t + h - t) / h = 1 := by field_simp; ring
    rwa [e1, e2] at h1
  have hg : ∀ y, A*(1-|y|)*f (t+h*y) = A / h * F (t + h*y) := by
    intro y
    have e : |t - (t + h*y)| = h * |y| := by
      rw [show t - (t + h*y) = -(h*y) by ring, abs_neg, abs_mul, abs_of_pos hh]
    simp only [F, e]
    field_simp
  have hgi : IntegrableOn (fun y => A*(1-|y|)*f (t+h*y)) (Set.Icc (-1:ℝ) 1) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 ?_
    simp only [hg]
    exact hG.const_mul _
  have hg0 : ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ A*(1-|y|)*f (t+h*y) := fun y hy =>
    mul_nonneg (mul_nonneg hA (by linarith [abs_le.2 ⟨hy.1, hy.2⟩])) (hf0 _)
  have hind : (fun y => ENNReal.ofReal (A*(1-|y|)*f (t+h*y))) =
      (Set.Icc (-1:ℝ) 1).indicator (fun y => ENNReal.ofReal (A*(1-|y|)*f (t+h*y))) := by
    funext y
    by_cases hy : y ∈ Set.Icc (-1:ℝ) 1
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have h1 : 1 < |y| := by
        by_contra hc
        exact hy (abs_le.1 (not_lt.1 hc))
      exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hA (by linarith)) (hf0 _))
  rw [hind, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hgi
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hg0)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  congr 1
  simp only [hg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul F hh.ne' t,
    smul_eq_mul, show t + h * (-1) = t - h by ring, show t + h * 1 = t + h by ring]
  field_simp

/-- A tent integral over the line is the integral over the base. -/
theorem tent_integral_base {t h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℝ) :
    ∫ u, tent t h u * f u = ∫ u in (t-h)..(t+h), (h-|t-u|) * f u := by
  have hle : t - h ≤ t + h := by linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  have h1 : ∫ u in Set.Icc (t-h) (t+h), tent t h u * f u = ∫ u, tent t h u * f u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have : tent t h u = 0 := by
      refine max_eq_left ?_
      have : h < |u - t| := by
        by_contra hc
        have := abs_le.1 (not_lt.1 hc)
        exact hu ⟨by linarith [this.1], by linarith [this.2]⟩
      linarith
    rw [this, zero_mul]
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
  have h2 : |u - t| ≤ h := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [tent]
  rw [max_eq_right (by linarith), abs_sub_comm]

/-- The rows below `ρ` on a tent strictly inside the window. -/
theorem tent_rows_interior (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (C : ℝ)
    (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → N₀ ≤ p.N →
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full C κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    ∀ H s : ℝ, speedScale p H → s ∈ Set.Icc 0 p.T →
    ∀ (i : Fin n) (t h : ℝ), 0 < h → Set.Icc (t-h) (t+h) ⊆ Set.Ioo 0 (H*s) →
    ell p H * h^2 ≤ tentEta p →
    ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j), (1+scaledR a H u i j)^(-3:ℝ)) ≤ tentEta p →
    logScale p.N ^ (-(18/sigma)) ≤ 1/1024 ∧
    ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j),
        (if scaledR a H u i j ≤ logScale p.N ^ (-(18/sigma))
          then (1+scaledR a H u i j)^(-3:ℝ) else 0)) ≤ tentEta p / 4 := by
  obtain ⟨Cr, CF, Cv, hCr, hCF, hCv, htent⟩ := tent_chord sigma hσ hσ'
  obtain ⟨N₁, hN₁⟩ := LongEnd.eta_occupation_small (3 * C) (by positivity)
  have hsα : 0 < √(1/32 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hinv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hρt : Tendsto (fun L : ℝ => L ^ (-(18/sigma))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Cr * L⁻¹ ≤ 1/2 ∧
      L ^ (-(18/sigma)) ≤ 1/1024 ∧ L ^ (-(18/sigma)) + CF * L⁻¹ ≤ 1/1024 ∧
      4 * (Cv * (L⁻¹)^5 / √(1/32 : ℝ)) ≤ 1/16 := by
    have h1 : Tendsto (fun L : ℝ => Cr * L⁻¹) atTop (𝓝 0) := by simpa using hinv.const_mul Cr
    have h2 : Tendsto (fun L : ℝ => L ^ (-(18/sigma)) + CF * L⁻¹) atTop (𝓝 0) := by
      simpa using hρt.add (hinv.const_mul CF)
    have h3 : Tendsto (fun L : ℝ => 4 * (Cv * (L⁻¹)^5 / √(1/32 : ℝ))) atTop (𝓝 0) := by
      simpa using (((hinv.pow 5).const_mul Cv).div_const (√(1/32 : ℝ))).const_mul 4
    filter_upwards [eventually_ge_atTop (1:ℝ),
      h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hρt.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1024)),
      h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1024)),
      h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with L a b c d e
    exact ⟨a, b.le, c.le, d.le, e.le⟩
  have hLt : Tendsto (fun N : ℕ => logScale N) atTop atTop := by
    unfold logScale
    exact Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max N₁ N₂, fun {n} p a hpσ hN ha full hfull κ Δ hκ hΔ hocc hsmall H s hSp hs i t h
    hh hbase0 hsq hmassR => ?_⟩
  obtain ⟨hL1, hLC, hρ1, hρδ, hDv⟩ := hN₂ p.N ((le_max_right _ _).trans hN)
  have hL0 : 0 < logScale p.N := zero_lt_one.trans_le hL1
  have hH : 0 < H := by
    obtain ⟨jj, -, hH1, -⟩ := hSp
    linarith
  have hηpos : 0 < tentEta p := tentEta_pos ha
  have hell : 0 < ell p H := ell_pos ha H hH
  set ρ := logScale p.N ^ (-(18/sigma)) with hρdef
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  refine ⟨hρ1, ?_⟩
  have hbase : Set.Icc (t-h) (t+h) ⊆ Set.Icc 0 (H*s) := hbase0.trans Ioo_subset_Icc_self
  have hle : t - h ≤ t + h := by linarith
  let m : Fin n → ℝ → ℝ := fun k u => (1+scaledR a H u i k)^(-3:ℝ)
  let ml : Fin n → ℝ → ℝ := fun k u => if scaledR a H u i k ≤ ρ then m k u else 0
  have hm0 : ∀ k u, 0 ≤ m k u := fun k u =>
    Real.rpow_nonneg (by linarith [scaledR_nonneg a H u i k]) _
  have hml0 : ∀ k u, 0 ≤ ml k u := fun k u => by
    simp only [ml]; split_ifs <;> first | exact hm0 k u | exact le_rfl
  have hcont : ∀ k, ContinuousOn (fun u => scaledR a H u i k) (Set.Icc (t-h) (t+h)) :=
    fun k => (scaledR_continuousOn p a ha H s hH hs i k).mono hbase
  have hmi : ∀ k, IntegrableOn (m k) (Set.Icc (t-h) (t+h)) := fun k =>
    ((continuousOn_const.add (hcont k)).rpow_const (fun u _ => Or.inl (ne_of_gt
      (add_pos_of_pos_of_nonneg one_pos (scaledR_nonneg a H u i k))))).integrableOn_Icc
  have hmli : ∀ k, IntegrableOn (ml k) (Set.Icc (t-h) (t+h)) := by
    intro k
    have hcl : IsClosed (Set.Icc (t-h) (t+h) ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Iic ρ) :=
      (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    refine ((hmi k).indicator hcl.measurableSet).congr_fun (fun u hu => ?_) measurableSet_Icc
    simp only [ml]
    split_ifs with hr
    · rw [Set.indicator_of_mem (show u ∈ _ ∩ _ from ⟨hu, hr⟩)]
    · rw [Set.indicator_of_notMem]
      exact fun hm => hr hm.2
  have hsumF : ∀ f : Fin n → ℝ → ℝ, (∀ k, IntegrableOn (f k) (Set.Icc (t-h) (t+h))) →
      ∑ k ∈ univ.filter (fun j => i ≠ j), ∫ u in (t-h)..(t+h), (h-|t-u|) * f k u =
      ∫ u in (t-h)..(t+h), (h-|t-u|) * ∑ k ∈ univ.filter (fun j => i ≠ j), f k u := by
    intro f hf
    rw [← intervalIntegral.integral_finsetSum]
    · simp only [Finset.mul_sum]
    · intro k _
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 (hf k)).continuousOn_mul
        (by fun_prop)
  -- the full budget
  set δ₀ := negativeLimit p with hδ
  have hδ0 : 0 ≤ δ₀ := by rw [hδ]; exact inv_nonneg.2 hL0.le
  have hfull_budget : ∫ y in Set.Icc (-1:ℝ) 1,
      (1-|y|) * (ell p H * h^2 * prefixFullM p a full H s (t+h*y) i) ≤ δ₀ := by
    have hloc : ell p H * (∫ u, tent t h u * prefixLocalM a H s u i) ≤ tentEta p := by
      rw [tent_integral_base hh.le]
      refine le_of_eq_of_le ?_ hmassR
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      simp only [prefixLocalM, if_pos (hbase hu), localCountM]
    have hb := LongEnd.tent_full_budget C κ Δ hC hκ hΔ p a ha full hfull hocc hsmall hSp hs
      i t h hh.le hsq hloc
    have hb' := hb.trans (hN₁ p.N ((le_max_left _ _).trans hN))
    rw [tent_integral_base hh.le] at hb'
    refine le_of_eq_of_le ?_ hb'
    set F : ℝ → ℝ := fun u => (h-|t-u|) * prefixFullM p a full H s u i with hF
    have e : ∀ y, (1-|y|) * (ell p H * h^2 * prefixFullM p a full H s (t+h*y) i) =
        ell p H * h * F (t+h*y) := by
      intro y
      have e : |t - (t + h*y)| = h * |y| := by
        rw [show t - (t + h*y) = -(h*y) by ring, abs_neg, abs_mul, abs_of_pos hh]
      simp only [F, e]; ring
    simp only [e]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul F hh.ne' t,
      smul_eq_mul, show t + h * (-1) = t - h by ring, show t + h * 1 = t + h by ring]
    field_simp
  -- labels
  set A := ell p H * h^2 / tentEta p with hA
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hell.le (sq_nonneg _)) hηpos.le
  have hAh : A / h^2 = ell p H / tentEta p := by rw [hA]; field_simp
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ → ENNReal, ∀ k y, w k y = if k = i then 0 else
      ENNReal.ofReal (A * (1-|y|) * (1+scaledR a H (t+h*y) i k)^(-3:ℝ)) := ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ f : Fin n → ℝ → ℝ, (∀ k u, 0 ≤ f k u) →
      (∀ k, IntegrableOn (f k) (Set.Icc (t-h) (t+h))) →
      (∑ k, if k = i then 0 else ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*f k (t+h*y))) =
      ENNReal.ofReal (ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) *
        ∑ k ∈ univ.filter (fun j => i ≠ j), f k u) := by
    intro f hf0 hf
    have hnn : ∀ k, 0 ≤ ∫ u in (t-h)..(t+h), (h-|t-u|) * f k u := by
      intro k
      refine intervalIntegral.integral_nonneg hle (fun u hu => mul_nonneg ?_ (hf0 k u))
      have : |t-u| ≤ h := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      linarith
    have h1 : (∑ k, if k = i then 0 else ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*f k (t+h*y))) =
        ∑ k ∈ univ.filter (fun j => i ≠ j),
          ENNReal.ofReal (ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) * f k u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k = i
      · subst hk; simp
      · rw [if_neg hk, if_pos (Ne.symm hk), tent_lintegral hh hA0 (f k) (hf k) (hf0 k), hAh]
    rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg (div_nonneg hell.le hηpos.le) (hnn k)), ← Finset.mul_sum, hsumF f hf]
  have hwint : ∀ k, ∫⁻ y, w k y = if k = i then 0 else
      ∫⁻ y, ENNReal.ofReal (A*(1-|y|)*m k (t+h*y)) := by
    intro k
    by_cases hk : k = i
    · simp [hw, hk]
    · simp only [hw, if_neg hk, m]
  have hmass : ∑ k, ∫⁻ y, w k y ≤ 1 := by
    simp only [hwint]
    rw [hsum m hm0 hmi]
    apply ENNReal.ofReal_le_one.2
    rw [div_mul_eq_mul_div, div_le_one hηpos]
    exact hmassR
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n), ∀ k, k ∈ G ↔
      (k ≠ i ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, scaledR a H (t+h*y) i k ≤ 1/4) :=
    ⟨univ.filter (fun k => k ≠ i ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, scaledR a H (t+h*y) i k ≤ 1/4),
      fun k => by simp⟩
  have hsm : ρ + CF * δ₀ ≤ 1/8 := by
    have : ρ + CF * δ₀ ≤ 1/1024 := hρδ
    linarith
  have hmain := (htent p a hpσ ha full hfull H s t h hSp hs hh hbase0 i δ₀ (tentEta p) (1/32) ρ
    hδ0 hηpos (by norm_num) hρpos hLC hsm hfull_budget w hw hmass G hG).1
  have hlow : (∑ k, ∫⁻ y, ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator (w k) y) =
      ENNReal.ofReal (ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) *
        ∑ k ∈ univ.filter (fun j => i ≠ j), ml k u) := by
    rw [← hsum ml hml0 hmli]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k = i
    · have : w k = fun _ => 0 := funext fun y => by rw [hw, if_pos hk]
      rw [ite_eq_left hk, this]; simp
    · rw [if_neg hk]
      refine lintegral_congr (fun y => ?_)
      simp only [Set.indicator_apply, Set.mem_setOf_eq, ml]
      split_ifs with hr
      · rw [hw, if_neg hk]
      · simp
  have hbound : (∑ k, ∫⁻ y, ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator (w k) y) ≤
      ENNReal.ofReal (1/4) := by
    refine hmain.trans ?_
    have h1 : ∑ k ∈ Gᶜ, ∫⁻ y, w k y ≤ 1 :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hmass
    have h128 : 128 * (ρ + CF * δ₀) ≤ 1/8 := by
      have : ρ + CF * δ₀ ≤ 1/1024 := hρδ
      linarith
    have hρr : ρ ^ (sigma/2) = (logScale p.N)⁻¹ ^ 9 := by
      rw [hρdef, ← Real.rpow_mul hL0.le, show -(18/sigma) * (sigma/2) = -((9:ℕ):ℝ) by
        push_cast; field_simp; ring, Real.rpow_neg hL0.le, Real.rpow_natCast, inv_pow]
    have hηr : √(tentEta p) = (logScale p.N)⁻¹ ^ 4 := by
      have : tentEta p = ((logScale p.N)⁻¹ ^ 4) ^ 2 := by
        unfold tentEta
        rw [Real.rpow_neg hL0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← pow_mul, inv_pow]
      rw [this, Real.sqrt_sq (by positivity)]
    have hD : 4 * (Cv * ρ ^ (sigma/2) / √(1/32 * tentEta p)) + 2 * (1/32) ≤ 1/8 := by
      have e : Cv * ρ ^ (sigma/2) / √(1/32 * tentEta p) =
          Cv * ((logScale p.N)⁻¹)^5 / √(1/32 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/32), hηr, hρr]
        have : (logScale p.N)⁻¹ ≠ 0 := (inv_pos.2 hL0).ne'
        field_simp
      rw [e]; linarith
    calc _ ≤ ENNReal.ofReal (1/8) * 1 + ENNReal.ofReal (1/8) := by
          refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal h128) h1) ?_
          split_ifs
          · exact ENNReal.ofReal_le_ofReal hD
          · exact bot_le
      _ = ENNReal.ofReal (1/4) := by
          rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  rw [hlow, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ hηpos] at hbound
  change ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
    ∑ k ∈ univ.filter (fun j => i ≠ j), ml k u) ≤ tentEta p / 4
  linarith

/-- `sel:local`: on every tent with `ℓh² ≤ η = L^{-8}` inside the window whose row
`L_i = Σ (1+r)^{-1}` has mass at most `η`, the part of the row below `ρ = L^{-18/σ}` has mass at
most `η/2`. No excursion hypothesis. -/
theorem tent_rows_local (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (C : ℝ)
    (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → N₀ ≤ p.N →
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full C κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    ∀ H s : ℝ, speedScale p H → s ∈ Set.Icc 0 p.T →
    ∀ (i : Fin n) (t h : ℝ), 0 < h → Set.Icc (t-h) (t+h) ⊆ Set.Icc 0 (H*s) →
    ell p H * h^2 ≤ tentEta p →
    ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j), (1+scaledR a H u i j)^(-1:ℝ)) ≤ tentEta p →
    ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j),
        (if scaledR a H u i j < logScale p.N ^ (-(18/sigma))
          then (1+scaledR a H u i j)^(-1:ℝ) else 0)) ≤ tentEta p / 2 := by
  obtain ⟨N₀, hcore⟩ := tent_rows_interior sigma hσ hσ' C hC
  refine ⟨N₀, fun {n} p a hpσ hN ha full hfull κ Δ hκ hΔ hocc hsmall H s hSp hs i t h
    hh hbase hsq hmassR => ?_⟩
  have hH : 0 < H := by
    obtain ⟨jj, -, hH1, -⟩ := hSp
    linarith
  have hell : 0 < ell p H := ell_pos ha H hH
  have hle : t - h ≤ t + h := by linarith
  set ρ := logScale p.N ^ (-(18/sigma)) with hρdef
  set S := univ.filter (fun j : Fin n => i ≠ j) with hS
  set I := Set.Icc (t-h) (t+h) with hI
  have hr0 : ∀ u j, 0 ≤ scaledR a H u i j := fun u j => scaledR_nonneg a H u i j
  have hcont : ∀ k, ContinuousOn (fun u => scaledR a H u i k) I :=
    fun k => (scaledR_continuousOn p a ha H s hH hs i k).mono hbase
  have hpw : ∀ (e : ℝ) k, ContinuousOn (fun u => (1+scaledR a H u i k)^e) I := fun e k =>
    (continuousOn_const.add (hcont k)).rpow_const (fun u _ => Or.inl (ne_of_gt
      (add_pos_of_pos_of_nonneg one_pos (hr0 u k))))
  let M : ℝ → ℝ := fun u => ∑ j ∈ S, (1+scaledR a H u i j)^(-3:ℝ)
  let R : ℝ → ℝ := fun u => ∑ j ∈ S, (1+scaledR a H u i j)^(-1:ℝ)
  let Rl : ℝ → ℝ := fun u => ∑ j ∈ S,
    (if scaledR a H u i j < ρ then (1+scaledR a H u i j)^(-1:ℝ) else 0)
  have hMR : ∀ u, M u ≤ R u := fun u => Finset.sum_le_sum (fun j _ =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [hr0 u j]) (by norm_num))
  have hM0 : ∀ u, 0 ≤ M u := fun u => Finset.sum_nonneg (fun j _ =>
    Real.rpow_nonneg (by linarith [hr0 u j]) _)
  have hRl0 : ∀ u, 0 ≤ Rl u := fun u => Finset.sum_nonneg (fun j _ => by
    split_ifs
    · exact Real.rpow_nonneg (by linarith [hr0 u j]) _
    · exact le_rfl)
  have hMi : IntegrableOn M I :=
    integrable_finsetSum _ (fun k _ => (hpw (-3) k).integrableOn_Icc)
  have hRi : IntegrableOn R I :=
    integrable_finsetSum _ (fun k _ => (hpw (-1) k).integrableOn_Icc)
  have hRli : IntegrableOn Rl I := by
    refine integrable_finsetSum _ (fun k _ => ?_)
    have hm : MeasurableSet (I ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Iio ρ) := by
      have hcl : IsClosed (I ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Ici ρ) :=
        (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have e : I ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Iio ρ =
          I \ (I ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Ici ρ) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_diff, Set.mem_Ici]
        constructor
        · exact fun hu => ⟨hu.1, fun h' => (not_le.2 hu.2) h'.2⟩
        · exact fun hu => ⟨hu.1, lt_of_not_ge (fun h' => hu.2 ⟨hu.1, h'⟩)⟩
      rw [e]
      exact measurableSet_Icc.diff hcl.measurableSet
    refine (IntegrableOn.indicator (hpw (-1) k).integrableOn_Icc hm).congr_fun
      (fun u hu => ?_) measurableSet_Icc
    split_ifs with hr
    · rw [Set.indicator_of_mem (show u ∈ _ ∩ _ from ⟨hu, hr⟩)]
    · rw [Set.indicator_of_notMem]
      exact fun hm => hr hm.2
  have hint : ∀ (f : ℝ → ℝ), IntegrableOn f I → ∀ h' : ℝ,
      IntegrableOn (fun u => max 0 (h'-|t-u|) * f u) I := by
    intro f hf h'
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hf).continuousOn_mul (by fun_prop)))
  have hbaseI : ∀ (f : ℝ → ℝ) (h' : ℝ), 0 ≤ h' → h' ≤ h →
      ∫ u in (t-h')..(t+h'), (h'-|t-u|) * f u = ∫ u in I, max 0 (h'-|t-u|) * f u := by
    intro f h' h0 h1
    have hle' : t - h' ≤ t + h' := by linarith
    rw [intervalIntegral.integral_of_le hle', ← integral_Icc_eq_integral_Ioc]
    have e1 : ∫ u in Set.Icc (t-h') (t+h'), (h'-|t-u|) * f u =
        ∫ u in Set.Icc (t-h') (t+h'), max 0 (h'-|t-u|) * f u := by
      refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
      have : |t-u| ≤ h' := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp only [max_eq_right (show 0 ≤ h'-|t-u| by linarith)]
    rw [e1]
    symm
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc
      (Set.Icc_subset_Icc (by linarith) (by linarith))
    intro u hu
    have : h' < |t-u| := by
      by_contra hc
      have := abs_le.1 (not_lt.1 hc)
      exact hu.2 ⟨by linarith [this.2], by linarith [this.1]⟩
    rw [max_eq_left (by linarith), zero_mul]
  -- the shrunken tents
  have key : ∀ h' : ℝ, 0 < h' → h' < h →
      ell p H * (∫ u in I, max 0 (h'-|t-u|) * Rl u) ≤ tentEta p / 2 := by
    intro h' h0 h1
    have hint0 : Set.Icc (t-h') (t+h') ⊆ Set.Ioo 0 (H*s) := by
      have e1 := (hbase (show t - h ∈ I from ⟨le_rfl, hle⟩)).1
      have e2 := (hbase (show t + h ∈ I from ⟨hle, le_rfl⟩)).2
      exact fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsq' : ell p H * h'^2 ≤ tentEta p :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1.le 2) hell.le).trans hsq
    have hM' : ell p H * (∫ u in (t-h')..(t+h'), (h'-|t-u|) * M u) ≤ tentEta p := by
      refine (mul_le_mul_of_nonneg_left ?_ hell.le).trans hmassR
      rw [hbaseI M h' h0.le h1.le, hbaseI R h hh.le le_rfl]
      refine setIntegral_mono (hint M hMi h') (hint R hRi h) (fun u => ?_)
      exact mul_le_mul (max_le_max le_rfl (by linarith)) (hMR u) (hM0 u) (le_max_left _ _)
    obtain ⟨hρ1, hc⟩ := hcore p a hpσ hN ha full hfull κ Δ hκ hΔ hocc hsmall H s hSp hs i t h'
      h0 hint0 hsq' hM'
    let Ml : ℝ → ℝ := fun u => ∑ j ∈ S,
      (if scaledR a H u i j ≤ ρ then (1+scaledR a H u i j)^(-3:ℝ) else 0)
    have hRlMl : ∀ u, Rl u ≤ 2 * Ml u := by
      intro u
      simp only [Rl, Ml, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hr : scaledR a H u i j < ρ
      · rw [if_pos hr, if_pos hr.le]
        have hx : 0 < 1 + scaledR a H u i j := by linarith [hr0 u j]
        have hx2 : (1 + scaledR a H u i j)^2 ≤ 2 := by
          have : scaledR a H u i j ≤ 1/1024 := hr.le.trans hρ1
          nlinarith [hr0 u j]
        have e : (1 + scaledR a H u i j)^(-1:ℝ) =
            (1 + scaledR a H u i j)^2 * (1 + scaledR a H u i j)^(-3:ℝ) := by
          rw [← Real.rpow_natCast (1 + scaledR a H u i j) 2, ← Real.rpow_add hx]
          norm_num
        rw [e]
        exact mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx.le _)
      · rw [if_neg hr]
        split_ifs
        · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hr0 u j]) _)
        · norm_num
    have hMli : IntegrableOn Ml I := by
      refine integrable_finsetSum _ (fun k _ => ?_)
      have hcl : IsClosed (I ∩ (fun u => scaledR a H u i k) ⁻¹' Set.Iic ρ) :=
        (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      refine (IntegrableOn.indicator (hpw (-3) k).integrableOn_Icc hcl.measurableSet).congr_fun
        (fun u hu => ?_) measurableSet_Icc
      split_ifs with hr
      · rw [Set.indicator_of_mem (show u ∈ _ ∩ _ from ⟨hu, hr⟩)]
      · rw [Set.indicator_of_notMem]
        exact fun hm => hr hm.2
    change ell p H * (∫ u in (t-h')..(t+h'), (h'-|t-u|) * Ml u) ≤ tentEta p / 4 at hc
    rw [hbaseI Ml h' h0.le h1.le] at hc
    have h2 : ∫ u in I, max 0 (h'-|t-u|) * Rl u ≤ 2 * ∫ u in I, max 0 (h'-|t-u|) * Ml u := by
      rw [← integral_const_mul]
      refine setIntegral_mono (hint Rl hRli h') ((hint Ml hMli h').const_mul 2) (fun u => ?_)
      have := mul_le_mul_of_nonneg_left (hRlMl u) (le_max_left 0 (h'-|t-u|))
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hell.le
    linarith
  -- pass to the limit
  change ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) * Rl u) ≤ tentEta p / 2
  rw [hbaseI Rl h hh.le le_rfl]
  set K := ∫ u in I, Rl u with hK
  have hK0 : 0 ≤ K := integral_nonneg hRl0
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set d := min (h/2) (ε / (ell p H * K + 1)) with hd
  have hden : 0 < ell p H * K + 1 := by positivity
  have hd0 : 0 < d := lt_min (by linarith) (div_pos hε hden)
  have hdh : d ≤ h/2 := min_le_left _ _
  have h1 := key (h - d) (by linarith) (by linarith)
  have h2 : ∫ u in I, max 0 (h-|t-u|) * Rl u ≤
      (∫ u in I, max 0 (h-d-|t-u|) * Rl u) + d * K := by
    rw [hK, ← integral_const_mul, ← integral_add (hint Rl hRli (h-d)) (hRli.const_mul d)]
    refine setIntegral_mono (hint Rl hRli h) ((hint Rl hRli (h-d)).add (hRli.const_mul d))
      (fun u => ?_)
    have h3 : max 0 (h-|t-u|) ≤ max 0 (h-d-|t-u|) + d :=
      max_le (add_nonneg (le_max_left _ _) hd0.le)
        (by linarith [le_max_right 0 (h-d-|t-u|)])
    have := mul_le_mul_of_nonneg_right h3 (hRl0 u)
    rw [add_mul] at this
    exact this
  have h4 : ell p H * (d * K) ≤ ε := by
    have h5 : d * (ell p H * K + 1) ≤ ε := (le_div_iff₀ hden).1 (min_le_right _ _)
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h2 hell.le
  rw [mul_add] at h6
  linarith

end RepulsiveChaos
