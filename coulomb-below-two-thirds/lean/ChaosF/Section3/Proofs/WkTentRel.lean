module

public import ChaosF.Section3.Proofs.WkData
public import RepulsiveChaos.Long.SelLocal

/-! # Part F, `sel:local` in relative form (prefix `wk_`)

On a tent with `ℓh² ≤ η` whose row `M = Σ (1+r)^{-3}` has tent mass at most `η`, and which is saturated (`ℓh² = η` or the mass equals `η`),
the part of the row within `ρ = L^{-18/σ}` is at most `1/100` of the row.  Application of `tent_chord` of Part D. -/

@[expose] public section

namespace ChaosF.Proofs

open RepulsiveChaos MeasureTheory Set Finset Filter Topology
open scoped ENNReal
open Classical

variable [ProfileFamily]

theorem wk_tent_rel (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → N₀ ≤ p.N →
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full C κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    ∀ H s : ℝ, speedScale p H → s ∈ Set.Icc 0 p.T →
    ∀ (i : Fin n) (t h : ℝ), 0 < h → Set.Icc (t-h) (t+h) ⊆ Set.Ioo 0 (H*s) →
    ell p H * h^2 ≤ tentEta p →
    ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j), (1+scaledR a H u i j)^(-3:ℝ)) ≤ tentEta p →
    (ell p H * h^2 = tentEta p ∨ ell p H * (∫ u in (t-h)..(t+h), (h-|t-u|) *
      ∑ j ∈ univ.filter (fun j => i ≠ j), (1+scaledR a H u i j)^(-3:ℝ)) = tentEta p) →
    (∫ u in (t-h)..(t+h), (h-|t-u|) * ∑ j ∈ univ.filter (fun j => i ≠ j),
        (if scaledR a H u i j ≤ RepulsiveChaos.logScale p.N ^ (-(18/sigma)) then (1+scaledR a H u i j)^(-3:ℝ) else 0)) ≤
      (1/100) * ∫ u in (t-h)..(t+h), (h-|t-u|) *
        ∑ j ∈ univ.filter (fun j => i ≠ j), (1+scaledR a H u i j)^(-3:ℝ) := by
  obtain ⟨Cr, CF, Cv, hCr, hCF, hCv, htent⟩ := tent_chord sigma hσ hσ'
  obtain ⟨N₁, hN₁⟩ := LongEnd.eta_occupation_small (3 * C) (by positivity)
  have hsα : 0 < √(1/2000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hinv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hρt : Tendsto (fun L : ℝ => L ^ (-(18/sigma))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Cr * L⁻¹ ≤ 1/2 ∧
      L ^ (-(18/sigma)) + CF * L⁻¹ ≤ 1/200000 ∧
      4 * (Cv * (L⁻¹)^5 / √(1/2000 : ℝ)) ≤ 1/1000 := by
    have h1 : Tendsto (fun L : ℝ => Cr * L⁻¹) atTop (𝓝 0) := by simpa using hinv.const_mul Cr
    have h2 : Tendsto (fun L : ℝ => L ^ (-(18/sigma)) + CF * L⁻¹) atTop (𝓝 0) := by
      simpa using hρt.add (hinv.const_mul CF)
    have h3 : Tendsto (fun L : ℝ => 4 * (Cv * (L⁻¹)^5 / √(1/2000 : ℝ))) atTop (𝓝 0) := by
      simpa using (((hinv.pow 5).const_mul Cv).div_const (√(1/2000 : ℝ))).const_mul 4
    filter_upwards [eventually_ge_atTop (1:ℝ),
      h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200000)),
      h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))] with L a b c d
    exact ⟨a, b.le, c.le, d.le⟩
  have hLt : Tendsto (fun N : ℕ => RepulsiveChaos.logScale N) atTop atTop := by
    unfold RepulsiveChaos.logScale
    exact Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max N₁ N₂, fun {n} p a hpσ hN ha full hfull κ Δ hκ hΔ hocc hsmall H s hSp hs i t h
    hh hbase0 hsq hmassR hsat => ?_⟩
  obtain ⟨hL1, hLC, hρδ, hDv⟩ := hN₂ p.N ((le_max_right _ _).trans hN)
  have hL0 : 0 < RepulsiveChaos.logScale p.N := zero_lt_one.trans_le hL1
  have hH : 0 < H := by
    obtain ⟨jj, -, hH1, -⟩ := hSp
    linarith
  have hηpos : 0 < tentEta p := tentEta_pos ha
  have hell : 0 < ell p H := ell_pos ha H hH
  set ρ := RepulsiveChaos.logScale p.N ^ (-(18/sigma)) with hρdef
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hL0 _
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
  set δ₀ := negativeLimit p with hδ
  have hδ0 : 0 ≤ δ₀ := by rw [hδ]; exact inv_nonneg.2 hL0.le
  have hδL : δ₀ = (RepulsiveChaos.logScale p.N)⁻¹ := rfl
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
  set T₀ := ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) *
    ∑ k ∈ univ.filter (fun j => i ≠ j), m k u with hT₀
  set T₁ := ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) *
    ∑ k ∈ univ.filter (fun j => i ≠ j), ml k u with hT₁
  have hW : ∑ k, ∫⁻ y, w k y = ENNReal.ofReal T₀ := by
    simp only [hwint]
    exact hsum m hm0 hmi
  have hT₀0 : 0 ≤ T₀ := by
    refine mul_nonneg (div_nonneg hell.le hηpos.le) (intervalIntegral.integral_nonneg hle (fun u hu => ?_))
    have : |t-u| ≤ h := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun k _ => hm0 k u))
  have hT₀1 : T₀ ≤ 1 := by
    rw [hT₀, div_mul_eq_mul_div, div_le_one hηpos]
    exact hmassR
  have hmass : ∑ k, ∫⁻ y, w k y ≤ 1 := by
    rw [hW]; exact ENNReal.ofReal_le_one.2 hT₀1
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n), ∀ k, k ∈ G ↔
      (k ≠ i ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, scaledR a H (t+h*y) i k ≤ 1/4) :=
    ⟨univ.filter (fun k => k ≠ i ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, scaledR a H (t+h*y) i k ≤ 1/4),
      fun k => by simp⟩
  have hsm : ρ + CF * δ₀ ≤ 1/8 := by
    rw [hδL]
    linarith
  obtain ⟨hmain, hGmass⟩ := htent p a hpσ ha full hfull H s t h hSp hs hh hbase0 i δ₀ (tentEta p) (1/2000) ρ
    hδ0 hηpos (by norm_num) hρpos (by rw [hδL]; exact hLC) hsm hfull_budget w hw hmass G hG
  have hlow : (∑ k, ∫⁻ y, ({y | scaledR a H (t+h*y) i k ≤ ρ}).indicator (w k) y) =
      ENNReal.ofReal T₁ := by
    rw [hT₁, ← hsum ml hml0 hmli]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k = i
    · have : w k = fun _ => 0 := funext fun y => by rw [hw, if_pos hk]
      rw [if_pos hk, this]; simp
    · rw [if_neg hk]
      refine lintegral_congr (fun y => ?_)
      simp only [Set.indicator_apply, Set.mem_setOf_eq, ml]
      split_ifs with hr
      · rw [hw, if_neg hk]
      · simp
  have h128 : 128 * (ρ + CF * δ₀) ≤ 1/1000 := by
    rw [hδL]
    linarith
  set e := 4 * (Cv * ρ ^ (sigma/2) / √(1/2000 * tentEta p)) + 2 * (1/2000) with he
  have he0 : 0 ≤ e := by positivity
  have heS : e ≤ 1/500 := by
    have hρr : ρ ^ (sigma/2) = (RepulsiveChaos.logScale p.N)⁻¹ ^ 9 := by
      rw [hρdef, ← Real.rpow_mul hL0.le, show -(18/sigma) * (sigma/2) = -((9:ℕ):ℝ) by
        push_cast; field_simp; ring, Real.rpow_neg hL0.le, Real.rpow_natCast, inv_pow]
    have hηr : √(tentEta p) = (RepulsiveChaos.logScale p.N)⁻¹ ^ 4 := by
      have : tentEta p = ((RepulsiveChaos.logScale p.N)⁻¹ ^ 4) ^ 2 := by
        unfold tentEta
        rw [Real.rpow_neg hL0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ← pow_mul, inv_pow]
      rw [this, Real.sqrt_sq (by positivity)]
    have e' : Cv * ρ ^ (sigma/2) / √(1/2000 * tentEta p) =
        Cv * ((RepulsiveChaos.logScale p.N)⁻¹)^5 / √(1/2000 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2000), hηr, hρr]
      have : (RepulsiveChaos.logScale p.N)⁻¹ ≠ 0 := (inv_pos.2 hL0).ne'
      field_simp
    rw [he, e']; linarith
  -- the relative bound
  have hcompl : ∑ k ∈ Gᶜ, ∫⁻ y, w k y ≤ ENNReal.ofReal T₀ := by
    rw [← hW]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hGlow : G.Nonempty → A / 4 ≤ T₀ := by
    rintro ⟨k, hk⟩
    have h1 := (hGmass k hk).trans (Finset.single_le_sum (f := fun k => ∫⁻ y, w k y) (fun _ _ => bot_le) (Finset.mem_univ k))
    rw [hW] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hT₀0).1 h1
  have hfin : T₁ ≤ 1/100 * T₀ := by
    have hcases : G.Nonempty → e ≤ (1/120) * T₀ := by
      intro hne
      rcases hsat with hA1 | hM
      · have hA' : A = 1 := by rw [hA, hA1, div_self hηpos.ne']
        have := hGlow hne
        rw [hA'] at this
        linarith
      · have : T₀ = 1 := by
          change ell p H / tentEta p * ∫ u in (t-h)..(t+h), (h-|t-u|) *
            ∑ k ∈ univ.filter (fun j => i ≠ j), m k u = 1
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq hηpos.ne']
          exact hM
        linarith
    have hstep : ENNReal.ofReal T₁ ≤ ENNReal.ofReal (1/100 * T₀) := by
      rw [← hlow]
      refine hmain.trans ?_
      have hfirst : ENNReal.ofReal (128*(ρ + CF*δ₀)) * (∑ k ∈ Gᶜ, ∫⁻ y, w k y) ≤ ENNReal.ofReal (1/1000 * T₀) := by
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h128) hcompl).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
      have hsecond : (if G.Nonempty then ENNReal.ofReal e else 0) ≤ ENNReal.ofReal (1/120 * T₀) := by
        split_ifs with hne
        · exact ENNReal.ofReal_le_ofReal (hcases hne)
        · exact bot_le
      refine (add_le_add hfirst hsecond).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hT₀0) (mul_nonneg (by norm_num) hT₀0)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hT₀0)).1 hstep
  have hpos : 0 < ell p H / tentEta p := div_pos hell hηpos
  rw [hT₁, hT₀, mul_left_comm] at hfin
  exact le_of_mul_le_mul_left hfin hpos

end ChaosF.Proofs
