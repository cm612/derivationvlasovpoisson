module

public import CoulombCutoff.Long.S4Pair.ShortAverageFinalDefs
public import CoulombCutoff.Long.S4Pair.ShortAverageTube
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodInputs
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodScales
public import CoulombCutoff.Long.S4Pair.SecondMomentLeafAux2
public import CoulombCutoff.Long.S5Paths.Exponents

/-!
# rev3 §4.7, one block of medium pairs: `ShortAvgBlockStatement` (node B.4.14)

Proves `ShortAvgBlockStatement` by instantiating `shortAvg_actual_medium_block` on the
block `[a, a + h]` with `J = 2h`, `D = 10 L^{11/10}`, `R = 5 L^{-20}`, `Cv = 512`
(the lemma's `Cv = 4` times the factor `128` from `(4Λ)(32Cv/(Nr))`), and `σ₀ = c/2` from
`shortAvg_good_scales`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The phase norm is at most the phase distance. -/
theorem shortAvg_block_phase_norm_le (z z' : Phase) : ‖z - z'‖ ≤ phaseDist z z' := by
  unfold phaseDist
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact max_le (by linarith [norm_nonneg (z.2 - z'.2)]) (by linarith [norm_nonneg (z.1 - z'.1)])

/-- `η ≤ L^{-8}` since `QExp β = 21(1-β) ≥ 8` on `β ≤ 14/25`. -/
theorem shortAvg_block_eta_le {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ}
    (hN : 1 ≤ N) : etaScale β N ≤ lScale N ^ (-(8 : ℝ)) := by
  rw [etaScale_eq β (by omega)]
  refine Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN) ?_
  unfold QExp
  linarith [hβ.2]

/-- `m ≤ L^{-13}` since `eExp ≥ 14`. -/
theorem shortAvg_block_m_le {β κ : ℝ} (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    mLong β κ N ≤ lScale N ^ (-(13 : ℝ)) := by
  unfold mLong
  refine Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN) ?_
  unfold eExp
  linarith [smla2_eZero_ge β]

set_option maxHeartbeats 1000000 in
theorem shortAvg_block : ShortAvgBlockStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP
  obtain ⟨_G, _R0, Lip, _hG, _hR0, _hLip0, hcons⟩ := shortAvgVp_consts hP
  obtain ⟨cB, α, hCB⟩ :=
    vp_bounds_long ω hP.ω_mem (T + 1) (by linarith [hP.T_pos]) W n fin hP.datum
  obtain ⟨cG, hcG, hGS⟩ := shortAvg_good_scales hP.β_mem hP.κ_mem
  refine ⟨cG / 2, half_pos hcG, ?_⟩
  intro Cs hCs
  refine ⟨10, 5, 512, by norm_num, by norm_num, by norm_num, ?_⟩
  intro CM σ' hCM hσ'
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = max Lip 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC_def]; exact le_max_right _ _
  have hLipC : Lip ≤ C := by rw [hC_def]; exact le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = |cB| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA_def]; exact abs_nonneg _
  have hcBA : ∀ x : ℝ, x ≤ cB → x ≤ A := fun x hx => hx.trans (hA_def ▸ le_abs_self cB)
  obtain ⟨D0, hD0_def⟩ : ∃ D0 : ℝ, D0 = max Cs 1 := ⟨_, rfl⟩
  have hD01 : 1 ≤ D0 := by rw [hD0_def]; exact le_max_right _ _
  have hCsD0 : Cs ≤ D0 := by rw [hD0_def]; exact le_max_left _ _
  have hD00 : 0 ≤ D0 := by linarith
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = 2 * (1 + 2 * C) * C * D0 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_def⟩ : ∃ K₁ : ℝ, K₁ = 4 * (1 + 2 * C) * C * D0 := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃_def⟩ : ∃ K₃ : ℝ, K₃ = 4 * C * D0 + 4 + 4 * A := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ_def]; exact mul_nonneg (mul_nonneg (by linarith) hC0) hD00
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁_def]; exact mul_nonneg (mul_nonneg (by linarith) hC0) hD00
  have hK₃0 : 0 ≤ K₃ := by
    rw [hK₃_def]; have := mul_nonneg hC0 hD00; linarith
  -- eventual scale facts
  have E1 := hGS hσ' hCM hQ0
  have E2 := shortAvg_absorb_small_power (show (0 : ℝ) < 3 by norm_num) (2 * K₃)
  have E3 := shortAvg_absorb_small_power (show (0 : ℝ) < 1 by norm_num) K₁
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (E1.and (E2.and E3))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨E1N, E2N, E3N⟩ := hN₀ N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  intro Cb' cc c₁ σ q M h m Z₀ ts hts hclose Λ hΛ a ha H hH k _hk i j
  have E1a : m ^ 2 * M ≤ cutoffScale β N := E1N.1
  have E1b : m * M ≤ lScale N ^ (-(5 : ℝ)) := E1N.2.1
  have E1c : Q * m * etaScale β N ≤ cutoffScale β N := E1N.2.2
  have E2N' : 2 * K₃ * lScale N ^ (-(3 : ℝ)) ≤ 1 := E2N
  have E3N' : K₁ * lScale N ^ (-(1 : ℝ)) ≤ 1 := E3N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  have hη0 : 0 < etaScale β N := by
    unfold etaScale
    exact Real.rpow_pos_of_pos (mul_pos hN0 (capAux_cutoffScale_pos β hN1)) _
  have hη_le : etaScale β N ≤ lScale N ^ (-(8 : ℝ)) := shortAvg_block_eta_le hP.β_mem hN1
  have hm0 : 0 < m := capAux_mLong_pos β κ hN1
  have hmh : m ≤ h := shortAvg_block_m_le hP.κ_mem.1.le hN1
  have hh13 : h ≤ lScale N ^ (-(13 : ℝ)) := le_refl _
  have hMnn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hCM (Real.rpow_nonneg hL0.le _))
      (by unfold M1Long; exact Real.rpow_nonneg hL0.le _)
  have hcut_r : cutoffScale β N ≤ shellScaleLong β N k := by
    unfold shellScaleLong
    exact le_mul_of_one_le_left (capAux_cutoffScale_pos β hN1).le (one_le_pow₀ (by norm_num))
  have hr0 : 0 < shellScaleLong β N k := shellScaleLong_pos β hN1 k
  have hX : lScale N ^ (-(8 : ℝ)) = lScale N ^ (-(5 : ℝ)) * lScale N ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hY : lScale N ^ (-(13 : ℝ)) = lScale N ^ (-(5 : ℝ)) * lScale N ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hZ : lScale N ^ (-(8 : ℝ)) * lScale N ^ (-(13 : ℝ))
      = lScale N ^ (-(1 : ℝ)) * lScale N ^ (-(20 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
  have h8_3 : lScale N ^ (-(8 : ℝ)) ≤ lScale N ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h13_8 : lScale N ^ (-(13 : ℝ)) ≤ lScale N ^ (-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h13_1 : lScale N ^ (-(13 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h20_1 : lScale N ^ (-(20 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h11_1 : 1 ≤ lScale N ^ (11 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hX0 : 0 < lScale N ^ (-(5 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hY0 : 0 ≤ lScale N ^ (-(3 : ℝ)) := (Real.rpow_pos_of_pos hL0 _).le
  have hP0 : 0 ≤ lScale N ^ (-(8 : ℝ)) := (Real.rpow_pos_of_pos hL0 _).le
  have h20_0 : 0 ≤ lScale N ^ (-(20 : ℝ)) := (Real.rpow_pos_of_pos hL0 _).le
  -- the block constants
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = D0 * etaScale β N := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg hD00 hη0.le
  have hηδ : etaScale β N ≤ C * δ := by
    have h1 : etaScale β N ≤ δ := by rw [hδ]; nlinarith
    nlinarith
  have hCδ : (C * δ) ≤ 4 * (C * δ) := by linarith
  -- main scale inequalities
  have hX2 : 2 * ((1 + 2 * C) * (C * δ)) * m ≤ shellScaleLong β N k := by
    have e1 : 2 * ((1 + 2 * C) * (C * δ)) * m = Q * m * etaScale β N := by
      rw [hδ, hQ_def]; ring
    rw [e1]; linarith
  have hF4 : 4 * (C * δ) + 2 * A * (2 * h) + 2 * (2 * etaScale β N)
      ≤ lScale N ^ (-(5 : ℝ)) / 2 := by
    have hA4 : 0 ≤ 4 * A := by linarith
    have hCD4 : 0 ≤ 4 * C * D0 := by have := mul_nonneg hC0 hD00; linarith
    have s1 : 4 * (C * δ) + 2 * A * (2 * h) + 2 * (2 * etaScale β N)
        ≤ K₃ * lScale N ^ (-(8 : ℝ)) := by
      rw [hδ, hK₃_def]
      nlinarith [mul_le_mul_of_nonneg_left hη_le hCD4,
        mul_le_mul_of_nonneg_left (hh13.trans h13_8) hA4,
        mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 4)]
    have s2 : K₃ * lScale N ^ (-(8 : ℝ)) ≤ lScale N ^ (-(5 : ℝ)) / 2 := by
      rw [hX]
      nlinarith [mul_le_mul_of_nonneg_left E2N' hX0.le]
    linarith
  have hK1h : K₁ * etaScale β N * h ≤ lScale N ^ (-(20 : ℝ)) := by
    have hh0 : 0 ≤ h := by
      have : (0 : ℝ) ≤ lScale N ^ (-(13 : ℝ)) := (Real.rpow_pos_of_pos hL0 _).le
      linarith
    have s1 : K₁ * etaScale β N * h ≤ K₁ * lScale N ^ (-(8 : ℝ)) * lScale N ^ (-(13 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (le_trans hh0 hh13)
      exact mul_le_mul_of_nonneg_left hη_le hK₁0
    have s2 : K₁ * lScale N ^ (-(8 : ℝ)) * lScale N ^ (-(13 : ℝ))
        = (K₁ * lScale N ^ (-(1 : ℝ))) * lScale N ^ (-(20 : ℝ)) := by
      rw [mul_assoc, hZ]; ring
    have s3 : (K₁ * lScale N ^ (-(1 : ℝ))) * lScale N ^ (-(20 : ℝ)) ≤ lScale N ^ (-(20 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right E3N' h20_0
      linarith
    linarith
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hh0 : 0 ≤ h := (Real.rpow_pos_of_pos hL0 _).le
  have hh1 : h ≤ 1 := hh13.trans h13_1
  have hbm : a + h + m ≤ a + 2 * h := by linarith
  have hm1 : m ≤ 1 := hmh.trans hh1
  have hJ : 0 ≤ 2 * h := by linarith
  have hMR : m ^ 2 * M ≤ shellScaleLong β N k := E1a.trans hcut_r
  have hCv4 : (0 : ℝ) < 4 := by norm_num
  have hη_nn : 0 ≤ etaScale β N := hη0.le
  -- the medium-pair claim, for every pair of weights
  have key : ∀ bi vi : ℝ → ℝ, (∀ t ∈ H, 0 ≤ bi t ∧ bi t ≤ m * M ∧ 0 ≤ vi t ∧ vi t ≤ M) →
      (∃ major : ℝ → ℝ≥0∞, Measurable major ∧
        (∀ t ∈ H, ENNReal.ofReal (shortAvgMediumCost q.env.ctx N Λ m
          (shellScaleLong β N k) t (bi t) (vi t) (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j))
            ≤ major t) ∧
        (∫⁻ t in Icc a (a + h), major t) ≤
          ENNReal.ofReal (512 * Λ / N * (shellScaleLong β N k)⁻¹)) ∧
      (∀ t ∈ H, ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
          (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j) →
        (q.Φ a Z₀ i, q.Φ a Z₀ j) ∈ shortAvgTubeRel (shortAvgRefPos q.φ a) (2 * h)
          (10 * lScale N ^ (11 / 10 : ℝ)) (5 * lScale N ^ (-(20 : ℝ)))) := by
    intro bi vi hb
    by_cases hne : ∃ t ∈ H, ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
        (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j)
    · obtain ⟨t₁, ht₁H, ht₁⟩ := hne
      obtain ⟨hr_lt, -, -, -⟩ := ht₁
      -- the block objects
      let z : ℝ → Phase := fun t => q.tl t (q.Φ t Z₀) i
      let z' : ℝ → Phase := fun t => q.tl t (q.Φ t Z₀) j
      let c_l : AvgCtx := { q.env.ctx with f := q.f }
      let H' : Set ℝ := {t | t ∈ H ∧ ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
        (z t) (z' t)}
      let Bf : ℝ → ℝ := fun t => Λ * (‖(z t).2 - (z' t).2‖ / ((N : ℝ) * m *
        (shellScaleLong β N k) ^ 2)) *
          visitTimeR q.env.ctx (3 * shellScaleLong β N k) m t (z t) (z' t)
      let Gxf : ℝ → ℝ := fun t => Λ * ((1 / (shellScaleLong β N k) ^ 2 +
        ‖(z t).2 - (z' t).2‖ / (shellScaleLong β N k) ^ 3) / (N : ℝ)) *
          visitTimeR q.env.ctx (3 * shellScaleLong β N k) m t (z t) (z' t)
      let Gvf : ℝ → ℝ := fun t => Λ * ((1 / (shellScaleLong β N k) ^ 2 +
        m * ‖(z t).2 - (z' t).2‖ / (shellScaleLong β N k) ^ 3) / (N : ℝ)) *
          visitTimeR q.env.ctx (3 * shellScaleLong β N k) m t (z t) (z' t)
      have hclose_l : ∀ v ∈ Icc (0 : ℝ) ts, ∀ k', ‖q.Φ v Z₀ k' - q.φ v 0 (Z₀ k')‖ ≤ δ := by
        intro v hv k'
        calc ‖q.Φ v Z₀ k' - q.φ v 0 (Z₀ k')‖
            ≤ phaseDist (q.Φ v Z₀ k') (q.φ v 0 (Z₀ k')) := shortAvg_block_phase_norm_le _ _
          _ ≤ Cs * etaScale β N := hclose v hv k'
          _ ≤ D0 * etaScale β N := mul_le_mul_of_nonneg_right hCsD0 hη_nn
          _ = δ := hδ.symm
      have hLipL : ∀ v ∈ Icc a (a + 2 * h), ∀ v' : ℝ, v' = ts ∨ v' ∈ Icc a (a + 2 * h) →
          ∀ u u' : Phase, ‖c_l.φ v v' u - c_l.φ v v' u'‖ ≤ C * ‖u - u'‖ := by
        intro v hv v' hv' u u'
        have hvT : v ∈ Icc (-1 : ℝ) (T + 1 + 1) :=
          ⟨by linarith [ha.1, hv.1], by linarith [hv.2, ha.2, hts.2, hh1]⟩
        have hv'T : v' ∈ Icc (-1 : ℝ) (T + 1 + 1) := by
          rcases hv' with hv'e | hv'
          · rw [hv'e]; exact ⟨by linarith [hts.1], by linarith [hts.2]⟩
          · exact ⟨by linarith [hv'.1, ha.1], by linarith [hv'.2, ha.2, hts.2, hh1]⟩
        have hh := (hcons q.f q.φ N q.Kε q.ob q.sol).2.2 v hvT v' hv'T u u'
        exact hh.trans (mul_le_mul_of_nonneg_right hLipC (norm_nonneg _))
      have hfieldL : ∀ s ∈ Icc a (a + 2 * h), ∀ x : Pos, ‖selfField c_l.ω c_l.f s x‖ ≤ A := by
        intro s hs x
        have hsT : s ∈ Icc (-1 : ℝ) (T + 1 + 1) :=
          ⟨by linarith [ha.1, hs.1], by linarith [hs.2, ha.2, hts.2, hh1]⟩
        exact hcBA _ ((hCB q.f q.sol.sol q.sol.init q.φ q.sol.char).field_le s hsT x)
      have hmarks : ∀ t ∈ Icc a (a + h), t ∈ H' →
          (z t).1 = (shortAvgExtended q.Φ q.φ ts Z₀ t i).1 ∧
          (z' t).1 = (shortAvgExtended q.Φ q.φ ts Z₀ t j).1 ∧
          ‖z t - shortAvgExtended q.Φ q.φ ts Z₀ t i‖ ≤ C * δ ∧
          ‖z' t - shortAvgExtended q.Φ q.φ ts Z₀ t j‖ ≤ C * δ ∧
          ‖((z t).2 - (z' t).2) - ((shortAvgExtended q.Φ q.φ ts Z₀ t i).2 -
            (shortAvgExtended q.Φ q.φ ts Z₀ t j).2)‖ ≤ 2 * etaScale β N := by
        intro t _ ht
        obtain ⟨htH, -⟩ := ht
        obtain ⟨htI, htts, hsm⟩ := hH t htH
        have hk := shortAvg_shiftMap_continued_marks q.env q.shift Z₀ i j
          ⟨by linarith [ha.1, htI.1], by linarith [hts.2, htts]⟩ htts hsm
        obtain ⟨m1, m2, m3, m4, m5⟩ := hk
        have hηC : etaScale β N ≤ C * δ := hηδ
        exact ⟨m1, m2, m3.trans hηC, m4.trans hηC, m5⟩
      have hscales : ∀ t ∈ Icc a (a + h), t ∈ H' →
          0 < ‖(z t).2 - (z' t).2‖ ∧ m * M ≤ ‖(z t).2 - (z' t).2‖ ∧
          4 * (C * δ) + 2 * A * (2 * h) + 2 * (2 * etaScale β N) ≤ ‖(z t).2 - (z' t).2‖ / 2 ∧
          3 * shellScaleLong β N k + 2 * ((1 + 2 * C) * (C * δ)) * m +
            2 * ‖(z t).2 - (z' t).2‖ * (2 * h) + 2 * ‖(z t).2 - (z' t).2‖ ≤
            10 * lScale N ^ (11 / 10 : ℝ) := by
        intro t _ ht
        obtain ⟨-, hmt⟩ := ht
        obtain ⟨-, hu11, hu5, -⟩ := hmt
        have hu0 : 0 < ‖(z t).2 - (z' t).2‖ := hX0.trans hu5
        have hu_nn : 0 ≤ ‖(z t).2 - (z' t).2‖ := hu0.le
        refine ⟨hu0, E1b.trans hu5.le, ?_, ?_⟩
        · linarith [hF4]
        · have hh_u : ‖(z t).2 - (z' t).2‖ * h ≤ ‖(z t).2 - (z' t).2‖ :=
            by nlinarith [mul_le_mul_of_nonneg_left hh1 hu_nn]
          nlinarith [hX2, hr_lt, hu11, h20_1, h11_1]
      have hCv' : 3 * shellScaleLong β N k + 2 * ((1 + 2 * C) * (C * δ)) * m ≤
          4 * shellScaleLong β N k := by linarith [hX2]
      have eK : 2 * ((1 + 2 * C) * (C * δ)) * (2 * h) = K₁ * etaScale β N * h := by
        rw [hδ, hK₁_def]; ring
      have hR : 3 * shellScaleLong β N k + 2 * ((1 + 2 * C) * (C * δ)) * m +
          2 * ((1 + 2 * C) * (C * δ)) * (2 * h) ≤ 5 * lScale N ^ (-(20 : ℝ)) := by
        rw [eK]; linarith [hK1h, hX2, hr_lt]
      have hpair : ∀ t ∈ Icc a (a + h), t ∈ H' →
          let v := ‖(z t).2 - (z' t).2‖
          let w := visitTimeR q.env.ctx (3 * shellScaleLong β N k) m t (z t) (z' t)
          0 ≤ Gxf t ∧ 0 ≤ Gvf t ∧ bi t ≤ m * M ∧ vi t ≤ M ∧
            Bf t ≤ Λ * (v / ((N : ℝ) * m * (shellScaleLong β N k) ^ 2)) * w ∧
            Gxf t ≤ Λ * ((1 / (shellScaleLong β N k) ^ 2 + v / (shellScaleLong β N k) ^ 3)
              / (N : ℝ)) * w ∧
            Gvf t ≤ Λ * ((1 / (shellScaleLong β N k) ^ 2 +
              m * v / (shellScaleLong β N k) ^ 3) / (N : ℝ)) * w := by
        intro t _ ht
        intro v w
        obtain ⟨htH, hmt⟩ := ht
        have hb1 := hb t htH
        obtain ⟨-, -, -, hvis⟩ := hmt
        have hw : 0 ≤ w := hvis.le
        have hr3 : 0 ≤ (shellScaleLong β N k) ^ 3 := pow_nonneg hr0.le 3
        have hr2 : 0 ≤ (shellScaleLong β N k) ^ 2 := pow_nonneg hr0.le 2
        have hv0 : 0 ≤ v := norm_nonneg _
        have hGx0 : 0 ≤ (1 / (shellScaleLong β N k) ^ 2 + v / (shellScaleLong β N k) ^ 3)
            / (N : ℝ) := div_nonneg (add_nonneg (by positivity) (div_nonneg hv0 hr3)) hN0.le
        have hGv0 : 0 ≤ (1 / (shellScaleLong β N k) ^ 2 +
            m * v / (shellScaleLong β N k) ^ 3) / (N : ℝ) :=
          div_nonneg (add_nonneg (by positivity) (div_nonneg (mul_nonneg hm0.le hv0) hr3))
            hN0.le
        refine ⟨mul_nonneg (mul_nonneg hΛ hGx0) hw, mul_nonneg (mul_nonneg hΛ hGv0) hw,
          hb1.2.1, hb1.2.2.2, le_rfl, le_rfl, le_rfl⟩
      obtain ⟨major, hmeas, hmaj, hint, htube⟩ :=
        shortAvg_actual_medium_block (K := q.Kε) (c := c_l) (Φ := q.Φ) q.sol.sol q.flow
          q.sol.char hω' (ts := ts) (a := a) (b := a + h) (J := 2 * h) (C := C) (δ := δ)
          (A := A) (ε := 2 * etaScale β N) (Cv := 4) (r := shellScaleLong β N k) (m := m)
          (M := M) (Λ := Λ) (D := 10 * lScale N ^ (11 / 10 : ℝ))
          (R := 5 * lScale N ^ (-(20 : ℝ)))
          hts.1 ha.1 hJ hbm hC1 hδ0 hA0 (by linarith [hη0]) hCv4 hr0 (by omega) hm0 hm1 hMnn hMR hΛ
          Z₀ i j hclose_l hLipL hfieldL z z' H' Bf Gxf Gvf bi vi hmarks hscales hCv' hR hpair
      refine ⟨⟨major, hmeas, ?_, ?_⟩, ?_⟩
      · intro t ht
        have htI : t ∈ Icc a (a + h) := (hH t ht).1
        by_cases hmt : ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
            (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j)
        · have htH' : t ∈ H' := ⟨ht, hmt⟩
          have hmaj_t := hmaj t htI
          rw [Set.indicator_of_mem htH'] at hmaj_t
          calc ENNReal.ofReal (shortAvgMediumCost q.env.ctx N Λ m (shellScaleLong β N k) t
                (bi t) (vi t) (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j))
              ≤ ENNReal.ofReal (Bf t + Gxf t * bi t + Gvf t * vi t) := by
                apply ENNReal.ofReal_le_ofReal
                unfold shortAvgMediumCost
                rw [if_pos hmt]
                refine (min_le_right _ _).trans (le_of_eq ?_)
                simp only [Bf, Gxf, Gvf]
                ring
            _ ≤ major t := hmaj_t
        · rw [shortAvgMediumCost, if_neg hmt]; simp
      · calc (∫⁻ t in Icc a (a + h), major t)
            ≤ ENNReal.ofReal ((4 * Λ) * (32 * 4 / ((N : ℝ) * shellScaleLong β N k))) := hint
          _ = ENNReal.ofReal (512 * Λ / N * (shellScaleLong β N k)⁻¹) := by
              congr 1; ring
      · intro t ht hmt
        have hext : ∀ x : Fin N, shortAvgExtended q.Φ c_l.φ ts Z₀ a x = q.Φ a Z₀ x :=
          fun x => by simp only [shortAvgExtended, if_pos ha.2]
        have htH' : t ∈ H' := ⟨ht, hmt⟩
        have htI : t ∈ Icc a (a + h) := (hH t ht).1
        obtain ⟨-, -, -, hvis⟩ := hmt
        have htube' := htube t htI htH' hvis
        rw [hext i, hext j] at htube'
        exact htube'
    · have hne' : ∀ t ∈ H, ¬ ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
          (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j) := fun t ht hm => hne ⟨t, ht, hm⟩
      refine ⟨⟨fun _ => 0, measurable_const, ?_, ?_⟩, ?_⟩
      · intro t ht
        unfold shortAvgMediumCost
        rw [if_neg (hne' t ht)]
        simp
      · simp
      · intro t ht hmt
        exact absurd hmt (hne' t ht)
  exact ⟨(key (fun _ => 0) (fun _ => 0)
      (fun _ _ => ⟨le_rfl, mul_nonneg hm0.le hMnn, le_rfl, hMnn⟩)).2,
    fun bi vi hb => (key bi vi hb).1⟩

end CoulombCutoff
