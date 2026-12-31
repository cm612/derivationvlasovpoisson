module

public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.Centring

/-! # Auxiliary lemmas for `zsp_1_basic` (L1): transport constancy and the weight bound -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- `⟨z⟩ ≤ 2 (1 + ‖z‖)` for the Japanese bracket on phase space. -/
theorem zsp1_jb_le (z : Phase) : japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
  unfold japaneseBracket phaseNormSq
  rw [Prod.norm_def]
  have h1 : 0 ≤ ‖z.1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖z.2‖ := norm_nonneg _
  have hm1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
  have hm2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
  have hM : 0 ≤ max ‖z.1‖ ‖z.2‖ := le_max_of_le_left h1
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith

/-- Pointwise weight bound: `x^{-p} x ≤ A^{1-p} ⟨w⟩^{-8}` when `x ⟨w⟩^k ≤ A`. -/
theorem zsp1_pt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {x A u : ℝ} {k : ℕ}
    (hk : 8 ≤ (k : ℝ) * (1 - p)) (hx : 0 < x) (hA : 0 ≤ A) (hu : 1 ≤ u)
    (hxu : x * u ^ k ≤ A) : x ^ (-p) * x ≤ A ^ (1 - p) * u ^ (-(8 : ℝ)) := by
  have hq : 0 < 1 - p := by linarith
  have hu0 : 0 < u := by linarith
  have h1 : x ^ (-p) * x = x ^ (1 - p) := by
    rw [show (1 - p) = -p + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have h2 : (x * u ^ k) ^ (1 - p) ≤ A ^ (1 - p) :=
    Real.rpow_le_rpow (by positivity) hxu hq.le
  have h3 : (x * u ^ k) ^ (1 - p) = x ^ (1 - p) * u ^ ((k : ℝ) * (1 - p)) := by
    rw [Real.mul_rpow hx.le (by positivity), ← Real.rpow_natCast u k,
      ← Real.rpow_mul hu0.le]
  have h4 : u ^ (8 : ℝ) ≤ u ^ ((k : ℝ) * (1 - p)) :=
    Real.rpow_le_rpow_of_exponent_le hu hk
  have hu8 : 0 < u ^ (8 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have h5 : x ^ (1 - p) * u ^ (8 : ℝ) ≤ A ^ (1 - p) := by
    calc x ^ (1 - p) * u ^ (8 : ℝ) ≤ x ^ (1 - p) * u ^ ((k : ℝ) * (1 - p)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (x * u ^ k) ^ (1 - p) := h3.symm
      _ ≤ A ^ (1 - p) := h2
  rw [h1, Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ hu8]
  exact h5

/-- Row bound in phase space: a density `ρ` bounded by `C ⟨bkA(x)⟩⟨bkA(v)⟩` gives the
spatial convolution bound of `bk_weight`. -/
theorem zsp1_row {ρ : Phase → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hρ : Measurable ρ)
    (hbd : ∀ w : Phase, ρ w ≤ C * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2)))
    (g : Pos → ℝ≥0∞) (hg : Measurable g) (x : Pos) :
    ∫⁻ w, ρ w * g (x - w.1) ∂(volume : Measure Phase) ≤
      C * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v))) := by
  have hA : Measurable (fun y : Pos => ENNReal.ofReal (bkA y)) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hF : Measurable (fun y : Pos => g (x - y) * ENNReal.ofReal (bkA y)) :=
    (hg.comp (measurable_const.sub measurable_id)).mul hA
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (bkA v)) := hA
  have hprod : ∫⁻ w : Phase, (g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2)
      ∂(volume : Measure Phase) =
      (∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  calc ∫⁻ w, ρ w * g (x - w.1) ∂(volume : Measure Phase)
      ≤ ∫⁻ w, C * ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2))
          ∂(volume : Measure Phase) := by
        refine lintegral_mono fun w => ?_
        calc ρ w * g (x - w.1)
            ≤ (C * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2))) * g (x - w.1) := by
              gcongr; exact hbd w
          _ = C * ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2)) := by ring
    _ = C * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v))) := by
        rw [lintegral_const_mul' _ _ hC, hprod]

/-- Weight bound of `zsp_1_basic`: the densities `F N s` have the row bound `F^{-p}` against
`bkA ⊗ bkA`, uniformly in `N ≥ 1` and `s`. -/
theorem zsp1_weight {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hmeas : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, Measurable (F N t))
    (hpos : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < F N t z)
    (hdec : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      ∀ z : Phase, (1 + ‖z‖) ^ k * F N t z ≤ A)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T,
      (∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) ∂vlasovMeasure (F N) s) ≤ c ∧
      ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
        (∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1) ∂vlasovMeasure (F N) s) ≤
          c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
  have hq : 0 < 1 - p := by linarith
  set k : ℕ := ⌈(8 : ℝ) / (1 - p)⌉₊ with hk
  have hk8 : 8 ≤ (k : ℝ) * (1 - p) := by
    have h1 : (8 : ℝ) / (1 - p) ≤ k := Nat.le_ceil _
    calc (8 : ℝ) = (8 / (1 - p)) * (1 - p) := by field_simp
      _ ≤ (k : ℝ) * (1 - p) := mul_le_mul_of_nonneg_right h1 hq.le
  obtain ⟨A, hA0, hA⟩ := hdec k
  have hA' : 0 ≤ (2 : ℝ) ^ k * A := mul_nonneg (by positivity) hA0
  set C : ℝ := ((2 : ℝ) ^ k * A) ^ (1 - p) * 2 ^ 8 with hC
  have hC0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hA' _) (by positivity)
  have hpt : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      F N t w ^ (-p) * F N t w ≤ C * (bkA w.1 * bkA w.2) := by
    intro N hN t ht w
    have hx := hpos N hN t ht w
    have hu : 1 ≤ japaneseBracket w := pr_jb_one_le w
    have hxu : F N t w * japaneseBracket w ^ k ≤ 2 ^ k * A := by
      calc F N t w * japaneseBracket w ^ k ≤ F N t w * (2 * (1 + ‖w‖)) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (zsp1_jb_le w) k) hx.le
        _ = 2 ^ k * ((1 + ‖w‖) ^ k * F N t w) := by rw [mul_pow]; ring
        _ ≤ 2 ^ k * A := mul_le_mul_of_nonneg_left (hA N hN t ht w) (by positivity)
    have h1 := zsp1_pt hp0 hp1 hk8 hx hA' hu hxu
    calc F N t w ^ (-p) * F N t w ≤ (2 ^ k * A) ^ (1 - p) * japaneseBracket w ^ (-(8 : ℝ)) := h1
      _ ≤ (2 ^ k * A) ^ (1 - p) * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) (Real.rpow_nonneg hA' _)
      _ = C * (bkA w.1 * bkA w.2) := by simp only [hC, bkA]; ring
  set M : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (bkA y) with hM
  have hMt : M < ⊤ := bkA_integral_lt_top
  set K : ℝ≥0∞ := ENNReal.ofReal C * M with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt.ne
  have hrow : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T, ∀ g : Pos → ℝ≥0∞,
      Measurable g → ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1) ∂vlasovMeasure (F N) s) ≤
        K * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
    intro N hN s hs g hg x
    have hFm : Measurable (F N s) := hmeas N hN s hs
    have hpm : Measurable (fun w : Phase => ENNReal.ofReal (F N s w ^ (-p))) :=
      (hFm.pow_const (-p)).ennreal_ofReal
    have hgm : Measurable (fun w : Phase => g (x - w.1)) :=
      hg.comp (measurable_const.sub measurable_fst)
    have hdens : ∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1) ∂vlasovMeasure (F N) s
        = ∫⁻ w, (ENNReal.ofReal (F N s w) * ENNReal.ofReal (F N s w ^ (-p))) * g (x - w.1)
          ∂(volume : Measure Phase) := by
      unfold vlasovMeasure
      have hmg : Measurable (fun w : Phase => ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1)) :=
        hpm.mul hgm
      rw [lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal hmg]
      refine lintegral_congr fun w => ?_
      simp only [Pi.mul_apply]
      ring
    have hρm : Measurable (fun w : Phase =>
        ENNReal.ofReal (F N s w) * ENNReal.ofReal (F N s w ^ (-p))) :=
      (hFm.comp measurable_id |>.ennreal_ofReal).mul (hpm.comp measurable_id)
    have hbd : ∀ w : Phase, ENNReal.ofReal (F N s w) * ENNReal.ofReal (F N s w ^ (-p)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2)) := by
      intro w
      rw [← ENNReal.ofReal_mul (hpos N hN s hs w).le, ← ENNReal.ofReal_mul (bkA_nonneg w.1),
        ← ENNReal.ofReal_mul hC0]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hpt N hN s hs w)
    calc ∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1) ∂vlasovMeasure (F N) s
        = ∫⁻ w, (ENNReal.ofReal (F N s w) * ENNReal.ofReal (F N s w ^ (-p))) * g (x - w.1)
          ∂(volume : Measure Phase) := hdens
      _ ≤ ENNReal.ofReal C * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) *
          (∫⁻ v, ENNReal.ofReal (bkA v))) :=
          zsp1_row ENNReal.ofReal_ne_top hρm hbd g hg x
      _ = K * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
          rw [hK, hM]; ring
  refine ⟨K * (1 + M), ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hKt)
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hMt⟩), ?_⟩
  intro N hN s hs
  refine ⟨?_, fun g hg x => ?_⟩
  · have h1 := hrow N hN s hs (fun _ => 1) measurable_const 0
    simp only [mul_one, one_mul] at h1
    rw [← hM] at h1
    refine h1.trans ?_
    gcongr
    exact le_add_self
  · have h1 := hrow N hN s hs g hg x
    refine h1.trans ?_
    gcongr
    exact le_mul_of_one_le_right' (le_add_right le_rfl)

end RieszChaos.ProofsB
