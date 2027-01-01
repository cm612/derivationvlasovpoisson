module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Support.SupportWeights
public import VPFPChaos.Tracking.Support.SupportY
public import VPFPChaos.Hierarchy.InitialBound
public import VPFPChaos.Setting.Sanity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# H4 support: the `k = 0`, `α = 0` case of `trkH4_Yineq`

At `k = 0` the phase space `Fin 0 → Phase` is a singleton, and at `α = 0`
the stopped weight `trkH4_weight` reduces to `χ_s`.  The weighted marginal
`trkH4_hk` is therefore `c_s • dirac default`, with
`c_s = ∫⁻ ω, ENNReal.ofReal (χ_s ω)` decreasing in `s`.  Consequently
`Y_0(s)` equals `(c_s).toReal` and is antitone, so the integrated
`trkH4_Yineq` at `k = 0`, `α = 0` holds unconditionally.

Main declarations: `trkH4_hk_zero_eq`, `trkH4_Y_zero_alpha_zero`,
`trkH4_Yineq_zero_alpha_zero`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H4 stopped marginal at `k = 0` is a scalar multiple of the Dirac mass
on the unique empty configuration. -/
lemma trkH4_hk_zero_eq
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun mfun fIn W Z t s =
      ((sampleLaw n fIn W).withDensity (fun ω =>
          ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun
            mfun Z t s ω)) Set.univ) •
        Measure.dirac (default : Fin 0 → Phase) := by
  unfold trkH4_hk
  have hmap : (fun (ω : Config n × Noise n) (i : Fin 0) =>
      Z ω s (Fin.castLE (Nat.zero_le n) i)) = fun _ => (default : Fin 0 → Phase) := by
    funext ω
    exact Subsingleton.elim _ _
  rw [hmap, Measure.map_const]

/-- At `k = 0`, `α = 0`, `trkH4_Y` is the total mass of the stopped marginal. -/
lemma trkH4_Y_zero_alpha_zero
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (hk0 : 0 ≤ n) (q : ℕ) (hq : 0 < q) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (Z : Config n × Noise n → ℝ → Config n)
    (lam : ℝ → ℝ) (t s : ℝ) :
    trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t s =
      ENNReal.toReal ((sampleLaw n fIn W).withDensity (fun ω =>
        ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω))
          Set.univ) := by
  let c : ℝ≥0∞ := (sampleLaw n fIn W).withDensity (fun ω =>
    ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω)) Set.univ
  have hhk := trkH4_hk_zero_eq (α := (0 : ℝ)) φ m N b M0 T E u Gfun mfun fIn W Z t s
  have hdens : ∀ z : Fin 0 → Phase,
      trkH4_hdens φ m N b M0 T E 0 hk0 0 u Gfun mfun fIn W Z t s z =
        c.toReal := by
    intro z
    let μ : Measure (Fin 0 → Phase) :=
      trkH4_hk φ m N b M0 T E 0 hk0 0 u Gfun mfun fIn W Z t s
    have hμ : μ = c • Measure.dirac (default : Fin 0 → Phase) := hhk
    have hvol : (volume : Measure (Fin 0 → Phase)) =
        Measure.dirac (default : Fin 0 → Phase) :=
      Measure.volume_pi_eq_dirac (default : Fin 0 → Phase)
    have hμ_density : μ =
        (Measure.dirac (default : Fin 0 → Phase)).withDensity
          (fun _ : Fin 0 → Phase => c) := by
      rw [dirac_withDensity (fun _ : Fin 0 → Phase => c) default]
      exact hμ
    have hae := Measure.rnDeriv_withDensity (Measure.dirac (default : Fin 0 → Phase))
      (f := fun _ : Fin 0 → Phase => c) measurable_const
    rw [← hμ_density] at hae
    have hmset : MeasurableSet {x : Fin 0 → Phase |
        μ.rnDeriv (Measure.dirac (default : Fin 0 → Phase)) x = c} :=
      (Measure.measurable_rnDeriv _ _) (measurableSet_singleton c)
    have hmem := (mem_ae_dirac_iff hmset).mp hae
    have hz : z = (default : Fin 0 → Phase) := Subsingleton.elim _ _
    have hrn : μ.rnDeriv (volume : Measure (Fin 0 → Phase)) z = c := by
      rw [hvol]
      simpa [hz] using hmem
    unfold trkH4_hdens
    rw [hrn]
  unfold trkH4_Y
  have hH0 : ∀ z : Fin 0 → Phase, trkH4_Hk φ N 0 z = 0 := by
    intro z
    simp [trkH4_Hk]
  have hW0 : ∀ z : Fin 0 → Phase, trkH4_Wcal m q 0 z = 1 := by
    intro z
    simp [trkH4_Wcal]
  have hint : (∫ z : Fin 0 → Phase,
      (Real.exp (lam s * trkH4_Hk φ N 0 z) *
          trkH4_hdens φ m N b M0 T E 0 hk0 0 u Gfun mfun fIn W Z t s z) ^ q *
        trkH4_Wcal m q 0 z) = c.toReal ^ q := by
    have hfun : (fun z : Fin 0 → Phase =>
        (Real.exp (lam s * trkH4_Hk φ N 0 z) *
            trkH4_hdens φ m N b M0 T E 0 hk0 0 u Gfun mfun fIn W Z t s z) ^ q *
          trkH4_Wcal m q 0 z)
        = fun _ => c.toReal ^ q := by
      funext z
      rw [hH0 z, hW0 z, hdens z]
      simp
    rw [hfun]
    have hvol : (volume : Measure (Fin 0 → Phase)) =
        Measure.dirac (default : Fin 0 → Phase) :=
      Measure.volume_pi_eq_dirac (default : Fin 0 → Phase)
    rw [hvol, integral_dirac]
  rw [hint]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hQ : ((q : ℕ) : ℝ) = (q : ℝ) := rfl
  have hc_nn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hpow : (c.toReal ^ q) ^ (1 / (q : ℝ) : ℝ) = c.toReal := by
    have h := Real.pow_rpow_inv_natCast (x := c.toReal) hc_nn hq.ne'
    have hexp : (((q : ℕ) : ℝ)⁻¹) = (1 / (q : ℝ)) := by norm_num
    rw [hexp] at h
    exact h
  exact hpow

/-- At `α = 0`, the H4 stopped weight is just the indicator `χ_s`. -/
lemma trkH4_weight_zero_alpha_eq_chi
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (hk0 : 0 ≤ n) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) :
    trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω =
      trkH4_chi φ m N b M0 T E (Z ω) s := by
  unfold trkH4_weight
  simp

/-- `χ_t` is antitone in time along a fixed path. -/
lemma trkH4_chi_antitone
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (Z : Config n × Noise n → ℝ → Config n) (ω : Config n × Noise n) {s r : ℝ}
    (hsr : s ≤ r) :
    trkH4_chi φ m N b M0 T E (Z ω) r ≤ trkH4_chi φ m N b M0 T E (Z ω) s := by
  unfold trkH4_chi
  by_cases hr : r < trkH4_tau φ m N b M0 T E (Z ω)
  · have hs : s < trkH4_tau φ m N b M0 T E (Z ω) := lt_of_le_of_lt hsr hr
    simp [hr, hs]
  · by_cases hs : s < trkH4_tau φ m N b M0 T E (Z ω) <;> simp [hr, hs]

/-- The total weighted stopped mass at `k = 0`, `α = 0` is antitone in time. -/
lemma trkH4_hk_zero_mass_antitone
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (hk0 : 0 ≤ n) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s r : ℝ) (hsr : s ≤ r) :
    ((sampleLaw n fIn W).withDensity (fun ω =>
        ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t r ω))
        Set.univ)
      ≤ ((sampleLaw n fIn W).withDensity (fun ω =>
          ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω))
          Set.univ) := by
  have hfull : (sampleLaw n fIn W).withDensity (fun ω =>
      ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t r ω))
      ≤ (sampleLaw n fIn W).withDensity (fun ω =>
        ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω)) := by
    refine withDensity_mono (μ := sampleLaw n fIn W) (ae_of_all _ fun ω => ?_)
    dsimp only
    have hw_r : trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t r ω =
        trkH4_chi φ m N b M0 T E (Z ω) r := by
      have := trkH4_weight_zero_alpha_eq_chi φ m N b M0 T E hk0 u Gfun mfun Z t r ω
      simpa using this
    have hw_s : trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω =
        trkH4_chi φ m N b M0 T E (Z ω) s := by
      have := trkH4_weight_zero_alpha_eq_chi φ m N b M0 T E hk0 u Gfun mfun Z t s ω
      simpa using this
    rw [hw_r, hw_s]
    exact ENNReal.ofReal_le_ofReal (trkH4_chi_antitone φ m N b M0 T E Z ω hsr)
  exact hfull Set.univ

/-- Unconditional `trkH4_Yineq` in the degenerate case `k = 0`, `α = 0`. -/
theorem trkH4_Yineq_zero_alpha_zero
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (ν b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (hk0 : 0 ≤ n) (q : ℕ) (hq : 0 < q) (C : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (hPfin : sampleLaw n fIn W Set.univ ≠ ⊤)
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t : ℝ) :
    trkH4_Yineq φ m N ν b M0 T E 0 hk0 q 0 C u Gfun mfun fIn W Z lam t := by
  intro s r hs hsr hrt
  dsimp only
  have hYmono : trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r ≤
      trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t s := by
    rw [trkH4_Y_zero_alpha_zero φ m N b M0 T E hk0 q hq u Gfun mfun fIn W Z lam t r,
      trkH4_Y_zero_alpha_zero φ m N b M0 T E hk0 q hq u Gfun mfun fIn W Z lam t s]
    have hc := trkH4_hk_zero_mass_antitone φ m N b M0 T E hk0 u Gfun mfun fIn W Z t s r hsr
    have hcs_fin : ((sampleLaw n fIn W).withDensity (fun ω =>
        ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω))
          Set.univ) ≠ ⊤ := by
      have hle : ((sampleLaw n fIn W).withDensity (fun ω =>
          ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω))
            Set.univ) ≤ (sampleLaw n fIn W) Set.univ := by
        have hmono : (sampleLaw n fIn W).withDensity (fun ω =>
            ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 hk0 0 u Gfun mfun Z t s ω))
            ≤ (sampleLaw n fIn W).withDensity (fun _ => (1 : ℝ≥0∞)) := by
          refine withDensity_mono (μ := sampleLaw n fIn W) (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [trkH4_weight_zero_alpha_eq_chi]
          unfold trkH4_chi
          split_ifs <;> simp
        have hle' := hmono Set.univ
        simpa [withDensity_one] using hle'
      exact ne_top_of_le_ne_top hPfin hle
    exact ENNReal.toReal_mono hcs_fin hc
  have hYr_nn : 0 ≤ trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_Y_nonneg
      φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r
  have hYs_nn : 0 ≤ trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t s :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_Y_nonneg
      φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t s
  have hpow : trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t r ^ q ≤
      trkH4_Y φ m N b M0 T E 0 hk0 q 0 u Gfun mfun fIn W Z lam t s ^ q :=
    pow_le_pow_left₀ hYr_nn hYmono q
  simp only [abs_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, zero_add, ↓reduceIte, intervalIntegral.integral_zero]
  linarith

/-- `sampleLaw n fIn W` is finite when `fIn` integrates to one and `W` is a
Wiener measure. -/
lemma trkH4_sampleLaw_univ_ne_top {n : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)}
    (hInt : ∫⁻ z, ENNReal.ofReal (fIn z) ∂(volume : Measure Phase) = 1)
    (hW : IsWienerMeasure W) :
    sampleLaw n fIn W Set.univ ≠ ⊤ := by
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Hierarchy.initialMeasure_isProb fIn hInt
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => initialMeasure fIn) :=
    inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => W) :=
    VPFPChaos.wienerPi_isProbabilityMeasure hW n
  have : IsProbabilityMeasure (sampleLaw n fIn W) := by
    unfold sampleLaw
    infer_instance
  simp

/-- `RefData` wrapper for the `k = 0`, `α = 0` Yineq case. -/
theorem trkH4_Yineq_zero_alpha_zero_of_RefData
    {φ : Pos → ℝ} {T C₀ m κ ν C₀' : ℝ} {N n : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ)
    (b M0 : ℝ) (hk0 : 0 ≤ n) (q : ℕ) (hq : 0 < q) (C : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t : ℝ) :
    trkH4_Yineq φ m N ν b M0 T E 0 hk0 q 0 C u Gfun mfun fIn W Z lam t :=
  trkH4_Yineq_zero_alpha_zero φ m N ν b M0 T E hk0 q hq C u Gfun mfun fIn W
    (trkH4_sampleLaw_univ_ne_top hD.mass hD.wiener) Z lam t

end VPFPChaos.Tracking.H4
