module

public import ChaosF.Final.Proofs.SgaLem
public import ChaosF.Final.Proofs.SgaAbs

/-! # Job S-A: assembly of `sga_signed_flux` (prefix `sga_`)

From the lemmas of `SgaLem.lean` (A0-A7) and `SgaAbs.lean`:
`|int_0^t int <J,A>| = |E R_t - int_0^t S| <= |E R_t| + T |S|_max`, with
* `|E R_t| <= Cg p/N + ((CR+Cg)/2) N^2 exp(-(c/2) p)` (split along `WeakGood`, `sga_split`, second moment `sga_R2`,
  tail `hW`), and `N^2 exp(-(c/2)p) <= Ca p/N` (`sga_absorb`);
* `|S(u)| <= CS K p^2/N` (`sga_S_bound`, from `hQ`).
The constant is `Cg + (CR+Cg)/2 Ca + T CS K` and `p/N <= p^2/N` since `p >= 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- **`sga_signed_flux_genG`**: the conclusion of `main_signed_flux` for a class `Cls` of data, from `flx_MainG`
(`hM`, through the flux bounds with the Hessian input `hH`), the weak tail bound for `Cls` (`hW`) and the quadratic
term (`hQ`). -/
theorem sga_signed_flux_genG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : sgaFlxMainG ζ β T Cls)
    (hW : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (hQ : sgaQuadG ζ β T Cls) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N), sgaConclusion ζ β T C f φ N hN := by
  obtain ⟨Cg, c, hCg, hc', hWf⟩ := hW
  obtain ⟨CR, hCR, hR2⟩ := sga_R2 ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀
  obtain ⟨CS, hCS, hSb⟩ := sga_S_bound ζ β T pad C₀ c₀ Cls hpad hQ hM
  obtain ⟨Ca, hCa, hab⟩ := sga_absorb (c / 2) (by positivity)
  have hpos : 0 < Cg + (CR + Cg) / 2 * Ca + T * CS * K₀ := by
    have h1 : 0 < (CR + Cg) / 2 * Ca := mul_pos (by linarith) hCa
    have h2 : 0 < T * CS * K₀ := mul_pos (mul_pos hT hCS) hK₀
    linarith
  refine ⟨Cg + (CR + Cg) / 2 * Ca + T * CS * K₀, hpos, ?_⟩
  intro f hfC φ hφ N hN
  have hf := hCls f hfC
  unfold sgaConclusion
  intro J hJ t ht
  refine ⟨sga_A7 ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad Cls hCls hH hM f hfC φ hφ N hN J hJ t ht, ?_⟩
  -- the identity A4 on `[0,t]`
  have hI := sga_A4 ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc Cls hCls hH hM f hfC φ hφ N hN J hJ t ht
  rw [hI]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set p := likelihoodScale N with hp_def
  have hp1 : 1 ≤ p := by
    rw [hp_def]
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by norm_num [eta])
  -- the time integral of S
  have hSint : |∫ u in (0 : ℝ)..t, sgaS ζ β f φ N hN u| ≤ CS * K₀ * p ^ 2 / N * T := by
    have hsub : ∀ x ∈ Set.uIoc (0 : ℝ) t, x ∈ Icc 0 T := by
      intro x hx
      rw [uIoc_of_le ht.1] at hx
      exact ⟨hx.1.le, hx.2.trans ht.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := CS * K₀ * p ^ 2 / N) (f := fun u => sgaS ζ β f φ N hN u)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hSb f hfC φ K₀ hφ N hN x (hsub x hx))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
    calc |∫ u in (0 : ℝ)..t, sgaS ζ β f φ N hN u| ≤ CS * K₀ * p ^ 2 / N * t := h
      _ ≤ CS * K₀ * p ^ 2 / N * T := by
          apply mul_le_mul_of_nonneg_left ht.2
          have : 0 ≤ CS * K₀ * p ^ 2 / N := by
            have := mul_pos (mul_pos hCS hK₀) (by positivity : (0 : ℝ) < p ^ 2)
            exact div_nonneg this.le hN0.le
          exact this
  -- the remainder: split along the good set of `WeakGood`
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hfi : Integrable (f 0) volume := (hf.probability 0 h0).1
  have hf1 : ∫ z, f 0 z = 1 := (hf.probability 0 h0).2
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun z => (hf.positive 0 h0 z).le), hf1, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure (productLaw f 0 N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => CoulombCutoff.initialMeasure (f 0))
    infer_instance
  obtain ⟨hRi, hRi2, hRm⟩ := hR2 f hf φ hφ N hN t ht
  set Gs : Set (Config N) := {Z₀ : Config N | WeakGood ζ β T Cg f φ Z₀} with hGs
  have hGm : MeasurableSet Gs := sga_good_meas ζ hζ β hβ T pad C₀ c₀ Cg K₀ hpad f hf φ hφ N
  set a : ℝ := (N : ℝ) ^ 2 * Real.exp ((c / 2) * p) with ha_def
  have ha : 0 < a := by rw [ha_def]; exact mul_pos (pow_pos hN0 2) (Real.exp_pos _)
  have hEG : Real.exp ((c / 2) * p) * Real.exp (-c * p) = Real.exp (-(c / 2) * p) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit := sga_split (productLaw f 0 N) (fun Z₀ => sgaRem ζ β f φ t Z₀) Gs hGm hRi hRi2
    (Cg * p / N) a ha (div_nonneg (mul_nonneg hCg.le (by linarith)) hN0.le)
    (fun Z hZ => by
      have h := hZ t ht
      unfold sgaRem
      exact h)
  -- the tail mass
  have htail : (productLaw f 0 N).real Gsᶜ ≤ Cg * Real.exp (-c * p) := by
    have h := hWf f hfC φ hφ N hN
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg.le (Real.exp_pos _).le) h
  have hEF : Real.exp ((c / 2) * p) * Real.exp (-(c / 2) * p) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  -- the variance term
  have T2 : (∫ Z₀, (sgaRem ζ β f φ t Z₀) ^ 2 ∂(productLaw f 0 N)) / (2 * a) ≤
      CR / 2 * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * p) := by
    rw [div_le_iff₀ (by rw [ha_def]; positivity)]
    calc (∫ Z₀, (sgaRem ζ β f φ t Z₀) ^ 2 ∂(productLaw f 0 N)) ≤ CR * (N : ℝ) ^ 4 := hRm
      _ = CR / 2 * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * p) * (2 * a) := by
          rw [ha_def]
          linear_combination (-(CR * (N : ℝ) ^ 4)) * hEF
  -- the tail term
  have T3 : a / 2 * (productLaw f 0 N).real Gsᶜ ≤ Cg / 2 * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * p) := by
    have h1 : a / 2 * (productLaw f 0 N).real Gsᶜ ≤ a / 2 * (Cg * Real.exp (-c * p)) :=
      mul_le_mul_of_nonneg_left htail (by linarith)
    have h2 : a / 2 * (Cg * Real.exp (-c * p)) = Cg / 2 * (N : ℝ) ^ 2 * Real.exp (-(c / 2) * p) := by
      rw [ha_def, ← hEG]; ring
    linarith
  -- the absorption
  have hab' := hab N hN
  have hT4 : (CR / 2 + Cg / 2) * ((N : ℝ) ^ 2 * Real.exp (-(c / 2) * p)) ≤
      (CR / 2 + Cg / 2) * (Ca * (p / N)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hER : |∫ Z₀, sgaRem ζ β f φ t Z₀ ∂(productLaw f 0 N)| ≤
      Cg * (p / N) + ((CR + Cg) / 2 * Ca) * (p / N) := by
    have e1 : Cg * p / N = Cg * (p / N) := by ring
    have e2 : ((CR + Cg) / 2 * Ca) * (p / N) = (CR / 2 + Cg / 2) * (Ca * (p / N)) := by ring
    rw [e2]
    rw [e1] at hsplit
    nlinarith [hsplit, T2, T3, hT4]
  -- the time integral of S
  have hS' : |∫ u in (0 : ℝ)..t, sgaS ζ β f φ N hN u| ≤ (T * CS * K₀) * (p ^ 2 / N) := by
    have e : CS * K₀ * p ^ 2 / N * T = (T * CS * K₀) * (p ^ 2 / N) := by ring
    linarith [hSint, e]
  have hqw : p / N ≤ p ^ 2 / N :=
    div_le_div_of_nonneg_right (by nlinarith) hN0.le
  have m1 : Cg * (p / N) ≤ Cg * (p ^ 2 / N) := mul_le_mul_of_nonneg_left hqw hCg.le
  have m2 : ((CR + Cg) / 2 * Ca) * (p / N) ≤ ((CR + Cg) / 2 * Ca) * (p ^ 2 / N) :=
    mul_le_mul_of_nonneg_left hqw (mul_nonneg (by linarith) hCa.le)
  have key : (Cg + (CR + Cg) / 2 * Ca + T * CS * K₀) * p ^ 2 / N =
      Cg * (p ^ 2 / N) + ((CR + Cg) / 2 * Ca) * (p ^ 2 / N) + (T * CS * K₀) * (p ^ 2 / N) := by ring
  rw [key]
  have habs := abs_sub (∫ Z₀, sgaRem ζ β f φ t Z₀ ∂(productLaw f 0 N)) (∫ u in (0 : ℝ)..t, sgaS ζ β f φ N hN u)
  linarith [habs, hER, hS', m1, m2]


/-- **`sga_signed_flux`**: the conclusion of `main_signed_flux` (`sgaConclusion`) for the `ChaosData` class. -/
theorem sga_signed_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (hM : sgaFlxMain ζ β T pad C₀ c₀)
    (hW : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (hQ : sgaQuad ζ β T pad C₀ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N), sgaConclusion ζ β T C f φ N hN :=
  sga_signed_flux_genG ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀ (fun f => ChaosData T pad C₀ c₀ f)
    (fun f h => h.toBaseData) (ChaosF.Proofs.flx_HessStmt_iff T pad C₀ c₀ |>.1 (ChaosF.Proofs.flx_hessian T pad C₀ c₀))
    hM hW hQ

end ChaosF.Proofs
