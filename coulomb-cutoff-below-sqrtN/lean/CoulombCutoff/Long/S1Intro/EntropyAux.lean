module

public import CoulombCutoff.Long.S2Law.DeductionAux2
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Flow.Density
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Common entropy estimates (rev3 Remark 2(ii) and Remark 7)

Generic facts used for the entropy bounds `Ent(F_N(t) | f_t^{⊗N})` when `W = f_in`:

* `cutoffKernel_norm_le`: `‖K_ε x‖ ≤ (1 + |C₀|) ε⁻²` (existing, LogDerivativeAux);
* `particleForce_norm_le`: the particle force is bounded by the same constant;
* `particle_displacement_le`: Gronwall bound between a particle trajectory and a characteristic;
* `log_fin_lipschitz`, `flow_lipschitz_of_fderiv`: Lipschitz bounds for `log f_in` and the flow;
* `klDiv_map_eq_ofReal_integral_logRatio`: `KL(law of Z(t) | f_t^{⊗N}) = ∫ λ(t)` for a positive
  reference density `f_t` of mass one (the argument of `long_entropy_of_event` with `g` replaced
  by `f`);
* `logRatio_measurable`, `logRatio_abs_le`: measurability and a deterministic bound on `λ(t)`.

Main declarations: `klDiv_map_eq_ofReal_integral_logRatio`, `logRatio_abs_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory Set

/-- Gronwall comparison of a trajectory `b` with a characteristic `a` (both on `[0, t]`), when
the velocity-field difference is bounded by `M + C`: `‖b t - a t‖ ≤ (M + C) e^t`. -/
theorem particle_displacement_le {a b : ℝ → Phase} {E : ℝ → Pos → Pos} {F : ℝ → Pos}
    {t C M : ℝ} (ht : 0 ≤ t) (ha : ∀ s ∈ Icc 0 t, HasDerivAt a ((a s).2, E s (a s).1) s)
    (hb : ∀ s ∈ Icc 0 t, HasDerivAt b ((b s).2, F s) s)
    (hE : ∀ s ∈ Icc 0 t, ∀ x, ‖E s x‖ ≤ C) (hF : ∀ s ∈ Icc 0 t, ‖F s‖ ≤ M)
    (h0 : a 0 = b 0) : ‖b t - a t‖ ≤ (M + C) * Real.exp t := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hE 0 ⟨le_rfl, ht⟩ 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF 0 ⟨le_rfl, ht⟩)
  set g : ℝ → Phase := fun s => b s - a s with hg
  set g' : ℝ → Phase := fun s => ((b s).2, F s) - ((a s).2, E s (a s).1) with hg'
  have hgd : ∀ s ∈ Icc 0 t, HasDerivAt g (g' s) s := fun s hs => (hb s hs).sub (ha s hs)
  have hbound : ∀ s ∈ Ico 0 t, ‖g' s‖ ≤ 1 * ‖g s‖ + (M + C) := by
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
    rw [one_mul]
    have e : g' s = ((b s).2 - (a s).2, F s - E s (a s).1) := rfl
    have hgs : ‖(b s).2 - (a s).2‖ ≤ ‖g s‖ := by
      have := norm_snd_le (g s)
      simpa [hg] using this
    have hFs : ‖F s - E s (a s).1‖ ≤ M + C :=
      (norm_sub_le _ _).trans (add_le_add (hF s hs') (hE s hs' _))
    have hgn : 0 ≤ ‖g s‖ := norm_nonneg _
    rw [e, Prod.norm_def]
    apply max_le
    · linarith
    · linarith
  have hcont : ContinuousOn g (Icc 0 t) := fun s hs =>
    (hgd s hs).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ico 0 t, HasDerivWithinAt g (g' x) (Ici x) x := fun x hx =>
    (hgd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hg0 : ‖g 0‖ ≤ 0 := by simp [hg, h0]
  have key := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder hg0 hbound t
    ⟨ht, le_rfl⟩
  unfold gronwallBound at key
  simp only [one_ne_zero, ite_false, one_mul, sub_zero, div_one, zero_mul, zero_add] at key
  have hexp := Real.exp_pos t
  have h1 : (M + C) * (Real.exp t - 1) ≤ (M + C) * Real.exp t :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact key.trans h1

/-- A characteristic with bounded derivative is Lipschitz. -/
theorem flow_lipschitz_of_fderiv {Ψ : Phase → Phase} {C : ℝ} (hd : Differentiable ℝ Ψ)
    (hC : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ C) (z z' : Phase) : ‖Ψ z - Ψ z'‖ ≤ C * ‖z - z'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hC x)
    convex_univ (mem_univ z') (mem_univ z)

/-- `log f_in` is Lipschitz when `|∇f_in| ≤ K f_in` (so `|∇ log f_in| ≤ |K|`). -/
theorem log_fin_lipschitz {fin : Phase → ℝ} {K : ℝ} (hd : Differentiable ℝ fin)
    (hpos : ∀ z, 0 < fin z) (hK : ∀ z, ‖fderiv ℝ fin z‖ ≤ K * fin z) (z z' : Phase) :
    |Real.log (fin z) - Real.log (fin z')| ≤ |K| * ‖z - z'‖ := by
  have hdiff : Differentiable ℝ (fun y => Real.log (fin y)) := fun y =>
    ((hd y).hasFDerivAt.log (hpos y).ne').differentiableAt
  have hbd : ∀ y, ‖fderiv ℝ (fun y => Real.log (fin y)) y‖ ≤ |K| := by
    intro y
    rw [((hd y).hasFDerivAt.log (hpos y).ne').fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hpos y))]
    calc (fin y)⁻¹ * ‖fderiv ℝ fin y‖ ≤ (fin y)⁻¹ * (K * fin y) :=
          mul_le_mul_of_nonneg_left (hK y) (inv_nonneg.2 (hpos y).le)
      _ = K := by field_simp [(hpos y).ne']
      _ ≤ |K| := le_abs_self K
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff y)
    (fun y _ => hbd y) convex_univ (mem_univ z') (mem_univ z)
  simpa [Real.norm_eq_abs] using this

/-- Entropy identity: for a positive reference density `f_t` of mass one (and `λ(t)` integrable),
`KL(law of Z(t) | f_t^{⊗N}) = ∫ λ(t)` (the argument of `long_entropy_of_event` with the
reference `f` in place of `g`). -/
theorem klDiv_map_eq_ofReal_integral_logRatio {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    {fin : Phase → ℝ} (hfinm : Measurable fin) (hfnn : ∀ z, 0 ≤ fin z)
    [IsProbabilityMeasure (initialLaw fin N)]
    {f : ℝ → Phase → ℝ} {t : ℝ} (hfm : Measurable (f t)) (hfpos : ∀ z, 0 < f t z)
    (hmass : ∫ z, f t z = 1)
    (hint : Integrable (logRatio Φ f fin t) (initialLaw fin N)) :
    InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
        (Measure.pi (fun _ : Fin N => vlasovMeasure f t)) =
      ENNReal.ofReal (∫ Z₀, logRatio Φ f fin t Z₀ ∂initialLaw fin N) := by
  have hΦc := continuous_particleFlow_of_isCutoffKernel hK hΦ
  have hΦm : ∀ s, Measurable (Φ s) := fun s =>
    (hΦc.comp (Continuous.prodMk_right s)).measurable
  set F : Config N → ℝ := jointDensity Φ fin t with hF
  set G : Config N → ℝ := fun Z => ∏ i, f t (Z i) with hGdef
  have hFm : Measurable F := Finset.measurable_prod _ (fun i _ =>
    hfinm.comp ((measurable_pi_apply i).comp (hΦm (-t))))
  have hGm : Measurable G := Finset.measurable_prod _ (fun i _ =>
    hfm.comp (measurable_pi_apply i))
  have hFnn : ∀ Z, 0 ≤ F Z := fun Z => Finset.prod_nonneg (fun i _ => hfnn _)
  have hGpos : ∀ Z, 0 < G Z := fun Z => Finset.prod_pos (fun i _ => hfpos _)
  set ρ : Config N → ℝ := fun Z => F Z / G Z with hρ
  have hρm : Measurable ρ := hFm.div hGm
  have hρnn : ∀ Z, 0 ≤ ρ Z := fun Z => div_nonneg (hFnn Z) (hGpos Z).le
  have hlaw := law_eq_withDensity_jointDensity hε hC₀ hK hΦ hfinm hfnn t
  have hν : Measure.pi (fun _ : Fin N => vlasovMeasure f t) =
      volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  have hGρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    Finset.measurable_prod _ fun i _ =>
      (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i)
  have hρm' : Measurable (fun Z => ENNReal.ofReal (ρ Z)) := ENNReal.measurable_ofReal.comp hρm
  have hlaw' : (initialLaw fin N).map (Φ t) =
      (Measure.pi (fun _ : Fin N => vlasovMeasure f t)).withDensity
        (fun Z => ENNReal.ofReal (ρ Z)) := by
    rw [hlaw, hν, ← withDensity_mul _ hGρm hρm']
    congr 1
    funext Z
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hfpos _).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hfpos _).le))]
    congr 1
    show F Z = G Z * (F Z / G Z)
    rw [mul_div_cancel₀ _ (hGpos Z).ne']
  have hνprob : IsProbabilityMeasure (vlasovMeasure f t) :=
    isProbabilityMeasure_vlasovMeasure_of_pos hfpos hmass
  have hmassρ : ∫⁻ Z, ENNReal.ofReal (ρ Z) ∂(Measure.pi (fun _ : Fin N => vlasovMeasure f t)) =
      1 := by
    have h1 : ∫⁻ Z, ENNReal.ofReal (ρ Z) ∂(Measure.pi (fun _ : Fin N => vlasovMeasure f t)) =
        ((Measure.pi (fun _ : Fin N => vlasovMeasure f t)).withDensity
          (fun Z => ENNReal.ofReal (ρ Z))) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, ← hlaw', Measure.map_apply (hΦm t) MeasurableSet.univ]
    simp [measure_univ]
  have hpos_ae : ∀ᵐ Z₀ ∂(initialLaw fin N), 0 < ∏ i, fin (Z₀ i) := by
    rw [ae_iff]
    have hPm : Measurable (fun Z₀ : Config N => ∏ i, fin (Z₀ i)) :=
      Finset.measurable_prod _ fun i _ => hfinm.comp (measurable_pi_apply i)
    have hS : MeasurableSet {Z₀ : Config N | ¬ 0 < ∏ i, fin (Z₀ i)} :=
      (measurableSet_lt measurable_const hPm).compl
    rw [initialLaw_eq_withDensity hfinm, withDensity_apply _ hS]
    calc _ = ∫⁻ Z in {Z₀ : Config N | ¬ 0 < ∏ i, fin (Z₀ i)}, (0 : ENNReal) := by
          refine setLIntegral_congr_fun hS fun Z hZ => ?_
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hfnn _)]
          exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hZ)
      _ = 0 := by simp
  have hlogeq : ∀ᵐ Z₀ ∂(initialLaw fin N),
      Real.log (ρ (Φ t Z₀)) = logRatio Φ f fin t Z₀ := by
    filter_upwards [hpos_ae] with Z₀ hZ₀
    have hFZ : F (Φ t Z₀) = ∏ i, fin (Z₀ i) := jointDensity_comp_flow hε hC₀ hK hΦ fin t Z₀
    show Real.log (F (Φ t Z₀) / G (Φ t Z₀)) = Real.log (F (Φ t Z₀)) - Real.log (G (Φ t Z₀))
    rw [Real.log_div (by rw [hFZ]; exact hZ₀.ne') (hGpos _).ne']
  have hint' : Integrable (fun Z => Real.log (ρ Z))
      ((Measure.pi (fun _ : Fin N => vlasovMeasure f t)).withDensity
        fun Z => ENNReal.ofReal (ρ Z)) := by
    rw [← hlaw']
    refine (integrable_map_measure (g := fun Z => Real.log (ρ Z))
      (Real.measurable_log.comp hρm).aestronglyMeasurable (hΦm t).aemeasurable).2 ?_
    exact hint.congr (hlogeq.mono fun Z₀ h => h.symm)
  rw [hlaw', klDiv_withDensity_eq_integral_log_of_nonneg _ ρ hρm hρnn hmassρ hint', ← hlaw',
    integral_map (φ := Φ t) (f := fun Z => Real.log (ρ Z)) (hΦm t).aemeasurable
      (Real.measurable_log.comp hρm).aestronglyMeasurable]
  congr 1
  exact integral_congr_ae hlogeq

/-- Measurability of the log-ratio `λ(t)` along the flow. -/
theorem logRatio_measurable {N : ℕ} {Φ : ℝ → Config N → Config N} {fin : Phase → ℝ}
    {f : ℝ → Phase → ℝ} {t : ℝ} (hΦc : Continuous (fun q : ℝ × Config N => Φ q.1 q.2))
    (hfinm : Measurable fin) (hfm : Measurable (f t)) :
    Measurable (logRatio Φ f fin t) := by
  have hΦm : ∀ s, Measurable (Φ s) := fun s => (hΦc.comp (Continuous.prodMk_right s)).measurable
  unfold logRatio jointDensity
  refine Measurable.sub (Real.measurable_log.comp ?_) (Real.measurable_log.comp ?_)
  · exact Finset.measurable_prod _ fun i _ =>
      hfinm.comp ((measurable_pi_apply i).comp ((hΦm (-t)).comp (hΦm t)))
  · exact Finset.measurable_prod _ fun i _ => hfm.comp ((measurable_pi_apply i).comp (hΦm t))

/-- Deterministic bound on the log-ratio along the particle flow, uniform in the initial
configuration: `|λ(t)(Z₀)| ≤ N |∇ log f_in| (C_w (1 + ε⁻²... ) e^t)`; explicitly with
`M = (1 + |C₀|) ε⁻²` the bound is `N · |Cg| · Cw · (M + Cw) e^t`. -/
theorem logRatio_abs_le {N : ℕ} {ω ε C₀ T t α : ℝ} {Kε : Pos → Pos} {n : ℝ}
    {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {Φ : ℝ → Config N → Config N} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) (hΦ : IsParticleFlow Kε Φ)
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (hφ : IsVlasovCharacteristic ω f φ)
    (hfd : Differentiable ℝ fin) (hfpos : ∀ z, 0 < fin z)
    {Cg Cw : ℝ} (hCg : ∀ z, ‖fderiv ℝ fin z‖ ≤ Cg * fin z)
    (hvb : VPBoundsLong ω fin n f φ T Cw α) (ht : t ∈ Icc (0 : ℝ) T) (Z₀ : Config N) :
    |logRatio Φ f fin t Z₀| ≤
      (N : ℝ) * (|Cg| * (Cw * (((1 + |C₀|) * ε⁻¹ ^ 2 + Cw) * Real.exp t))) := by
  have hωm : ω ∈ ({1, -1} : Set ℝ) := by rcases hω with rfl | rfl <;> simp
  set M : ℝ := (1 + |C₀|) * ε⁻¹ ^ 2 with hM
  have hCw : 0 ≤ Cw := by
    have := hvb.flow_bounds 0 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ 0
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    exact (norm_nonneg _).trans ((this.2 0).1)
  have hdisp : ∀ i : Fin N, ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ ≤ (M + Cw) * Real.exp t := by
    intro i
    have h0 : φ 0 0 (Z₀ i) = Φ 0 Z₀ i := by rw [hφ.self 0 (Z₀ i), hΦ.zero Z₀]
    refine particle_displacement_le (a := fun s => φ s 0 (Z₀ i))
      (b := fun s => Φ s Z₀ i) (E := selfField ω f) (F := fun s => particleForce Kε (Φ s Z₀) i)
      (M := M) (C := Cw) ht.1 (fun s _ => hφ.deriv 0 (Z₀ i) s)
      (fun s _ => hasDerivAt_pi.1 (hΦ.deriv Z₀ s) i) ?_ ?_ h0
    · intro s hs x
      exact hvb.field_le s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2, ht.2]⟩ x
    · intro s _
      exact particleForce_norm_le (fun x => cutoffKernel_norm_le hωm hε hK x) _ i
  obtain ⟨hcd, hfdb⟩ := hvb.flow_bounds 0 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    t ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hdiffΨ : Differentiable ℝ (φ 0 t) := hcd.differentiable (by norm_num)
  have hcomp : ∀ z : Phase, φ 0 t (φ t 0 z) = z := fun z =>
    (IsVlasovCharacteristic.comp hω hf hφ 0 t 0 z).trans (hφ.self 0 z)
  have hpart : ∀ i : Fin N, |Real.log (fin (Z₀ i)) - Real.log (fin (φ 0 t (Φ t Z₀ i)))| ≤
      |Cg| * (Cw * ((M + Cw) * Real.exp t)) := by
    intro i
    have hZ : ‖Z₀ i - φ 0 t (Φ t Z₀ i)‖ ≤ Cw * ((M + Cw) * Real.exp t) := by
      have e : Z₀ i - φ 0 t (Φ t Z₀ i) = φ 0 t (φ t 0 (Z₀ i)) - φ 0 t (Φ t Z₀ i) := by
        rw [hcomp]
      rw [e]
      refine (flow_lipschitz_of_fderiv hdiffΨ (fun z => (hfdb z).1) _ _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hdisp i) hCw
    have hl := log_fin_lipschitz hfd hfpos hCg (Z₀ i) (φ 0 t (Φ t Z₀ i))
    calc _ ≤ |Cg| * ‖Z₀ i - φ 0 t (Φ t Z₀ i)‖ := hl
      _ ≤ |Cg| * (Cw * ((M + Cw) * Real.exp t)) :=
        mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
  unfold logRatio
  rw [jointDensity_comp_flow hε hC₀ hK hΦ fin t Z₀]
  have hprod : ∏ i, f t (Φ t Z₀ i) = ∏ i, fin (φ 0 t (Φ t Z₀ i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← vpSolution_comp_characteristic hω hf hφ 0 t, hf0]
  rw [hprod, Real.log_prod (fun i _ => (hfpos _).ne'),
    Real.log_prod (fun i _ => (hfpos _).ne'), ← Finset.sum_sub_distrib]
  calc |∑ i, (Real.log (fin (Z₀ i)) - Real.log (fin (φ 0 t (Φ t Z₀ i))))|
      ≤ ∑ i, |Real.log (fin (Z₀ i)) - Real.log (fin (φ 0 t (Φ t Z₀ i)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, |Cg| * (Cw * ((M + Cw) * Real.exp t)) :=
        Finset.sum_le_sum fun i _ => hpart i
    _ = (N : ℝ) * (|Cg| * (Cw * ((M + Cw) * Real.exp t))) := by simp

/-- Sum formula for the log-ratio along the flow:
`λ(t)(Z) = ∑_i (log f_in(Z_i) - log f_in(φ_{0,t}(Φ_t Z)_i))`. -/
theorem logRatio_eq_sum {N : ℕ} {ω ε C₀ t : ℝ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε)
    (hΦ : IsParticleFlow Kε Φ) (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    (hφ : IsVlasovCharacteristic ω f φ) (hfpos : ∀ z, 0 < fin z) (Z : Config N) :
    logRatio Φ f fin t Z =
      ∑ i, (Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))) := by
  unfold logRatio
  rw [jointDensity_comp_flow hε hC₀ hK hΦ fin t Z]
  have hprod : ∏ i, f t (Φ t Z i) = ∏ i, fin (φ 0 t (Φ t Z i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← vpSolution_comp_characteristic hω hf hφ 0 t, hf0]
  rw [hprod, Real.log_prod (fun i _ => (hfpos _).ne'),
    Real.log_prod (fun i _ => (hfpos _).ne'), Finset.sum_sub_distrib]

/-- Per-particle displacement between the particle flow and the characteristic at time `t`:
`‖Z_i - φ_{0,t}(Φ_t Z)_i‖ ≤ C_w (((1 + |C₀|) ε⁻² + C_w) e^t)`. -/
theorem particle_char_dist_le {N : ℕ} {ω ε C₀ T α n : ℝ} {Kε : Pos → Pos}
    {Φ : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε)
    (hΦ : IsParticleFlow Kε Φ) (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) {Cw : ℝ} (hvb : VPBoundsLong ω fin n f φ T Cw α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (Z : Config N) (i : Fin N) :
    ‖Z i - φ 0 t (Φ t Z i)‖ ≤ Cw * (((1 + |C₀|) * ε⁻¹ ^ 2 + Cw) * Real.exp t) := by
  have hωm : ω ∈ ({1, -1} : Set ℝ) := by rcases hω with rfl | rfl <;> simp
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith [ht.1, ht.2]⟩
  have hIt : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCw : 0 ≤ Cw := (norm_nonneg _).trans (((hvb.flow_bounds 0 hI0 0 hI0).2 0).1)
  have hdisp : ‖Φ t Z i - φ t 0 (Z i)‖ ≤ ((1 + |C₀|) * ε⁻¹ ^ 2 + Cw) * Real.exp t := by
    have h0 : φ 0 0 (Z i) = Φ 0 Z i := by rw [hφ.self 0 (Z i), hΦ.zero Z]
    refine particle_displacement_le (a := fun s => φ s 0 (Z i))
      (b := fun s => Φ s Z i) (E := selfField ω f) (F := fun s => particleForce Kε (Φ s Z) i)
      (M := (1 + |C₀|) * ε⁻¹ ^ 2) (C := Cw) ht.1 (fun s _ => hφ.deriv 0 (Z i) s)
      (fun s _ => hasDerivAt_pi.1 (hΦ.deriv Z s) i) ?_ ?_ h0
    · intro s hs x
      exact hvb.field_le s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ x
    · intro s _
      exact particleForce_norm_le (fun x => cutoffKernel_norm_le hωm hε hK x) _ i
  have hcomp : ∀ z : Phase, φ 0 t (φ t 0 z) = z := fun z =>
    (IsVlasovCharacteristic.comp hω hf hφ 0 t 0 z).trans (hφ.self 0 z)
  obtain ⟨hcd, hfdb⟩ := hvb.flow_bounds 0 hI0 t hIt
  have e : Z i - φ 0 t (Φ t Z i) = φ 0 t (φ t 0 (Z i)) - φ 0 t (Φ t Z i) := by
    rw [hcomp]
  rw [e]
  refine (flow_lipschitz_of_fderiv (hcd.differentiable (by norm_num))
    (fun z => (hfdb z).1) _ _).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_left hdisp hCw

end CoulombCutoff
