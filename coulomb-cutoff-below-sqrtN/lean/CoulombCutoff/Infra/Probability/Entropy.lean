module

public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Infra.Flow.Density
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.VP.Bounds
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Entropy of the particle law, and exchangeability

Realises rev4 §2 (deduction of `eq:tv`: `ent(F_N | f_t^{⊗N}) = E λ(t)`, and the symmetry of `F_N`;
R4.2.2 consequences, E9, E10; node A.I6.10).
* `klDiv_withDensity_eq_integral_log`: relative entropy of a measure with strictly positive density.
* `isParticleFlow_comp_perm`, `jointDensity_exchangeable`, `law_exchangeable`: permutation
  symmetry of the flow, of `F_N` and of the law of `Z(t)` (uniqueness of the ODE for the symmetric
  Lipschitz field).
* `klDiv_law_eq_integral_logRatio`: `KL(law of Z(t) ‖ f_t^{⊗N}) = E λ(t)` for solutions of the data
  class (needs Liouville, infrastructure I2, and positivity/mass of `f_t`, infrastructure I4;
  not imported here).
Differs from the paper: the integrability of `λ(t)` is a hypothesis (the paper's `E λ` is implicit).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory
open scoped ENNReal

/-- Relative entropy of `ν.withDensity g` against `ν` (A.I6.10): for a strictly positive
measurable density `g` of total mass one with `log g` integrable against the measure itself,
`KL = ∫ log g dP`. -/
theorem klDiv_withDensity_eq_integral_log {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (g : α → ℝ) (hg : Measurable g) (hpos : ∀ x, 0 < g x)
    (hmass : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = 1)
    (hint : Integrable (fun x => Real.log (g x)) (ν.withDensity fun x => ENNReal.ofReal (g x))) :
    klDiv (ν.withDensity fun x => ENNReal.ofReal (g x)) ν =
      ENNReal.ofReal (∫ x, Real.log (g x) ∂(ν.withDensity fun x => ENNReal.ofReal (g x))) := by
  set P := ν.withDensity fun x => ENNReal.ofReal (g x) with hP
  have hgm : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]⟩
  have hac : P ≪ ν := withDensity_absolutelyContinuous _ _
  have hllr : llr P ν =ᵐ[P] fun x => Real.log (g x) := by
    refine hac.ae_le ?_
    filter_upwards [Measure.rnDeriv_withDensity ν hgm] with x hx
    rw [llr_def]
    show Real.log ((ν.withDensity fun x => ENNReal.ofReal (g x)).rnDeriv ν x).toReal = _
    rw [hx, ENNReal.toReal_ofReal (hpos x).le]
  have hint' : Integrable (llr P ν) P := hint.congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint', integral_congr_ae hllr]
  simp

/-- Variant of `particleField_sub_le` (Existence) without sign hypotheses: if the kernel is
globally Lipschitz with a constant `C ≥ 0` then so is `particleField` (constant `1 + 2 C`). -/
theorem particleField_sub_le_of_lipschitz {N : ℕ} {Kε : Pos → Pos} {C : ℝ} (hC0 : 0 ≤ C)
    (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ C * ‖x - y‖) (Z Z' : Config N) :
    ‖particleField Kε Z - particleField Kε Z'‖ ≤ (1 + 2 * C) * ‖Z - Z'‖ := by
  have hZ : ∀ i, ‖Z i - Z' i‖ ≤ ‖Z - Z'‖ := fun i => norm_le_pi_norm (Z - Z') i
  have hZ1 : ∀ i, ‖(Z i).1 - (Z' i).1‖ ≤ ‖Z - Z'‖ := fun i =>
    le_trans (by simpa using norm_fst_le (Z i - Z' i)) (hZ i)
  have hZ2 : ∀ i, ‖(Z i).2 - (Z' i).2‖ ≤ ‖Z - Z'‖ := fun i =>
    le_trans (by simpa using norm_snd_le (Z i - Z' i)) (hZ i)
  have hn : 0 ≤ ‖Z - Z'‖ := norm_nonneg _
  have hr : 0 ≤ (1 + 2 * C) * ‖Z - Z'‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  have hforce : ‖particleForce Kε Z i - particleForce Kε Z' i‖ ≤ 2 * C * ‖Z - Z'‖ := by
    have hij : ∀ j ∈ Finset.univ.erase i,
        ‖Kε ((Z i).1 - (Z j).1) - Kε ((Z' i).1 - (Z' j).1)‖ ≤ 2 * C * ‖Z - Z'‖ := by
      intro j _
      refine (hK _ _).trans ?_
      have : ‖((Z i).1 - (Z j).1) - ((Z' i).1 - (Z' j).1)‖ ≤ 2 * ‖Z - Z'‖ := by
        calc _ = ‖((Z i).1 - (Z' i).1) - ((Z j).1 - (Z' j).1)‖ := by congr 1; abel
          _ ≤ ‖(Z i).1 - (Z' i).1‖ + ‖(Z j).1 - (Z' j).1‖ := norm_sub_le _ _
          _ ≤ 2 * ‖Z - Z'‖ := by linarith [hZ1 i, hZ1 j]
      calc C * ‖_‖ ≤ C * (2 * ‖Z - Z'‖) := by gcongr
        _ = 2 * C * ‖Z - Z'‖ := by ring
    unfold particleForce
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Real.norm_natCast]
    have hcard : ((Finset.univ.erase i).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have : 1 ≤ N := Fin.pos i
      simp [Nat.cast_sub this]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
            (Kε ((Z i).1 - (Z j).1) - Kε ((Z' i).1 - (Z' j).1))‖
        ≤ (N : ℝ)⁻¹ * ((Finset.univ.erase i).card * (2 * C * ‖Z - Z'‖)) := by
          gcongr
          simpa using (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hij)
      _ = ((N - 1) / N) * (2 * C * ‖Z - Z'‖) := by rw [hcard]; field_simp
      _ ≤ 1 * (2 * C * ‖Z - Z'‖) := by
          gcongr
          rw [div_le_one hNpos]; linarith
      _ = _ := one_mul _
  have : ‖particleField Kε Z i - particleField Kε Z' i‖ =
      max ‖(Z i).2 - (Z' i).2‖ ‖particleForce Kε Z i - particleForce Kε Z' i‖ := by
    simp [particleField, Prod.norm_def]
  show ‖particleField Kε Z i - particleField Kε Z' i‖ ≤ _
  rw [this]
  refine max_le ?_ ?_
  · nlinarith [hZ2 i, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC0) hn]
  · nlinarith [hforce]


/-- The Lipschitz constant `C₀ ε⁻³` of a cutoff kernel is nonnegative (`Pos` is nontrivial). -/
theorem IsCutoffKernel.lipConst_nonneg {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) : 0 ≤ C₀ * (ε ^ 3)⁻¹ := by
  set u : Pos := EuclideanSpace.single 0 1 with hu
  have hu1 : ‖u‖ = 1 := by simp [hu]
  have h := hK.lipschitz u 0
  rw [sub_zero, hu1, mul_one] at h
  exact (norm_nonneg _).trans h

/-- `particleField` of a cutoff kernel is Lipschitz (no sign hypothesis on `ε`, `C₀` needed). -/
theorem IsCutoffKernel.particleField_lipschitz {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (N : ℕ) :
    LipschitzWith (Real.toNNReal (1 + 2 * (C₀ * (ε ^ 3)⁻¹))) (particleField (N := N) Kε) :=
  LipschitzWith.of_dist_le_mul fun Z Z' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith [hK.lipConst_nonneg])]
    exact particleField_sub_le_of_lipschitz hK.lipConst_nonneg hK.lipschitz Z Z'

/-- `particleField` is equivariant under relabelling of particles. -/
theorem particleField_comp_perm {N : ℕ} (Kε : Pos → Pos) (σ : Equiv.Perm (Fin N))
    (Z : Config N) : particleField Kε (fun i => Z (σ i)) = fun i => particleField Kε Z (σ i) := by
  funext i
  simp only [particleField, particleForce]
  congr 2
  refine Finset.sum_equiv σ (fun j => ?_) (fun j _ => rfl)
  simp

/-- Permutation symmetry of the particle flow (A.I6.10, E10): for a Lipschitz cutoff kernel the
flow commutes with relabelling of particles. -/
theorem isParticleFlow_comp_perm {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (σ : Equiv.Perm (Fin N))
    (t : ℝ) (Z : Config N) : Φ t (fun i => Z (σ i)) = fun i => Φ t Z (σ i) := by
  have hF := hK.particleField_lipschitz N
  have key : (fun s => Φ s (fun i => Z (σ i))) = fun s => fun i => Φ s Z (σ i) := by
    refine ode_global_unique hF (fun s => hΦ.deriv _ s) (fun s => ?_) ?_
    · rw [particleField_comp_perm]
      rw [hasDerivAt_pi]
      intro i
      exact hasDerivAt_pi.1 (hΦ.deriv Z s) (σ i)
    · funext i; simp [hΦ.zero]
  exact congrFun key t

/-- `F_N` is symmetric (A.I6.10, E10): `F_N(t, Z ∘ σ) = F_N(t, Z)`. -/
theorem jointDensity_exchangeable {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) (Z : Config N) :
    jointDensity Φ fin t (fun i => Z (σ i)) = jointDensity Φ fin t Z := by
  simp only [jointDensity]
  rw [isParticleFlow_comp_perm hK hΦ σ (-t) Z]
  exact Equiv.prod_comp σ (fun i => fin (Φ (-t) Z i))

/-- A product of identical `σ`-finite measures is invariant under relabelling of the coordinates. -/
theorem pi_map_perm {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    (Measure.pi (fun _ : Fin N => ν)).map (fun (Z : Fin N → α) i => Z (σ i)) =
      Measure.pi (fun _ : Fin N => ν) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun (Z : Fin N → α) (i : Fin N) => Z (σ i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun (Z : Fin N → α) (i : Fin N) => Z (σ i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => s (σ.symm i)) := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i; simpa using h (σ.symm i)
    · intro h i; simpa using h (σ i)
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => ν (s i))

/-- The law of `Z(t)` is invariant under relabelling (A.I6.10, E10), so that A.I6.9 applies. -/
theorem law_exchangeable {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ)
    (hfin_meas : Measurable fin) (hfin_nonneg : ∀ z, 0 ≤ fin z)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) := by
  have hσm : Measurable (fun (Z : Config N) i => Z (σ i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (σ i))
  have hΦm : Measurable (Φ t) :=
    ((continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
      (Continuous.prodMk_right t)).measurable
  have hsf : SigmaFinite (initialMeasure fin) := by
    unfold initialMeasure; infer_instance
  rw [Measure.map_map hσm hΦm]
  have : ((fun (Z : Config N) i => Z (σ i)) ∘ Φ t) = Φ t ∘ (fun (Z : Config N) i => Z (σ i)) := by
    funext Z
    exact (isParticleFlow_comp_perm hK hΦ σ t Z).symm
  rw [this, ← Measure.map_map hΦm hσm]
  congr 1
  exact pi_map_perm (initialMeasure fin) σ

/-- `ent(law of Z(t) | f_t^{⊗N}) = E λ(t)` (A.I6.10, E9): for a classical solution `f` with datum
`f_in` of the short class and any `Φ` flow of a cutoff kernel, the relative entropy of the law of
`Z(t)` against `(f_t dz)^{⊗N}` equals the expectation of `λ(t)` under the initial law. -/
theorem klDiv_law_eq_integral_logRatio {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) {Kε : Pos → Pos}
    (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ)
    (hint : Integrable (logRatio Φ f fin t) (initialLaw fin N)) :
    klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) =
      ENNReal.ofReal (∫ Z₀, logRatio Φ f fin t Z₀ ∂initialLaw fin N) := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hK.lipConst_nonneg
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hfm : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
  have hfpos : ∀ z, 0 < f t z := vpSolution_pos hω hfin hf hf0 t
  have hmass : ∫ z, f t z = 1 := vp_mass_eq_one hω hfin hf hf0 t
  have hflowm : ∀ u, Measurable (Φ u) := fun u =>
    ((continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
      (Continuous.prodMk_right u)).measurable
  -- probability measures
  have hprob1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfin.integrable
        (Filter.Eventually.of_forall fun z => (hfin.pos z).le), hfin.integral_eq_one]
    simp
  have hprob_t : IsProbabilityMeasure (initialMeasure (f t)) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable t)
        (Filter.Eventually.of_forall fun z => (hf.nonneg t z)), hmass]
    simp
  have hprobL : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  have hprobR : IsProbabilityMeasure (productLaw f t N) := by
    have : IsProbabilityMeasure (initialLaw (f t) N) := by unfold initialLaw; infer_instance
    exact this
  -- the densities
  set F : Config N → ℝ := jointDensity Φ fin t with hF
  set r : Config N → ℝ := fun Z => ∏ i, f t (Z i) with hr
  have hFm : Measurable F :=
    Finset.measurable_prod _ (fun i _ => hfinm.comp ((measurable_pi_apply i).comp (hflowm (-t))))
  have hrm : Measurable r :=
    Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))
  have hFpos : ∀ Z, 0 < F Z := fun Z => Finset.prod_pos (fun i _ => hfin.pos _)
  have hrpos : ∀ Z, 0 < r Z := fun Z => Finset.prod_pos (fun i _ => hfpos _)
  set g : Config N → ℝ := fun Z => F Z / r Z with hg
  have hgm : Measurable g := hFm.div hrm
  have hgpos : ∀ Z, 0 < g Z := fun Z => div_pos (hFpos Z) (hrpos Z)
  have hlaw := law_eq_withDensity_jointDensity hε hC₀ hK hΦ hfinm (fun z => (hfin.pos z).le) t
  have hR : productLaw f t N =
      volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  have hρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    Finset.measurable_prod _ (fun i _ =>
      (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i))
  have hgm' : Measurable (fun Z => ENNReal.ofReal (g Z)) := ENNReal.measurable_ofReal.comp hgm
  have hlaw' : (initialLaw fin N).map (Φ t) =
      (productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z)) := by
    rw [hlaw, hR, ← withDensity_mul _ hρm hgm']
    congr 1
    funext Z
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hf.nonneg t _)), ← ENNReal.ofReal_mul
      (Finset.prod_nonneg (fun i _ => (hf.nonneg t _)))]
    congr 1
    simp only [hg]
    rw [mul_div_cancel₀ _ (hrpos Z).ne']
  have hmassg : ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) = 1 := by
    have h1 : ∫⁻ Z, ENNReal.ofReal (g Z) ∂(productLaw f t N) =
        ((productLaw f t N).withDensity (fun Z => ENNReal.ofReal (g Z))) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, ← hlaw', Measure.map_apply (hflowm t) MeasurableSet.univ]
    simp
  have hlogeq : ∀ Z₀, Real.log (g (Φ t Z₀)) = logRatio Φ f fin t Z₀ := by
    intro Z₀
    simp only [logRatio, hg, hF, hr]
    rw [Real.log_div (hFpos _).ne' (hrpos _).ne']
  have hint' : Integrable (fun Z => Real.log (g Z))
      ((productLaw f t N).withDensity fun Z => ENNReal.ofReal (g Z)) := by
    rw [← hlaw']
    refine (integrable_map_measure (g := fun Z => Real.log (g Z))
      (Real.measurable_log.comp hgm).aestronglyMeasurable (hflowm t).aemeasurable).2 ?_
    show Integrable (fun Z₀ => Real.log (g (Φ t Z₀))) (initialLaw fin N)
    refine hint.congr (Filter.Eventually.of_forall fun Z₀ => ?_)
    exact (hlogeq Z₀).symm
  rw [hlaw', klDiv_withDensity_eq_integral_log (productLaw f t N) g hgm hgpos hmassg hint', ← hlaw',
    integral_map (φ := Φ t) (f := fun Z => Real.log (g Z)) (hflowm t).aemeasurable
      (Real.measurable_log.comp hgm).aestronglyMeasurable]
  simp_rw [hlogeq]

end CoulombCutoff
