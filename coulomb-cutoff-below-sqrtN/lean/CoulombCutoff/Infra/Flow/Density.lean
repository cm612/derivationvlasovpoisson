module

public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Infra.Flow.Group
public import CoulombCutoff.Infra.Flow.Existence

/-!
# The joint density `F_N` is the density of the law of `Z(t)`

Infrastructure I2, nodes A.I2.5, A.I2.6 (PLAN §3, S6). Realises rev4 R4.2.2 ("`F_N` is constant
along the flow") and the statement-layer clause that `F_N(t)` is the density of the law of the
particle system at time `t` (used in eq:transfer R4.2.7, in the entropy identity
`Ent = E λ` of R4.2.9 and in the exchangeability of A.I6.10).
Lean form: with `F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)` (A.Set.15, not defined explicitly in the paper).
Hypotheses: `f_in` measurable and nonnegative, the flow of a cutoff kernel with `ε > 0`.

Main declarations: `law_eq_withDensity_jointDensity`, `jointDensity_zero`,
`jointDensity_comp_flow`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- Fubini for a finite product measure with product integrand, `[0, ∞]`-valued version of
`integral_fin_nat_prod_eq_prod` (bookkeeping for A.I2.5). -/
theorem lintegral_fin_prod_pi {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp']
          · simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
          · exact (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- The product initial law has density `∏ ofReal (f_in Z_i)` with respect to Lebesgue measure on
`Config N` (bookkeeping for A.I2.5). -/
theorem initialLaw_eq_withDensity {N : ℕ} {fin : Phase → ℝ} (hmeas : Measurable fin) :
    initialLaw fin N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (fin (Z i))) := by
  have hf : Measurable (fun z => ENNReal.ofReal (fin z)) := ENNReal.measurable_ofReal.comp hmeas
  have : SigmaFinite (initialMeasure fin) := by
    unfold initialMeasure; infer_instance
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hg : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (fin (Z i))) :=
    Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (fin (Z i))) =
      fun Z => ∏ i, (s i).indicator (fun z => ENNReal.ofReal (fin z)) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i, hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hvol : (volume : Measure (Config N)) = Measure.pi (fun _ : Fin N => (volume : Measure Phase)) :=
    rfl
  rw [hind, hvol, lintegral_fin_prod_pi (μ := fun _ : Fin N => (volume : Measure Phase))
    (fun _ => (s _).indicator (fun z => ENNReal.ofReal (fin z)))
    (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i)]
  show _ = (volume.withDensity _) (s i)
  rw [withDensity_apply _ (hs i)]

/-- Push-forward of a density under a measure preserving injection with a two-sided inverse
(bookkeeping for A.I2.5). -/
theorem map_withDensity_of_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T S : X → X} (hT : MeasurePreserving T μ μ) (hemb : MeasurableEmbedding T)
    (hS : ∀ x, S (T x) = x) (g : X → ENNReal) :
    (μ.withDensity g).map T = μ.withDensity (g ∘ S) := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, ← hT.setLIntegral_comp_preimage_emb hemb (g ∘ S) s]
  simp [hS]

/-- A.I2.5 (S6 clause, Liouville): the law of `Z(t)` under the product initial law has density
`F_N(t)` with respect to Lebesgue measure. -/
theorem law_eq_withDensity_jointDensity {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {fin : Phase → ℝ} (hmeas : Measurable fin)
    (hnn : ∀ z, 0 ≤ fin z) (t : ℝ) :
    (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)) := by
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹)) (particleField (N := N) Kε) :=
    LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact particleField_sub_le hε hC₀ hK Z Z'
  have hF := (isParticleFlow_iff_isFlow Kε Φ).1 hΦ
  have hmp := particleFlow_measurePreserving hε hC₀ hK hΦ t
  have hmp' := particleFlow_measurePreserving hε hC₀ hK hΦ (-t)
  have hemb : MeasurableEmbedding (Φ t) :=
    (MeasurableEquiv.mk ⟨Φ t, Φ (-t), flow_neg_comp hL hF t, fun x => by
      simpa using flow_neg_comp hL hF (-t) x⟩ hmp.measurable hmp'.measurable).measurableEmbedding
  rw [initialLaw_eq_withDensity hmeas,
    map_withDensity_of_measurePreserving hmp hemb (S := Φ (-t)) (flow_neg_comp hL hF t) ]
  congr 1
  funext Z
  simp only [Function.comp_apply, jointDensity]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hnn _]


/-- A.I2.6 (R4.2.2): `F_N(0, Z) = ∏ f_in(Z_i)`. -/
theorem jointDensity_zero {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ) (Z : Config N) :
    jointDensity Φ fin 0 Z = ∏ i, fin (Z i) := by
  simp [jointDensity, hΦ.zero]

/-- A.I2.6 (R4.2.2, `F_N` is constant along the flow): `F_N(t, Φ_t Z₀) = ∏ f_in((Z₀)_i)`. -/
theorem jointDensity_comp_flow {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ) (t : ℝ) (Z₀ : Config N) :
    jointDensity Φ fin t (Φ t Z₀) = ∏ i, fin (Z₀ i) := by
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹)) (particleField (N := N) Kε) :=
    LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact particleField_sub_le hε hC₀ hK Z Z'
  simp [jointDensity, flow_neg_comp hL ((isParticleFlow_iff_isFlow Kε Φ).1 hΦ)]

end CoulombCutoff
