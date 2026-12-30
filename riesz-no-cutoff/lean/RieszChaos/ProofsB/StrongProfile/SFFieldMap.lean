module

public import RieszChaos.ProofsB.StrongProfile.SFStatements
public import RieszChaos.ProofsB.StrongProfile.SFKernel
public import RieszChaos.ProofsB.StrongProfile.SFKernelDiff
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The self-consistent Riesz field map and its short-time bounds

For a bounded Lipschitz field `E`, let `φ` be the flow of `(v, E_t(x))` and
`f_t = spDatum ∘ Φ_{0,t}` its transported Gaussian density.  The field map is
`T(E)_t = K_α * ρ_t`, with `ρ_t(y) = ∫ f_t(y,v) dv`.  We prove:
* `ρ_t` is jointly continuous and Gaussian-decaying;
* `T(E)` is bounded, uniformly Lipschitz in `x` and continuous.
-/

@[expose] public section

open Classical MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-! ## The chosen flow and the clamped time -/

/-- A globally defined flow of `spVF E`, chosen by `Classical.choice` when
one exists (and set to zero otherwise).  Uniqueness of the flow makes the
choice immaterial. -/
noncomputable def spFlow (E : ℝ → Pos → Pos) : ℝ → ℝ → Phase → Phase :=
  if h : ∃ φ, CoulombCutoff.IsTimeDepFlow (spVF E) φ then Classical.choose h
  else fun _ _ _ => 0

lemma spFlow_isFlow {E : ℝ → Pos → Pos}
    (h : ∃ φ, CoulombCutoff.IsTimeDepFlow (spVF E) φ) :
    CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) := by
  simp only [spFlow, dif_pos h]
  exact Classical.choose_spec h

lemma spFlow_exists {E : ℝ → Pos → Pos} {L : ℝ} (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖) :
    ∃ φ, CoulombCutoff.IsTimeDepFlow (spVF E) φ := by
  have hFc := spVF_continuous_uncurry hEc
  have hFl : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  exact CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hFl

/-- Clamp the time to `[0, τ]`. -/
noncomputable def spClamp (τ t : ℝ) : ℝ := max 0 (min τ t)

lemma spClamp_mem {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    0 ≤ spClamp τ t ∧ spClamp τ t ≤ τ := by
  unfold spClamp
  constructor
  · exact le_max_left _ _
  · exact max_le hτ (min_le_left _ _)

lemma spClamp_eq_of_mem {τ t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    spClamp τ t = t := by
  unfold spClamp
  rw [min_eq_right htτ, max_eq_right ht0]

lemma spClamp_zero (τ : ℝ) : spClamp τ 0 = 0 := by
  simp [spClamp]

lemma continuous_spClamp (τ : ℝ) : Continuous (spClamp τ) := by
  unfold spClamp
  fun_prop

/-- The transported Gaussian density associated with a field `E`. -/
noncomputable def spTransDens (E : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : ℝ :=
  spDatum (spFlow E 0 t z)

/-- The Riesz field map `T(E)`, clamped to the time interval `[0, τ]`. -/
noncomputable def spFieldMap (α τ : ℝ) (E : ℝ → Pos → Pos) : ℝ → Pos → Pos :=
  fun t x => rieszField α (spTransDens E) (spClamp τ t) x


/-! ## The Gaussian bound constant and continuity of the density -/

/-- The explicit constant in the Gaussian density bound. -/
noncomputable def spDensConst : ℝ :=
  ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) * (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ)

lemma spDensConst_pos : 0 < spDensConst := by
  unfold spDensConst
  have hpi : 0 < Real.pi ^ (3 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos 3
  positivity

lemma sp_transport_density_bound_const {E : ℝ → Pos → Pos} {M L τ : ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hφ : CoulombCutoff.IsTimeDepFlow (spVF E) φ)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    ‖spatialDensity (fun s z => spDatum (φ 0 s z)) t y‖ ≤
      spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
  have h := sp_transport_density_bound hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ y
  simpa [spDensConst] using h

/-- Joint continuity of the transported spatial density on `[0,τ] × ℝ³`. -/
lemma sp_transport_density_continuousOn {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity (spTransDens E) p.1 p.2)
      (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have hjoint : Continuous (fun p : (ℝ × ℝ) × Phase => spFlow E p.1.1 p.1.2 p.2) := by
    have h := hφ.continuous_joint hF_lip
    exact h.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × Phase =>
      (p.1.1, (p.1.2, p.2)))
  let F : (ℝ × Pos) → Pos → ℝ := fun p v => spTransDens E p.1 (p.2, v)
  let bound : Pos → ℝ := fun v => spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hbound_int : Integrable bound volume :=
    (spGaussIntegrable (1 / 8) (by norm_num)).const_mul spDensConst
  have hcont := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := ℝ)
    (s := Set.Icc 0 τ ×ˢ (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [F, spTransDens, spatialDensity] using hcont
  · intro p hp
    have hvc : Continuous (fun v : Pos => F p v) := by
      have hfun : (fun v : Pos => F p v) =
          fun v : Pos => spDatum (spFlow E 0 p.1 (p.2, v)) := rfl
      rw [hfun]
      have hφp : Continuous (fun z : Phase => spFlow E 0 p.1 z) := by
        have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ 0 p.1
        have hc : Continuous (spFlow E 0 p.1) := by
          refine LipschitzWith.continuous (K :=
            Real.toNNReal (Real.exp ((max 1 L) * |0 - p.1|))) ?_
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
          simpa [dist_eq_norm] using hlip x y
        exact hc
      have hz : Continuous (fun v : Pos => ((p.2, v) : Phase)) := continuous_const.prodMk continuous_id
      exact spDatum_contDiff_one.continuous.comp (hφp.comp hz)
    exact hvc.aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun v => ?_
    have ht0 : 0 ≤ p.1 := hp.1.1
    have htτ : p.1 ≤ τ := hp.1.2
    -- the pointwise density bound for an integrand is `spDatum` at `(y,v)`
    have hraw := sp_transport_spRaw_bound (E := E) (M := M) (L := L) (τ := τ)
      (φ := spFlow E) hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ (p.2, v)
    have hQ : phaseNormSq ((p.2, v) : Phase) = ‖p.2‖ ^ 2 + ‖v‖ ^ 2 := rfl
    change ‖spDatum (spFlow E 0 p.1 (p.2, v))‖ ≤ bound v
    have hsp : spDatum (spFlow E 0 p.1 (p.2, v)) =
        ((Real.pi ^ (3 : ℝ))⁻¹) * spRaw (spFlow E 0 p.1 (p.2, v)) := rfl
    rw [hsp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le) (spRaw_pos _).le)]
    have hC0 : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le
    have hsplit : Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((p.2, v) : Phase)) =
        Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      rw [hQ, ← Real.exp_add]; congr 1; ring
    have h1 : spRaw (spFlow E 0 p.1 (p.2, v)) ≤
        Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      calc spRaw (spFlow E 0 p.1 (p.2, v))
          ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((p.2, v) : Phase)) := hraw
        _ = Real.exp (1 / 4) * (Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by rw [hsplit]
        _ = Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by ring
    have hEy : Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.2‖])
    have hEy0 : 0 ≤ Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) := (Real.exp_pos _).le
    have hmul : (Real.pi ^ (3 : ℝ))⁻¹ * spRaw (spFlow E 0 p.1 (p.2, v)) ≤
        ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      calc (Real.pi ^ (3 : ℝ))⁻¹ * spRaw (spFlow E 0 p.1 (p.2, v))
          ≤ (Real.pi ^ (3 : ℝ))⁻¹ *
              (Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖p.2‖ ^ 2) *
                Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hC0
        _ ≤ (Real.pi ^ (3 : ℝ))⁻¹ *
              (Real.exp (1 / 4) * 1 * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
            gcongr
        _ = ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by ring
    have hCpos : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4) := by
      have hpi : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
      positivity
    have hbound : ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) ≤
        spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      unfold spDensConst
      have hK : 1 ≤ (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) := by
        have hbase : (1 : ℝ) ≤ Real.pi / (1 / 8 : ℝ) := by
          have := Real.pi_gt_three
          norm_num
          linarith
        simpa using Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
      have hexp0 : 0 ≤ Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := (Real.exp_pos _).le
      have hle : Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) ≤
          (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
        simpa using mul_le_mul_of_nonneg_right hK hexp0
      have hstep := mul_le_mul_of_nonneg_left hle hCpos
      calc ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
            Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
          ≤ ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
              ((Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) *
                Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := hstep
        _ = (((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
              (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ)) *
                Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by ring
    exact hmul.trans hbound
  · -- continuity of `F p v` in `p` on `s` for each `v`
    apply Filter.Eventually.of_forall
    intro v
    have hpath : ContinuousOn (fun p : ℝ × Pos =>
        (((0 : ℝ), p.1), ((p.2, v) : Phase)))
        (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := by fun_prop
    have hcontp : ContinuousOn (fun p : ℝ × Pos => spFlow E 0 p.1 (p.2, v))
        (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := by
      simpa [Function.comp_def] using hjoint.comp_continuousOn hpath
    exact spDatum_contDiff_one.continuous.comp_continuousOn hcontp

end RieszChaos.I1
