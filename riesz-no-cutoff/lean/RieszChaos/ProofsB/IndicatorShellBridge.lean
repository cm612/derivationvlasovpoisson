module

public import RieszChaos.ProofsB.ShellAssembly
public import RieszChaos.ProofsB.PulledBackJointIntegrable

/-!
# Indicator-shell decomposition bridge

This module bridges the indicator-cut shell estimates (the form produced by
the `ShellNorm` / `ShellNormFar` steps at dyadic radii) to the assembled
dyadic decomposition of the time-integrated pulled-back kernel.

The shells are the exact disjoint annuli
`2^{-(j+1)} < |x_r(z) - x_r(z')| ≤ 2^{-j}` (`j : ℕ`), and the far/centring
piece is `|x_r(z) - x_r(z')| > 1` minus the field term.  Their finite sums
telescope exactly to the truncated raw kernel `1_{d > 2^{-N}} K`, converge
pointwise to the pulled-back kernel, and (by dominated convergence along
time, using joint integrability of the pulled-back kernel) their time
integrals converge a.e. to the time-integrated pulled-back kernel.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

set_option linter.style.haveILetI false

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Definitions of the indicator decomposition -/

/-- Raw attraction part of the pulled-back linearised kernel:
`⟪ψ_r(Φ_{r,0} z), K(x_r(z) - x_r(z'))⟫`. -/
noncomputable def m12RawKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f r (Φ r 0 z),
    rieszKernel α (position (Φ r 0 z) - position (Φ r 0 z'))⟫_ℝ

/-- Field/centring part of the pulled-back linearised kernel:
`⟪ψ_r(Φ_{r,0} z), E_r(x_r(z))⟫`. -/
noncomputable def m12FieldKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z _z' : Phase) : ℝ :=
  ⟪velocityScore f r (Φ r 0 z), rieszField α f r (position (Φ r 0 z))⟫_ℝ

lemma m12_pulledBackKernel_eq (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) :
    pulledBackKernel α f Φ r z z' =
      m12RawKernel α f Φ r z z' - m12FieldKernel α f Φ r z z' := by
  unfold pulledBackKernel linearisedKernel linearisedForceKernel m12RawKernel m12FieldKernel
  rw [inner_sub_right]

/-- Relative spatial distance of the two characteristics at time `r`. -/
noncomputable def m12RelDist (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ)
    (p : Phase × Phase) : ℝ :=
  ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖

/-- The dyadic shell `a/2 < |x_r(z) - x_r(z')| ≤ a`. -/
noncomputable def m12ShellSet (Φ : ℝ → ℝ → Phase → Phase) (a r : ℝ) :
    Set (Phase × Phase) :=
  {p | a / 2 < m12RelDist Φ r p ∧ m12RelDist Φ r p ≤ a}

/-- The closed ball `|x_r(z) - x_r(z')| ≤ a`. -/
noncomputable def m12BallSet (Φ : ℝ → ℝ → Phase → Phase) (a r : ℝ) :
    Set (Phase × Phase) :=
  {p | m12RelDist Φ r p ≤ a}

/-- `j`-th dyadic indicator shell at radius `a = 2^{-j}`. -/
noncomputable def m12ShellKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) : ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    m12RawKernel α f Φ r z z' *
      Set.indicator (m12ShellSet Φ ((2 : ℝ) ^ (-(j : ℝ))) r)
        (fun _ => (1 : ℝ)) (z, z')

/-- The far/centring piece: raw kernel on `|x_r(z)-x_r(z')| > 1` minus the
field term. -/
noncomputable def m12FarKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    m12RawKernel α f Φ r z z' *
        Set.indicator {p : Phase × Phase | 1 < m12RelDist Φ r p}
          (fun _ => (1 : ℝ)) (z, z') -
      m12FieldKernel α f Φ r z z'

/-- Partial kernel: far piece plus the first `N` indicator shells. -/
noncomputable def m12PartialKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) : ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    m12FarKernel α f Φ r z z' +
      ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z'

/-! ## Pointwise telescoping and convergence -/

lemma m12_two_rpow_succ_half (j : ℕ) :
    (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) / 2 := by
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  rw [show -((j : ℝ) + 1) = -(j : ℝ) + (-1) by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num [Real.rpow_neg_one]
  ring

lemma m12_indicator_real (a d : ℝ) (ha : 0 < a) :
    (if a / 2 < d ∧ d ≤ a then (1 : ℝ) else 0) =
      (if d ≤ a then (1 : ℝ) else 0) - (if d ≤ a / 2 then (1 : ℝ) else 0) := by
  by_cases h1 : d ≤ a / 2
  · have h2 : d ≤ a := by linarith
    have h3 : ¬ (a / 2 < d ∧ d ≤ a) := fun h => by linarith [h.1, h1]
    simp [h1, h2]
  · by_cases h2 : d ≤ a
    · have h3 : a / 2 < d := lt_of_not_ge h1
      simp [h1, h2, h3]
    · have h3 : ¬ (a / 2 < d ∧ d ≤ a) := fun h => h2 h.2
      simp [h1, h2]

lemma m12_shell_indicator_eq (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) (r : ℝ)
    (p : Phase × Phase) :
    Set.indicator (m12ShellSet Φ ((2 : ℝ) ^ (-(j : ℝ))) r)
        (fun _ => (1 : ℝ)) p =
      Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-(j : ℝ))) r)
          (fun _ => (1 : ℝ)) p -
        Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) r)
          (fun _ => (1 : ℝ)) p := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hd := m12_indicator_real ((2 : ℝ) ^ (-(j : ℝ))) (m12RelDist Φ r p) hpos
  rw [m12_two_rpow_succ_half j]
  simpa only [Set.indicator_apply, m12ShellSet, m12BallSet, Set.mem_ofPred_eq, Pi.one_apply] using hd

lemma m12_far_indicator_eq (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ)
    (p : Phase × Phase) :
    Set.indicator {q : Phase × Phase | 1 < m12RelDist Φ r q}
        (fun _ => (1 : ℝ)) p =
      (1 : ℝ) - Set.indicator (m12BallSet Φ 1 r) (fun _ => (1 : ℝ)) p := by
  by_cases h : p ∈ m12BallSet Φ 1 r
  · have hnot : ¬ (1 < m12RelDist Φ r p) := by
      have : m12RelDist Φ r p ≤ 1 := h
      linarith
    rw [Set.indicator_of_mem (show p ∈ m12BallSet Φ 1 r from h)]
    have hnotmem : p ∉ {q : Phase × Phase | 1 < m12RelDist Φ r q} := hnot
    rw [Set.indicator_of_notMem hnotmem]
    norm_num
  · have hgt : 1 < m12RelDist Φ r p := by
      have : ¬ m12RelDist Φ r p ≤ 1 := h
      linarith
    rw [Set.indicator_of_notMem (show p ∉ m12BallSet Φ 1 r from h)]
    have hmem : p ∈ {q : Phase × Phase | 1 < m12RelDist Φ r q} := hgt
    rw [Set.indicator_of_mem hmem]
    norm_num

/-- Preimage form of the shell indicator. -/
lemma m12_shell_indicator_preimage (Φ : ℝ → ℝ → Phase → Phase) (a r : ℝ)
    (z z' : Phase) :
    Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioc (a / 2) a)
        (fun _ => (1 : ℝ)) r =
      Set.indicator (m12ShellSet Φ a r) (fun _ => (1 : ℝ)) (z, z') := by
  by_cases h : a / 2 < m12RelDist Φ r (z, z') ∧ m12RelDist Φ r (z, z') ≤ a
  · rw [Set.indicator_of_mem (show r ∈ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc (a / 2) a) from h)]
    rw [Set.indicator_of_mem (show (z, z') ∈ m12ShellSet Φ a r from h)]
  · rw [Set.indicator_of_notMem (show r ∉ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc (a / 2) a) from h)]
    rw [Set.indicator_of_notMem (show (z, z') ∉ m12ShellSet Φ a r from h)]

/-- Preimage form of the ball indicator. -/
lemma m12_ball_indicator_preimage (Φ : ℝ → ℝ → Phase → Phase) (a r : ℝ)
    (z z' : Phase) :
    Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Iic a)
        (fun _ => (1 : ℝ)) r =
      Set.indicator (m12BallSet Φ a r) (fun _ => (1 : ℝ)) (z, z') := by
  by_cases h : m12RelDist Φ r (z, z') ≤ a
  · rw [Set.indicator_of_mem (show r ∈ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Iic a) from h)]
    rw [Set.indicator_of_mem (show (z, z') ∈ m12BallSet Φ a r from h)]
  · rw [Set.indicator_of_notMem (show r ∉ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Iic a) from h)]
    rw [Set.indicator_of_notMem (show (z, z') ∉ m12BallSet Φ a r from h)]

/-- Preimage form of the far indicator. -/
lemma m12_far_indicator_preimage (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ)
    (z z' : Phase) :
    Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioi 1)
        (fun _ => (1 : ℝ)) r =
      Set.indicator {p : Phase × Phase | 1 < m12RelDist Φ r p}
        (fun _ => (1 : ℝ)) (z, z') := by
  by_cases h : 1 < m12RelDist Φ r (z, z')
  · rw [Set.indicator_of_mem (show r ∈ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioi 1) from h)]
    rw [Set.indicator_of_mem (show (z, z') ∈ {p : Phase × Phase | 1 < m12RelDist Φ r p} from h)]
  · rw [Set.indicator_of_notMem (show r ∉ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioi 1) from h)]
    rw [Set.indicator_of_notMem (show (z, z') ∉ {p : Phase × Phase | 1 < m12RelDist Φ r p} from h)]

/-- Telescoping of the indicator shell weights. -/
lemma m12_sum_shell_eq (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (r : ℝ) (z z' : Phase) :
    ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z' =
      m12RawKernel α f Φ r z z' *
        (Set.indicator (m12BallSet Φ 1 r) (fun _ => (1 : ℝ)) (z, z') -
          Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-(N : ℝ))) r)
            (fun _ => (1 : ℝ)) (z, z')) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [m12ShellKernel, m12_shell_indicator_eq Φ N r (z, z')]
      ring

/-- The partial kernel is the raw kernel cut to `d > 2^{-N}` minus the field
term. -/
lemma m12_partialKernel_eq (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (r : ℝ) (z z' : Phase) :
    m12PartialKernel α f Φ N r z z' =
      m12RawKernel α f Φ r z z' *
          (1 - Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-(N : ℝ))) r)
            (fun _ => (1 : ℝ)) (z, z')) -
        m12FieldKernel α f Φ r z z' := by
  unfold m12PartialKernel m12FarKernel
  rw [m12_sum_shell_eq α f Φ N r z z', m12_far_indicator_eq Φ r (z, z')]
  ring

/-- The partial kernels converge pointwise to the pulled-back kernel. -/
lemma m12_tendsto_partialKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) :
    Tendsto (fun N : ℕ => m12PartialKernel α f Φ N r z z') atTop
      (𝓝 (pulledBackKernel α f Φ r z z')) := by
  set d : ℝ := m12RelDist Φ r (z, z') with hddef
  have hdiff : ∀ N : ℕ,
      pulledBackKernel α f Φ r z z' - m12PartialKernel α f Φ N r z z' =
        Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-(N : ℝ))) r)
          (fun _ => (1 : ℝ)) (z, z') * m12RawKernel α f Φ r z z' := by
    intro N
    rw [m12_pulledBackKernel_eq, m12_partialKernel_eq]
    ring
  rcases eq_or_ne d 0 with hzero | hne
  · have hraw0 : m12RawKernel α f Φ r z z' = 0 := by
      have hd0 : m12RelDist Φ r (z, z') = 0 := by rw [← hddef]; exact hzero
      have hvec : position (Φ r 0 z) - position (Φ r 0 z') = 0 := norm_eq_zero.mp hd0
      simp [m12RawKernel, hvec, rieszKernel_zero]
    have hconst : (fun N : ℕ => m12PartialKernel α f Φ N r z z') =
        fun _ : ℕ => pulledBackKernel α f Φ r z z' := by
      funext N
      have h := hdiff N
      rw [hraw0, mul_zero] at h
      exact (sub_eq_zero.mp h).symm
    rw [hconst]
    exact tendsto_const_nhds
  · have hpos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have htend0 : Tendsto (fun N : ℕ => (2 : ℝ) ^ (-(N : ℝ))) atTop (𝓝 0) := by
      have h1 : (fun N : ℕ => (2 : ℝ) ^ (-(N : ℝ))) =
          fun N : ℕ => ((1 / 2 : ℝ) ^ N) := by
        funext N
        have hmul : (-(N : ℝ)) = (-(1 : ℝ)) * (N : ℝ) := by ring
        rw [hmul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ))) N]
        have hbase : (2 : ℝ) ^ (-(1 : ℝ)) = (1 / 2 : ℝ) := by
          norm_num [Real.rpow_neg_one]
        rw [hbase]
      rw [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-(N : ℝ)) < d :=
      htend0.eventually (gt_mem_nhds hpos)
    have heq : (fun N : ℕ => m12PartialKernel α f Φ N r z z') =ᶠ[atTop]
        (fun _ : ℕ => pulledBackKernel α f Φ r z z') := by
      filter_upwards [hev] with N hN
      have hind : Set.indicator (m12BallSet Φ ((2 : ℝ) ^ (-(N : ℝ))) r)
          (fun _ => (1 : ℝ)) (z, z') = 0 := by
        have hnotmem : (z, z') ∉ m12BallSet Φ ((2 : ℝ) ^ (-(N : ℝ))) r := by
          have : ¬ m12RelDist Φ r (z, z') ≤ (2 : ℝ) ^ (-(N : ℝ)) := by
            rw [← hddef]; exact not_le.mpr hN
          exact this
        exact Set.indicator_of_notMem hnotmem _
      have h := hdiff N
      rw [hind, zero_mul] at h
      exact (sub_eq_zero.mp h).symm
    exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds

/-! ## Time-integral representation and slice integrability -/

/-- On `[0,s]` with `s ≥ 0`, the pointwise time integral is the Bochner
integral against `volume.restrict (uIoc 0 s)`. -/
lemma m12_timeIntegratedKernel_eq_restrict (K : ℝ → Phase → Phase → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (z z' : Phase) :
    timeIntegratedKernel K 0 s z z' =
      ∫ r, K r z z' ∂(volume.restrict (Set.uIoc 0 s)) := by
  unfold timeIntegratedKernel
  rw [intervalIntegral.integral_of_le hs]
  change (∫ r in Set.Ioc 0 s, K r z z' ∂volume) =
    ∫ r, K r z z' ∂(volume.restrict (Set.uIoc 0 s))
  rw [Set.uIoc_of_le hs]

/-- Joint integrability of the pulled-back kernel over `(0,s] × (μ₀ × μ₀)`
against the product measure, obtained from `pulledBackKernel_jointIntegrable`
with the constant test function `1 ∈ L²(μ₀)`. -/
lemma m12_pulledBackKernel_jointIntegrable_one
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let μ0 : Measure Phase := vlasovMeasure f 0
  let one : Lp ℝ 2 μ0 := Lp.const 2 μ0 (1 : ℝ)
  have h := pulledBackKernel_jointIntegrable hbase hα hframe h0s h0 hs one one
  have hone : (one : Phase → ℝ) =ᵐ[μ0] fun _ => (1 : ℝ) :=
    Lp.coeFn_const (p := 2) (μ := μ0) (c := (1 : ℝ))
  have h1 : (fun p : Phase × Phase => (one : Phase → ℝ) p.1) =ᵐ[μ0.prod μ0]
      fun _ => (1 : ℝ) := by
    simpa [Function.comp_def] using
      (Measure.quasiMeasurePreserving_fst (μ := μ0) (ν := μ0)).ae_eq_comp hone
  have h2 : (fun p : Phase × Phase => (one : Phase → ℝ) p.2) =ᵐ[μ0.prod μ0]
      fun _ => (1 : ℝ) := by
    simpa [Function.comp_def] using
      (Measure.quasiMeasurePreserving_snd (μ := μ0) (ν := μ0)).ae_eq_comp hone
  have hpair : (fun p : Phase × Phase => (one : Phase → ℝ) p.1 * (one : Phase → ℝ) p.2)
      =ᵐ[μ0.prod μ0] fun _ => (1 : ℝ) := by
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, one_mul]
  have hpair' : (fun q : ℝ × (Phase × Phase) =>
      (one : Phase → ℝ) q.2.2 * (one : Phase → ℝ) q.2.1)
      =ᵐ[(volume.restrict (Set.uIoc 0 s)).prod (μ0.prod μ0)] fun _ => (1 : ℝ) := by
    have hcomp := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Set.uIoc 0 s)) (ν := μ0.prod μ0)).ae_eq_comp hpair
    simpa [Function.comp_def, mul_comm] using hcomp
  refine h.congr ?_
  filter_upwards [hpair'] with q hq
  show pulledBackKernel α f Φ q.1 q.2.1 q.2.2 * (one : Phase → ℝ) q.2.2 *
      (one : Phase → ℝ) q.2.1 = pulledBackKernel α f Φ q.1 q.2.1 q.2.2
  rw [mul_assoc, hq, mul_one]

/-- The restricted time measure on `(0,s]` is a finite measure. -/
lemma m12_isFiniteMeasure_restrict_uIoc {s : ℝ} (hs : 0 ≤ s) :
    IsFiniteMeasure (volume.restrict (Set.uIoc 0 s)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_uIoc]
  simp [abs_of_nonneg hs]

/-- For fixed `z, z'`, the field kernel is continuous in time on the profile
interval. -/
lemma m12_continuousOn_fieldKernel (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => m12FieldKernel α f Φ r z z') (profileTimeInterval T) := by
  have hscore : ContinuousOn (fun r : ℝ => velocityScore f r (Φ r 0 z))
      (profileTimeInterval T) := by
    have hmap : ContinuousOn (fun r : ℝ => (r, Φ r 0 z)) (profileTimeInterval T) :=
      continuousOn_id.prodMk (pr_flow_time_continuousOn hframe z)
    have hmap2 : MapsTo (fun r : ℝ => (r, Φ r 0 z)) (profileTimeInterval T)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact (pr_score_continuousOn hbase.toC2).comp hmap hmap2
  have hfield : ContinuousOn (fun r : ℝ => rieszField α f r (position (Φ r 0 z)))
      (profileTimeInterval T) := by
    have hmap : ContinuousOn (fun r : ℝ => (r, position (Φ r 0 z))) (profileTimeInterval T) :=
      continuousOn_id.prodMk
        (continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z))
    have hmap2 : MapsTo (fun r : ℝ => (r, position (Φ r 0 z))) (profileTimeInterval T)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact (rieszField_continuousOn hα hbase).comp hmap hmap2
  have hinner : ContinuousOn
      (fun r : ℝ => ⟪velocityScore f r (Φ r 0 z),
        rieszField α f r (position (Φ r 0 z))⟫_ℝ) (profileTimeInterval T) :=
    hscore.inner hfield
  simpa [m12FieldKernel] using hinner

/-- For fixed `z, z'`, the relative distance is continuous in time on the
profile interval. -/
lemma m12_continuousOn_relDist (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => m12RelDist Φ r (z, z')) (profileTimeInterval T) := by
  have hz : ContinuousOn (fun r : ℝ => position (Φ r 0 z)) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z)
  have hz' : ContinuousOn (fun r : ℝ => position (Φ r 0 z')) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z')
  simpa [m12RelDist] using (hz.sub hz').norm

/-- For fixed `z, z'`, the field kernel is integrable in time on `(0,s]`. -/
lemma m12_field_slice_integrable (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) (z z' : Phase) :
    Integrable (fun r : ℝ => m12FieldKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s)) := by
  haveI hfin := m12_isFiniteMeasure_restrict_uIoc (s := s) h0s
  have hsub : Set.uIoc 0 s ⊆ profileTimeInterval T := by
    intro r hr
    rw [Set.uIoc_of_le h0s] at hr
    exact ⟨le_of_lt hr.1, hr.2.trans hs.2⟩
  have hcont : ContinuousOn (fun r : ℝ => m12FieldKernel α f Φ r z z')
      (Set.uIoc 0 s) :=
    (m12_continuousOn_fieldKernel hbase hα hframe z z').mono hsub
  have hae : AEStronglyMeasurable (fun r : ℝ => m12FieldKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s)) :=
    hcont.aemeasurable measurableSet_uIoc |>.aestronglyMeasurable
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨E, hE0, hE⟩ := pr_field_bounded hbase.toC2
  refine Integrable.of_bound hae (B * E) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  have hrmem : r ∈ profileTimeInterval T := hsub hr
  have hsB : ‖velocityScore f r (Φ r 0 z)‖ ≤ B := hB r hrmem (Φ r 0 z)
  have hfE : ‖rieszField α f r (position (Φ r 0 z))‖ ≤ E := hE r hrmem _
  calc ‖m12FieldKernel α f Φ r z z'‖
      = ‖⟪velocityScore f r (Φ r 0 z),
          rieszField α f r (position (Φ r 0 z))⟫_ℝ‖ := rfl
    _ ≤ ‖velocityScore f r (Φ r 0 z)‖ *
          ‖rieszField α f r (position (Φ r 0 z))‖ := norm_inner_le_norm _ _
    _ ≤ B * E := mul_le_mul hsB hfE (norm_nonneg _) hB0

/-- The raw kernel slice is integrable in time for a.e. `p`, from joint
integrability of the pulled-back kernel and uniform boundedness of the field
term. -/
lemma m12_raw_slice_integrable_ae (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Integrable (fun r : ℝ => m12RawKernel α f Φ r p.1 p.2)
        (volume.restrict (Set.uIoc 0 s)) := by
  have hjoint := m12_pulledBackKernel_jointIntegrable_one hbase hα hframe h0 hs h0s
  filter_upwards [hjoint.prod_left_ae] with p hp
  have hfield := m12_field_slice_integrable hbase hα hframe hs h0s p.1 p.2
  have hfun : (fun r : ℝ => m12RawKernel α f Φ r p.1 p.2) =
      fun r : ℝ => pulledBackKernel α f Φ r p.1 p.2 +
        m12FieldKernel α f Φ r p.1 p.2 := by
    funext r
    rw [m12_pulledBackKernel_eq]
    ring
  rw [hfun]
  exact hp.add hfield

/-- An indicator of a measurable preimage under an a.e.-measurable real
function is a.e. strongly measurable. -/
lemma m12_indicator_preimage_aestronglyMeasurable {d : ℝ → ℝ} {ν : Measure ℝ}
    (hd : AEMeasurable d ν) {S : Set ℝ} (hS : MeasurableSet S) :
    AEStronglyMeasurable (Set.indicator (d ⁻¹' S) (fun _ => (1 : ℝ))) ν := by
  rw [aestronglyMeasurable_indicator_iff₀ (hd.nullMeasurableSet_preimage hS)]
  exact aestronglyMeasurable_const

/-- The shell kernel slice is integrable in time whenever the raw slice is. -/
lemma m12_shell_slice_integrable (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (h0s : 0 ≤ s) (j : ℕ) {z z' : Phase}
    (hraw : Integrable (fun r : ℝ => m12RawKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s))) :
    Integrable (fun r : ℝ => m12ShellKernel α f Φ j r z z')
      (volume.restrict (Set.uIoc 0 s)) := by
  have hsub : Set.uIoc 0 s ⊆ profileTimeInterval T := by
    intro r hr
    rw [Set.uIoc_of_le h0s] at hr
    exact ⟨le_of_lt hr.1, hr.2.trans hs.2⟩
  have hcont : ContinuousOn (fun r : ℝ => m12RelDist Φ r (z, z'))
      (Set.uIoc 0 s) :=
    (m12_continuousOn_relDist hframe z z').mono hsub
  have hd : AEMeasurable (fun r : ℝ => m12RelDist Φ r (z, z'))
      (volume.restrict (Set.uIoc 0 s)) :=
    hcont.aemeasurable measurableSet_uIoc
  have hS : MeasurableSet (Set.Ioc ((2 : ℝ) ^ (-(j : ℝ)) / 2) ((2 : ℝ) ^ (-(j : ℝ)))) :=
    measurableSet_Ioc
  have hind : AEStronglyMeasurable
      (fun r : ℝ => Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc ((2 : ℝ) ^ (-(j : ℝ)) / 2) ((2 : ℝ) ^ (-(j : ℝ))))
        (fun _ => (1 : ℝ)) r) (volume.restrict (Set.uIoc 0 s)) :=
    m12_indicator_preimage_aestronglyMeasurable hd hS
  have hbound : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 s)),
      ‖Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc ((2 : ℝ) ^ (-(j : ℝ)) / 2) ((2 : ℝ) ^ (-(j : ℝ))))
        (fun _ => (1 : ℝ)) r‖ ≤ (1 : ℝ) := by
    filter_upwards with r
    by_cases hr : r ∈ ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc ((2 : ℝ) ^ (-(j : ℝ)) / 2) ((2 : ℝ) ^ (-(j : ℝ))))
    · rw [Set.indicator_of_mem hr]; simp
    · rw [Set.indicator_of_notMem hr]; simp
  have hmul := hraw.bdd_mul hind hbound
  have hfun : (fun r : ℝ => Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹'
        Set.Ioc ((2 : ℝ) ^ (-(j : ℝ)) / 2) ((2 : ℝ) ^ (-(j : ℝ))))
        (fun _ => (1 : ℝ)) r * m12RawKernel α f Φ r z z') =
      fun r : ℝ => m12ShellKernel α f Φ j r z z' := by
    funext r
    rw [mul_comm]
    simp only [m12ShellKernel]
    rw [m12_shell_indicator_preimage Φ ((2 : ℝ) ^ (-(j : ℝ))) r z z']
  rwa [hfun] at hmul

/-- The far/centring kernel slice is integrable in time whenever the raw and
field slices are. -/
lemma m12_far_slice_integrable (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (h0s : 0 ≤ s) {z z' : Phase}
    (hraw : Integrable (fun r : ℝ => m12RawKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s)))
    (hfield : Integrable (fun r : ℝ => m12FieldKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s))) :
    Integrable (fun r : ℝ => m12FarKernel α f Φ r z z')
      (volume.restrict (Set.uIoc 0 s)) := by
  have hsub : Set.uIoc 0 s ⊆ profileTimeInterval T := by
    intro r hr
    rw [Set.uIoc_of_le h0s] at hr
    exact ⟨le_of_lt hr.1, hr.2.trans hs.2⟩
  have hcont : ContinuousOn (fun r : ℝ => m12RelDist Φ r (z, z'))
      (Set.uIoc 0 s) :=
    (m12_continuousOn_relDist hframe z z').mono hsub
  have hd : AEMeasurable (fun r : ℝ => m12RelDist Φ r (z, z'))
      (volume.restrict (Set.uIoc 0 s)) :=
    hcont.aemeasurable measurableSet_uIoc
  have hind : AEStronglyMeasurable
      (fun r : ℝ => Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioi 1)
        (fun _ => (1 : ℝ)) r) (volume.restrict (Set.uIoc 0 s)) :=
    m12_indicator_preimage_aestronglyMeasurable hd measurableSet_Ioi
  have hbound : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 s)),
      ‖Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioi 1)
        (fun _ => (1 : ℝ)) r‖ ≤ (1 : ℝ) := by
    filter_upwards with r
    by_cases hr : r ∈ (fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioi 1
    · rw [Set.indicator_of_mem hr]; simp
    · rw [Set.indicator_of_notMem hr]; simp
  have hmul := hraw.bdd_mul hind hbound
  have hfun : m12FarKernel α f Φ =
      fun r z z' => Set.indicator ((fun r => m12RelDist Φ r (z, z')) ⁻¹' Set.Ioi 1)
          (fun _ => (1 : ℝ)) r * m12RawKernel α f Φ r z z' -
        m12FieldKernel α f Φ r z z' := by
    funext r z z'
    rw [mul_comm]
    simp only [m12FarKernel]
    rw [m12_far_indicator_preimage Φ r z z']
  rw [hfun]
  exact hmul.sub hfield

/-! ## Linearity of time integration and dominated convergence -/

/-- All slices (pulled-back, raw, field, shells, far) are integrable in time
for almost every `p`. -/
lemma m12_all_slice_integrable_ae (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Integrable (fun r : ℝ => pulledBackKernel α f Φ r p.1 p.2)
          (volume.restrict (Set.uIoc 0 s)) ∧
        Integrable (fun r : ℝ => m12RawKernel α f Φ r p.1 p.2)
          (volume.restrict (Set.uIoc 0 s)) ∧
        Integrable (fun r : ℝ => m12FieldKernel α f Φ r p.1 p.2)
          (volume.restrict (Set.uIoc 0 s)) ∧
        (∀ j : ℕ, Integrable (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2)
          (volume.restrict (Set.uIoc 0 s))) ∧
        Integrable (fun r : ℝ => m12FarKernel α f Φ r p.1 p.2)
          (volume.restrict (Set.uIoc 0 s)) := by
  have hjoint := m12_pulledBackKernel_jointIntegrable_one hbase hα hframe h0 hs h0s
  filter_upwards [hjoint.prod_left_ae] with p hp
  have hfield := m12_field_slice_integrable hbase hα hframe hs h0s p.1 p.2
  have hraw : Integrable (fun r : ℝ => m12RawKernel α f Φ r p.1 p.2)
      (volume.restrict (Set.uIoc 0 s)) := by
    have hfun : (fun r : ℝ => m12RawKernel α f Φ r p.1 p.2) =
        fun r : ℝ => pulledBackKernel α f Φ r p.1 p.2 +
          m12FieldKernel α f Φ r p.1 p.2 := by
      funext r; rw [m12_pulledBackKernel_eq]; ring
    rw [hfun]; exact hp.add hfield
  refine ⟨hp, hraw, hfield, fun j => ?_, ?_⟩
  · exact m12_shell_slice_integrable hframe hs h0s j hraw
  · exact m12_far_slice_integrable hframe hs h0s hraw hfield

/-- Convert integrability against `volume.restrict (uIoc 0 s)` into interval
integrability on `0..s`. -/
lemma m12_intervalIntegrable_of_integrable {g : ℝ → ℝ} {s : ℝ} (h0s : 0 ≤ s)
    (hg : Integrable g (volume.restrict (Set.uIoc 0 s))) :
    IntervalIntegrable g volume 0 s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0s]
  change Integrable g (volume.restrict (Set.Ioc 0 s))
  rwa [Set.uIoc_of_le h0s] at hg

/-- Finite-sum linearity of the time-integrated indicator decomposition, for
almost every pair `(z,z')`. -/
lemma m12_hadd (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) (N : ℕ) :
    Function.uncurry
        (timeIntegratedKernel
          (fun r z z' => m12FarKernel α f Φ r z z' +
            ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z') 0 s)
      =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
        fun p : Phase × Phase =>
          timeIntegratedKernel (m12FarKernel α f Φ) 0 s p.1 p.2 +
            ∑ j ∈ Finset.range N,
              timeIntegratedKernel (m12ShellKernel α f Φ j) 0 s p.1 p.2 := by
  filter_upwards [m12_all_slice_integrable_ae hbase hα hframe h0 hs h0s] with p hp
  obtain ⟨hpull, hraw, hfield, hshell, hfar⟩ := hp
  have hfarI : IntervalIntegrable (fun r : ℝ => m12FarKernel α f Φ r p.1 p.2)
      volume 0 s := m12_intervalIntegrable_of_integrable h0s hfar
  have hshellI : ∀ j ∈ Finset.range N,
      IntervalIntegrable (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2)
        volume 0 s :=
    fun j _ => m12_intervalIntegrable_of_integrable h0s (hshell j)
  have hsumI : IntervalIntegrable
      (fun r : ℝ => ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r p.1 p.2)
      volume 0 s := by
    have h := IntervalIntegrable.sum (Finset.range N) hshellI
    have hfun : (∑ j ∈ Finset.range N,
        (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2)) =
        fun r : ℝ => ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r p.1 p.2 := by
      funext r; simp [Finset.sum_apply]
    rw [← hfun]
    exact h
  have hlin1 := intervalIntegral.integral_add hfarI hsumI
  have hlin2 := intervalIntegral.integral_finsetSum hshellI
  simp only [Function.uncurry, timeIntegratedKernel]
  rw [hlin1, hlin2]

/-- Dominated convergence of the time-integrated partial kernels to the
time-integrated pulled-back kernel, for almost every `(z,z')`. -/
lemma m12_hconv (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Tendsto (fun N : ℕ =>
          timeIntegratedKernel
            (fun r z z' => m12FarKernel α f Φ r z z' +
              ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z') 0 s p.1 p.2)
        atTop
        (𝓝 (timeIntegratedKernel (pulledBackKernel α f Φ) 0 s p.1 p.2)) := by
  haveI hfin := m12_isFiniteMeasure_restrict_uIoc (s := s) h0s
  let ν : Measure ℝ := volume.restrict (Set.uIoc 0 s)
  filter_upwards [m12_all_slice_integrable_ae hbase hα hframe h0 hs h0s] with p hp
  obtain ⟨hpull, hraw, hfield, hshell, hfar⟩ := hp
  let bound : ℝ → ℝ := fun r =>
    ‖pulledBackKernel α f Φ r p.1 p.2‖ + ‖m12RawKernel α f Φ r p.1 p.2‖
  have hbound_int : Integrable bound ν := hpull.norm.add hraw.norm
  have hcont : ContinuousOn (fun r : ℝ => m12RelDist Φ r p) (profileTimeInterval T) :=
    m12_continuousOn_relDist hframe p.1 p.2
  have hsub : Set.uIoc 0 s ⊆ profileTimeInterval T := by
    intro r hr
    rw [Set.uIoc_of_le h0s] at hr
    exact ⟨le_of_lt hr.1, hr.2.trans hs.2⟩
  have hd : AEMeasurable (fun r : ℝ => m12RelDist Φ r p) ν :=
    (hcont.mono hsub).aemeasurable measurableSet_uIoc
  have hmeas_ind : ∀ N : ℕ,
      AEStronglyMeasurable
        (fun r : ℝ => Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
          Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r) ν :=
    fun N => m12_indicator_preimage_aestronglyMeasurable hd measurableSet_Iic
  have hF_meas : ∀ N : ℕ,
      AEStronglyMeasurable
        (fun r : ℝ => m12PartialKernel α f Φ N r p.1 p.2) ν := by
    intro N
    have hEq : (fun r : ℝ => m12PartialKernel α f Φ N r p.1 p.2) =
        fun r : ℝ => pulledBackKernel α f Φ r p.1 p.2 -
          Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
            Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r *
            m12RawKernel α f Φ r p.1 p.2 := by
      funext r
      rw [m12_partialKernel_eq α f Φ N r p.1 p.2,
        m12_pulledBackKernel_eq α f Φ r p.1 p.2,
        m12_ball_indicator_preimage Φ ((2 : ℝ) ^ (-(N : ℝ))) r p.1 p.2]
      ring
    rw [hEq]
    exact hpull.aestronglyMeasurable.sub
      ((hmeas_ind N).mul hraw.aestronglyMeasurable)
  have hbound : ∀ N : ℕ, ∀ᵐ r ∂ν,
      ‖m12PartialKernel α f Φ N r p.1 p.2‖ ≤ bound r := by
    intro N
    filter_upwards with r
    have hEq : m12PartialKernel α f Φ N r p.1 p.2 =
        pulledBackKernel α f Φ r p.1 p.2 -
          Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
            Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r *
            m12RawKernel α f Φ r p.1 p.2 := by
      rw [m12_partialKernel_eq α f Φ N r p.1 p.2,
        m12_pulledBackKernel_eq α f Φ r p.1 p.2,
        m12_ball_indicator_preimage Φ ((2 : ℝ) ^ (-(N : ℝ))) r p.1 p.2]
      ring
    have hind_le : ‖Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
            Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r‖ ≤ 1 := by
      have hae := hmeas_ind N
      -- pointwise indicator norm bound
      by_cases h : r ∈ ((fun r => m12RelDist Φ r p) ⁻¹' Set.Iic ((2 : ℝ) ^ (-(N : ℝ))))
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    calc ‖m12PartialKernel α f Φ N r p.1 p.2‖
        = ‖pulledBackKernel α f Φ r p.1 p.2 -
              Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
                Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r *
                m12RawKernel α f Φ r p.1 p.2‖ := by rw [hEq]
      _ ≤ ‖pulledBackKernel α f Φ r p.1 p.2‖ +
            ‖Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
              Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r *
              m12RawKernel α f Φ r p.1 p.2‖ := norm_sub_le _ _
      _ ≤ ‖pulledBackKernel α f Φ r p.1 p.2‖ +
            ‖m12RawKernel α f Φ r p.1 p.2‖ := by
          have hmul_le : ‖Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
                Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r *
                m12RawKernel α f Φ r p.1 p.2‖ ≤ ‖m12RawKernel α f Φ r p.1 p.2‖ := by
            rw [norm_mul]
            calc ‖Set.indicator ((fun r => m12RelDist Φ r p) ⁻¹'
                  Set.Iic ((2 : ℝ) ^ (-(N : ℝ)))) (fun _ => (1 : ℝ)) r‖ *
                  ‖m12RawKernel α f Φ r p.1 p.2‖
                ≤ 1 * ‖m12RawKernel α f Φ r p.1 p.2‖ :=
                  mul_le_mul_of_nonneg_right hind_le (norm_nonneg _)
              _ = ‖m12RawKernel α f Φ r p.1 p.2‖ := one_mul _
          exact add_le_add (le_refl _) hmul_le
  have hlim : ∀ᵐ r ∂ν,
      Tendsto (fun N : ℕ => m12PartialKernel α f Φ N r p.1 p.2) atTop
        (𝓝 (pulledBackKernel α f Φ r p.1 p.2)) :=
    Filter.Eventually.of_forall fun r => m12_tendsto_partialKernel α f Φ r p.1 p.2
  have hDCT := tendsto_integral_of_dominated_convergence (F := fun N r =>
      m12PartialKernel α f Φ N r p.1 p.2)
    (f := fun r => pulledBackKernel α f Φ r p.1 p.2)
    (μ := ν) bound hF_meas hbound_int hbound hlim
  -- transfer interval integrals to restricted-measure integrals
  have hEqT : ∀ N : ℕ,
      timeIntegratedKernel
          (fun r z z' => m12FarKernel α f Φ r z z' +
            ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z') 0 s p.1 p.2 =
        ∫ r, m12PartialKernel α f Φ N r p.1 p.2 ∂ν := by
    intro N
    exact m12_timeIntegratedKernel_eq_restrict
      (fun r z z' => m12FarKernel α f Φ r z z' +
        ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z') h0s p.1 p.2
  have hEqTlim : timeIntegratedKernel (pulledBackKernel α f Φ) 0 s p.1 p.2 =
      ∫ r, pulledBackKernel α f Φ r p.1 p.2 ∂ν :=
    m12_timeIntegratedKernel_eq_restrict (pulledBackKernel α f Φ) h0s p.1 p.2
  have hDCT' : Tendsto (fun N : ℕ =>
      ∫ r, m12PartialKernel α f Φ N r p.1 p.2 ∂ν) atTop
      (𝓝 (∫ r, pulledBackKernel α f Φ r p.1 p.2 ∂ν)) := hDCT
  rw [hEqTlim]
  exact Filter.Tendsto.congr'
    (Filter.Eventually.of_forall fun N => (hEqT N).symm) hDCT'

/-! ## Assembly of `ShellKernelBound` from indicator shell bounds -/

set_option linter.unusedVariables false in
/-- Indicator-shell bounds (far part `≤ Cfar s`, dyadic shell `j` at radius
`2^{-j}` with `≤ Csh √s 2^{-j(2-α)}`) imply `ShellKernelBound D t`. -/
theorem m12_shellKernelBound_of_indicator_bounds
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) {t Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (ht : t ∈ profileTimeInterval T)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ≤
          Csh * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)))
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ≤ Cfar * s) :
    ShellKernelBound D t := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  refine shellKernelBound_of_shell_decomp hbase hα hα2 D (le_trans hCsh (le_max_left Csh Cfar)) ht ?_
  intro s hs
  have h0s : 0 ≤ s := hs.1
  have hsProf : s ∈ profileTimeInterval T := ⟨h0s, by linarith [hs.2, ht.2]⟩
  have hCmax : 0 ≤ max Csh Cfar := le_trans hCsh (le_max_left _ _)
  refine ⟨timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s,
    fun j => timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s,
    (hFar s hs).1, ?_, fun j => (hShell j s hs).1, fun j => ?_, ?_⟩
  · calc kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s)
        ≤ Cfar * s := (hFar s hs).2
      _ ≤ max Csh Cfar * s :=
          mul_le_mul_of_nonneg_right (le_max_right Csh Cfar) h0s
  · calc kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s)
        ≤ Csh * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := (hShell j s hs).2
      _ ≤ max Csh Cfar * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := by
          gcongr
          exact le_max_left Csh Cfar
  · filter_upwards [m12_hconv hbase hα D.frame h0 hsProf h0s,
      ae_all_iff.2 fun N => m12_hadd hbase hα D.frame h0 hsProf h0s N] with p hp hN
    exact Filter.Tendsto.congr'
      (Filter.Eventually.of_forall fun N => by simpa [Function.uncurry] using hN N) hp

/-- Frozen `A_t` closing term from the indicator-shell bounds. -/
theorem m12_A_t_hilbertSchmidt_selfAdjoint_positive_of_indicator_bounds
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (ht : t ∈ profileTimeInterval T)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ≤
          Csh * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)))
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ≤ Cfar * s) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht
    (m12_shellKernelBound_of_indicator_bounds hbase hα hα2 D hCsh hCfar ht hShell hFar)

/-- Frozen `sigma_sub_one` closing term from the indicator-shell bounds. -/
theorem m12_sigma_sub_one_hilbertSchmidt_of_indicator_bounds
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (ht : t ∈ profileTimeInterval T)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12ShellKernel α f D.Φ j) 0 s) ≤
          Csh * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)))
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (m12FarKernel α f D.Φ) 0 s) ≤ Cfar * s) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (m12_shellKernelBound_of_indicator_bounds hbase hα hα2 D hCsh hCfar ht hShell hFar)

end RieszChaos.ProofsB
