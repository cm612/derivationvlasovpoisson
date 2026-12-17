module

public import CoulombCutoff.Long.S4Pair.AssemblyAux
public import CoulombCutoff.Short.S4Average.AssemblyFlowAux
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Density
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Proposition 5 of rev3: `P` along the particle flow and `∫ R` (node B.2.1)

Auxiliary results for the assembly `log_correction_of_pieces` (Proposition 5, `prop:log`, rev3
L668-681, L1509-1517; node B.2.1): the clauses of Proposition 5 that concern trajectories.
Route (rev3 L1509-1517: "all derivatives above can be taken almost everywhere ... the reference
flows preserve volume, so Fubini gives the kernel derivatives"; the same argument as the rev4
assembly `Pfixed_flow_identity`, A.S4.23b):
* `ae_traj_regular_basic`: if `P` is locally Lipschitz and a.e. differentiable on `[0, T] × Config N`
  (B.4.15 (1)-(3)) and the derivative of `s ↦ P(s, Φ_s Z₀)` is bounded by `M₀` wherever the path
  `s ↦ tl(s, Φ_s Z₀)` is differentiable (B.4.15 (4)), then for a.e. `Z₀` and a.e. `t ∈ (0, T)`:
  `P` is differentiable at `(t, Φ_t Z₀)` (volume preservation, `ae_ae_flow_of_ae_prod`), its
  derivative along the field has size `≤ M₀`, and the path is differentiable at `t` (Rademacher in
  one variable, the path being Lipschitz on `[0, T]`);
* `flow_identity_flowDerivCap`: hence `P(t, Φ_t Z₀) - P(s, Φ_s Z₀) = ∫_s^t Q` with
  `Q = flowDerivCap` (absolute continuity, `ftc_of_absolutelyContinuous_ae`);
* `ae_traj_regSet`: with the a.e. differentiability of the §4 objects (an input), almost every
  time of almost every trajectory is regular;
* `int_logR_le`: the event `∫_0^{t_*} R > a` is contained, up to a `volume`-null set, in the event
  of `int_R_small` (B.4.14) (`R ≤ Rlong` at the regular points, `‖∫ R‖ₑ ≤ ∫⁻ ‖R‖ₑ`).
Also: facts on the particle flow of a cutoff kernel (`IsCutoffKernel.nonneg_C₀`,
`IsParticleFlow.long_facts`), and `initialLaw ≪ volume` for a datum of `eq:data`.

Differs from the paper: none in substance (the a.e. statements are explicit).

Main declarations: `ae_traj_regular_basic`, `flow_identity_flowDerivCap`, `ae_traj_regSet`,
`int_logR_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### The particle flow of a cutoff kernel -/

/-- The Lipschitz constant `C₀` of a cutoff kernel is nonnegative. -/
theorem IsCutoffKernel.nonneg_C₀ {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) : 0 ≤ C₀ := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ : ∃ x : Pos, x ≠ 0 := exists_ne 0
  have h1 := hK.lipschitz x 0
  have h2 : 0 < ‖x - 0‖ := by simpa using hx
  have h3 : C₀ * (ε ^ 3)⁻¹ * ‖x - 0‖ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by positivity)) h2
  linarith [norm_nonneg (Kε x - Kε 0)]

/-- The particle field of a cutoff kernel is globally Lipschitz. -/
theorem particleField_lipschitzWith {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) :
    LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹)) (particleField (N := N) Kε) := by
  have hC₀ := hK.nonneg_C₀ hε
  exact LipschitzWith.of_dist_le_mul fun Z Z' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'

/-- Facts on the particle flow of a cutoff kernel (A.I1.2, A.I1.4, A.I2.4): group law, joint
continuity, volume preservation, continuity of the field. -/
theorem IsParticleFlow.long_facts {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) :
    (∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z)) ∧ Continuous (Function.uncurry Φ) ∧
      (∀ t, MeasurePreserving (Φ t) volume volume) ∧
      Continuous (particleField Kε : Config N → Config N) := by
  have hL := particleField_lipschitzWith (N := N) hε hK
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  exact ⟨flow_add hL hF, continuous_flow hL hF,
    particleFlow_measurePreserving hε (hK.nonneg_C₀ hε) hK hΦ, hL.continuous⟩

/-- Two particle flows of a cutoff kernel coincide (A.I1.2). -/
theorem IsParticleFlow.eq_of_cutoffKernel {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) {Φ Ψ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    (hΨ : IsParticleFlow Kε Ψ) : Φ = Ψ :=
  flow_unique (particleField_lipschitzWith (N := N) hε hK) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)
    ((isParticleFlow_iff_isFlow _ Ψ).1 hΨ)

/-- Along a trajectory of a flow with the group law, `shiftPath` through `(t, Φ_t Z₀)` is the path
`s ↦ tl(s, Φ_s Z₀)`. -/
theorem shiftPath_flow {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hg : ∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z)) (tl : ℝ → Config N → Config N) (t : ℝ)
    (Z₀ : Config N) : shiftPath Φ tl t (Φ t Z₀) = fun s => tl s (Φ s Z₀) := by
  funext s
  simp only [shiftPath, ← hg, sub_add_cancel]

/-- A datum of `eq:data` is continuous (`f_in = W ((f_in/W)^{1/2})²`). -/
theorem IsLongDatum.continuous_fin_aux {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) : Continuous fin := by
  have hs := (h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)).1.continuous
  have hW : Continuous W := h.W_contDiff.continuous
  have e : fin = fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2 := by
    funext z
    have hW0 := h.W_pos z
    have hq : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hW0.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
    field_simp
  rw [e]
  exact hW.mul (hs.pow 2)

/-- `initialLaw ≪ volume` for a datum of `eq:data`. -/
theorem initialLaw_absolutelyContinuous_long {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) (N : ℕ) :
    initialLaw fin N ≪ (volume : Measure (Config N)) := by
  rw [initialLaw_eq_withDensity h.continuous_fin_aux.measurable]
  exact withDensity_absolutelyContinuous _ _

/-! ### Almost every time of almost every trajectory -/

/-- **Regularity along almost every trajectory** (B.2.1; rev3 L1509-1517): for a.e. `Z₀` and
a.e. `t ∈ (0, T)`, `P` is differentiable at `(t, Φ_t Z₀)`, its derivative along the field has size
`≤ M₀`, the path `s ↦ tl(s, Φ_s Z₀)` is differentiable at `t`, and the chain rule holds. -/
theorem ae_traj_regular_basic {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    (hF : Continuous (particleField Kε : Config N → Config N)) {T M₀ : ℝ}
    {P : ℝ → Config N → ℝ} {tl : ℝ → Config N → Config N}
    (htl : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2))
    (hdiff : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))),
      DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) p)
    (hbd : ∀ Z₀ : Config N, ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => P s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t → |q| ≤ M₀) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Φ t Z₀) ∧
      |fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Φ t Z₀)
          (1, particleField Kε (Φ t Z₀))| ≤ M₀ ∧
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t ∧
      HasDerivAt (fun s => P s (Φ s Z₀))
        (fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Φ t Z₀)
          (1, particleField Kε (Φ t Z₀))) t := by
  have hσ := config_sigmaFinite N
  have hG : MeasurableSet {q : ℝ × Config N |
      DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) q} :=
    measurableSet_of_differentiableAt ℝ _
  have hprod : (volume.restrict (Icc (0 : ℝ) T)).prod (volume : Measure (Config N)) =
      (volume : Measure (ℝ × Config N)).restrict (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h1 := ae_ae_flow_of_ae_prod hc hmp hG (I := Icc (0 : ℝ) T) (by rw [hprod]; exact hdiff)
  have h2 : ∀ Z₀ : Config N, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t := by
    intro Z₀
    obtain ⟨R, -, K, -, hγ⟩ := flow_traj_lipschitz hF hΦ hc T Z₀
    have hcpt : IsCompact ((fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T) :=
      isCompact_Icc.image_of_continuousOn hγ.continuousOn
    have hsub : (fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T ⊆
        Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)) := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨ht, mem_univ _⟩
    obtain ⟨L, hL⟩ := (htl.mono hsub).exists_lipschitzOnWith_of_compact hcpt
    have hmaps : MapsTo (fun t => ((t, Φ t Z₀) : ℝ × Config N)) (Icc (0 : ℝ) T)
        ((fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T) := mapsTo_image _ _
    have hcomp0 := LipschitzOnWith.comp hL hγ hmaps
    have hcomp : LipschitzOnWith (L * K) (fun s => tl s (Φ s Z₀)) (Icc (0 : ℝ) T) := hcomp0
    have hR := hcomp.ae_differentiableWithinAt_of_mem (μ := (volume : Measure ℝ))
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hR] with t ht htI
    exact (ht (Ioo_subset_Icc_self htI)).differentiableAt (Icc_mem_nhds htI.1 htI.2)
  filter_upwards [h1] with Z₀ hZ₀
  have hZ₀' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Φ t Z₀) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hZ₀
  have hIoo : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ Ioo (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hZ₀', h2 Z₀, hIoo] with t hd hp ht
  have hγ : HasDerivAt (fun s : ℝ => ((s, Φ s Z₀) : ℝ × Config N))
      ((1 : ℝ), particleField Kε (Φ t Z₀)) t :=
    (hasDerivAt_id t).prodMk (hΦ.deriv Z₀ t)
  have hder : HasDerivAt (fun s => P s (Φ s Z₀))
      (fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Φ t Z₀)
        (1, particleField Kε (Φ t Z₀))) t :=
    hd.hasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × Config N => P q.1 q.2)
      (f := fun s : ℝ => ((s, Φ s Z₀) : ℝ × Config N)) t hγ
  exact ⟨hd, hbd Z₀ t ht _ hder hp, hp, hder⟩

/-- **Clause "`P(t) - P(s) = ∫_s^t Q`" of Proposition 5** (B.2.1; rev3 L1509-1517, as rev4
`Pfixed_flow_identity`): for `P` locally Lipschitz and a.e. differentiable on `[0, T] × Config N`
with derivative along trajectories bounded by `M₀` (B.4.15), and `Q = flowDerivCap Kε P M₀`. -/
theorem flow_identity_flowDerivCap {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    (hF : Continuous (particleField Kε : Config N → Config N)) {T M₀ : ℝ}
    {P : ℝ → Config N → ℝ} {tl : ℝ → Config N → Config N}
    (htl : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2))
    (hP : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => P q.1 q.2))
    (hdiff : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))),
      DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) p)
    (hbd : ∀ Z₀ : Config N, ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => P s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t → |q| ≤ M₀) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc s T,
        IntervalIntegrable (fun r => flowDerivCap Kε P M₀ r (Φ r Z₀)) volume s t ∧
        P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, flowDerivCap Kε P M₀ r (Φ r Z₀) := by
  filter_upwards [ae_traj_regular_basic hΦ hc hmp hF htl hdiff hbd] with Z₀ hZ₀
  intro s hs t ht
  obtain ⟨R, -, K, -, hγ⟩ := flow_traj_lipschitz hF hΦ hc T Z₀
  have hcpt : IsCompact ((fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T) :=
    isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hsub : (fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T ⊆
      Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht, mem_univ _⟩
  obtain ⟨L, hL⟩ := (hP.mono hsub).exists_lipschitzOnWith_of_compact hcpt
  have hmaps : MapsTo (fun t => ((t, Φ t Z₀) : ℝ × Config N)) (Icc (0 : ℝ) T)
      ((fun t => ((t, Φ t Z₀) : ℝ × Config N)) '' Icc (0 : ℝ) T) := mapsTo_image _ _
  have hcomp0 := LipschitzOnWith.comp hL hγ hmaps
  have hcomp : LipschitzOnWith (L * K) (fun r => P r (Φ r Z₀)) (Icc (0 : ℝ) T) := hcomp0
  have hst : s ≤ t := ht.1
  have hac : AbsolutelyContinuousOnInterval (fun r => P r (Φ r Z₀)) s t := by
    refine (hcomp.mono ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs.1 ht.2
  refine ftc_of_absolutelyContinuous_ae hst hac ?_
  rw [ae_restrict_iff' measurableSet_Ioo] at hZ₀
  filter_upwards [hZ₀] with r hr hrst
  have hr0 : r ∈ Ioo (0 : ℝ) T := ⟨lt_of_le_of_lt hs.1 hrst.1, lt_of_lt_of_le hrst.2 ht.2⟩
  obtain ⟨hd, hb, -, hder⟩ := hr hr0
  have e : flowDerivCap Kε P M₀ r (Φ r Z₀) =
      fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (r, Φ r Z₀)
        (1, particleField Kε (Φ r Z₀)) := by
    unfold flowDerivCap
    simp only [hd, hb, and_self, ↓reduceIte]
  rw [e]
  exact hder

/-- **Almost every time of almost every trajectory is regular** (B.2.1): the basic regularity of
`ae_traj_regular_basic` for `P = Pfull N tl`, together with the a.e. differentiability of the §4
objects where the cutoff of `eq:inverse` is one (input `hX`). -/
theorem ae_traj_regSet (e : PairEnv) {Cb cc : ℝ} {N : ℕ} {T M₀ : ℝ}
    {tl Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow e.Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    (hF : Continuous (particleField e.Kε : Config N → Config N))
    (hg : ∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z))
    (htl : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2))
    (hdiff : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))),
      DifferentiableAt ℝ (fun q : ℝ × Config N => e.Pfull N tl q.1 q.2) p)
    (hbd : ∀ Z₀ : Config N, ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => e.Pfull N tl s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t → |q| ≤ M₀)
    (hX : ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      e.CutoffNear Cb cc N Φ t (Φ t Z₀) → e.ExtraDiff N t (tl t (Φ t Z₀))) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (t, Φ t Z₀) ∈ e.regSet Cb cc N T M₀ tl Φ := by
  filter_upwards [ae_traj_regular_basic hΦ hc hmp hF htl hdiff hbd, hX] with Z₀ h1 h2
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht
  refine ⟨ht, ht1.1, ht1.2.1, ?_, ht2⟩
  rw [shiftPath_flow hg]
  exact ht1.2.2.1

/-! ### `∫ R` -/

/-- **Clause "`∫_0^{t_*} R ≪ p`" of Proposition 5 from B.4.14** (B.2.1): if almost every time of
almost every trajectory is regular, the event `{∃ t_*, Cond, ∫_0^{t_*} R > a}` is contained, up to
a null set, in the event `{∃ t_*, Cond, ∫⁻_0^{t_*} Rlong > a}` of `int_R_small` (`R ≤ Rlong` at the
regular points, `R ≥ 0`, `a ≥ 0`). -/
theorem int_logR_le (e : PairEnv) {Cb cc : ℝ} (hCb : 0 ≤ Cb) {N : ℕ} {T M₀ M : ℝ} (hM : 0 ≤ M)
    {tl Φ : ℝ → Config N → Config N} {𝒢fun : ℝ → Config N → Finset (Fin N)}
    (hg : ∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z))
    {μ : Measure (Config N)} (hμ : μ ≪ volume)
    (hreg : ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (t, Φ t Z₀) ∈ e.regSet Cb cc N T M₀ tl Φ)
    (Cond : ℝ → Config N → Prop) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞}
    (hint : μ {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T, Cond ts Z₀ ∧
      ENNReal.ofReal a < ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal
        (e.Rlong Cb N t (tl t (Φ t Z₀)) (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i)
          (𝒢fun t (tl t (Φ t Z₀))))} ≤ b) :
    μ {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T, Cond ts Z₀ ∧
      a < ∫ t in (0 : ℝ)..ts, e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)} ≤ b := by
  set Bad := {Z₀ : Config N | ¬ ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
    (t, Φ t Z₀) ∈ e.regSet Cb cc N T M₀ tl Φ} with hBad_def
  have hBad : volume Bad = 0 := by
    have := hreg
    rw [ae_iff] at this
    exact this
  have hBadμ : μ Bad = 0 := hμ hBad
  refine (measure_mono (t := {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T, Cond ts Z₀ ∧
      ENNReal.ofReal a < ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal
        (e.Rlong Cb N t (tl t (Φ t Z₀)) (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i)
          (𝒢fun t (tl t (Φ t Z₀))))} ∪ Bad) ?_).trans
    ((measure_union_le _ Bad).trans ?_)
  · rintro Z₀ ⟨ts, hts, hC, hlt⟩
    by_cases hZ : Z₀ ∈ Bad
    · exact Or.inr hZ
    left
    refine ⟨ts, hts, hC, ?_⟩
    have hZ' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
        (t, Φ t Z₀) ∈ e.regSet Cb cc N T M₀ tl Φ := by
      by_contra h
      exact hZ h
    have hpos : 0 < ∫ t in (0 : ℝ)..ts, e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀) :=
      lt_of_le_of_lt ha hlt
    have hRnn : ∀ t, 0 ≤ e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀) := fun t =>
      e.logR_nonneg hCb cc N T M₀ hM tl Φ 𝒢fun t _
    -- `R ≤ Rlong` for a.e. `t ∈ [0, ts]`
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ts)),
        ENNReal.ofReal (e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)) ≤
          ENNReal.ofReal (e.Rlong Cb N t (tl t (Φ t Z₀))
            (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) (𝒢fun t (tl t (Φ t Z₀)))) := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hZ'
      have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({0} : Set ℝ) :=
        (Set.countable_singleton 0).ae_notMem volume
      have hT : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({T} : Set ℝ) :=
        (Set.countable_singleton T).ae_notMem volume
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hZ', h0, hT] with t ht ht0 htT htI
      have ht0' : t ≠ 0 := by simpa using ht0
      have htT' : t ≠ T := by simpa using htT
      have hmem : t ∈ Ioo (0 : ℝ) T :=
        ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0'), lt_of_le_of_ne (htI.2.trans hts.2) htT'⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have h := e.logR_le_RlongAt (M := M) (𝒢fun := 𝒢fun) (ht hmem)
      unfold PairEnv.RlongAt at h
      rwa [shiftPath_flow hg] at h
    calc ENNReal.ofReal a
        < ENNReal.ofReal (∫ t in (0 : ℝ)..ts, e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)) :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt
      _ = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) ts,
            e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)) := by
          rw [intervalIntegral.integral_of_le hts.1]
      _ ≤ ‖∫ t in Ioc (0 : ℝ) ts, e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) ts, ‖e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t in Ioc (0 : ℝ) ts,
            ENNReal.ofReal (e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)) := by
          refine lintegral_congr fun t => ?_
          exact Real.eNorm_eq_ofReal (hRnn t)
      _ ≤ ∫⁻ t in Icc (0 : ℝ) ts,
            ENNReal.ofReal (e.logR Cb cc N T M₀ M tl Φ 𝒢fun t (Φ t Z₀)) :=
          lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ _ := lintegral_mono_ae hae
  · rw [hBadμ, add_zero]
    exact hint

end CoulombCutoff
