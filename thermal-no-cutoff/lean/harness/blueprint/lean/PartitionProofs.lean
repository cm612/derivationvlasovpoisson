import Mathlib
import ThermalChaos.Partition.Repulsion
import ThermalChaos.Partition.Split
import CoulombCutoff.Infra.Probability.Superadditivity
import CoulombCutoff.Infra.Probability.Pinsker
import CoulombCutoff.Infra.Probability.Entropy

/-!
# Blueprint lemmas for `Partition/{Marked,Split,Repulsion}.lean` (Gate E2b, block P)

Plan lemmas (`sorry`) with the exact statements the writers have to prove, and the assemblies of the frozen
statements from them (PROVED, no `sorry`).  Routes, sizes, `[R]` marks and truth checks:
`harness/blueprint/E-PROOFS-MAIN.md`, section 1.  Names of the form `*_of_plan` are the frozen statement re-proved from the
plan lemmas (the writer copies the body into the frozen file).  Fully proved here: `pm_prob`, `pm_zero`, `pm_positions`
(from `pm_phase_fst`), `fm_marks_lower`, `bk_measurable`, `fixed_marks_partition_of_plan`, `gibbs_variational_proof` (the
frozen statement, complete), `laws_symmetric_of_plan` (complete), `block_marginal_tv_of_plan` (complete),
`repel_marginal_tv_of_plan`, `repel_energy_bound_of_plan`, `repel_global_of_plan`, `repel_entropy_identity_of_plan`,
`repel_kl_bound_of_plan`, `split_kernel_of_plan`, `jKernel_measurable`, `jKernel_potential_of_plan`,
`split_decomposition_of_plan`.
Part A imports needed in the frozen files (not present now): `CoulombCutoff.Infra.Probability.{Superadditivity,Pinsker,Entropy}`.
-/

namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem pm_prob (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N k : ℕ) (x : Fin N → Position g) : IsProbabilityMeasure (markedLaw g ρ k x) := by
  haveI := mu_probability g Cρ ρ hρ
  unfold markedLaw
  haveI : ∀ i : Fin N, IsProbabilityMeasure
      (if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ) := fun i => by
    split_ifs <;> infer_instance
  infer_instance

theorem pm_zero (g : Geometry) (ρ : Position g → ℝ) {N : ℕ} (x : Fin N → Position g) :
    markedLaw g ρ 0 x = Measure.pi (fun _ : Fin N => mu g ρ) := by
  unfold markedLaw
  simp

theorem pm_phase_fst (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    (phaseLaw g β ρ).map Prod.fst = mu g ρ := by
  sorry

theorem pm_positions (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    (initialLaw g β ρ N).map (fun Z i => (Z i).1) = Measure.pi (fun _ : Fin N => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  have h := pm_phase_fst g hg Cρ hCρ β hβ ρ hρ
  have hs : SigmaFinite (Measure.map (fun z : Phase g => z.1) (phaseLaw g β ρ)) := by
    rw [show (fun z : Phase g => z.1) = Prod.fst from rfl, h]; infer_instance
  unfold initialLaw
  have := Measure.pi_map_pi (μ := fun _ : Fin N => phaseLaw g β ρ)
    (f := fun _ => fun z : Phase g => z.1) (fun _ => measurable_fst.aemeasurable)
  rw [show (fun z : Phase g => z.1) = Prod.fst from rfl] at this
  simpa [h] using this

theorem markedLaw_facts_of_plan (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (β : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (k : ℕ) (x : Fin N → Position g) :
    IsProbabilityMeasure (markedLaw g ρ k x) ∧
    markedLaw g ρ 0 x = Measure.pi (fun _ : Fin N => mu g ρ) ∧
    (initialLaw g β ρ N).map (fun Z i => (Z i).1) = Measure.pi (fun _ : Fin N => mu g ρ) :=
  ⟨pm_prob g Cρ ρ hρ N k x, pm_zero g ρ x, pm_positions g hg Cρ hCρ β hβ ρ hρ N⟩


/-! ## FM. `fixed_marks_partition` -/

/-- Last `N - k` coordinates of an array (the non-prescribed ones). -/
def tail {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (X : Fin N → α) : Fin (N - k) → α :=
  fun i => X ⟨k + i.1, by have := i.2; omega⟩

theorem measurable_tail {α : Type*} [MeasurableSpace α] {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    Measurable (tail (α := α) (N := N) k hk) :=
  measurable_pi_iff.2 (fun _ => measurable_pi_apply _)

/-- FM1.  The last `N-k` coordinates of `markedLaw` are i.i.d. `mu`
(`Measure.pi_map_pi` after splitting `Fin N` with `Fin.natAdd`/`Fin.castLE`; the `dirac` factors are
integrated out because every factor is a probability measure).  60 lines [R] (index bookkeeping). -/
theorem fm_tail_law (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    {N : ℕ} (k : ℕ) (hk : k ≤ N) (x : Fin N → Position g) :
    (markedLaw g ρ k x).map (tail k hk) = Measure.pi (fun _ : Fin (N - k) => mu g ρ) := by
  sorry

/-- FM2.  Pure combinatorics, any kernel and measure: the centred sum splits into the pairs of
two free indices (`≥ k`) and the pairs with at least one mark `i < k` (`i < j`).  40 lines. -/
theorem fm_bkernel_tail {α : Type*} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ)
    {N : ℕ} (k : ℕ) (hk : k ≤ N) (X : Fin N → α) :
    Bkernel ν h N X = Bkernel ν h N (tail k hk X) +
      q N * ∑ i : Fin N, if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0 := by
  sorry

/-- FM3.  Each of the `≤ k N` mark terms is `≥ -2 b q` (`centered_facts`: `c ≥ -2b`). -/
theorem fm_marks_lower {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (X : Fin N → α) :
    -(2 * k * b) ≤ q N * ∑ i : Fin N,
      if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0 := by
  have hb : 0 ≤ b := hh.b_nonneg
  have hc : ∀ x y, -2 * b ≤ centered ν h x y := fun x y => ((centered_facts ν h b v hh).2.1 x y).2
  have hterm : ∀ i : Fin N, -(2 * b * N) * (if (i : ℕ) < k then (1:ℝ) else 0) ≤
      (if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true, mul_one]
      have h1 : ∑ j ∈ Finset.Ioi i, (-2 * b) ≤ ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) :=
        Finset.sum_le_sum (fun j _ => hc _ _)
      have h2 : ((Finset.Ioi i).card : ℝ) ≤ N := by
        have := Finset.card_le_univ (Finset.Ioi i)
        simpa using (Nat.cast_le (α := ℝ)).2 this
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      nlinarith
    · simp [hi]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, Finset.sum_boole] at hsum
  have hcard : (((Finset.univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < k)).card : ℝ) ≤ k := by
    have : ((Finset.univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < k)).card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N => (i : ℕ)) ?_ ?_
      · intro i hi; simpa using hi
      · intro i _ j _ hij; exact Fin.ext (by simpa using hij)
    simpa using (Nat.cast_le (α := ℝ)).2 this
  have hq : q N * N = 1 := by
    unfold q; field_simp
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 ≤ q N := by unfold q; positivity
  calc -(2 * (k:ℝ) * b) ≤ q N * (-(2 * b * N) * ((Finset.univ.filter (fun i : Fin N => (i:ℕ) < k)).card : ℝ)) := by
        have : -(2 * b * N) * (k:ℝ) ≤ -(2 * b * N) * ((Finset.univ.filter (fun i : Fin N => (i:ℕ) < k)).card : ℝ) := by
          apply mul_le_mul_of_nonpos_left hcard; have := mul_nonneg hb hNpos.le; linarith
        have h3 := mul_le_mul_of_nonneg_left this hq0
        have e : q N * (-(2 * b * N) * (k:ℝ)) = -(2 * (k:ℝ) * b) := by
          rw [show q N * (-(2 * b * N) * (k:ℝ)) = -(2 * b * k) * (q N * N) by ring, hq]; ring
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hq0

/-- FM4.  Measurability of `Bkernel` (needed for `lintegral_map`). -/
theorem bk_measurable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) :
    Measurable (fun X : Fin n → α => Bkernel ν h N X) := by
  have hc : Measurable (Function.uncurry (centered ν h)) := (centered_facts ν h b v hh).1
  have hij : ∀ i j : Fin n, Measurable fun X : Fin n → α => centered ν h (X i) (X j) := by
    intro i j
    have hp : Measurable fun X : Fin n → α => ((X i, X j) : α × α) :=
      Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
    have h2 := hc.comp hp
    simpa [Function.comp_def, Function.uncurry] using h2
  unfold Bkernel
  exact (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hij i j))).const_mul _

/-- FM5.  Almost every `markedLaw` array has pairwise distinct positions, if the marks are
distinct (`mu` has a density, so no atom; the diagonal and the lattice translates are null).  40 lines. -/
theorem fm_ae_posDistinct (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (k : ℕ) (x : Fin N → Position g)
    (hx : MarksDistinct g k x) : ∀ᵐ X ∂markedLaw g ρ k x, PosDistinct g X := by
  sorry

/-- FM6 (shared with `partition_estimate`, OJ2, and `split_decomposition`).  `BG = L + B_short` on
every `PosDistinct` array: `green = smoothGreen + shortGreen + c` off the singular set (`green_split`),
rows equal `μ`-a.e. (the singular fibre is null), rows integrable, constants cancel in `centered`.  60 lines. -/
theorem bg_eq_smooth_add_short (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ) (X : Fin N → Position g), PosDistinct g X →
        BG g ρ X = Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X +
          Bkernel (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) N X := by
  sorry

/-- FM7 (shared with OJ).  `KernelData` of the short part with `b ≤ C a²`, `v ≤ C a` (`green_split`
rows, evenness, nonnegativity, measurability of `shortGreen`).  40 lines. -/
theorem fm_kernelData_short (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ →
        KernelData (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val))
          (C * a^2) (C * a) := by
  sorry

/-- Assembly of `fixed_marks_partition` (P6).  The constant is
`exp (s C₂ / a + 2 s k C₁ a² + C₃ s² C₁ a)` with `a = min (1/32) √(c/(s C₁ + 1))`. -/
theorem fixed_marks_partition_of_plan (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ)
    (hCρ : 0 < Cρ) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hkd⟩ := fm_kernelData_short g hg Cρ hCρ
  obtain ⟨C₂, hC₂, hsm⟩ := smooth_B_lower g hg Cρ hCρ
  obtain ⟨c, C₃, hc, hC₃, h4c, hos⟩ := one_sided_exponential 1 le_rfl
  set a : ℝ := min (1/32) (Real.sqrt (c / (s * C₁ + 1))) with ha
  have hden : 0 < s * C₁ + 1 := by positivity
  have ha0 : 0 < a := lt_min (by norm_num) (Real.sqrt_pos.2 (div_pos hc hden))
  have ha1 : a < 1/16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsa : s * (C₁ * a^2) ≤ c := by
    have h1 : a ≤ Real.sqrt (c / (s * C₁ + 1)) := min_le_right _ _
    have h2 : a^2 ≤ c / (s * C₁ + 1) := by
      calc a^2 ≤ (Real.sqrt (c / (s * C₁ + 1)))^2 := by gcongr
        _ = c / (s * C₁ + 1) := Real.sq_sqrt (div_pos hc hden).le
    have h3 : a^2 * (s * C₁ + 1) ≤ c := by rwa [le_div_iff₀ hden] at h2
    nlinarith [sq_nonneg a]
  refine ⟨Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2) + C₃ * s^2 * (C₁ * a)),
    Real.exp_pos _, ?_⟩
  intro ρ hρ N hN hkN x hx
  haveI := mu_probability g Cρ ρ hρ
  haveI := pm_prob g Cρ ρ hρ N k x
  set hk : Position g → Position g → ℝ := fun x y => shortGreen g a (x.val - y.val) with hhk
  have hh : KernelData (mu g ρ) hk (C₁ * a^2) (C₁ * a) := hkd a ha0 ha1 ρ hρ
  have hN1 : 1 ≤ N := by omega
  -- pointwise bound on distinct arrays
  have hpt : ∀ X : Fin N → Position g, PosDistinct g X →
      -s * BG g ρ X ≤ s * C₂ / a + 2 * s * k * (C₁ * a^2) +
        (-s) * Bkernel (mu g ρ) hk N (tail k hkN X) := by
    intro X hX
    have e1 := bg_eq_smooth_add_short g hg Cρ hCρ a ha0 ha1 ρ hρ N X hX
    have e2 := hsm a ha0 ha1 ρ hρ N hN1 X
    have e3 := fm_bkernel_tail (mu g ρ) hk (N := N) k hkN X
    have e4 := fm_marks_lower (mu g ρ) hk _ _ hh hN1 k X
    have : -(C₂ / a + 2 * k * (C₁ * a^2)) ≤ BG g ρ X - Bkernel (mu g ρ) hk N (tail k hkN X) := by
      rw [e1, e3]; simp only [hk] at *; have := neg_div a C₂; linarith
    have h5 := mul_le_mul_of_nonneg_left this hs
    have : s * C₂ / a = s * (C₂ / a) := by ring
    nlinarith [h5]
  have hae := fm_ae_posDistinct g hg Cρ ρ hρ k x hx
  have hmeas := bk_measurable (mu g ρ) hk _ _ hh N (N - k)
  calc ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x
      ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ENNReal.ofReal (Real.exp ((-s) * Bkernel (mu g ρ) hk N (tail k hkN X)))
          ∂markedLaw g ρ k x := by
        refine lintegral_mono_ae (hae.mono fun X hX => ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hpt X hX]))
    _ = ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ∫⁻ Y, ENNReal.ofReal (Real.exp ((-s) * Bkernel (mu g ρ) hk N Y))
            ∂Measure.pi (fun _ : Fin (N - k) => (mu g ρ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← fm_tail_law g Cρ ρ hρ k hkN x,
          lintegral_map (by fun_prop : Measurable fun Y => ENNReal.ofReal
            (Real.exp ((-s) * Bkernel (mu g ρ) hk N Y)))
            (measurable_tail k hkN)]
    _ ≤ ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ENNReal.ofReal (Real.exp (C₃ * (-s)^2 * (C₁ * a))) := by
        gcongr
        have hl : |(-s)| * (C₁ * a^2) ≤ c := by rwa [abs_neg, abs_of_nonneg hs]
        have hrest := negative_restriction (mu g ρ) hk _ _ hh N (N - k) hN1 (Nat.sub_le N k) (-s) 1
          (by linarith) le_rfl (by rw [abs_neg, abs_of_nonneg hs]; nlinarith)
        have := hos (Position g) (mu g ρ) hk _ _ hh N (N - k) hN1 (Nat.sub_le N k) (-s) hl
        rw [hrest, Measure.restrict_univ] at this
        exact this
    _ = ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2) +
          C₃ * s^2 * (C₁ * a))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring


/-! ## RE. Repulsion block (`Partition/Repulsion.lean`) -/

/-- RE0 = `flow_energy_const` (cross-block hypothesis, decided: the Flow block exports it with exactly this statement and no equilibrium).  Energy conservation along a surviving
trajectory, for every `Z`, both signs, without any hypothesis on a density: the corollary
`fc_hamiltonian_project` + `fc_energy_const` + `fb_liftFlow_eq` of `FlowProofs.lean`.  The frozen
`flow_likelihood` cannot be used instead (it needs `Equilibrium g s β Cρ ρ`, which need not exist for the
trap with a given `ω`; `repel_energy_bound` and `repel_global` carry no `ρ`).  The Flow writer must export
it as a theorem of its own.  10 lines on top of FC3. -/
theorem flow_energy_const (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config g N) (t : ℝ) (h : survives g s t Z) :
    hamiltonian g s (liveFlow g s t Z) = hamiltonian g s Z := by
  sorry

/-- RE1 = `live_distinct` (exported by the Flow block with exactly this statement).  Along a surviving trajectory the wrapped positions of distinct particles never coincide
mod the lattice (`TrajectoryOn` gives `distinct g (γ t)`; `project` shifts by lattice vectors).  Used by
every statement that evaluates `green`/`distance` on `liveFlow` (also by Paths).  15 lines. -/
theorem live_distinct (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (t : ℝ)
    (h : survives g s t Z) : ∀ i j : Fin N, i ≠ j →
      (liveFlow g s t Z i).1.val - (liveFlow g s t Z j).1.val ∉ singularSet g := by
  sorry

/-- RE2.  Wrapping does not change the periodic distance (`geometry_facts`, 11th clause): the
distance of the lifted and of the projected positions agree.  5 lines. -/
theorem re_live_distance_eq (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (t : ℝ)
    (i j : Fin N) :
    distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 =
      distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val := by
  sorry

/-- RE3.  Deterministic algebra for repulsion (`σ = -1`, so `ℋ = K + ΣW + q Σ_{i<j} G`):
`K ≤ ℋ + C N` because `W ≥ 0` and `G ≥ -C` (`green_bounds`, `q·N(N-1)/2 ≤ N`); and for one pair
`q G(r_ij) ≤ ℋ + C N`, together with the coercivity `G(x) ≥ 1/d(x) - C` (trap: `G = 1/|x|`; torus:
`TorusGreenSpec.singular` near the lattice, `green_bounds` away from it), which gives the bound on
`1/r_ij`.  Needs `ℋ + C N ≥ 0` (true by the first clause).  60 lines. -/
theorem re_hamiltonian_bounds (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ Z : Config g N,
      (∀ i j : Fin N, i ≠ j → (Z i).1.val - (Z j).1.val ∉ singularSet g) →
      (∑ i, ‖(Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N) ∧
      ∀ i j : Fin N, i ≠ j →
        (distance g (Z i).1.val (Z j).1.val)⁻¹ ≤ C * (1 + N * (hamiltonian g .repel Z + C * N)) := by
  sorry

theorem repel_energy_bound_of_plan (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      survives g .repel t Z →
        (∑ i, ‖(liveFlow g .repel t Z i).2‖^2 / 2 ≤ hamiltonian g .repel Z + C * N) ∧
        ∀ i j : Fin N, i ≠ j →
          (distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val)⁻¹ ≤
            C * (1 + N * (hamiltonian g .repel Z + C * N)) := by
  obtain ⟨C, hC, hb⟩ := re_hamiltonian_bounds g hg
  refine ⟨C, hC, fun N hN Z t _ hs => ?_⟩
  have := hb N hN (liveFlow g .repel t Z) (live_distinct g .repel Z t hs)
  rwa [flow_energy_const g hg .repel hN Z t hs] at this

theorem repel_global_of_plan (g : Geometry) (hg : ValidGeometry g) (N : ℕ) (hN : 2 ≤ N) :
    ∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤ := by
  intro Z hZ
  by_contra hfin
  obtain ⟨C, hC, hb⟩ := repel_energy_bound g hg
  set K : ℝ := C * (1 + N * (hamiltonian g .repel Z + C * N)) with hK
  obtain ⟨t, hs, i, j, hij, hd⟩ := finite_lifetime_close g hg .repel N hN Z hZ
    (lt_top_iff_ne_top.2 hfin) (1 / (|K| + 1)) (by positivity)
  rw [re_live_distance_eq] at hd
  have hinv := (hb N hN Z t hs.1 hs).2 i j hij
  have hpos : 0 < distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val := by
    have hgeo := geometry_facts.2.2.2.2.2.2.2.1 g (liveFlow g .repel t Z i).1.val
      (liveFlow g .repel t Z j).1.val
    rcases hgeo.1.eq_or_lt with h0 | h0
    · exact absurd (hgeo.2.2.1 h0.symm) (live_distinct g .repel Z t hs i j hij)
    · exact h0
  have h1 : |K| + 1 < (distance g (liveFlow g .repel t Z i).1.val (liveFlow g .repel t Z j).1.val)⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hpos]; simpa [one_div] using hd
  linarith [le_abs_self K]


/-- RE4.  `gibbs_variational` is PROVED here in 15 lines (it is not a risk): `P ≪ Q` and `llr` integrable from
`klDiv_ne_top_iff`; `Q.tilted f` is a probability measure (`isProbabilityMeasure_tilted`), `P ≪ Q.tilted f`
(`absolutelyContinuous_tilted`), `integral_llr_tilted_right` gives
`∫ llr P (Q.tilted f) dP = ∫ llr P Q dP - ∫ f dP + log ∫ e^f dQ`, nonnegativity of the left side is
`integral_llr_add_sub_measure_univ_nonneg`, and `toReal_klDiv_of_measure_eq` identifies `∫ llr P Q dP`.  The
measurability hypothesis of the frozen statement is not used. -/
theorem gibbs_variational_proof {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ⊤)
    (f : α → ℝ) (_hf : Measurable f) (hfP : Integrable f P)
    (hfQ : Integrable (fun x => Real.exp (f x)) Q) :
    ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log (∫ x, Real.exp (f x) ∂Q) := by
  have hPQ : P ≪ Q := (klDiv_ne_top_iff.1 hkl).1
  have hint : Integrable (llr P Q) P := (klDiv_ne_top_iff.1 hkl).2
  have : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hfQ
  have hQt : P ≪ Q.tilted f := hPQ.trans (absolutelyContinuous_tilted hfQ)
  have hint2 : Integrable (llr P (Q.tilted f)) P := integrable_llr_tilted_right hPQ hfP hint hfQ
  have h1 := integral_llr_add_sub_measure_univ_nonneg hQt hint2
  have h2 := integral_llr_tilted_right hPQ hfP hfQ hint
  have h3 : (klDiv P Q).toReal = ∫ x, llr P Q x ∂P := toReal_klDiv_of_measure_eq hPQ (by simp)
  simp at h1
  linarith

/-- RE5.  `laws_symmetric` is PROVED here (45 lines) from `flow_measurable` (equivariance of `killedFlow`),
`CoulombCutoff.pi_map_perm` (exchangeability) and `Measure.restrict_map` for the conditioned law. -/
theorem laws_symmetric_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ π : Equiv.Perm (Fin N), (F g s β ρ N t).map (fun Z i => Z (π i)) = F g s β ρ N t) ∧
    ∀ G : Set (Config g N), MeasurableSet G → SymmetricEvent g G →
      ∀ π : Equiv.Perm (Fin N), (conditionalF g s β ρ G t).map (fun Z i => Z (π i)) =
        conditionalF g s β ρ G t := by
  obtain ⟨hlt, hflow, hkill, hsym⟩ := flow_measurable g hg s N hN
  obtain ⟨B, hB, hreg⟩ := equilibrium_regular g hg s β Cρ hβ hCρ
  obtain ⟨_, _, _, _, _, _, hph, _⟩ := hreg ρ heq
  have hperm : ∀ π : Equiv.Perm (Fin N), (initialLaw g β ρ N).map (fun Z i => Z (π i)) =
      initialLaw g β ρ N := fun π => CoulombCutoff.pi_map_perm (phaseLaw g β ρ) π
  have hmeasπ : ∀ π : Equiv.Perm (Fin N), Measurable (fun (Z : Config g N) i => Z (π i)) :=
    fun π => measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hmeasπK : ∀ π : Equiv.Perm (Fin N), Measurable (fun (Z : KilledConfig g N) i => Z (π i)) :=
    fun π => measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hkm : Measurable (killedFlow g s t (N := N)) :=
    (hkill).comp (measurable_const.prodMk measurable_id)
  have hequiv : ∀ π : Equiv.Perm (Fin N), (fun (Y : KilledConfig g N) i => Y (π i)) ∘ killedFlow g s t =
      killedFlow g s t ∘ (fun (Z : Config g N) i => Z (π i)) := by
    intro π; funext Z
    exact ((hsym t ht).2.2 π Z).symm
  constructor
  · intro π
    unfold F
    rw [Measure.map_map (hmeasπK π) hkm, hequiv π, ← Measure.map_map hkm (hmeasπ π), hperm π]
  · intro G hG hGs π
    unfold conditionalF conditioned
    rw [Measure.map_map (hmeasπK π) hkm, hequiv π, ← Measure.map_map hkm (hmeasπ π)]
    congr 1
    have hGπ : (fun (Z : Config g N) i => Z (π i)) ⁻¹' G = G := by
      ext Z; exact (hGs π Z).symm
    rw [Measure.map_smul]
    congr 1
    have := Measure.restrict_map (μ := initialLaw g β ρ N) (hmeasπ π) hG
    rw [hGπ, hperm π] at this
    exact this.symm
    exact (hmeasπ π).aemeasurable

/-- RE6.  `block_marginal_tv` is PROVED here (60 lines): `CoulombCutoff.klDiv_marginal_mul_le` with `n = N / k`,
`CoulombCutoff.tvDist_le_sqrt_klDiv`, and `N ≤ 2 k n`.  The only input from the equilibrium is
`IsProbabilityMeasure (phaseLaw ..)` (`equilibrium_regular`, 7th clause) - which is not needed in this proof after
all (`klDiv_marginal_mul_le` takes `[IsProbabilityMeasure ν]`, supplied by it). -/
theorem block_marginal_tv_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (P : Measure (KilledConfig g N)) [IsProbabilityMeasure P]
    (hsym : ∀ π : Equiv.Perm (Fin N), P.map (fun Z i => Z (π i)) = P)
    (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hkl : klDiv P (Q g β ρ N) ≤ ENNReal.ofReal C₁)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N) :
    tvDist (marginal g hk P) (Q g β ρ k) / 2 ≤ Real.sqrt (C₁ * k / N) := by
  obtain ⟨B, hB, hreg⟩ := equilibrium_regular g hg s β Cρ hβ hCρ
  obtain ⟨_, _, _, _, _, _, hph, _⟩ := hreg ρ heq
  set ν : Measure (KilledPhase g) := (phaseLaw g β ρ).map Sum.inl with hν
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set n := N / k with hn
  have hn1 : 1 ≤ n := (Nat.one_le_div_iff (by omega)).2 hk
  have hnk : n * k ≤ N := Nat.div_mul_le_self N k
  have hmain := CoulombCutoff.klDiv_marginal_mul_le ν hnk P hsym hk
  have hmeasc : Measurable (fun (Z : KilledConfig g N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 (fun i => measurable_pi_apply _)
  have hPk : IsProbabilityMeasure (marginal g hk P) :=
    by unfold marginal; infer_instance
  have hQk : IsProbabilityMeasure (Q g β ρ k) := by unfold Q; infer_instance
  have hKN : klDiv P (Measure.pi fun _ : Fin N => ν) ≤ ENNReal.ofReal C₁ := hkl
  have h2 : (n : ℝ≥0∞) * klDiv (marginal g hk P) (Q g β ρ k) ≤ ENNReal.ofReal C₁ :=
    hmain.trans hKN
  have hfin : klDiv (marginal g hk P) (Q g β ρ k) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  set K : ℝ := (klDiv (marginal g hk P) (Q g β ρ k)).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hnK : (n : ℝ) * K ≤ C₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁, ENNReal.toReal_natCast] at this
  have hpin := CoulombCutoff.tvDist_le_sqrt_klDiv (marginal g hk P) (Q g β ρ k) hfin
  have htv0 : 0 ≤ tvDist (marginal g hk P) (Q g β ρ k) := by
    exact tvDist_nonneg
  have htv2 : (tvDist (marginal g hk P) (Q g β ρ k))^2 ≤ 2 * K := by
    calc _ ≤ (Real.sqrt (2 * K))^2 := by gcongr
      _ = 2 * K := Real.sq_sqrt (by positivity)
  have hNle : (N : ℝ) ≤ 2 * k * n := by
    have h1 : N < k * (n + 1) := Nat.lt_mul_div_succ N (by omega)
    have h3 : k * (n + 1) = k * n + k := by ring
    have h4 : k ≤ k * n := Nat.le_mul_of_pos_right k hn1
    have h5 : N ≤ 2 * (k * n) := by omega
    have : (N : ℝ) ≤ 2 * ((k * n : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at this
    linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have hKle : K ≤ C₁ / n := by rw [le_div_iff₀ hn0]; linarith
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have : K / 2 ≤ C₁ * k / N := by
    calc K / 2 ≤ C₁ / n / 2 := by linarith
      _ = C₁ / (2 * n) := by field_simp
      _ ≤ C₁ * k / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]
        nlinarith [mul_nonneg hC₁ (sub_nonneg.2 hNle)]
  nlinarith

theorem repel_marginal_tv_of_plan (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t : ℝ, 0 ≤ t →
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤ C * Real.sqrt ((k:ℝ) / N) := by
  obtain ⟨C, hC, hKL⟩ := repel_kl_bound g hg β Cρ hβ hCρ
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun ρ heq N hN k hk1 hk t ht => ?_⟩
  have hP := (laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN).2.2.1 t ht
  have hsym := (laws_symmetric_of_plan g hg .repel β Cρ hβ hCρ ρ heq N hN t ht).1
  have := block_marginal_tv_of_plan g hg .repel β Cρ hβ hCρ ρ heq N hN (F g .repel β ρ N t) hsym C
    hC.le (hKL ρ heq N hN t ht) k hk1 hk
  refine this.trans (le_of_eq ?_)
  rw [mul_div_assoc, Real.sqrt_mul hC.le]

/-! ### REI.  `repel_entropy_identity` (assembly proved below from three lemmas) -/


/-- REI1 [R] (the core).  For repulsion: `F ≪ Q` and, for `initialLaw`-a.e. `Z`, `log dF/dQ` at the image point
equals `-β (B(X(t)) - B(X(0)))`.  Route: `repel_global` + `laws_probability` (so `killedFlow = inl ∘ liveFlow` a.e. and
`Q = initialLaw.map inl`); `sublaw_density` with `G = survivalDomain` (`likelihoodFactor` with `σ = -1`, density
of `(initialLaw.restrict G).map (liveFlow t)` w.r.t. `initialLaw.restrict (image)`), `flow_volume`
(`inverseLive (liveFlow Z) = Z` on the domain, `InjOn`), `Measure.rnDeriv_withDensity`, `llr` definition.
The cemetery summand has `F`-measure `0` (a.e. all alive).  120 lines. -/
theorem rei_llr_ae (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    F g .repel β ρ N t ≪ Q g β ρ N ∧
    ∀ᵐ Z ∂initialLaw g β ρ N,
      llr (F g .repel β ρ N t) (Q g β ρ N) (killedFlow g .repel t Z) =
        -β * (B g ρ (fun i => (liveFlow g .repel t Z i).1) - B g ρ (configPos Z)) := by
  sorry

/-- REI2.  `B ∘ configPos ∈ L¹(initialLaw)`: the position marginal of `initialLaw` is `μ^{⊗N}`
(`pm_positions`); `B = q Σ_{i<j} G(X_i - X_j) - Σ_i U(X_i) + (N/2) ∫U dμ` with `∫∫|G| dμ dμ ≤ B₀`
(`green_bounds`, last clause) and `|U| ≤ B₁` (`potential_bounds`).  50 lines. -/
theorem rei_B_integrable (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) :
    Integrable (fun Z : Config g N => B g ρ (configPos Z)) (initialLaw g β ρ N) := by
  sorry

/-- REI3.  `B(X(t)) ∈ L¹(initialLaw)` for repulsion: with `repel_global`, `live_distinct` and `repel_energy_bound`,
`|q Σ_{i<j} G(X_i(t) - X_j(t))| ≤ |ℋ(Z(0))| + C N` (kinetic energy and `W` are `≥ 0`, `G ≥ -C`), and `|U| ≤ B₁`;
`ℋ ∈ L¹` is REI4.  Measurability of `Z ↦ B(liveFlow t Z)` on the full-measure alive set: `flow_measurable`.  50 lines. -/
theorem rei_B_flow_integrable (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1))
      (initialLaw g β ρ N) := by
  sorry

theorem repel_entropy_identity_of_plan (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    klDiv (F g .repel β ρ N t) (Q g β ρ N) ≠ ⊤ ∧
    Integrable (fun Z : Config g N => B g ρ (configPos Z)) (initialLaw g β ρ N) ∧
    Integrable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1))
      (initialLaw g β ρ N) ∧
    (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal =
      β * ((∫ Z, B g ρ (configPos Z) ∂initialLaw g β ρ N) -
        ∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂initialLaw g β ρ N) := by
  obtain ⟨hac, hllr⟩ := rei_llr_ae g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hlaw := laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN
  have hPF : IsProbabilityMeasure (F g .repel β ρ N t) := hlaw.2.2.1 t ht
  have hPQ : IsProbabilityMeasure (Q g β ρ N) := hlaw.2.1
  have h0 := rei_B_integrable g hg β Cρ hβ hCρ ρ heq N hN
  have h1 := rei_B_flow_integrable g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hkm : Measurable (killedFlow g .repel t (N := N)) :=
    (flow_measurable g hg .repel N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hℓ : Integrable (fun Z : Config g N => -β * (B g ρ (fun i => (liveFlow g .repel t Z i).1) -
      B g ρ (configPos Z))) (initialLaw g β ρ N) := (h1.sub h0).const_mul (-β)
  have hint : Integrable (llr (F g .repel β ρ N t) (Q g β ρ N)) (F g .repel β ρ N t) := by
    unfold F
    rw [integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hkm.aemeasurable]
    exact hℓ.congr (hllr.mono fun Z hZ => hZ.symm)
  refine ⟨klDiv_ne_top hac hint, h0, h1, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have himg : ∫ y, llr (F g .repel β ρ N t) (Q g β ρ N) y ∂(F g .repel β ρ N t) =
      ∫ Z, llr (F g .repel β ρ N t) (Q g β ρ N) (killedFlow g .repel t Z) ∂initialLaw g β ρ N :=
    integral_map hkm.aemeasurable (measurable_llr _ _).aestronglyMeasurable
  rw [himg, integral_congr_ae hllr, integral_const_mul, integral_sub h1 h0]
  ring

/-- REI4.  `ℋ ∈ L¹(initialLaw g β ρ N)` under an equilibrium (either sign; used for `σ = -1`).  `Σ ‖V_i‖²/2`:
second moment of `maxwell β` (Gaussian, `Equilibrium`/`equilibrium_regular`); `Σ W(X_i)`: torus `0`, trap
`ω²‖x‖²/2` integrated against `ρ ≤ C·exp(-β W + β|U|)` a.e. (`Equilibrium.gibbs`, `potential_bounds`, Gaussian moment
`integral_mul_exp_neg_mul_sq`-type lemma of Mathlib); `q Σ_{i<j} G`: `green_bounds`, last clause.  70 lines [R] (trap
moment). -/
theorem rei_hamiltonian_integrable (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) : Integrable (fun Z : Config g N => hamiltonian g s Z) (initialLaw g β ρ N) := by
  sorry

/-! ### RK.  `repel_kl_bound` -/

/-- RK1 [R] (cemetery bookkeeping).  Gibbs on the killed space: `f(Y) = -2β B(positions of Y)` if all coordinates
are `inl`, `0` otherwise; `P = F`, `Q = Q g β ρ N = initialLaw.map inl`.  By `gibbs_variational_proof`,
`laws_probability` (clause 5), `integral_map`, and `repel_global` (a.e. alive):
`-2β ∫ B(X(t)) d initialLaw ≤ H + log ∫ exp(-2β B(X(0))) d initialLaw`.  Hypotheses `Integrable f F` (REI3) and
`Integrable (exp f) Q` (RK3).  70 lines. -/
theorem rk_gibbs_on_F (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    -2 * β * (∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂initialLaw g β ρ N) ≤
      (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal +
        Real.log (∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂initialLaw g β ρ N) := by
  sorry

/-- RK2.  `|E_Q B| ≤ C` uniformly in `N`, `ρ`: `B_correction` gives `|B - BG| ≤ C₀`; `E BG = 0` because every pair term
`G°(X_i, X_j)` has mean `0` (`centered_facts`, third clause, `Fubini` on `μ ⊗ μ`) and `pm_positions`.  40 lines. -/
theorem rk_EB (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      |∫ Z, B g ρ (configPos Z) ∂initialLaw g β ρ N| ≤ C := by
  sorry

/-- RK3.  `e^{-2βB} ∈ L¹(initialLaw)` and `log E e^{-2βB} ≤ C`: `B ≥ BG - C₀` (`B_correction`), so
`E e^{-2βB} ≤ e^{2βC₀} E e^{-2β BG}`; `partition_estimate` with `s = 2β` (integrability, `log ≤ C min(s², s^{3/2})`),
`pm_positions`.  `C` after `(g, β, Cρ)`, before `ρ`, `N`.  50 lines. -/
theorem rk_exp_moment (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      Integrable (fun Z : Config g N => Real.exp (-2 * β * B g ρ (configPos Z))) (initialLaw g β ρ N) ∧
      Real.log (∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂initialLaw g β ρ N) ≤ C := by
  sorry

theorem repel_kl_bound_of_plan (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 ≤ t →
        klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hEB⟩ := rk_EB g hg β Cρ hβ hCρ
  obtain ⟨C₂, hexp⟩ := rk_exp_moment g hg β Cρ hβ hCρ
  refine ⟨max (2 * β * C₁ + C₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro ρ heq N hN t ht
  obtain ⟨hfin, -, -, hid⟩ := repel_entropy_identity_of_plan g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hgib := rk_gibbs_on_F g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hE := hEB ρ heq N hN
  have hL := (hexp ρ heq N hN).2
  have hH : (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal ≤ 2 * β * C₁ + C₂ := by
    have := (abs_le.1 hE).2
    nlinarith
  calc klDiv (F g .repel β ρ N t) (Q g β ρ N)
      = ENNReal.ofReal (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (max (2 * β * C₁ + C₂) 1) :=
        ENNReal.ofReal_le_ofReal (hH.trans (le_max_left _ _))

/-! ## SP. Split block (`Partition/Split.lean`) -/

/-- The eight clauses of `split_kernel` for one `(g, C, a, N)`. -/
def SplitKernelProps (g : Geometry) (C a : ℝ) (N : ℕ) : Prop :=
  Measurable (hKernel g a N) ∧ Measurable (jKernel g N) ∧
  (∀ x, hKernel g a N (-x) = hKernel g a N x) ∧
  (∀ x, 0 ≤ hKernel g a N x ∧ q N * hKernel g a N x ≤ 1) ∧
  (∀ x, 0 ≤ jKernel g N x) ∧
  (∀ x ∉ singularSet g, hKernel g a N x ≤ shortGreen g a x ∧
    shortGreen g a x = hKernel g a N x + jKernel g N x) ∧
  (∀ x, 2 * a ≤ distance g x 0 → hKernel g a N x = 0) ∧
  (∀ x y, |hKernel g a N x - hKernel g a N y| ≤ C * (N : ℝ)^2 * ‖x - y‖)

/-- SK1.  Closed form on the trap, any `N ≥ 1` (no largeness needed): with `Φ_a := smoothGreen (.trap 1) a`,
`hKernel (.trap ω) a N x = min (1/‖x‖) N - Φ_a x` for `x ≠ 0` and `= N - Φ_a 0` at `0`.  This is the key
observation: `h = min(1/r, 1/q) - Φ_a` is a Lipschitz function, so no gradient case analysis and no
piecewise mean value theorem is needed.  Proof: unfold `hKernel`, `jKernel`, `shortGreen = euclidH`,
`(q N)⁻¹ = N`, `max (1/r - N) 0 = 1/r - min (1/r) N`.  25 lines. -/
theorem sk_hKernel_trap_eq (ω : ℝ) (a : ℝ) (N : ℕ) (hN : 1 ≤ N) (x : Pos) :
    hKernel (.trap ω) a N x =
      (if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) - smoothGreen (.trap 1) a x := by
  sorry

/-- SK2 [R].  The mollified Coulomb potential `Φ_a = |·|⁻¹ * ν_a` (`smoothGreen (.trap 1) a`, `green (.trap _) =
invRadius`): `0 ≤ Φ_a ≤ C/a` (`ν_a ≤ C a⁻³`, supported in `‖y‖ ≤ 2a`, `integral_rpow_norm_ball` for `∫_{‖z‖<R} ‖z‖⁻¹ =
2πR²` and the tail `‖x-y‖ ≥ 2a`) and `Φ_a` is `C/a²`-Lipschitz (differentiate the smooth factor:
`∇Φ_a = |·|⁻¹ * ∇ν_a`, `‖∇ν_a‖ ≤ C a⁻⁴`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, mean value inequality).
`C` universal.  130 lines. -/
theorem sk_phi_bounds : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
    (∀ x, 0 ≤ smoothGreen (.trap 1) a x ∧ smoothGreen (.trap 1) a x ≤ C / a) ∧
    ∀ x y, |smoothGreen (.trap 1) a x - smoothGreen (.trap 1) a y| ≤ C / a^2 * ‖x - y‖ := by
  sorry

/-- SK3.  `split_kernel` on the trap, `C` universal (independent of `ω`), `N₀ = ⌈C'/a²⌉ + ⌈1/(2a)⌉`.
From SK1 + SK2 + `mollifier_facts` (`euclidH = 0` for `‖x‖ ≥ 2a`, i.e. `Φ_a = 1/‖x‖` there): measurability of
`min (1/‖x‖) N`, evenness (`Φ_a` even, `green_split`), `0 ≤ h` from `Φ_a ≤ C/a ≤ N`, `q h ≤ 1` from `Φ_a ≥ 0`,
`shortGreen = h + j` by definition, Lipschitz `N² + C/a² ≤ 2N²` since `t ↦ min(1/t, N)` is `N²`-Lipschitz on
`[0,∞)`.  80 lines. -/
theorem sk_trap : ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ, 0 < ω → ∀ a : ℝ, 0 < a → a < 1/16 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → SplitKernelProps (.trap ω) C a N := by
  sorry

/-- SK4 [R].  Periodisation: for `N ≥ 2`, `hKernel .torus a N x = ∑' k, hKernel (.trap 1) a N (x + intVec k)`, and
all but one summand vanish (supports `‖y‖ < 2a < 1/8`, lattice spacing `1`).  Uses `shortGreen .torus = ∑' euclidH (·+k)`
(definition), `distance .torus x 0 = ‖nearRepresentative x‖`, SK1 at `‖y‖ ≥ 1` (`min (1/‖y‖) N = 1/‖y‖`, `Φ_a = 1/‖y‖`).
60 lines. -/
theorem sk_torus_periodise (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (hN : 2 ≤ N) (x : Pos) :
    hKernel .torus a N x = ∑' k : Fin 3 → ℤ, hKernel (.trap 1) a N (x + intVec k) := by
  sorry

/-- SK5.  `split_kernel` on the torus from SK3, SK4: a sum of translates with pairwise separated supports is
Lipschitz with constant `4 N²` (for `‖x-y‖ ≤ 1/4` only one translate is involved, for `‖x-y‖ > 1/4` use `|h| ≤ N`).
60 lines [R]. -/
theorem sk_torus : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → SplitKernelProps .torus C a N := by
  sorry

theorem split_kernel_of_plan (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (hKernel g a N) ∧ Measurable (jKernel g N) ∧
      (∀ x, hKernel g a N (-x) = hKernel g a N x) ∧
      (∀ x, 0 ≤ hKernel g a N x ∧ q N * hKernel g a N x ≤ 1) ∧
      (∀ x, 0 ≤ jKernel g N x) ∧
      (∀ x ∉ singularSet g, hKernel g a N x ≤ shortGreen g a x ∧
        shortGreen g a x = hKernel g a N x + jKernel g N x) ∧
      (∀ x, 2*a ≤ distance g x 0 → hKernel g a N x = 0) ∧
      (∀ x y, |hKernel g a N x - hKernel g a N y| ≤ C * (N:ℝ)^2 * ‖x - y‖) := by
  cases g with
  | torus => exact sk_torus
  | trap ω =>
    obtain ⟨C, hC, h⟩ := sk_trap
    exact ⟨C, hC, h ω hg⟩

/-- JP1 [R] (torus unfolding).  `∫ j(x - y) dy ≤ C q²` over the position space with Lebesgue measure, for both
geometries, `x` arbitrary: `j ≤ (1/r) 1_{r < q}` and `∫_{‖z‖<q} ‖z‖⁻¹ dz = 2π q²` (`integral_rpow_norm_ball`, Part A
`Infra/Potential/LocalIntegrability`); torus: for `q ≤ 1/2` the set `{y ∈ cell : d(x-y) < q}` is isometric to the
ball (`Infra/Torus/Prelude`, `tile_lintegral`), for `q > 1/2` (only `N = 1`) bound `∫_cell 1/d ≤ C₀`.  `C₀` universal.
100 lines. -/
theorem jp_lintegral (g : Geometry) (hg : ValidGeometry g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : Position g,
      ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g ≤
        ENNReal.ofReal (C₀ * (q N)^2) := by
  sorry

/-- JP2.  `jKernel` is measurable (the periodic distance is continuous, `geometry_facts` clause 9). -/
theorem jKernel_measurable (g : Geometry) (N : ℕ) : Measurable (jKernel g N) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcont, -⟩ := geometry_facts
  have hcc : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := hcont g
  have hc0 := hcc.comp (continuous_id.prodMk (continuous_const (y := (0 : Pos))))
  have hc : Continuous (fun x : Pos => distance g x 0) := by exact hc0
  have h1 : Measurable (fun x : Pos => 1 / distance g x 0) := measurable_const.div hc.measurable
  have h2 : Measurable (fun x : Pos => 1 / distance g x 0 - (q N)⁻¹) := h1.sub measurable_const
  unfold jKernel
  exact h2.max measurable_const

theorem jKernel_potential_of_plan (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ x : Position g,
        Integrable (fun y : Position g => jKernel g N (x.val - y.val)) (mu g ρ) ∧
        (∫ y, jKernel g N (x.val - y.val) ∂mu g ρ) ≤ C * (q N)^2 := by
  obtain ⟨C₀, hC₀, hj⟩ := jp_lintegral g hg
  refine ⟨Cρ * C₀, by positivity, fun ρ hρ N hN x => ?_⟩
  obtain ⟨hρm, hρb, -, -⟩ := hρ
  have hjm : Measurable (fun y : Position g => jKernel g N (x.val - y.val)) :=
    (jKernel_measurable g N).comp (measurable_const.sub measurable_subtypeVal)
  have hnn : ∀ y : Position g, 0 ≤ jKernel g N (x.val - y.val) := fun y => le_max_right _ _
  have hl : ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂mu g ρ ≤
      ENNReal.ofReal (Cρ * (C₀ * (q N)^2)) := by
    unfold mu
    rw [lintegral_withDensity_eq_lintegral_mul (positionMeasure g)
      (show Measurable (fun x => ENNReal.ofReal (ρ x)) from ENNReal.measurable_ofReal.comp hρm)
      (show Measurable (fun y : Position g => ENNReal.ofReal (jKernel g N (x.val - y.val))) from
        ENNReal.measurable_ofReal.comp hjm)]
    calc ∫⁻ y : Position g, ((fun x => ENNReal.ofReal (ρ x)) * fun y : Position g => ENNReal.ofReal (jKernel g N (x.val - y.val))) y
            ∂positionMeasure g
        ≤ ∫⁻ y, ENNReal.ofReal Cρ * ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g := by
          refine lintegral_mono_ae (hρb.mono fun y hy => ?_)
          show ENNReal.ofReal (ρ y) * ENNReal.ofReal (jKernel g N (x.val - y.val)) ≤ _
          gcongr
          exact hy.2
      _ = ENNReal.ofReal Cρ * ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cρ * ENNReal.ofReal (C₀ * (q N)^2) := by gcongr; exact hj N hN x
      _ = _ := (ENNReal.ofReal_mul hCρ.le).symm
  refine ⟨⟨hjm.aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    calc ∫⁻ y, ‖jKernel g N (x.val - y.val)‖ₑ ∂mu g ρ
        = ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂mu g ρ := by
          congr 1; ext y; exact Real.eNorm_eq_ofReal (hnn y)
      _ < ⊤ := hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hjm.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    nlinarith

/-- HD1 (shared with FM5, SD).  For each `x`, `μ`-a.e. `y` has `x - y ∉ singularSet g` (`μ ≪ positionMeasure`,
the singular fibre `{y | x - y ∈ singularSet}` is a point (trap) or a lattice translate (torus), null).  20 lines. -/
theorem mu_ae_not_singular (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (x : Position g) :
    ∀ᵐ y ∂mu g ρ, x.val - y.val ∉ singularSet g := by
  sorry

/-- HD2.  Pointwise sandwich for the capped kernel, `μ`-a.e. in the row variable: `0 ≤ h ≤ shortGreen` (clauses 4 and 6
of `split_kernel` together with HD1).  Then `KernelData`: measurability and symmetry from clauses 1, 3; `h ≤ N` from
clause 4 (`rowInt`, `rowSqInt` by boundedness, `Integrable.of_bound`); `rowBound`/`rowSqBound` by monotonicity of the
integral and the two `green_split` row bounds `C a²`, `C a`.  60 lines. -/
theorem hKernel_data_of_plan (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
        KernelData (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val))
          (C * a^2) (C * a) := by
  sorry

/-- SD1.  `Bkernel` of the short part splits as `D + B_j` (rows of `h` and of `j` integrable: `green_split`,
`jKernel_potential`; entries at `(X_i, X_j)` are off the singular set because `PosDistinct`; rows equal `μ`-a.e.
by HD1).  `shortGreen = h + j` off the singular set is the definition of `hKernel`, valid for every `N`.  40 lines. -/
theorem sd_short_eq (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Position g), PosDistinct g X →
        Bkernel (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) N X =
          Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X +
          Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X := by
  sorry

/-- SD2.  `|B_j - J| ≤ C`: `B_j - J = q Σ_{i<j} (-j_μ(X_i) - j_μ(X_j) + ∫ j_μ)`, `0 ≤ j_μ ≤ C q²`
(`jKernel_potential`), so `|B_j - J| ≤ q (N-1) N C q² + q (N(N-1)/2) C q² ≤ 2C`.  60 lines (finite-sum algebra:
`Σ_{i<j}(f_i + f_j) = (N-1) Σ_i f_i`). -/
theorem sd_bj (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Position g),
        |Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X - Jval g X| ≤ C := by
  sorry

theorem split_decomposition_of_plan (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
        ∀ X : Fin N → Position g, PosDistinct g X →
          |B g ρ X - (Lval g a ρ X + Dval g a ρ X + Jval g X)| ≤ C ∧ 0 ≤ Jval g X := by
  obtain ⟨C₁, hC₁, hcorr⟩ := B_correction g hg Cρ hCρ
  obtain ⟨C₂, hC₂, hbj⟩ := sd_bj g hg Cρ hCρ
  refine ⟨C₁ + C₂, by positivity, fun a ha0 ha1 ρ hρ N hN X hX => ⟨?_, ?_⟩⟩
  · have e1 := bg_eq_smooth_add_short g hg Cρ hCρ a ha0 ha1 ρ hρ N X hX
    have e2 := sd_short_eq g hg Cρ hCρ a ha0 ha1 ρ hρ N (by omega) X hX
    have e3 := (hcorr ρ hρ N (by omega) X).2
    have e4 := hbj ρ hρ N (by omega) X
    unfold Lval Dval
    have : B g ρ X - (Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X +
        Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X + Jval g X) =
        (B g ρ X - BG g ρ X) + (Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X
          - Jval g X) := by
      rw [e1, e2]; ring
    rw [this]
    calc _ ≤ |B g ρ X - BG g ρ X| + |Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X
          - Jval g X| := abs_add_le _ _
      _ ≤ C₁ + C₂ := add_le_add e3 e4
  · unfold Jval
    refine mul_nonneg (by unfold q; positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact le_max_right _ _

end ThermalChaos.PartitionProofs
