module

public import RieszChaos.Estimates.Micro
public import RieszChaos.Infra.Asymptotics
public import RieszChaos.Estimates.MidScaleShell

/-!
# Velocity translation at intermediate scales (`lem:mid`)

This module states Lemma 8 (`lem:mid`, `eq:mid0`–`eq:mid3`) of
`Coulomb-subcritical-rev1.tex`, TeX 983–1028 and the quantities defined at
1042–1044, 1145–1152 and 1221–1225.  `MidScaleData` has one field for every
power-scale and smallness relation, and the loss `H` is an explicit sequence.

The source is the actual separately centred shell kernel `b_{s,r}` built from
`K_r = K(χ(|·|/r)-χ(2|·|/r))`.  The correction is permutation symmetric,
measurable and differentiable along the true particle flow.  All estimates
are uniform in `s ∈ [0,T]`, expressed by eventual inequalities rather than
by a real supremum that could totalize an unbounded value.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
noncomputable def uniformRelationsSubcritical :
    UniformMidScaleRelations (Set.Icc (17 / 100 : ℝ) (5612 / 10000))
      expScalesSubcritical where
  delta := midDelta
  delta_pos := by unfold midDelta; norm_num
  h_little := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun z => midSubXi * z) (by
        intro z hz; simp only [midDelta, midSubXi]; linarith [hz.1])⟩
  c_little_B := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubC) (q := midSubB) (by
        intro z hz; simp only [midDelta, midSubC, midSubB]; linarith [hz.1, hz.2])⟩
  B_little_L := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubB) (q := midSubL) (by
        intro z hz; simp only [midDelta, midSubB, midSubL]; linarith [hz.1, hz.2])⟩
  L_little_h := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubL) (q := fun z => midSubXi * z) (by
        intro z hz; simp only [midDelta, midSubL, midSubXi]; linarith [hz.1, hz.2])⟩
  B_little_nu := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := midSubB) (q := midSubNu) (by
        intro z hz; simp only [midDelta, midSubB, midSubNu]; linarith [hz.1, hz.2])⟩
  nu_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := midSubNu) (by
        intro z hz; simp only [midDelta, midSubNu]; linarith [hz.1, hz.2])⟩
  e_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := midSubE) (by
        intro z hz; simp only [midDelta, midSubE]; linarith [hz.1, hz.2])⟩
  inverse_moment_little := ⟨1, by norm_num, by
    simpa using sub_inverse_moment_bound_uniform⟩
  mid0_first := ⟨2, by norm_num, by
    simpa using sub_mid0First_bound_uniform⟩
  mid0_second := ⟨1, by norm_num, by
    simpa using sub_mid0Second_bound_uniform⟩
  mid1_first := ⟨2, by norm_num, sub_mid1First_bound_uniform⟩
  mid1_second := ⟨1, by norm_num, sub_mid1Second_bound_uniform⟩
  mid2_first := ⟨7, by norm_num, sub_mid2First_bound_uniform⟩
  mid2_second := ⟨7, by norm_num, sub_mid2Second_bound_uniform⟩
  mid3_little := ⟨4, by norm_num, sub_mid3_bound_uniform⟩

noncomputable def uniformRelationsCoulomb :
    UniformMidScaleRelations (Set.Icc (95 / 1000 : ℝ) (5457 / 10000))
      expScalesCoulomb where
  delta := midDelta
  delta_pos := by unfold midDelta; norm_num
  h_little := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (95 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  c_little_B := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (7635 / 10000 : ℝ)) (q := fun _ => (2868 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  B_little_L := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2868 / 10000 : ℝ)) (q := fun _ => (2858 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  L_little_h := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2858 / 10000 : ℝ)) (q := fun _ => (95 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  B_little_nu := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound (c := midDelta)
      (p := fun _ => (2868 / 10000 : ℝ)) (q := fun _ => (159 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  nu_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (159 / 1000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  e_little_one := ⟨1, by norm_num, by
    exact lengthScale_uniform_bound_one (c := midDelta)
      (p := fun _ => (5712 / 10000 : ℝ)) (by
        intro z hz; simp only [midDelta]; norm_num)⟩
  inverse_moment_little := ⟨1, by norm_num, by
    simpa using coul_inverse_moment_bound_uniform⟩
  mid0_first := ⟨2, by norm_num, by
    simpa using coul_mid0First_bound_uniform⟩
  mid0_second := ⟨1, by norm_num, by
    simpa using coul_mid0Second_bound_uniform⟩
  mid1_first := ⟨2, by norm_num, coul_mid1First_bound_uniform⟩
  mid1_second := ⟨1, by norm_num, coul_mid1Second_bound_uniform⟩
  mid2_first := ⟨7, by norm_num, coul_mid2First_bound_uniform⟩
  mid2_second := ⟨7, by norm_num, coul_mid2Second_bound_uniform⟩
  mid3_little := ⟨4, by norm_num, coul_mid3_bound_uniform⟩

/-- The explicit subcritical table with compact-shell uniform hypotheses. -/
noncomputable def shellMidScaleDataSubcritical : ShellMidScaleData
    (Set.Icc (17 / 100 : ℝ) (5612 / 10000)) expScalesSubcritical where
  toUniformMidScaleRelations := uniformRelationsSubcritical
  compact := isCompact_Icc
  d_nonneg := by intro z hz; norm_num [expScalesSubcritical, expScales]
  d_lt_half := by intro z hz; norm_num [expScalesSubcritical, expScales]
  r_power := by intro z hz; exact isPowerScale_lengthScale _
  h_power := by intro z hz; exact isPowerScale_lengthScale _
  c_power := by intro z hz; exact isPowerScale_lengthScale _
  B_power := by intro z hz; exact isPowerScale_lengthScale _
  L_power := by intro z hz; exact isPowerScale_lengthScale _
  e_power := by intro z hz; exact isPowerScale_lengthScale _
  nu_power := by intro z hz; exact isPowerScale_lengthScale _
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    exact expScales_positive_lengths _ _ _ _ _ _ _ _ _ N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    have hxi : midSubXi < 1 := by norm_num [midSubXi]
    nlinarith [hz.1]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    change 1 ≤ lengthScale (-(0 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  uniform_power_lower := by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    have hxi : midSubXi < 1 := by norm_num [midSubXi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply lengthScale_one_le_of_le_one (hN := hN)
    · linarith [hz.2]
    · nlinarith [hz.1, hz.2]
    · simp only [midSubC]
      linarith [hz.1, hz.2]
    · simp only [midSubB]
      linarith [hz.1, hz.2]
    · simp only [midSubL]
      linarith [hz.1, hz.2]
    · simp only [midSubE]
      linarith [hz.1, hz.2]
    · simp only [midSubNu]
      linarith [hz.1, hz.2]

/-- The explicit Coulomb table with compact-shell uniform hypotheses. -/
noncomputable def shellMidScaleDataCoulomb : ShellMidScaleData
    (Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) expScalesCoulomb where
  toUniformMidScaleRelations := uniformRelationsCoulomb
  compact := isCompact_Icc
  d_nonneg := by intro z hz; norm_num [expScalesCoulomb, expScales]
  d_lt_half := by intro z hz; norm_num [expScalesCoulomb, expScales]
  r_power := by intro z hz; exact isPowerScale_lengthScale _
  h_power := by intro z hz; exact isPowerScale_lengthScale _
  c_power := by intro z hz; exact isPowerScale_lengthScale _
  B_power := by intro z hz; exact isPowerScale_lengthScale _
  L_power := by intro z hz; exact isPowerScale_lengthScale _
  e_power := by intro z hz; exact isPowerScale_lengthScale _
  nu_power := by intro z hz; exact isPowerScale_lengthScale _
  positive_lengths := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    exact expScales_positive_lengths _ _ _ _ _ _ _ _ _ N hN
  r_le_h := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    apply lengthScale_le_lengthScale_of_le (N := N) (hN := hN)
    nlinarith [hz.1]
  H_ge_one := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    change 1 ≤ lengthScale (-(19 / 400 : ℝ)) N
    exact lengthScale_neg_ge_one (by norm_num) hN
  uniform_power_lower := by
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro z hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply lengthScale_one_le_of_le_one (hN := hN)
    · linarith [hz.2]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

theorem exists_midScaleData_and_uniform_subcritical :
    Nonempty MidScaleData ∧
      Nonempty (UniformMidScaleRelations (Set.Icc (17 / 100 : ℝ) (5612 / 10000))
        expScalesSubcritical) :=
  ⟨exists_midScaleData_explicit_subcritical, ⟨uniformRelationsSubcritical⟩⟩

theorem exists_midScaleData_and_uniform_coulomb :
    Nonempty MidScaleData ∧
      Nonempty (UniformMidScaleRelations (Set.Icc (95 / 1000 : ℝ) (5457 / 10000))
        expScalesCoulomb) :=
  ⟨exists_midScaleData_explicit_coulomb, ⟨uniformRelationsCoulomb⟩⟩

/-! ### Check against the rational rows of `eq:scales` and `eq:midtable` -/

theorem midSub_h_outer_eq_scalesRowSubcritical :
    midSubXi * (5612 / 10000 : ℝ) = (scalesRowSubcritical.h : ℝ) := by
  norm_num [midSubXi, scalesRowSubcritical]

theorem midSub_r_outer_eq_scalesRowSubcritical :
    (5612 / 10000 : ℝ) = (scalesRowSubcritical.Rstar : ℝ) := by
  norm_num [scalesRowSubcritical]

theorem coul_h_eq_scalesRowCoulomb :
    (95 / 1000 : ℝ) = (scalesRowCoulomb.h : ℝ) := by
  norm_num [scalesRowCoulomb]

theorem midSubC_low_eq_row : midSubC (17 / 100) = (midtableRowSubcriticalLow.c : ℝ) := by
  norm_num [midSubC, midtableRowSubcriticalLow]
theorem midSubB_low_eq_row : midSubB (17 / 100) = (midtableRowSubcriticalLow.B : ℝ) := by
  norm_num [midSubB, midtableRowSubcriticalLow]
theorem midSubL_low_eq_row : midSubL (17 / 100) = (midtableRowSubcriticalLow.L : ℝ) := by
  norm_num [midSubL, midtableRowSubcriticalLow]
theorem midSubE_low_eq_row : midSubE (17 / 100) = (midtableRowSubcriticalLow.e : ℝ) := by
  norm_num [midSubE, midtableRowSubcriticalLow]
theorem midSubNu_low_eq_row : midSubNu (17 / 100) = (midtableRowSubcriticalLow.nu : ℝ) := by
  norm_num [midSubNu, midtableRowSubcriticalLow]

theorem midSubC_high_eq_row : midSubC (5612 / 10000) = (midtableRowSubcriticalRstar.c : ℝ) := by
  norm_num [midSubC, midtableRowSubcriticalRstar]
theorem midSubB_high_eq_row : midSubB (5612 / 10000) = (midtableRowSubcriticalRstar.B : ℝ) := by
  norm_num [midSubB, midtableRowSubcriticalRstar]
theorem midSubL_high_eq_row : midSubL (5612 / 10000) = (midtableRowSubcriticalRstar.L : ℝ) := by
  norm_num [midSubL, midtableRowSubcriticalRstar]
theorem midSubE_high_eq_row : midSubE (5612 / 10000) = (midtableRowSubcriticalRstar.e : ℝ) := by
  norm_num [midSubE, midtableRowSubcriticalRstar]
theorem midSubNu_high_eq_row : midSubNu (5612 / 10000) = (midtableRowSubcriticalRstar.nu : ℝ) := by
  norm_num [midSubNu, midtableRowSubcriticalRstar]

theorem coulC_eq_row : (7635 / 10000 : ℝ) = (midtableRowCoulomb.c : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulB_eq_row : (2868 / 10000 : ℝ) = (midtableRowCoulomb.B : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulL_eq_row : (2858 / 10000 : ℝ) = (midtableRowCoulomb.L : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulE_eq_row : (5712 / 10000 : ℝ) = (midtableRowCoulomb.e : ℝ) := by
  norm_num [midtableRowCoulomb]
theorem coulNu_eq_row : (159 / 1000 : ℝ) = (midtableRowCoulomb.nu : ℝ) := by
  norm_num [midtableRowCoulomb]

/-! ### The exponent condition `d ≤ 2 - α` -/

theorem midScaleDataSubcritical_d_eq (z : ℝ)
    (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000)) :
    (midScaleDataSubcritical z hz).d = 73 / 1000 := rfl

theorem midScaleDataCoulomb_d_eq (z : ℝ)
    (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) :
    (midScaleDataCoulomb z hz).d = 0 := rfl

theorem midScaleDataSubcritical_d_le_two_sub_alpha (z : ℝ)
    (hz : z ∈ Set.Icc (17 / 100 : ℝ) (5612 / 10000)) {α : ℝ}
    (hα : α ≤ maxSubcriticalAlpha) :
    (midScaleDataSubcritical z hz).d ≤ 2 - α := by
  rw [midScaleDataSubcritical_d_eq]
  have hmax : maxSubcriticalAlpha = 2 - (73 / 1000 : ℝ) := by
    norm_num [maxSubcriticalAlpha]
  linarith

theorem midScaleDataCoulomb_d_le_two_sub_alpha (z : ℝ)
    (hz : z ∈ Set.Icc (95 / 1000 : ℝ) (5457 / 10000)) {α : ℝ}
    (hα : α ≤ 2) :
    (midScaleDataCoulomb z hz).d ≤ 2 - α := by
  rw [midScaleDataCoulomb_d_eq]
  linarith
/-- **Explicit non-vacuity node.**  The exact rows of `eq:scales` and
`eq:midtable`, and their affine interpolants, provide scale data satisfying
all the smallness relations (proved by rational arithmetic at the compact
interval endpoints). -/
theorem exists_midScaleData : Nonempty MidScaleData :=
  exists_midScaleData_explicit

/-! ## The actual shell source -/

/-- The shell force `K_r = K(χ(|·|/r)-χ(2|·|/r))`, totalized by zero for
`r ≤ 0` (TeX 831–837). -/
noncomputable def shellRieszKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) : Pos :=
  if 0 < r then (χ (‖x‖ / r) - χ (2 * ‖x‖ / r)) • rieszKernel α x else 0

/-- The centring field obtained by convolving the shell force with the
spatial density (TeX 831–843). -/
noncomputable def shellRieszField (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f s y • shellRieszKernel α χ r (x - y)

/-- The physical shell linearised kernel `T_{s,r}`. -/
noncomputable def shellLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f s z, shellRieszKernel α χ r (position z - position z') -
    shellRieszField α χ r f s (position z)⟫_ℝ

/-- The separately centred symmetric shell kernel `b_{s,r}`. -/
noncomputable def shellSymmetrisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) : ℝ → Phase → Phase → ℝ :=
  bKernel (shellLinearisedKernel α χ r f)

/-! ## Uniform-in-time estimates -/

/-- `StarBound` uniformly for a family of real quantities indexed by time. -/
def UniformTimeStarBound (T : ℝ) (A : ℕ → ℝ → ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A N s‖ ≤
      C * (N : ℝ) ^ η * ‖B N‖

/-- `StarBound` uniformly in time and in a compact shell parameter, with one
constant and one eventual threshold independent of that parameter. -/
def UniformShellTimeStarBound (K : Set ℝ) (T : ℝ)
    (A : ℝ → ℕ → ℝ → ℝ) (B : ℝ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A z N s‖ ≤
      C * (N : ℝ) ^ η * ‖B z N‖

/-- The first norm of the transport residual for a shell source `Q`. -/
noncomputable def midResidualL1 {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
    pairKernelAverage (Q s) Z)

/-! ## Lemma 8 -/

/-- Lemma 8 (`lem:mid`) of `Coulomb-subcritical-rev1.tex`, TeX 1001–1028,
in the compact-shell formulation needed for the `O(log N)` shells.

The scales depend on `z ∈ K`, with `K` compact. All scale relations and all
conclusions use one constant and one eventual threshold independent of `z`;
in particular, the residual margin `σ` is independent of `z`. The fixed-power
statement is the singleton special case. -/
theorem lemma_mid {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : ℝ → (N : ℕ) → ConfigObservable N,
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z| ≤ B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N) := by
  sorry

end RieszChaos
