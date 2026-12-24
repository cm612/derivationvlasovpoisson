module
public import RepulsiveChaos.Restart.Rest.Remaining.Slices
public import RepulsiveChaos.Restart.Rest.Remaining.Times
public import RepulsiveChaos.Restart.Rest.Remaining.Row
public import RepulsiveChaos.Restart.Rest.Remaining.Centring
public import RepulsiveChaos.Restart.Rest.Remaining.Exponents
public import RepulsiveChaos.Restart.Rest.Primitive.PrimitiveRegularity
public import RepulsiveChaos.Step.Prices.Defs
public import RepulsiveChaos.Step.Comparison.Defs

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Crude per-pair bound: `|centredScore| ≤ 8 Cs Kb` when `‖nearForce‖ ≤ Kb` and `|score diff| ≤ 2 Cs`. -/
theorem crude_pair_bound {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cdata cdata f) (u : ℝ) (hu : u ∈ Icc 0 T) (Cs Kb : ℝ)
    (hCs0 : 0 ≤ Cs) (hCs : ∀ z z', ‖score f u z - score f u z'‖ ≤ 2*Cs)
    (hKb : ∀ x : Pos, ‖nearForce χ δ σ N x‖ ≤ Kb) (z z' : Phase) :
    |centredScore f (nearForce χ δ σ N) u z z'| ≤ 8*Cs*Kb := by
  have hU : ∀ a b : Phase, pairScore f (nearForce χ δ σ N) u a b = pairScore f (nearForce χ δ σ N) u b a :=
    fun a b => pairScore_symm f _ (fun x => nearForce_odd χ δ σ N x) u a b
  have hpb : ∀ a b : Phase, |pairScore f (nearForce χ δ σ N) u a b| ≤ 2*Cs*Kb := by
    intro a b
    unfold pairScore
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hCs a b) (hKb _) (norm_nonneg _) (by linarith)
  haveI : IsProbabilityMeasure (markLaw f u) := (markLaw_facts hf u (stop_padded hf hu)).1
  have h1 : ∀ a, |∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u| ≤ 2*Cs*Kb :=
    fun a => abs_integral_le_of_bound _ (fun b => hpb a b)
  have h2 : |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u ∂markLaw f u| ≤ 2*Cs*Kb :=
    abs_integral_le_of_bound _ h1
  have h3 : ∀ a, |pairScore f (nearForce χ δ σ N) u z a| ≤ 2*Cs*Kb := fun a => hpb z a
  have h4 : ∀ a, |pairScore f (nearForce χ δ σ N) u z' a| ≤ 2*Cs*Kb := fun a => hpb z' a
  have hz : |∫ a, pairScore f (nearForce χ δ σ N) u z a ∂markLaw f u| ≤ 2*Cs*Kb :=
    abs_integral_le_of_bound _ h3
  have hz' : |∫ a, pairScore f (nearForce χ δ σ N) u z' a ∂markLaw f u| ≤ 2*Cs*Kb :=
    abs_integral_le_of_bound _ h4
  have hs := centre_kernel_split (markLaw f u) (pairScore f (nearForce χ δ σ N) u) hU z z'
  show |centreKernel (markLaw f u) (pairScore f (nearForce χ δ σ N) u) z z'| ≤ 8*Cs*Kb
  linarith [hs, hpb z z', hz, hz', h2]

/-- Polynomial dominance: `N · 8 Cs · (core⁻¹)² ≤ N⁴` for large `N`, with `core⁻² = N^(4/3 - 2δ)`. -/
theorem crude_dom (δ Cs : ℝ) (hδ : 0 < δ) (hCs : 0 ≤ Cs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (N:ℝ)*(8*Cs*((coreRadius δ N)⁻¹^2)) ≤ (N:ℝ)^4 := by
  obtain ⟨N₀, hN₀⟩ := poly_ge_rest (8*Cs) (5/3 + 2*δ) (by linarith) (by linarith)
  refine ⟨N₀, fun N hN hN1 => ?_⟩
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hX : (coreRadius δ N)⁻¹^2 = (N:ℝ)^(4/3 - 2*δ) := by
    unfold coreRadius
    rw [← Real.rpow_neg hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    push_cast
    ring
  rw [hX]
  have hsplit : (N:ℝ)^4 = (N:ℝ)^(1 + (4/3 - 2*δ)) * (N:ℝ)^(3 - (4/3 - 2*δ)) := by
    rw [← Real.rpow_add hNpos]
    rw [show (1 + (4/3 - 2*δ)) + (3 - (4/3 - 2*δ)) = (4:ℝ) by ring,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hle : 8*Cs ≤ (N:ℝ)^(3 - (4/3 - 2*δ)) := by
    have := hN₀ N hN
    rw [show (3:ℝ) - (4/3 - 2*δ) = 5/3 + 2*δ by ring]
    exact this
  have hpos : 0 ≤ (N:ℝ)^(1 + (4/3 - 2*δ)) := (Real.rpow_pos_of_pos hNpos _).le
  calc (N:ℝ)*(8*Cs*(N:ℝ)^(4/3 - 2*δ)) = (N:ℝ)^(1 + (4/3 - 2*δ)) * (8*Cs) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]; ring
    _ ≤ (N:ℝ)^(1 + (4/3 - 2*δ)) * (N:ℝ)^(3 - (4/3 - 2*δ)) := mul_le_mul_of_nonneg_left hle hpos
    _ = (N:ℝ)^4 := hsplit.symm

/-- Joint continuity along a trajectory: `u ↦ centredScore f K u (γ u i) (γ u j)` is continuous on
`Icc a b ⊆ Icc 0 T` when the trajectory `γ` is continuous in `u` (abstract, to avoid unfolding). -/
theorem centred_traj_continuousOn {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ1 : σ < 1) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cdata cdata f) (γ : ℝ → Config N)
    (hγ : ∀ i : Fin N, Continuous (fun u => γ u i))
    (a b : ℝ) (hab : Icc a b ⊆ Icc 0 T) (i j : Fin N) :
    ContinuousOn (fun u => centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j)) (Icc a b) := by
  have hcont := near_score_continuousOn δ σ T pad Cdata cdata χ hχ hδ hσ hσ1 N hN f hf
  have hc1 : Continuous (fun u : ℝ => (u, γ u i, γ u j)) :=
    continuous_id.prodMk ((hγ i).prodMk (hγ j))
  have hmaps : MapsTo (fun u : ℝ => (u, γ u i, γ u j)) (Icc a b)
      (Icc 0 T ×ˢ (univ ×ˢ univ)) := by
    intro u hu
    exact ⟨hab hu, mem_univ _, mem_univ _⟩
  have key : ContinuousOn ((fun q : ℝ × Phase × Phase => centredScore f (nearForce χ δ σ N) q.1 q.2.1 q.2.2) ∘
      (fun u : ℝ => (u, γ u i, γ u j))) (Icc a b) :=
    ContinuousOn.comp hcont hc1.continuousOn hmaps
  exact key

/-- An `if`-gated continuous integrand is integrable on `Icc a b` when the gate is measurable. -/
theorem integrableOn_ite_of_cont {a b : ℝ} (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {u | P u}) :
    IntegrableOn (fun u => if P u then g u else 0) (Icc a b) := by
  have h : IntegrableOn (Set.indicator {u | P u} g) (Icc a b) volume :=
    (hg.integrableOn_Icc (μ := volume)).indicator hP
  refine h.congr_fun (fun u _ => ?_) (measurableSet_Icc : MeasurableSet (Icc a b))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]


/-- A gate `Q ∧ h u` is measurable when `h` is. -/
theorem meas_gate (Q : Prop) (h : ℝ → Prop) (hh : MeasurableSet {u | h u}) :
    MeasurableSet {u | Q ∧ h u} := by
  by_cases hQ : Q
  · simpa [hQ] using hh
  · simp [hQ]

/-- Measurability of `u ↦ ‖(γ u i).1 - (γ u j).1‖` for a continuous trajectory. -/
theorem measurable_dist_traj {N : ℕ} (γ : ℝ → Config N) (hγ : ∀ i : Fin N, Continuous fun u => γ u i)
    (i j : Fin N) : Measurable fun u => ‖(γ u i).1 - (γ u j).1‖ := by
  have h1 : Continuous fun u => (γ u i).1 := continuous_fst.comp (hγ i)
  have h2 : Continuous fun u => (γ u j).1 := continuous_fst.comp (hγ j)
  exact (continuous_norm.comp (h1.sub h2)).measurable

/-- A gated centred-score term on a trajectory is integrable on `Icc a b`. -/
theorem integrableOn_gated_cs {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ1 : σ < 1) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cdata cdata f) (γ : ℝ → Config N)
    (hγ : ∀ i : Fin N, Continuous fun u => γ u i) (a b : ℝ) (hab : Icc a b ⊆ Icc 0 T)
    (i j : Fin N) (Q : Prop) (d : ℝ) :
    IntegrableOn (fun u => if Q ∧ d ≤ ‖(γ u i).1 - (γ u j).1‖ then
      centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j) else 0) (Icc a b) := by
  have hmeas : MeasurableSet {u : ℝ | d ≤ ‖(γ u i).1 - (γ u j).1‖} :=
    measurableSet_le measurable_const (measurable_dist_traj γ hγ i j)
  exact integrableOn_ite_of_cont (fun u => centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j))
    (centred_traj_continuousOn δ σ T pad Cdata cdata χ hχ hδ hσ hσ1 hN f hf γ hγ a b hab i j)
    (fun u => Q ∧ d ≤ ‖(γ u i).1 - (γ u j).1‖) (meas_gate Q _ hmeas)


/-- Uniform score-difference bound on `Icc 0 T` (from `field_score_derivatives`, `j = 0`). -/
theorem score_diff_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {u : ℝ} (hu : u ∈ Icc 0 T) (z z' : Phase) : ‖score f u z - score f u z'‖ ≤ 2*C := by
  have hpad : u ∈ paddedWindow T pad := paddedWindow_of_Icc hf.pad_pos hu
  have h1 := hf.field_score_derivatives u hpad z 0 (by norm_num)
  have h2 := hf.field_score_derivatives u hpad z' 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h1 h2
  have hz : ‖score f u z‖ ≤ C := le_trans (le_add_of_nonneg_left (norm_nonneg _)) h1
  have hz' : ‖score f u z'‖ ≤ C := le_trans (le_add_of_nonneg_left (norm_nonneg _)) h2
  linarith [norm_sub_le (score f u z) (score f u z')]

/-- Crude bound for a gated double sum over pairs `i < j` with pointwise bound `B ≥ 0`. -/
theorem crude_pair_sum {N : ℕ} (h : Fin N → Fin N → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i j, |h i j| ≤ B)
    (hN : 1 ≤ N) :
    |(N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), h i j| ≤ N*B := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hin : ∀ i : Fin N, |∑ j ∈ Finset.univ.filter (fun j => i < j), h i j| ≤ N*B := by
    intro i
    calc |∑ j ∈ Finset.univ.filter (fun j => i < j), h i j|
        ≤ ∑ j ∈ Finset.univ.filter (fun j => i < j), |h i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => i < j), B := Finset.sum_le_sum (fun j _ => hB i j)
      _ = ((Finset.univ.filter (fun j => i < j)).card : ℝ) * B := by simp
      _ ≤ (N:ℝ) * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have hc : (Finset.univ.filter (fun j => i < j)).card ≤ N :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast hc
  have htot : |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), h i j| ≤ N*(N*B) := by
    calc |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), h i j|
        ≤ ∑ i : Fin N, |∑ j ∈ Finset.univ.filter (fun j => i < j), h i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, (N:ℝ)*B := Finset.sum_le_sum (fun i _ => hin i)
      _ = (N:ℝ)*(N*B) := by simp
  rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
  calc (N:ℝ)⁻¹ * |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), h i j|
      ≤ (N:ℝ)⁻¹ * ((N:ℝ)*((N:ℝ)*B)) := mul_le_mul_of_nonneg_left htot (inv_pos.2 hNpos).le
    _ = (N:ℝ)*B := by field_simp

/-- Integrability of a gated sum of centred scores along a continuous trajectory. -/
theorem integrableOn_gated_sum {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ1 : σ < 1) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cdata cdata f) (γ : ℝ → Config N)
    (hγ : ∀ i : Fin N, Continuous fun u => γ u i) (a b : ℝ) (hab : Icc a b ⊆ Icc 0 T)
    (Q : Fin N → Fin N → Prop) (d : ℝ) :
    IntegrableOn (fun u => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if Q i j ∧ d ≤ ‖(γ u i).1 - (γ u j).1‖ then
        centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j) else 0)) (Icc a b) := by
  have hint : ∀ i j : Fin N, IntegrableOn (fun u => if Q i j ∧ d ≤ ‖(γ u i).1 - (γ u j).1‖ then
      centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j) else 0) (Icc a b) :=
    fun i j => integrableOn_gated_cs δ σ T pad Cdata cdata χ hχ hδ hσ hσ1 hN f hf γ hγ a b hab i j (Q i j) d
  have hsum : ∀ i : Fin N, IntegrableOn (fun u => ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if Q i j ∧ d ≤ ‖(γ u i).1 - (γ u j).1‖ then
        centredScore f (nearForce χ δ σ N) u (γ u i) (γ u j) else 0)) (Icc a b) := by
    intro i
    exact integrable_finsetSum _ (fun j _ => hint i j)
  exact integrable_finsetSum _ (fun i _ => hsum i)


/-- Far pairs of a gated sum with any gate `Q` whose pairs meet `O`: the bound of `far_slice_bound`. -/
theorem far_time_bound {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (u : ℝ) (W : Config N)
    (O : Finset (Fin N)) (Q : Fin N → Fin N → Prop) (d Cs Cc Rrow : ℝ)
    (hN : 1 ≤ N)
    (hCs : ∀ z z', ‖score f u z - score f u z'‖ ≤ 2*Cs) (hCs0 : 0 ≤ Cs)
    (hcent : (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) u z a ∂markLaw f u| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u ∂markLaw f u| ≤ Cc*radiusR δ N)
    (hker : (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧
      (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0))
    (hrow : ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧ ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N),
          (‖(W i).1-(W j).1‖^2)⁻¹ ≤ Rrow)
    (hd : 0 < d) (hQO : ∀ i j, Q i j → i ∈ O ∨ j ∈ O) :
    |charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if Q i j ∧ d ≤ ‖(W i).1-(W j).1‖ then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)| ≤
      (O.card:ℝ)*(4*Cs*Rrow+8*Cc*radiusR δ N) := by
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hpt : ∀ i j : Fin N, |(if Q i j ∧ d ≤ ‖(W i).1-(W j).1‖ then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)| ≤
      (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) := by
    intro i j
    by_cases hq : Q i j ∧ d ≤ ‖(W i).1-(W j).1‖
    · have hO := hQO i j hq.1
      rw [if_pos hq, if_pos ⟨hO, hq.2⟩]
    · rw [if_neg hq, abs_zero]
      split_ifs <;> simp
  have hdouble : |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if Q i j ∧ d ≤ ‖(W i).1-(W j).1‖ then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)| ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt i j))
  have hfar := far_slice_bound δ σ χ f u W O d Cs Cc Rrow hN hCs hCs0 hcent hker hrow hd
  calc |charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if Q i j ∧ d ≤ ‖(W i).1-(W j).1‖ then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)|
      = charge N * |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if Q i j ∧ d ≤ ‖(W i).1-(W j).1‖ then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)| := by
        rw [abs_mul, abs_of_nonneg hc]
    _ ≤ charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) :=
        mul_le_mul_of_nonneg_left hdouble hc
    _ ≤ _ := hfar

/-- Crude bound for any gated pair sum (no gate structure needed). -/
theorem crude_gate_bound {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ1 : σ < 1) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cdata cdata f) (u : ℝ) (hu : u ∈ Icc 0 T) (W : Config N)
    (P : Fin N → Fin N → Prop) :
    |charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if P i j then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)| ≤
      (N:ℝ)*(8*Cdata*((coreRadius δ N)⁻¹^2)) := by
  have hKb : ∀ x : Pos, ‖nearForce χ δ σ N x‖ ≤ (coreRadius δ N)⁻¹^2 :=
    (nearForce_facts δ σ χ hχ hδ hσ hσ1 N hN).2.2.2
  have hK0 : 0 ≤ (coreRadius δ N)⁻¹^2 := by positivity
  have hB0 : 0 ≤ 8*Cdata*((coreRadius δ N)⁻¹^2) := by
    have := hf.C_pos.le
    positivity
  refine crude_pair_sum (fun i j => if P i j then centredScore f (nearForce χ δ σ N) u (W i) (W j) else 0)
    (8*Cdata*((coreRadius δ N)⁻¹^2)) hB0 (fun i j => ?_) hN
  by_cases hp : P i j
  · rw [if_pos hp]
    exact crude_pair_bound δ σ T pad Cdata cdata χ f hf u hu Cdata ((coreRadius δ N)⁻¹^2) hf.C_pos.le
      (fun z z' => score_diff_bound hf hu z z') hKb (W i) (W j)
  · rw [if_neg hp, abs_zero]
    exact hB0

/-- Integrability of a gated pair sum with two gates: `Q i j` (constant in time) and `G i j u`. -/
theorem integrableOn_gate_sum {N : ℕ} {a b : ℝ} (g : Fin N → Fin N → ℝ → ℝ)
    (hg : ∀ i j, ContinuousOn (g i j) (Icc a b)) (Q : Fin N → Fin N → Prop)
    (G : Fin N → Fin N → ℝ → Prop) (hG : ∀ i j, MeasurableSet {u | G i j u}) :
    IntegrableOn (fun u => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if Q i j ∧ G i j u then g i j u else 0)) (Icc a b) := by
  have hint : ∀ i j : Fin N, IntegrableOn (fun u => if Q i j ∧ G i j u then g i j u else 0) (Icc a b) :=
    fun i j => integrableOn_ite_of_cont (g i j) (hg i j) (fun u => Q i j ∧ G i j u)
      (meas_gate (Q i j) (G i j) (hG i j))
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))


/-- Absolute value of a gated pair sum is bounded by the gated sum of absolute values. -/
theorem abs_gate_sum_le {N : ℕ} (P : Fin N → Fin N → Prop) (x : Fin N → Fin N → ℝ) :
    |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (if P i j then x i j else 0)| ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (if P i j then |x i j| else 0) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by split_ifs <;> simp))

/-- Per-step bound: far pairs by `far_slice_bound` on the good times, the exceptional times by
`slice_good_bad`, and the absolute near part is kept for the hypothesis `near_slice_integral`. -/
theorem step_split_bound {N : ℕ} (δ σ T pad Cdata cdata Cc : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ1 : σ < 1) (hN : 1 ≤ N) (tuning : StepTuning) (hc0 : 0 < tuning.c₀)
    (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cdata cdata f) (s : PhysicalStep N)
    (hinit : s.initial ∈ goodInitial s.δ s.σ) (hT : s.b ≤ T) (ha0 : 0 ≤ s.a) (hab : s.a ≤ s.b)
    (S : Finset (Fin N)) (Rrow ε : ℝ) (hRrow : 0 ≤ Rrow) (hCc : 0 ≤ Cc) (hε0 : 0 ≤ ε)
    (hN4 : (N:ℝ)*(8*Cdata*((coreRadius δ N)⁻¹^2)) ≤ (N:ℝ)^4)
    (hcent : ∀ t ∈ Icc 0 T, (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t ∂markLaw f t| ≤ Cc*radiusR δ N)
    (hvol : MeasureTheory.volume ((fun u => physical s u) ⁻¹' rowBadSet δ tuning.c₀ Rrow N ∩ Icc s.a s.b) ≤
      ENNReal.ofReal ε) :
    |charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if excludedPair tuning s S i j then 0 else centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))| ≤
      (s.b - s.a)*(((Sᶜ).card:ℝ)*(4*Cdata*Rrow+8*Cc*radiusR δ N)) + ε*(N:ℝ)^4 +
      charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) := by
  have hsub : Icc s.a s.b ⊆ Icc 0 T := fun u hu => ⟨le_trans ha0 hu.1, le_trans hu.2 hT⟩
  have hγ : ∀ i : Fin N, Continuous fun u => physical s u i := fun i => physical_continuous s hinit i
  have hmeasP : Measurable fun u => physical s u := (continuous_pi hγ).measurable
  have hd : 0 < stepSide tuning N := by
    unfold stepSide; exact mul_pos hc0 (spacingD_pos (by omega))
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hcont : ∀ i j : Fin N, ContinuousOn (fun u => centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)) (Icc s.a s.b) :=
    fun i j => centred_traj_continuousOn δ σ T pad Cdata cdata χ hχ hδ hσ hσ1 hN f hf (physical s) hγ s.a s.b hsub i j
  have hcontAbs : ∀ i j : Fin N, ContinuousOn (fun u => |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)|) (Icc s.a s.b) :=
    fun i j => continuous_abs.comp_continuousOn (hcont i j)
  have hGfar : ∀ i j : Fin N, MeasurableSet {u | stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖} :=
    fun i j => measurableSet_le measurable_const (measurable_dist_traj (physical s) hγ i j)
  have hGnear : ∀ i j : Fin N, MeasurableSet {u | ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N} :=
    fun i j => measurableSet_lt (measurable_dist_traj (physical s) hγ i j) measurable_const
  have hIfar := integrableOn_gate_sum (fun i j u => centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))
    hcont (fun i j => ¬ excludedPair tuning s S i j)
    (fun i j u => stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖) hGfar
  have hInear := integrableOn_gate_sum (fun i j u => centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))
    hcont (fun i j => ¬ excludedPair tuning s S i j)
    (fun i j u => ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N) hGnear
  have hIY := integrableOn_gate_sum (fun i j u => |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)|)
    hcontAbs (fun i j => ¬ excludedPair tuning s S i j)
    (fun i j u => ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N) hGnear
  have hsplit : ∀ u : ℝ, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (if excludedPair tuning s S i j then 0 else centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)) := by
    intro u
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hx : excludedPair tuning s S i j
    · simp [hx]
    · by_cases hdd : stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖
      · have hn : ¬ (‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N) := not_lt.2 hdd
        simp [hx, hdd, hn]
      · have hlt : ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N := lt_of_not_ge hdd
        simp [hx, hdd, hlt]
  have hR0 : 0 ≤ radiusR δ N := (radiusR_pos hN).le
  have hCd : 0 ≤ Cdata := hf.C_pos.le
  have hF : 0 ≤ ((Sᶜ).card:ℝ)*(4*Cdata*Rrow+8*Cc*radiusR δ N) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd) hRrow) (mul_nonneg (mul_nonneg (by norm_num) hCc) hR0))
  have hLHS : charge N * ∫ u in Icc s.a s.b, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if excludedPair tuning s S i j then 0 else centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j))) =
      ∫ u in Icc s.a s.b, charge N * ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc (fun u _ => by rw [hsplit u])
  have hfarI : IntegrableOn (fun u => charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))) (Icc s.a s.b) := by
    refine (Integrable.const_mul hIfar (charge N)).congr (ae_of_all _ fun u => ?_)
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hnearI : IntegrableOn (fun u => charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))) (Icc s.a s.b) := by
    refine (Integrable.const_mul hInear (charge N)).congr (ae_of_all _ fun u => ?_)
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hg : IntegrableOn (fun u => charge N * ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)))) (Icc s.a s.b) := by
    refine ((Integrable.const_mul hIfar (charge N)).add (Integrable.const_mul hInear (charge N))).congr
      (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Pi.add_apply, mul_add]
    congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    all_goals split_ifs <;> first | rfl | tauto
  have hgood : ∀ u ∈ Icc s.a s.b, u ∉ (fun u => physical s u) ⁻¹' rowBadSet δ tuning.c₀ Rrow N →
      |charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))| ≤
      ((Sᶜ).card:ℝ)*(4*Cdata*Rrow+8*Cc*radiusR δ N) := by
    intro u hu hnot
    have hu' : u ∈ Icc 0 T := hsub hu
    have hall : ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ ∧
        ‖(physical s u i).1-(physical s u j).1‖ ≤ 2*radiusR δ N), (‖(physical s u i).1-(physical s u j).1‖^2)⁻¹ ≤ Rrow := by
      intro i
      by_contra hc'
      exact hnot (fun hh => hc' (hh i))
    have hQO : ∀ i j : Fin N, ¬ excludedPair tuning s S i j → i ∈ (Sᶜ : Finset (Fin N)) ∨ j ∈ (Sᶜ : Finset (Fin N)) := by
      intro i j h
      by_contra hc'
      apply h
      unfold excludedPair
      left
      simp only [Finset.mem_compl, not_or, not_not] at hc'
      exact hc'
    have hfarB := far_time_bound δ σ χ f u (physical s u) (Sᶜ) (fun i j => ¬ excludedPair tuning s S i j)
      (stepSide tuning N) Cdata Cc Rrow hN (fun z z' => score_diff_bound hf hu' z z') hCd (hcent u hu')
      ⟨(nearForce_facts δ σ χ hχ hδ hσ hσ1 N hN).1, (nearForce_facts δ σ χ hχ hδ hσ hσ1 N hN).2.1⟩
      hall hd hQO
    refine le_trans (le_of_eq ?_) hfarB
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hcrude : ∀ u ∈ Icc s.a s.b,
      |charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))| ≤ (N:ℝ)^4 := by
    intro u hu
    have hc4 := crude_gate_bound δ σ T pad Cdata cdata χ hχ hδ hσ hσ1 hN f hf u (hsub hu) (physical s u)
      (fun i j => ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖)
    refine le_trans (le_of_eq ?_) (hc4.trans hN4)
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hkey := slice_good_bad s.a s.b hab
    (fun u => charge N * ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))))
    (fun u => charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ stepSide tuning N ≤ ‖(physical s u i).1-(physical s u j).1‖ then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)))
    (fun u => charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)))
    (fun u _ => by simp only [mul_add])
    hg hfarI hnearI
    ((fun u => physical s u) ⁻¹' rowBadSet δ tuning.c₀ Rrow N)
    (hmeasP (rowBadSet_measurable δ tuning.c₀ Rrow N))
    ε hvol (((Sᶜ).card:ℝ)*(4*Cdata*Rrow+8*Cc*radiusR δ N)) ((N:ℝ)^4) hF (by positivity) hε0 hgood hcrude
  have hYI : IntegrableOn (fun u => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0)) (Icc s.a s.b) := by
    refine Integrable.congr hIY (ae_of_all _ fun u => ?_)
    dsimp only
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | rfl | tauto
  have hpt : ∀ u : ℝ, |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0)| ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) := by
    intro u
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  have hnearAbs : ∫ u in Icc s.a s.b, |charge N * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j) else 0))| ≤
      charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
          |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) := by
    rw [← integral_const_mul]
    refine integral_mono (Integrable.abs hnearI)
      (Integrable.const_mul hYI (charge N)) (fun u => ?_)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hpt u) hc
  rw [hLHS]
  have hk := hkey
  beta_reduce at hk
  linarith [hk, hnearAbs]

end RepulsiveChaos.RestartRest
