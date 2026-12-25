module

public import RepulsiveChaos.Stress.Rest.Removable.Defs
public import RepulsiveChaos.Stress.Rest.Growing.ImpulseSeries

/-! # Removable work: packing of the positive bumps (blueprint `R1`, `bump_packing`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric Finset

theorem phase_norm_le_phaseE (z : Phase) : ‖z‖ ≤ phaseEuclideanNorm z := by
  unfold phaseEuclideanNorm
  rw [Prod.norm_def]
  apply max_le
  · calc ‖z.1‖ = Real.sqrt (‖z.1‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1‖^2 + ‖z.2‖^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.2‖])
  · calc ‖z.2‖ = Real.sqrt (‖z.2‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1‖^2 + ‖z.2‖^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.1‖])

theorem phaseE_le_two_norm (z : Phase) : phaseEuclideanNorm z ≤ 2 * ‖z‖ := by
  unfold phaseEuclideanNorm
  rw [Prod.norm_def]
  have hM : 0 ≤ max ‖z.1‖ ‖z.2‖ := le_max_of_le_left (norm_nonneg _)
  have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
  have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
  calc Real.sqrt (‖z.1‖^2 + ‖z.2‖^2) ≤ Real.sqrt ((2 * max ‖z.1‖ ‖z.2‖)^2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z.1, norm_nonneg z.2])
    _ = 2 * max ‖z.1‖ ‖z.2‖ := Real.sqrt_sq (by linarith)

/-- The positive bump is dominated by `exp(-‖w‖)`. -/
theorem positiveBump_le_exp (w : Phase) : positiveBump w ≤ Real.exp (-‖w‖) := by
  unfold positiveBump
  apply Real.exp_le_exp.2
  have hE : 0 ≤ phaseEuclideanNorm w := Real.sqrt_nonneg _
  have h1 : phaseEuclideanNorm w ≤ Real.sqrt (1 + (phaseEuclideanNorm w)^2) := by
    calc phaseEuclideanNorm w = Real.sqrt ((phaseEuclideanNorm w)^2) := (Real.sqrt_sq hE).symm
      _ ≤ Real.sqrt (1 + (phaseEuclideanNorm w)^2) := Real.sqrt_le_sqrt (by linarith)
  linarith [phase_norm_le_phaseE w]

/-- Centres at phase-distance `≥ 1` are at sup-distance `≥ 1/2`. -/
theorem dist_half_of_phaseE {x y : Phase} (h : 1 ≤ phaseEuclideanNorm (x - y)) : 1/2 ≤ dist x y := by
  rw [dist_eq_norm]
  have := phaseE_le_two_norm (x - y)
  linarith

/-- Counting: the number of centres within `R` of `z` is at most `(4R+1)⁶`. -/
theorem phase_card_le (m : ℕ) (center : Fin m → Phase)
    (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (center i - center j)) (z : Phase) (R : ℝ)
    (hR : 0 ≤ R) :
    ((univ.filter (fun i => ‖z - center i‖ < R)).card : ℝ) ≤ (4*R+1)^6 := by
  set S := univ.filter (fun i => ‖z - center i‖ < R) with hS
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint (fun i => ball (center i) (1/4)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.2
    intro x hx hy
    have h1 := dist_half_of_phaseE (hsep i j hij)
    have h2 : dist (center i) x < 1/4 := by rw [dist_comm]; exact mem_ball.1 hx
    have h3 : dist x (center j) < 1/4 := mem_ball.1 hy
    have := dist_triangle (center i) x (center j)
    linarith
  have hsub : (⋃ i ∈ S, ball (center i) (1/4)) ⊆ ball z (R + 1/4) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rw [hS, mem_filter] at hi
    rw [mem_ball] at hxi ⊢
    have hcz : dist (center i) z = ‖z - center i‖ := by rw [dist_comm, dist_eq_norm]
    have := dist_triangle x (center i) z
    have h2 := mem_ball.1 hxi
    linarith [hi.2]
  have hfr : Module.finrank ℝ Phase = 6 := by
    simp [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hHaar : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hball : ∀ (x : Phase) (r : ℝ), 0 ≤ r →
      volume (ball x r) = ENNReal.ofReal (r^6) * volume (ball (0:Phase) 1) := by
    intro x r hr
    rw [Measure.addHaar_ball (volume : Measure Phase) x hr, hfr]
  have hV0 : volume (ball (0:Phase) 1) ≠ 0 := (measure_ball_pos (volume : Measure Phase) _ one_pos).ne'
  have hVtop : volume (ball (0:Phase) 1) ≠ ⊤ := (measure_ball_lt_top (μ := (volume : Measure Phase))).ne
  have hcard : ((S.card : ENNReal)) * ENNReal.ofReal ((1/4:ℝ)^6) * volume (ball (0:Phase) 1) ≤
      ENNReal.ofReal ((R+1/4)^6) * volume (ball (0:Phase) 1) := by
    calc ((S.card : ENNReal)) * ENNReal.ofReal ((1/4:ℝ)^6) * volume (ball (0:Phase) 1)
        = ∑ i ∈ S, volume (ball (center i) (1/4)) := by
          rw [Finset.sum_congr rfl (fun i _ => hball (center i) (1/4) (by norm_num)), Finset.sum_const,
            nsmul_eq_mul]
          ring
      _ = volume (⋃ i ∈ S, ball (center i) (1/4)) :=
          (measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)).symm
      _ ≤ volume (ball z (R + 1/4)) := measure_mono hsub
      _ = ENNReal.ofReal ((R+1/4)^6) * volume (ball (0:Phase) 1) := hball z (R+1/4) (by linarith)
  have hcard' := (ENNReal.mul_le_mul_iff_left hV0 hVtop).1 hcard
  have hreal : (S.card:ℝ) * (1/4:ℝ)^6 ≤ (R+1/4)^6 := by
    have h1 : ((S.card : ENNReal)) * ENNReal.ofReal ((1/4:ℝ)^6) =
        ENNReal.ofReal ((S.card:ℝ) * (1/4:ℝ)^6) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [h1] at hcard'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcard'
  have e : (R+1/4)^6 = (4*R+1)^6 * (1/4:ℝ)^6 := by ring
  rw [e] at hreal
  exact le_of_mul_le_mul_right hreal (by norm_num)

/-- Exponential-polynomial shell bound. -/
theorem exp_poly_shell (k : ℕ) :
    ((4:ℝ)*k+5)^6 * Real.exp (-(k:ℝ)) ≤
      (8^6 * 720 * Real.exp 5) * (Real.exp (-(1/2:ℝ)))^k := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hy0 : (0:ℝ) ≤ ((k:ℝ) + 10)/2 := by positivity
  have h6 : (((k:ℝ) + 10)/2)^6 ≤ 720 * Real.exp (((k:ℝ) + 10)/2) := by
    have := Real.pow_div_factorial_le_exp _ hy0 6
    norm_num [Nat.factorial] at this
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  have hpoly : (4*(k:ℝ)+5) ≤ 8 * (((k:ℝ) + 10)/2) := by linarith
  have hA : (4*(k:ℝ)+5)^6 ≤ 8^6*720*Real.exp 5 * Real.exp ((k:ℝ)/2) := by
    calc (4*(k:ℝ)+5)^6 ≤ (8 * (((k:ℝ) + 10)/2))^6 :=
          pow_le_pow_left₀ (by linarith) hpoly 6
      _ = 8^6 * (((k:ℝ) + 10)/2)^6 := by ring
      _ ≤ 8^6 * (720 * Real.exp (((k:ℝ) + 10)/2)) := by gcongr
      _ = 8^6*720*Real.exp 5 * Real.exp ((k:ℝ)/2) := by
          rw [show ((k:ℝ) + 10)/2 = (k:ℝ)/2 + 5 by ring, Real.exp_add]
          ring
  have hB : Real.exp ((k:ℝ)/2) * Real.exp (-(k:ℝ)) = Real.exp (-((k:ℝ)/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((4:ℝ)*k+5)^6 * Real.exp (-(k:ℝ))
      ≤ (8^6*720*Real.exp 5 * Real.exp ((k:ℝ)/2)) * Real.exp (-(k:ℝ)) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = (8^6*720*Real.exp 5) * Real.exp (-((k:ℝ)/2)) := by rw [mul_assoc, hB]
    _ = (8^6*720*Real.exp 5) * (Real.exp (-(1/2:ℝ)))^k := by
        rw [← Real.exp_natCast_mul]; congr 2; ring

theorem bump_packing :
    ∃ Cpk : ℝ, 0 < Cpk ∧ ∀ (m : ℕ) (center : Fin m → Phase),
      (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (center i - center j)) →
      ∀ z : Phase, ∑ i, positiveBump (z - center i) ≤ Cpk := by
  have hq0 : 0 < Real.exp (-(1/2:ℝ)) := Real.exp_pos _
  have hq1 : Real.exp (-(1/2:ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hA0 : (0:ℝ) < 8^6*720*Real.exp 5 := by positivity
  refine ⟨(8^6*720*Real.exp 5) / (1 - Real.exp (-(1/2:ℝ))), div_pos hA0 (by linarith), ?_⟩
  intro m center hsep z
  set d : Fin m → ℝ := fun i => ‖z - center i‖ with hd
  have hterm1 : ∀ i, positiveBump (z - center i) ≤ Real.exp (-((⌊d i⌋₊ : ℕ) : ℝ)) := by
    intro i
    refine (positiveBump_le_exp _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact Nat.floor_le (norm_nonneg _)
  set M := ∑ i, (⌊d i⌋₊ + 1) with hM
  have hkM : ∀ i, ⌊d i⌋₊ < M := by
    intro i
    have : ⌊d i⌋₊ + 1 ≤ M :=
      Finset.single_le_sum (f := fun i => ⌊d i⌋₊ + 1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hexp : ∀ i, Real.exp (-((⌊d i⌋₊ : ℕ) : ℝ)) =
      ∑ k ∈ range M, if ⌊d i⌋₊ = k then Real.exp (-(k:ℝ)) else 0 := by
    intro i
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hkM i))]
  have hsum1 : ∑ i, positiveBump (z - center i) ≤
      ∑ i, ∑ k ∈ range M, if ⌊d i⌋₊ = k then Real.exp (-(k:ℝ)) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← hexp i]
    exact hterm1 i
  have hswap : ∑ i, ∑ k ∈ range M, (if ⌊d i⌋₊ = k then Real.exp (-(k:ℝ)) else 0) =
      ∑ k ∈ range M, Real.exp (-(k:ℝ)) * ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : ∀ k : ℕ, ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ) ≤ ((4:ℝ)*k+5)^6 := by
    intro k
    have hsub : univ.filter (fun i => ⌊d i⌋₊ = k) ⊆ univ.filter (fun i => ‖z - center i‖ < (k:ℝ)+1) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := Nat.lt_floor_add_one (d i)
      rw [hi.2] at h1
      exact h1
    have h1 := phase_card_le m center hsep z ((k:ℝ)+1) (by positivity)
    have h2 : ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ) ≤
        ((univ.filter (fun i => ‖z - center i‖ < (k:ℝ)+1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have e : (4*((k:ℝ)+1)+1) = 4*(k:ℝ)+5 := by ring
    rw [e] at h1
    linarith
  have hbound : ∑ k ∈ range M, Real.exp (-(k:ℝ)) * ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ) ≤
      (8^6*720*Real.exp 5) * ∑ k ∈ range M, (Real.exp (-(1/2:ℝ)))^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc Real.exp (-(k:ℝ)) * ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ)
        ≤ Real.exp (-(k:ℝ)) * ((4:ℝ)*k+5)^6 :=
          mul_le_mul_of_nonneg_left (hcount k) (Real.exp_pos _).le
      _ = ((4:ℝ)*k+5)^6 * Real.exp (-(k:ℝ)) := mul_comm _ _
      _ ≤ _ := exp_poly_shell k
  have hgeo := geom_partial_le hq0.le hq1 M
  have hfinal : (8^6*720*Real.exp 5) * ∑ k ∈ range M, (Real.exp (-(1/2:ℝ)))^k ≤
      (8^6*720*Real.exp 5) / (1 - Real.exp (-(1/2:ℝ))) := by
    calc (8^6*720*Real.exp 5) * ∑ k ∈ range M, (Real.exp (-(1/2:ℝ)))^k
        ≤ (8^6*720*Real.exp 5) * (1 / (1 - Real.exp (-(1/2:ℝ)))) :=
          mul_le_mul_of_nonneg_left hgeo hA0.le
      _ = (8^6*720*Real.exp 5) / (1 - Real.exp (-(1/2:ℝ))) := by ring
  calc ∑ i, positiveBump (z - center i)
      ≤ ∑ i, ∑ k ∈ range M, (if ⌊d i⌋₊ = k then Real.exp (-(k:ℝ)) else 0) := hsum1
    _ = ∑ k ∈ range M, Real.exp (-(k:ℝ)) * ((univ.filter (fun i => ⌊d i⌋₊ = k)).card : ℝ) := hswap
    _ ≤ (8^6*720*Real.exp 5) * ∑ k ∈ range M, (Real.exp (-(1/2:ℝ)))^k := hbound
    _ ≤ (8^6*720*Real.exp 5) / (1 - Real.exp (-(1/2:ℝ))) := hfinal

end RepulsiveChaos
