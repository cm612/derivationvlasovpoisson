module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.ChordSlackProof
public import RepulsiveChaos.Stress.CorrectionPrimitiveProof

/-! Definitions and helper lemmas moved textually unchanged from `RepulsiveChaos/Stress/Correction.lean`
so that the files of `Stress/Chord/` (which Correction imports at its end) can use them. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def budgetE {n : ℕ} (a : StressPaths n) (s : ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i, ‖a.f t i‖

noncomputable def scaledAccel {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i : Fin n) : Pos := (H^2)⁻¹ • dimAccel p a (τ/H) i

noncomputable def chordK {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
    (chord u (frameH a P H τ b i) (frameH a P H τ b j))

noncomputable def chordBudgetU {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (c : FrameTests d) : ℝ :=
  ell p H * (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
    (∫ u in Icc 0 1,
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
        chordK a P H τ b (c.test b) i j u))

/-- The comparability constant `|c| ≤ corrK · r F` of the radial correction (`12` in Part D up to `Cg²`). -/
noncomputable def corrK : ℝ := 12 * ProfileFamily.Cg ^ 2

/-- `corrK * Cg`: the constant in `|c(r)| ≤ corrM * λ μ(r)`. -/
noncomputable def corrM : ℝ := corrK * ProfileFamily.Cg

noncomputable def correctionC (p : StressParams) (H r : ℝ) : ℝ :=
  ell p H * if r ≤ 1 then
    corrC0 p * stressTheta r - corrG p r
    else r⁻¹

noncomputable def locA {d : ℕ} (P : CoordinateProj d) (b : Frame)
    (v : Pos) : Space (d+1) :=
  velocityWeight (v-frameVec b) • spaceTimeVector 1 (projection P (v-frameVec b))

noncomputable def locSecond {d : ℕ} (P : CoordinateProj d) (b : Frame)
    (v n : Pos) : Space (d+1) :=
  fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w n) v n

noncomputable def correctionIntegrand {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) *
    (∫ u in Icc 0 1,
      inner ℝ (locSecond P b (chord u (scaledV a H τ i) (scaledV a H τ j))
        (scaledN a H τ i j))
        (gradient (c.test b) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))))

noncomputable def transitionIntegral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (c : FrameTests d) : ℝ :=
  (corrC0 p)*ell p H * (∫ τ in Icc 0 (H*s),
    ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      deriv stressTheta (scaledR a H τ i j) *
        inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
        correctionIntegrand a P H τ c b i j)

/-- The denominator of `stressMu` is at least one. -/
theorem stressMu_den_ge_one (r : ℝ) : 1 ≤ 1 + smoothSwitch (r - 1) * (r - 1) := by
  by_cases h : r - 1 ≤ 0
  · have h0 : smoothSwitch (r - 1) = 0 := by
      unfold smoothSwitch
      rw [if_pos h]
    rw [h0, zero_mul]
    norm_num
  · have hx : 0 < r - 1 := not_le.1 h
    have hs := (smoothSwitch_mem_Icc (r - 1)).1
    have hm := mul_nonneg hs hx.le
    linarith

/-- `stressMu` takes values in `(0, 1]`. -/
theorem stressMu_pos_le_one (r : ℝ) : 0 < stressMu r ∧ stressMu r ≤ 1 := by
  unfold stressMu
  have h1 := stressMu_den_ge_one r
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h1⟩

/-- `stressMu` is continuous. -/
theorem stressMu_continuous : Continuous stressMu := by
  unfold stressMu
  refine Continuous.inv₀ (continuous_const.add ((smoothSwitch_continuous.comp
    (continuous_id.sub continuous_const)).mul (continuous_id.sub continuous_const))) (fun r => ?_)
  have := stressMu_den_ge_one r
  exact (by linarith : (0:ℝ) < 1 + smoothSwitch (r - 1) * (r - 1)).ne'

/-- The unit relative direction has norm one when the separation is nonzero. -/
theorem norm_relN_eq_one {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n)
    (h : relR a t i j ≠ 0) : ‖relN a t i j‖ = 1 := by
  unfold relN
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (show 0 ≤ relR a t i j from norm_nonneg _)]
  exact inv_mul_cancel₀ h

/-- Symmetry of the pair distance. -/
theorem relR_comm {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    relR a t j i = relR a t i j := by
  unfold relR relX
  rw [norm_sub_rev]

/-- Norm of the internal-plus-external acceleration. -/
theorem norm_dimAccel_le {n : ℕ} {p : StressParams} (hlam : 0 ≤ p.lam) (a : StressPaths n)
    (t : ℝ) (i : Fin n) (hd : ∀ j, i ≠ j → relR a t i j ≠ 0) :
    ‖dimAccel p a t i‖ ≤
      (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l)) + ‖a.f t i‖ := by
  unfold dimAccel
  have h1 : ‖∑ j ∈ Finset.univ.filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), dimForce p (relR a t i j) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j hj => ?_)))
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2
    rw [norm_smul, norm_relN_eq_one a t i j (hd j hij), mul_one,
      Real.norm_of_nonneg (dimForce_nonneg hlam (show 0 ≤ relR a t i j from norm_nonneg _))]
  calc ‖∑ j ∈ Finset.univ.filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j + a.f t i‖
      ≤ ‖∑ j ∈ Finset.univ.filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖
          + ‖a.f t i‖ := norm_add_le _ _
    _ ≤ _ := by linarith [h1]

/-- Reindexing of an unordered pair sum into ordered pairs. -/
theorem sum_pairs_reindex {n : ℕ} (G : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (G i j + G j i) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), G i j := by
  have hI : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := fun i => by
    ext j; simp
  have step1 : ∑ i, ∑ j, (if i < j then G j i else 0) = ∑ i, ∑ j, (if j < i then G i j else 0) := by
    rw [Finset.sum_comm]
  simp only [hI, Finset.sum_add_distrib, Finset.sum_filter]
  rw [step1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp
  · simp [h, h.ne', not_lt.2 h.le]

/-- Pointwise majorant of the ordered pair sum of acceleration norms. -/
theorem psi_le_bound {n : ℕ} {p : StressParams} (hlam : 0 ≤ p.lam) (hkn : n ≤ p.k)
    (a : StressPaths n) (t : ℝ) (hd : ∀ i j, i ≠ j → relR a t i j ≠ 0) :
    ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (relR a t i j) *
        (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) ≤
      (∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) +
      (p.k : ℝ) * ∑ i, ‖a.f t i‖ := by
  set G : Fin n → Fin n → ℝ := fun i j => stressMu (relR a t i j) * ‖dimAccel p a t i‖ with hG
  have hL : ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (relR a t i j) *
        (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (G i j + G j i) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [hG, relR_comm a t j i, mul_add]
  rw [hL, sum_pairs_reindex G]
  have hstep : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), G i j ≤
      ∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l) + ‖a.f t i‖) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2
    have hA := norm_dimAccel_le hlam a t i (fun j' hj' => hd i j' hj')
    have hμ := (stressMu_pos_le_one (relR a t i j)).1.le
    simp only [hG]
    exact mul_le_mul_of_nonneg_left hA hμ
  have hX : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) ≤ (p.k : ℝ) := by
    intro i
    calc (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j))
        ≤ ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => (stressMu_pos_le_one _).2)
      _ = ((Finset.univ.filter (fun j => i ≠ j)).card : ℝ) := by simp
      _ ≤ (n : ℝ) := by
          have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => i ≠ j)
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact_mod_cast h
      _ ≤ (p.k : ℝ) := by exact_mod_cast hkn
  have hfpart : ∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        ‖a.f t i‖ ≤ (p.k : ℝ) * ∑ i, ‖a.f t i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hX i) (norm_nonneg _))
  have hsplit : ∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l) + ‖a.f t i‖) ≤
      (∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) +
      (p.k : ℝ) * ∑ i, ‖a.f t i‖ := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith [hfpart]
  exact hstep.trans hsplit

/-- Change of variables `τ = H t` for set integrals on `[0, H s]`. -/
theorem integral_scale_div (ψ : ℝ → ℝ) {H s : ℝ} (hH : 0 < H) (hs : 0 ≤ s) :
    ∫ τ in Icc 0 (H * s), ψ (τ / H) = H * ∫ t in Icc 0 s, ψ t := by
  have h1 : ∫ τ in Icc 0 (H * s), ψ (τ / H) = ∫ τ in (0:ℝ)..(H * s), ψ (τ / H) :=
    integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le (mul_nonneg hH.le hs)).symm
  have h2 : ∫ t in Icc 0 s, ψ t = ∫ t in (0:ℝ)..s, ψ t :=
    integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hs).symm
  rw [h1, h2, intervalIntegral.integral_comp_div (f := ψ) (c := H) (ne_of_gt hH), zero_div,
    mul_div_cancel_left₀ s hH.ne', smul_eq_mul]

/-- First conjunct of D4: the scaled ordered-pair acceleration integral. -/
theorem stress_chord_first {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) :
    (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖)) ≤
      1 / H * (budgetB p a s + p.k * budgetE a s) := by
  obtain ⟨-, -, hH1, -⟩ := hH
  have hHpos : 0 < H := by linarith
  have hs0 : 0 ≤ s := hs.1
  have hlam : 0 ≤ p.lam := by
    obtain ⟨-, -, -, -, -, -, -, hl, -, -, -⟩ := ha.valid
    exact hl.le
  have hkn : n ≤ p.k := ha.count
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 p.T := Icc_subset_Icc le_rfl hs.2
  have hd : ∀ t ∈ Icc (0:ℝ) s, ∀ i j, i ≠ j → relR a t i j ≠ 0 := fun t ht i j hij =>
    (ha.distinct t (hsub ht) i j hij).ne'
  set ψ : ℝ → ℝ := fun t => ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (relR a t i j) *
      (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) with hψ
  have hpt : ∀ τ : ℝ, (∑ i, ∑ j ∈ Finset.Ioi i, stressMu (scaledR a H τ i j) *
      (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖)) = (H^2)⁻¹ * ψ (τ / H) := by
    intro τ
    have hc : ‖(H^2)⁻¹‖ = (H^2)⁻¹ := Real.norm_of_nonneg (by positivity)
    simp only [hψ, scaledR, scaledAccel, norm_smul, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hLHS : (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖)) =
      (H^2)⁻¹ * (H * ∫ t in Icc 0 s, ψ t) := by
    calc _ = ∫ τ in Icc 0 (H*s), (H^2)⁻¹ * ψ (τ / H) :=
          setIntegral_congr_fun measurableSet_Icc (fun τ _ => hpt τ)
      _ = (H^2)⁻¹ * ∫ τ in Icc 0 (H*s), ψ (τ / H) := integral_const_mul _ _
      _ = (H^2)⁻¹ * (H * ∫ t in Icc 0 s, ψ t) := by rw [integral_scale_div ψ hHpos hs0]
  have hRc : ∀ i j, ContinuousOn (fun t => relR a t i j) (Icc 0 s) := by
    intro i j
    have hxi := (ha.continuous_x i).mono hsub
    have hxj := (ha.continuous_x j).mono hsub
    unfold relR relX
    exact (hxi.sub hxj).norm
  have hBc : ContinuousOn (fun t => ∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      stressMu (relR a t i j)) * (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l)))
      (Icc 0 s) := by
    refine continuousOn_finsetSum _ (fun i _ => ContinuousOn.mul ?_ ?_)
    · exact continuousOn_finsetSum (Finset.univ.filter (fun j => i ≠ j))
        (fun j _ => stressMu_continuous.comp_continuousOn (hRc i j))
    · refine continuousOn_finsetSum (Finset.univ.filter (fun l => i ≠ l)) (fun l hl => ?_)
      have hil : i ≠ l := (Finset.mem_filter.1 hl).2
      exact (dimForce_continuousOn p).comp (hRc i l) (fun t ht => Set.mem_Ioi.2
        (ha.distinct t (hsub ht) i l hil))
  have hBint := ContinuousOn.integrableOn_Icc (μ := volume) hBc
  have hE : ∀ i, IntegrableOn (fun t => a.f t i) (Icc 0 s) := fun i =>
    (ha.ext_int i).mono_set hsub
  have hEint : IntegrableOn (fun t => ∑ i, ‖a.f t i‖) (Icc 0 s) :=
    integrable_finsetSum _ (fun i _ => (hE i).norm)
  have hmaj : IntegrableOn (fun t => (∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      stressMu (relR a t i j)) * (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) +
      (p.k : ℝ) * ∑ i, ‖a.f t i‖) (Icc 0 s) := hBint.add (hEint.const_mul _)
  have hmaj_int : ∫ t in Icc 0 s, ((∑ i, (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      stressMu (relR a t i j)) * (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) +
      (p.k : ℝ) * ∑ i, ‖a.f t i‖) = budgetB p a s + p.k * budgetE a s := by
    rw [integral_add hBint (hEint.const_mul _), integral_const_mul]
    rfl
  have hnonneg_B : 0 ≤ budgetB p a s := by
    unfold budgetB
    refine setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (Finset.sum_nonneg (fun j _ => (stressMu_pos_le_one _).1.le))
        (Finset.sum_nonneg (fun l _ => dimForce_nonneg hlam (norm_nonneg _)))))
  have hnonneg_E : 0 ≤ budgetE a s := by
    unfold budgetE
    exact setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))
  have hkey : ∫ t in Icc 0 s, ψ t ≤ budgetB p a s + p.k * budgetE a s := by
    by_cases hψi : IntegrableOn ψ (Icc 0 s)
    · rw [← hmaj_int]
      exact setIntegral_mono_on hψi hmaj measurableSet_Icc
        (fun t ht => psi_le_bound hlam hkn a t (hd t ht))
    · rw [integral_undef hψi]
      have hk : (0:ℝ) ≤ p.k := by positivity
      exact add_nonneg hnonneg_B (mul_nonneg hk hnonneg_E)
  rw [hLHS]
  calc (H^2)⁻¹ * (H * ∫ t in Icc 0 s, ψ t) = 1 / H * ∫ t in Icc 0 s, ψ t := by
        field_simp
    _ ≤ 1 / H * (budgetB p a s + p.k * budgetE a s) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)


end RepulsiveChaos
