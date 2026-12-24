module
public import RepulsiveChaos.Blocks.Launch.Tail

/-! Exponential batch bounds (LG8 ingredients). Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- The grid scale identity `N (11 gR)^3 = 1331 L^3`, with `L = logScale N`. -/
lemma gR_cube_mul (N : ℕ) (hN : 1 ≤ N) :
    (N:ℝ) * (11 * groupRadius N)^3 = 1331 * (logScale N)^3 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsp3 : spacingD N ^ 3 = (N:ℝ)⁻¹ := by
    unfold spacingD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      show (-1/3:ℝ) * ((3:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  unfold groupRadius
  have e : (N:ℝ) * (11 * (logScale N * spacingD N))^3 =
      1331 * (logScale N)^3 * ((N:ℝ) * spacingD N ^ 3) := by ring
  rw [e, hsp3, mul_inv_cancel₀ hN0.ne', mul_one]

/-- Per-batch factorial bound: with `s = K ⌈L^3⌉` labels, `(N q)^s / s! ≤ exp(-c s)`, where
`q = κ (11 gR)^3`. The constant `K` depends on `κ` and `c` only. -/
lemma ball_exp_bound {κ : ℝ} (hκ : 0 ≤ κ) (c : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ s : ℕ, s = K * ⌈(logScale N)^3⌉₊ →
      ((N:ℝ) * (κ * (11 * groupRadius N)^3))^s / (s.factorial : ℝ) ≤ Real.exp (-c * s) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈1331 * κ * Real.exp (c+1) + 20⌉₊ + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact Nat.le_add_left 1 _
  have hKbd : 1331 * κ * Real.exp (c+1) + 20 ≤ (K:ℝ) := by
    have h1 := Nat.le_ceil (1331 * κ * Real.exp (c+1) + 20)
    have h2 : (K:ℝ) = ((⌈1331 * κ * Real.exp (c+1) + 20⌉₊ : ℕ) : ℝ) + 1 := by
      rw [hKdef]; push_cast; ring
    linarith
  refine ⟨K, hK1, fun N hN s hs => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ logScale N := by
    unfold logScale
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * N) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set L := logScale N with hL
  have hL3 : 1 ≤ L^3 := one_le_pow₀ hL1
  have hcpos : 0 < ⌈L^3⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hspos : (0:ℝ) < s := by
    rw [hs]; exact_mod_cast Nat.mul_pos (by omega) hcpos
  have hsK : (K:ℝ) * L^3 ≤ (s:ℝ) := by
    rw [hs]
    have h1 : L^3 ≤ (⌈L^3⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set X : ℝ := 1331 * κ * L^3 with hX
  have hXnn : 0 ≤ X := by rw [hX]; positivity
  have hLHS : (N:ℝ) * (κ * (11 * groupRadius N)^3) = X := by
    rw [show (N:ℝ) * (κ * (11 * groupRadius N)^3) = κ * ((N:ℝ) * (11 * groupRadius N)^3) by ring,
      gR_cube_mul N hN1, hX]
    ring
  rw [hLHS]
  have hfpos : (0:ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hspow : (0:ℝ) < (s:ℝ)^s := pow_pos hspos s
  -- exp(-c) * exp(c+1) = exp 1
  have key : Real.exp (-c) * Real.exp (c+1) = Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have hXexp : X * Real.exp (c+1) ≤ s := by
    have h1 : (1331 * κ * Real.exp (c+1)) * L^3 ≤ (K:ℝ) * L^3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : X * Real.exp (c+1) = (1331 * κ * Real.exp (c+1)) * L^3 := by rw [hX]; ring
    linarith
  have hXe : X * Real.exp 1 / s ≤ Real.exp (-c) := by
    rw [div_le_iff₀ hspos]
    have e1 : X * Real.exp 1 = Real.exp (-c) * (X * Real.exp (c+1)) := by
      linear_combination (-X) * key
    rw [e1]
    exact mul_le_mul_of_nonneg_left hXexp (Real.exp_pos _).le
  have hes : Real.exp (s:ℝ) = Real.exp 1 ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  have h1 : (s:ℝ)^s / (s.factorial:ℝ) ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hspos.le s
  have h1' : (s:ℝ)^s ≤ Real.exp s * (s.factorial:ℝ) := (div_le_iff₀ hfpos).1 h1
  have h2 : 1 / (s.factorial:ℝ) ≤ Real.exp s / (s:ℝ)^s := by
    rw [div_le_div_iff₀ hfpos hspow]
    linarith
  calc X^s / (s.factorial:ℝ) = X^s * (1 / (s.factorial:ℝ)) := by ring
    _ ≤ X^s * (Real.exp s / (s:ℝ)^s) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hXnn s)
    _ = (X * Real.exp 1 / s)^s := by rw [hes, div_pow, mul_pow]; ring
    _ ≤ (Real.exp (-c))^s := pow_le_pow_left₀ (by positivity) hXe s
    _ = Real.exp (-c * s) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Grid-batch union bound: the probability that there are `m` pairwise disjoint batches of `s`
labels, each batch lying in the `11 gR`-ball of some point of the grid `G`, is at most
`(N^s/s! * |G| * q^s)^m` with `q = ballConst * (11 gR)^3`. -/
lemma grid_batch_bad_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N s m : ℕ) (G : Finset (ℝ × Pos)) (hr : 0 ≤ 11 * groupRadius N) :
    productLaw f t N {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, ‖freePosition Z g.1 i - g.2‖ ≤ 11*groupRadius N) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ≤
      ENNReal.ofReal ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        (ballConst C c * (11 * groupRadius N)^3)^s) ^ m) := by
  haveI := repulsive_isProb hf ht
  have hq0 : 0 ≤ ballConst C c * (11 * groupRadius N)^3 :=
    mul_nonneg (ballConst_nonneg _ _) (pow_nonneg hr 3)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset (Finset (Fin N))),
      P = Finset.powersetCard m (Finset.powersetCard s (Finset.univ : Finset (Fin N))) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Finset (Finset (Finset (Fin N))),
      P' = P.filter (fun F : Finset (Finset (Fin N)) => (F : Set (Finset (Fin N))).PairwiseDisjoint id) := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℝ × Pos, g0 = (0, 0) := ⟨_, rfl⟩
  have hbound : ∀ g : ℝ × Pos, (volume.withDensity fun z => ENNReal.ofReal (f t z))
      {z : Phase | ‖z.1 + g.1 • z.2 - g.2‖ ≤ 11 * groupRadius N} ≤
      ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) :=
    fun g => ball_label_le (u := g.1) hf ht g.2 hr
  -- containment in a union of boxes indexed by (family, grid assignment)
  have hsub : {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
        (∀ S ∈ batches, S.card = s ∧ ∃ g ∈ G, ∀ i ∈ S, ‖freePosition Z g.1 i - g.2‖ ≤ 11*groupRadius N) ∧
        (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ⊆
      ⋃ F ∈ P', ⋃ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ {z : Phase | ‖z.1 + (φ S).1 • z.2 - (φ S).2‖ ≤ 11 * groupRadius N}} := by
    rintro Z ⟨batches, hcard, hSb, hdisj⟩
    have hbP : batches ∈ P' := by
      rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard]
      refine ⟨⟨fun S hS => ?_, hcard⟩, hdisj⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (hSb S hS).1⟩
    have hsel : ∀ S : Finset (Fin N), ∃ g : ℝ × Pos, S ∈ batches → g ∈ G ∧
        ∀ i ∈ S, ‖freePosition Z g.1 i - g.2‖ ≤ 11*groupRadius N := by
      intro S
      by_cases hS : S ∈ batches
      · obtain ⟨g, hg, hgS⟩ := (hSb S hS).2
        exact ⟨g, fun _ => ⟨hg, hgS⟩⟩
      · exact ⟨g0, fun h => absurd h hS⟩
    choose φ0 hφ0 using hsel
    obtain ⟨φ, hφdef⟩ : ∃ φ : Finset (Fin N) → ℝ × Pos,
        φ = fun S => if S ∈ batches then φ0 S else g0 := ⟨_, rfl⟩
    have hφmem : φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ batches then G else {g0}) := by
      rw [Fintype.mem_piFinset]
      intro S
      by_cases hS : S ∈ batches
      · simp only [hφdef, hS, if_true]
        exact (hφ0 S hS).1
      · simp only [hφdef, hS, if_false, Finset.mem_singleton]
    refine Set.mem_iUnion₂.2 ⟨batches, hbP, Set.mem_iUnion₂.2 ⟨φ, hφmem, fun S hS i hi => ?_⟩⟩
    have hφS : φ S = φ0 S := by rw [hφdef]; simp only [hS, if_true]
    rw [hφS]
    exact (hφ0 S hS).2 i hi
  rw [productLaw_eq_pi]
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun F _ => measure_biUnion_finset_le _ _) ?_
  have hbox : ∀ F ∈ P', ∀ φ : Finset (Fin N) → ℝ × Pos,
      Measure.pi (fun _ : Fin N => volume.withDensity fun z => ENNReal.ofReal (f t z))
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ {z : Phase | ‖z.1 + (φ S).1 • z.2 - (φ S).2‖ ≤ 11 * groupRadius N}} ≤
      ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m) := by
    intro F hF φ
    rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard] at hF
    obtain ⟨⟨hFsub, hFm⟩, hFdisj⟩ := hF
    have hcard : ∀ S ∈ F, S.card = s := fun S hS => (Finset.mem_powersetCard.1 (hFsub hS)).2
    exact box_prob_le (volume.withDensity fun z => ENNReal.ofReal (f t z))
      (fun g : ℝ × Pos => {z : Phase | ‖z.1 + g.1 • z.2 - g.2‖ ≤ 11 * groupRadius N})
      (ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3)) hbound s m F φ hFdisj hcard hFm
  have hfin : ∀ F ∈ P', ∑ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
      Measure.pi (fun _ : Fin N => volume.withDensity fun z => ENNReal.ofReal (f t z))
        {Z : Config N | ∀ S ∈ F, ∀ i ∈ S,
          Z i ∈ {z : Phase | ‖z.1 + (φ S).1 • z.2 - (φ S).2‖ ≤ 11 * groupRadius N}} ≤
      ((G.card ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m) := by
    intro F hF
    have hFm : F.card = m := by
      rw [hP', Finset.mem_filter, hP, Finset.mem_powersetCard] at hF
      exact hF.1.2
    calc _ ≤ ∑ φ ∈ Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0}),
          ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m) :=
            Finset.sum_le_sum fun φ _ => hbox F hF φ
      _ = (Fintype.piFinset (fun S : Finset (Fin N) => if S ∈ F then G else {g0})).card •
            ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m) := Finset.sum_const _
      _ = ((G.card ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m) := by
            rw [piFinset_grid_card G g0 F, hFm, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum hfin) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardP : ((P'.card : ℕ) : ℝ) ≤ ((N:ℝ)^s / (s.factorial:ℝ))^m := by
    have h1 : P'.card ≤ P.card := by rw [hP']; exact Finset.card_filter_le _ _
    have h2 := families_card_real N s m
    rw [← hP] at h2
    exact le_trans (Nat.cast_le.2 h1) h2
  have hGnn : (0:ℝ) ≤ (G.card:ℝ) := Nat.cast_nonneg _
  have hreal : ((P'.card : ℕ) : ℝ) * (((G.card ^ m : ℕ) : ℝ) * (ballConst C c * (11 * groupRadius N)^3)^(s*m)) ≤
      ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        (ballConst C c * (11 * groupRadius N)^3)^s) ^ m) := by
    have hexp : ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) *
        (ballConst C c * (11 * groupRadius N)^3)^s) ^ m) =
        ((N:ℝ)^s / (s.factorial:ℝ))^m * (((G.card ^ m : ℕ) : ℝ) *
          (ballConst C c * (11 * groupRadius N)^3)^(s*m)) := by
      push_cast
      ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hcardP
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
  have hL : ((P'.card : ℕ) : ℝ≥0∞) * ((((G.card ^ m : ℕ)) : ℝ≥0∞) *
      ENNReal.ofReal (ballConst C c * (11 * groupRadius N)^3) ^ (s*m)) =
      ENNReal.ofReal (((P'.card : ℕ) : ℝ) * (((G.card ^ m : ℕ) : ℝ) *
        (ballConst C c * (11 * groupRadius N)^3)^(s*m))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow hq0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hL]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Grid-batch factor: with the constant `K` of `ball_exp_bound`, for `N ≥ 2` with `L = logScale N ≥ 5`,
`s = K ⌈L^3⌉`, `|G| ≤ N^20`, the `m`-th power of `N^s/s! * |G| * q^s` is at most `exp(-c0 s m)`. -/
lemma grid_exp_factor {κ : ℝ} (hκ : 0 ≤ κ) (c0 : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → 5 ≤ logScale N → ∀ (s : ℕ) (G : Finset (ℝ × Pos)),
      s = K * ⌈(logScale N)^3⌉₊ → (G.card : ℝ) ≤ (N:ℝ)^20 → ∀ m : ℕ,
      ((((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) * (κ * (11 * groupRadius N)^3)^s) ^ m) ≤
        Real.exp (-c0 * s * m) := by
  obtain ⟨K, hK1, hK⟩ := ball_exp_bound hκ (c0 + 1)
  refine ⟨K, hK1, fun N hN hL5 s G hs hG m => ?_⟩
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 ≤ 11 * groupRadius N := by
    unfold groupRadius
    have hL0 : 0 ≤ logScale N := by linarith
    have hsp0 : 0 ≤ spacingD N := by unfold spacingD; positivity
    exact mul_nonneg (by norm_num) (mul_nonneg hL0 hsp0)
  set L := logScale N with hL
  have hL3 : 20 * L ≤ L^3 := by
    have h1 : (25:ℝ) ≤ L^2 := by nlinarith
    have h2 : L * 25 ≤ L * L^2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : L^3 = L * L^2 := by ring
    linarith
  have hK1' : (1:ℝ) ≤ K := by exact_mod_cast hK1
  have hLs : L^3 ≤ (s:ℝ) := by
    rw [hs]; push_cast
    calc L^3 ≤ (⌈L^3⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (K:ℝ) * (⌈L^3⌉₊ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hK1'
  have hG' : (G.card:ℝ) ≤ Real.exp (s:ℝ) := by
    have hexpL : Real.exp L = 2 * N := by
      rw [hL]; unfold logScale; exact Real.exp_log (by positivity)
    have h20 : (N:ℝ)^20 ≤ Real.exp (20 * L) := by
      rw [show Real.exp (20 * L) = Real.exp L ^ 20 by rw [← Real.exp_nat_mul]; norm_num, hexpL]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 20
    calc (G.card:ℝ) ≤ (N:ℝ)^20 := hG
      _ ≤ Real.exp (20 * L) := h20
      _ ≤ Real.exp (L^3) := Real.exp_le_exp.2 hL3
      _ ≤ Real.exp (s:ℝ) := Real.exp_le_exp.2 hLs
  have hYnn : 0 ≤ ((N:ℝ) * (κ * (11 * groupRadius N)^3))^s / (s.factorial : ℝ) :=
    div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hκ (pow_nonneg hq0 3))) _) (Nat.cast_nonneg _)
  have e1 : ((N:ℝ)^s / (s.factorial:ℝ)) * (κ * (11 * groupRadius N)^3)^s =
      ((N:ℝ) * (κ * (11 * groupRadius N)^3))^s / (s.factorial:ℝ) := by
    rw [mul_pow]; ring
  have hX : ((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) * (κ * (11 * groupRadius N)^3)^s =
      (G.card:ℝ) * (((N:ℝ) * (κ * (11 * groupRadius N)^3))^s / (s.factorial:ℝ)) := by
    rw [← e1]; ring
  have hXb : ((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) * (κ * (11 * groupRadius N)^3)^s ≤
      Real.exp (-c0 * s) := by
    rw [hX]
    have hK' := hK N hN s hs
    calc (G.card:ℝ) * (((N:ℝ) * (κ * (11 * groupRadius N)^3))^s / (s.factorial:ℝ))
        ≤ Real.exp (s:ℝ) * Real.exp (-(c0+1) * s) :=
          mul_le_mul hG' hK' hYnn (Real.exp_pos _).le
      _ = Real.exp (-c0 * s) := by rw [← Real.exp_add]; congr 1; ring
  have hXnn : 0 ≤ ((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) * (κ * (11 * groupRadius N)^3)^s :=
    mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (pow_nonneg (mul_nonneg hκ (pow_nonneg hq0 3)) _)
  calc (((N:ℝ)^s / (s.factorial:ℝ)) * (G.card:ℝ) * (κ * (11 * groupRadius N)^3)^s) ^ m
      ≤ (Real.exp (-c0 * s)) ^ m := pow_le_pow_left₀ hXnn hXb m
    _ = Real.exp (-c0 * s * m) := by rw [← Real.exp_nat_mul]; congr 1; ring

end RepulsiveChaos
