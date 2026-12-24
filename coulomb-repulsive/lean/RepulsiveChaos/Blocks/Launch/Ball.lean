module
public import RepulsiveChaos.Blocks.Launch.Connect

/-! Ball batches (blueprint BLOCKS-PROOFS, LG6): single-label ball mass and the product formula for
disjoint label sets. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- Single-label ball mass: the free position `z.1 + u z.2` of one mark lies in a ball of radius `r`
with probability at most `|C| · vol(B_1) · r³ · ∫ e^{-c‖v‖} dv`. -/
lemma ball_single {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ Icc 0 T) {u : ℝ} (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)) {z : Phase | ‖z.1 + u • z.2 - x‖ ≤ r} ≤
      ENNReal.ofReal (|C| * (volume (Metric.closedBall (0:Pos) 1)).toReal * r^3) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖))) := by
  set E : Set Phase := {z : Phase | ‖z.1 + u • z.2 - x‖ ≤ r} with hEdef
  have hE : MeasurableSet E := by
    have h1 : Measurable (fun z : Phase => ‖z.1 + u • z.2 - x‖) := by fun_prop
    exact measurableSet_le h1 measurable_const
  rw [withDensity_apply _ hE]
  have hG : ∀ z : Phase, f t z ≤ |C| * Real.exp (-(c * ‖z.2‖)) := by
    intro z
    have h := (repulsive_density_exp_bound hf ht z).2
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    apply Real.exp_le_exp.2
    have hc := hf.c_pos
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  set G : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (|C| * Real.exp (-(c * ‖y‖))) with hGdef
  have hpt : ∀ z ∈ E, ENNReal.ofReal (f t z) ≤ G z.2 := fun z _ =>
    ENNReal.ofReal_le_ofReal (hG z)
  have hGm : Measurable (fun z : Phase => G z.2) := by
    rw [hGdef]; fun_prop
  -- ball volume in the first coordinate
  set Vb : ℝ≥0∞ := volume (Metric.closedBall (0:Pos) 1) with hVb
  set V : ℝ := Vb.toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVbt : Vb = ENNReal.ofReal V := (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hsec : ∀ y : Pos, ∀ x1 : Pos, (x1, y) ∈ E ↔ x1 ∈ Metric.closedBall (x - u • y) r := by
    intro y x1
    rw [hEdef, mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm]
    have e : x1 - (x - u • y) = x1 + u • y - x := by abel
    rw [e]
  have hball : ∀ y : Pos, volume (Metric.closedBall (x - u • y) r) = ENNReal.ofReal (r^3) * Vb := by
    intro y
    rw [Measure.addHaar_closedBall' _ _ hr, finrank_euclideanSpace_fin]
  calc ∫⁻ z in E, ENNReal.ofReal (f t z)
      ≤ ∫⁻ z in E, G z.2 := setLIntegral_mono' hE hpt
    _ = ∫⁻ z, E.indicator (fun z => G z.2) z := (lintegral_indicator hE _).symm
    _ = ∫⁻ y, ∫⁻ x1, E.indicator (fun z => G z.2) (x1, y) ∂volume ∂volume := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hGm.indicator hE).aemeasurable]
    _ = ∫⁻ y, G y * (ENNReal.ofReal (r^3) * Vb) ∂volume := by
        refine lintegral_congr fun y => ?_
        have hind : ∀ x1 : Pos, E.indicator (fun z => G z.2) (x1, y) =
            (Metric.closedBall (x - u • y) r).indicator (fun _ => G y) x1 := by
          intro x1
          by_cases h : x1 ∈ Metric.closedBall (x - u • y) r
          · rw [indicator_of_mem h, indicator_of_mem ((hsec y x1).2 h)]
          · have h' : (x1, y) ∉ E := fun hh => h ((hsec y x1).1 hh)
            rw [indicator_of_notMem h', indicator_of_notMem h]
        simp_rw [hind]
        rw [lintegral_indicator_const measurableSet_closedBall, hball y, mul_comm]
    _ = (∫⁻ y, G y ∂volume) * (ENNReal.ofReal (r^3) * Vb) := lintegral_mul_const' _ _ (by
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
    _ = ENNReal.ofReal (|C| * V * r^3) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖))) := by
        have hGI : ∫⁻ y, G y = ENNReal.ofReal |C| * ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun y => ENNReal.ofReal_mul (abs_nonneg C)
        have hr3 : 0 ≤ r^3 := pow_nonneg hr 3
        have e : ENNReal.ofReal (|C| * V * r^3) = ENNReal.ofReal |C| * (ENNReal.ofReal (r^3) * ENNReal.ofReal V) := by
          rw [show |C| * V * r^3 = |C| * (r^3 * V) by ring, ENNReal.ofReal_mul (abs_nonneg C),
            ENNReal.ofReal_mul hr3]
        rw [hGI, hVbt, e]
        ring

/-- `N · (11 gR)³ = 1331 L³` for `gR = L N^{-1/3}`, `L = logScale N`. -/
lemma N_mul_cube_groupRadius {N : ℕ} (hN : 2 ≤ N) :
    (N:ℝ) * (11 * groupRadius N)^3 = 1331 * (logScale N)^3 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ((N:ℝ)^(-1/3:ℝ))^3 = (N:ℝ)^(-1:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hsp : spacingD N ^ 3 = (N:ℝ)^(-1:ℝ) := by
    unfold spacingD; rw [← h1]
  unfold groupRadius
  rw [mul_pow, mul_pow, hsp, Real.rpow_neg_one]
  field_simp
  norm_num
  ring

/-- Real estimate for the batch count: `(N κ (11 gR)³)^s / s! ≤ N^{-A}` when `s = K ⌈L³⌉`
and `K ≥ 2662 κ e + A/log 2`, `K ≥ 1`, `L = logScale N`. -/
lemma ball_real {κ A : ℝ} {K : ℕ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hK1 : 1 ≤ K)
    (hK : 2662*κ*Real.exp 1 + A/Real.log 2 ≤ (K:ℝ))
    {N : ℕ} (hN : 2 ≤ N) {s : ℕ} (hs : s = K * ⌈(logScale N)^3⌉₊) :
    ((N:ℝ) * κ * (11 * groupRadius N)^3)^s / (s.factorial : ℝ) ≤ (N:ℝ)^(-A) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : 1 ≤ logScale N := by
    unfold logScale
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ 2 * N)
    have := Real.log_two_gt_d9
    linarith
  have hLpos : 0 < logScale N := by linarith
  have hx : (N:ℝ) * κ * (11 * groupRadius N)^3 = 1331 * κ * (logScale N)^3 := by
    have := N_mul_cube_groupRadius hN
    calc (N:ℝ) * κ * (11 * groupRadius N)^3 = κ * ((N:ℝ) * (11 * groupRadius N)^3) := by ring
      _ = κ * (1331 * (logScale N)^3) := by rw [this]
      _ = 1331 * κ * (logScale N)^3 := by ring
  rw [hx]
  set L := logScale N with hLdef
  set x : ℝ := 1331 * κ * L^3 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hL3 : 0 < L^3 := by positivity
  have hceil : L^3 ≤ (⌈L^3⌉₊ : ℝ) := Nat.le_ceil _
  have hsK : (K:ℝ) * L^3 ≤ (s:ℝ) := by
    have hs' : (s:ℝ) = (K:ℝ) * (⌈L^3⌉₊:ℝ) := by rw [hs]; push_cast; ring
    rw [hs']
    exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by
    have : (1:ℝ) ≤ (K:ℝ) * L^3 := by
      have hK1' : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK1
      have hL3' : 1 ≤ L^3 := one_le_pow₀ hL1
      nlinarith
    linarith
  have hspos : (0:ℝ) < (s:ℝ) := by linarith
  have hexpK : 2662*κ*Real.exp 1 ≤ (K:ℝ) := by
    have : 0 ≤ A/Real.log 2 := div_nonneg hA hlog2.le
    linarith
  -- ratio bound
  have hratio : x * Real.exp 1 / (s:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hspos]
    have h1 : 2662*κ*Real.exp 1 * L^3 ≤ (K:ℝ) * L^3 :=
      mul_le_mul_of_nonneg_right hexpK hL3.le
    have h2 : 1331 * κ * Real.exp 1 * L^3 * 2 ≤ (s:ℝ) := by nlinarith
    rw [hxdef]
    nlinarith [Real.exp_pos 1]
  -- factorial bound
  have hfact : x^s / (s.factorial : ℝ) ≤ (x * Real.exp 1 / (s:ℝ))^s := by
    have hsf : (0:ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have hss : (0:ℝ) < (s:ℝ)^s := by positivity
    have hmain := Real.pow_div_factorial_le_exp (s:ℝ) (by positivity) s
    have hexp2 : (x * Real.exp 1)^s = x^s * Real.exp (s:ℝ) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    rw [div_pow, hexp2, div_le_div_iff₀ hsf hss]
    have h3 : (s:ℝ)^s ≤ Real.exp (s:ℝ) * (s.factorial : ℝ) := by
      rw [div_le_iff₀ hsf] at hmain
      linarith
    have := mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 s)
    nlinarith
  have hpow : (x * Real.exp 1 / (s:ℝ))^s ≤ (1/2:ℝ)^s :=
    pow_le_pow_left₀ (by positivity) hratio s
  have hrp : (1/2:ℝ)^s ≤ (1/2:ℝ)^((K:ℝ) * L^3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsK
  have hfin : (1/2:ℝ)^((K:ℝ) * L^3) ≤ (N:ℝ)^(-A) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.2
    have hlog12 : Real.log (1/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog12]
    have hAK : A ≤ (K:ℝ) * Real.log 2 := by
      have h0 : 0 ≤ 2662*κ*Real.exp 1 := by positivity
      have : A/Real.log 2 ≤ (K:ℝ) := by linarith
      rwa [div_le_iff₀ hlog2] at this
    have hlogN : Real.log (N:ℝ) ≤ L^3 := by
      have h1 : Real.log (N:ℝ) ≤ L := by
        rw [hLdef]
        unfold logScale
        exact Real.log_le_log hN0 (by linarith)
      have h2 : L ≤ L^3 := by
        have hL2 : 1 ≤ L^2 := one_le_pow₀ hL1
        have e3 : L^3 = L * L^2 := by ring
        rw [e3]
        nlinarith
      linarith
    have hlogN0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
    have hprod := mul_le_mul hAK hlogN hlogN0 (by positivity)
    nlinarith
  exact le_trans hfact (le_trans hpow (le_trans hrp hfin))

/-- Product formula: the event that all labels of `U` lie in `E` has probability `μ(E)^{|U|}`. -/
lemma pi_label_set {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : Finset (Fin N)) (E : Set α) :
    Measure.pi (fun _ : Fin N => μ) {Z : Fin N → α | ∀ i ∈ U, Z i ∈ E} = μ E ^ U.card := by
  have hset : {Z : Fin N → α | ∀ i ∈ U, Z i ∈ E} =
      Set.univ.pi (fun i => if i ∈ U then E else univ) := by
    ext Z
    simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ U
      · simp only [hi, if_true]; exact h i hi
      · simp [hi]
    · intro h i hi
      have := h i
      simp only [hi, if_true] at this
      exact this
  rw [hset, Measure.pi_pi]
  have hc : ∀ i : Fin N, μ (if i ∈ U then E else univ) = if i ∈ U then μ E else 1 := by
    intro i
    by_cases hi : i ∈ U <;> simp [hi]
  simp only [hc]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hf : Finset.univ.filter (fun i : Fin N => i ∈ U) = U := by
    ext; simp
  rw [hf]

/-- Counting: the families of `m` distinct `s`-subsets number at most `(N^s/s!)^m`. -/
lemma families_card_real (N s m : ℕ) :
    ((Finset.powersetCard m (Finset.powersetCard s (Finset.univ : Finset (Fin N)))).card : ℝ) ≤
      ((N:ℝ)^s / (s.factorial : ℝ))^m := by
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h1 := Nat.choose_le_pow_div (α := ℝ) m (N.choose s)
  have h2 : (1:ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h3 : ((N.choose s : ℕ) : ℝ) ≤ (N:ℝ)^s / (s.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) s N
    push_cast at this
    exact this
  calc (((N.choose s).choose m : ℕ) : ℝ)
      ≤ ((N.choose s : ℕ) : ℝ)^m / (m.factorial : ℝ) := h1
    _ ≤ ((N.choose s : ℕ) : ℝ)^m := div_le_self (by positivity) h2
    _ ≤ ((N:ℝ)^s / (s.factorial : ℝ))^m := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 m

/-- The exponential weight on the velocity coordinate has finite integral. -/
lemma pos_exp_lintegral_lt_top {c : ℝ} (hc : 0 < c) :
    ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖))) < ⊤ := by
  have hi := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hnn : 0 ≤ᵐ[volume] (fun y : Pos => Real.exp (-(c*‖y‖))) :=
    Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
  exact (hasFiniteIntegral_iff_ofReal hnn).1 hi.2

/-- The constant `κ = |C| · vol(B_1) · ∫ e^{-c‖v‖} dv` in the single-label ball bound. -/
noncomputable def ballConst (C c : ℝ) : ℝ :=
  |C| * (volume (Metric.closedBall (0:Pos) 1)).toReal *
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖)))).toReal

lemma ballConst_nonneg (C c : ℝ) : 0 ≤ ballConst C c :=
  mul_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Single-label ball mass in the form `ofReal (κ r³)`. -/
lemma ball_label_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ Icc 0 T) {u : ℝ} (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)) {z : Phase | ‖z.1 + u • z.2 - x‖ ≤ r} ≤
      ENNReal.ofReal (ballConst C c * r^3) := by
  have hI := pos_exp_lintegral_lt_top hf.c_pos
  have hVn : 0 ≤ |C| * (volume (Metric.closedBall (0:Pos) 1)).toReal * r^3 :=
    mul_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) (pow_nonneg hr 3)
  calc _ ≤ ENNReal.ofReal (|C| * (volume (Metric.closedBall (0:Pos) 1)).toReal * r^3) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖))) := ball_single hf ht x hr
    _ = ENNReal.ofReal (|C| * (volume (Metric.closedBall (0:Pos) 1)).toReal * r^3) *
        ENNReal.ofReal (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖)))).toReal := by
        rw [ENNReal.ofReal_toReal hI.ne]
    _ = ENNReal.ofReal (|C| * (volume (Metric.closedBall (0:Pos) 1)).toReal * r^3 *
        (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(c * ‖v‖)))).toReal) :=
        (ENNReal.ofReal_mul hVn).symm
    _ = ENNReal.ofReal (ballConst C c * r^3) := by
        congr 1; unfold ballConst; ring

lemma productLaw_eq_pi (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) :
    productLaw f t N = Measure.pi (fun _ : Fin N => volume.withDensity fun z => ENNReal.ofReal (f t z)) :=
  rfl

/-- (LG6) Ball batches: for a fixed grid ball, the probability of `m` pairwise disjoint batches of
`K ⌈L³⌉` labels each lying within `11 gR` of `x` is at most `N^{-A m}`. -/
theorem ball_batch_tail (δ T pad Cdata cdata : ℝ) (A : ℝ) :
    ∃ K : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ∀ m : ℕ,
        productLaw f t N {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
            (∀ S ∈ batches, S.card = K*⌈logScale N^3⌉₊ ∧ ∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 11*groupRadius N) ∧
            (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ≤
          ENNReal.ofReal ((N:ℝ)^(-A*m)) := by
  by_cases hc : 0 < cdata
  swap
  · exact ⟨1, 2, fun f hf => absurd hf.c_pos hc⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = max A 0 := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by rw [hA']; exact le_max_right _ _
  have hAA' : A ≤ A' := by rw [hA']; exact le_max_left _ _
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈2662 * ballConst Cdata cdata * Real.exp 1 + A'/Real.log 2⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact Nat.le_add_left 1 _
  have hKbd : 2662 * ballConst Cdata cdata * Real.exp 1 + A'/Real.log 2 ≤ (K:ℝ) := by
    have h1 := Nat.le_ceil (2662 * ballConst Cdata cdata * Real.exp 1 + A'/Real.log 2)
    have h2 : (K:ℝ) = ((⌈2662 * ballConst Cdata cdata * Real.exp 1 + A'/Real.log 2⌉₊ : ℕ) : ℝ) + 1 := by
      rw [hKdef]; push_cast; ring
    linarith
  refine ⟨K, 2, fun f hf N hN t ht u _hu x m => ?_⟩
  haveI := repulsive_isProb hf ht
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ logScale N := by
    unfold logScale; exact Real.log_nonneg (by linarith)
  have hsp0 : 0 ≤ spacingD N := by unfold spacingD; positivity
  have hgR0 : 0 ≤ 11 * groupRadius N := by
    unfold groupRadius; exact mul_nonneg (by norm_num) (mul_nonneg hL0 hsp0)
  have hqnn : 0 ≤ ballConst Cdata cdata * (11 * groupRadius N)^3 :=
    mul_nonneg (ballConst_nonneg _ _) (pow_nonneg (by positivity) 3)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = K * ⌈logScale N^3⌉₊ := ⟨_, rfl⟩
  obtain ⟨Eb, hEb⟩ : ∃ Eb : Set Phase, Eb = {z : Phase | ‖z.1 + u • z.2 - x‖ ≤ 11 * groupRadius N} :=
    ⟨_, rfl⟩
  have hbl : (volume.withDensity fun z => ENNReal.ofReal (f t z)) Eb ≤
      ENNReal.ofReal (ballConst Cdata cdata * (11 * groupRadius N)^3) := by
    rw [hEb]; exact ball_label_le hf ht x hgR0
  -- the family of all `m` distinct `s`-subsets, and its pairwise disjoint members
  obtain ⟨fam, hfam⟩ : ∃ fam : Finset (Finset (Finset (Fin N))),
      fam = Finset.powersetCard m (Finset.powersetCard s (Finset.univ : Finset (Fin N))) := ⟨_, rfl⟩
  obtain ⟨fam', hfam'⟩ : ∃ fam' : Finset (Finset (Finset (Fin N))),
      fam' = fam.filter (fun F : Finset (Finset (Fin N)) => Set.PairwiseDisjoint (↑F : Set (Finset (Fin N))) id) :=
    ⟨_, rfl⟩
  have hsub : {Z : Config N | ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
            (∀ S ∈ batches, S.card = K*⌈logScale N^3⌉₊ ∧ ∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 11*groupRadius N) ∧
            (batches : Set (Finset (Fin N))).PairwiseDisjoint id} ⊆
        ⋃ F ∈ fam', {Z : Config N | ∀ i ∈ F.biUnion id, Z i ∈ Eb} := by
    rintro Z ⟨batches, hcard, hS, hdisj⟩
    have hbat : batches ∈ fam := by
      rw [hfam, Finset.mem_powersetCard]
      refine ⟨fun S hSb => ?_, hcard⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [hs]; exact (hS S hSb).1⟩
    have hmem : batches ∈ fam' := by
      rw [hfam']; exact Finset.mem_filter.2 ⟨hbat, hdisj⟩
    refine Set.mem_iUnion₂.2 ⟨batches, hmem, fun i hi => ?_⟩
    rw [Finset.mem_biUnion] at hi
    obtain ⟨S, hSb, hiS⟩ := hi
    rw [hEb]
    exact (hS S hSb).2 i hiS
  have hev : ∀ F ∈ fam', productLaw f t N {Z : Config N | ∀ i ∈ F.biUnion id, Z i ∈ Eb} ≤
      ENNReal.ofReal (ballConst Cdata cdata * (11 * groupRadius N)^3) ^ (s*m) := by
    intro F hF
    rw [hfam'] at hF
    obtain ⟨hFfam, hFdisj⟩ := Finset.mem_filter.1 hF
    rw [hfam, Finset.mem_powersetCard] at hFfam
    obtain ⟨hFsub, hFm⟩ := hFfam
    have hsum : ∑ S ∈ F, (id S).card = ∑ S ∈ F, s := by
      refine Finset.sum_congr rfl fun S hSF => ?_
      have := hFsub hSF
      rw [Finset.mem_powersetCard] at this
      exact this.2
    have hcardU : (F.biUnion id).card = s * m := by
      rw [Finset.card_biUnion hFdisj, hsum, Finset.sum_const, hFm, smul_eq_mul, mul_comm]
    rw [productLaw_eq_pi, pi_label_set _ _ _, hcardU]
    exact pow_le_pow_left₀ zero_le hbl _
  have hid : ((N:ℝ) * ballConst Cdata cdata * (11 * groupRadius N)^3)^s / (s.factorial : ℝ) =
      ((N:ℝ)^s / (s.factorial:ℝ)) * (ballConst Cdata cdata * (11 * groupRadius N)^3)^s := by
    rw [show (N:ℝ) * ballConst Cdata cdata * (11 * groupRadius N)^3 =
      (N:ℝ) * (ballConst Cdata cdata * (11 * groupRadius N)^3) by ring,
      mul_pow (N:ℝ) (ballConst Cdata cdata * (11 * groupRadius N)^3) s]
    ring
  have h2 : ((N:ℝ) * ballConst Cdata cdata * (11 * groupRadius N)^3)^s / (s.factorial:ℝ) ≤
      (N:ℝ)^(-A') :=
    ball_real (κ := ballConst Cdata cdata) (A := A') (K := K) (ballConst_nonneg _ _) hA'0 hK1 hKbd hN hs
  have h1 := families_card_real N s m
  rw [← hfam] at h1
  have hq0 : 0 ≤ (ballConst Cdata cdata * (11 * groupRadius N)^3)^(s*m) := pow_nonneg hqnn _
  have hchain : (fam.card : ℝ) * (ballConst Cdata cdata * (11 * groupRadius N)^3)^(s*m) ≤
      (N:ℝ)^(-A' * m) := by
    calc (fam.card : ℝ) * (ballConst Cdata cdata * (11 * groupRadius N)^3)^(s*m)
        ≤ ((N:ℝ)^s / (s.factorial:ℝ))^m * (ballConst Cdata cdata * (11 * groupRadius N)^3)^(s*m) :=
          mul_le_mul_of_nonneg_right h1 hq0
      _ = (((N:ℝ)^s / (s.factorial:ℝ)) * (ballConst Cdata cdata * (11 * groupRadius N)^3)^s)^m := by
          rw [mul_pow ((N:ℝ)^s / (s.factorial:ℝ)) _ m,
            pow_mul (ballConst Cdata cdata * (11 * groupRadius N)^3) s m]
      _ = (((N:ℝ) * ballConst Cdata cdata * (11 * groupRadius N)^3)^s / (s.factorial:ℝ))^m := by
          rw [hid]
      _ ≤ ((N:ℝ)^(-A'))^m :=
          pow_le_pow_left₀
            (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hN0.le (ballConst_nonneg _ _))
              (pow_nonneg hgR0 3)) _) (Nat.cast_nonneg _)) h2 m
      _ = (N:ℝ)^(-A' * m) := by rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
  have hsubfam : fam' ⊆ fam := by rw [hfam']; exact Finset.filter_subset _ _
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum hev) ?_
  refine le_trans (Finset.sum_le_sum_of_subset hsubfam) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hexp : -A' * (m:ℝ) ≤ -A * m := by
    have := mul_le_mul_of_nonneg_right hAA' (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    linarith
  calc (fam.card : ℝ≥0∞) * (ENNReal.ofReal (ballConst Cdata cdata * (11 * groupRadius N)^3)) ^ (s*m)
      = ENNReal.ofReal ((fam.card : ℝ) * (ballConst Cdata cdata * (11 * groupRadius N)^3)^(s*m)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow hqnn]
    _ ≤ ENNReal.ofReal ((N:ℝ)^(-A*m)) :=
        ENNReal.ofReal_le_ofReal (le_trans hchain (Real.rpow_le_rpow_of_exponent_le hN1 hexp))

end RepulsiveChaos
