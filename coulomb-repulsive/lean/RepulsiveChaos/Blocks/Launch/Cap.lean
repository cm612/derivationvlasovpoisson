module
public import RepulsiveChaos.Blocks.Launch.Prob

/-! Phase cap tails (blueprint BLOCKS-PROOFS, LG4): an exponential tail of the phase density gives
an `exp(-a p)` bound for the event that some mark leaves the cap `‖Z_i‖+‖v_i‖ ≤ N`. Upstream of
`Blocks/Selection.lean`. The statement needs `0 ≤ δ` (see the report), which holds in the use. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology
open scoped ENNReal

/-- The one-particle exponential weight `e^{-κ ‖x‖}` has finite Lebesgue integral on phase space. -/
theorem phase_exp_lintegral_lt_top {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(κ*(‖z.1‖+‖z.2‖)))) < ⊤ := by
  have h1 : ∀ x : Pos, ENNReal.ofReal (Real.exp (-(κ*‖x‖))) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hfin : ∀ x : Pos, (∫⁻ y : Pos, ENNReal.ofReal (Real.exp (-(κ*‖y‖)))) < ⊤ := by
    intro x
    have hi := CoulombCutoff.integrable_exp_neg_const_mul_norm hκ
    have hnn : 0 ≤ᵐ[volume] (fun y : Pos => Real.exp (-(κ*‖y‖))) :=
      Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
    exact (hasFiniteIntegral_iff_ofReal hnn).1 hi.2
  have hsplit : ∀ z : Phase, ENNReal.ofReal (Real.exp (-(κ*(‖z.1‖+‖z.2‖)))) =
      ENNReal.ofReal (Real.exp (-(κ*‖z.1‖))) * ENNReal.ofReal (Real.exp (-(κ*‖z.2‖))) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hsplit]
  rw [Measure.volume_eq_prod]
  exact lt_of_eq_of_lt
    (lintegral_prod_mul (f := fun x : Pos => ENNReal.ofReal (Real.exp (-(κ*‖x‖))))
      (g := fun y : Pos => ENNReal.ofReal (Real.exp (-(κ*‖y‖))))
      (by fun_prop) (by fun_prop)) (ENNReal.mul_lt_top (hfin 0) (hfin 0))

/-- The density bound of the reference law: `f_t z ≤ |C| e^{-c(‖z.1‖+‖z.2‖)}` on the window. -/
theorem repulsive_density_exp_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    0 ≤ f t z ∧ f t z ≤ |C| * Real.exp (-c * (‖z.1‖+‖z.2‖)) := by
  have hd := hf.density_derivatives t (paddedWindow_of_Icc hf.pad_pos ht) z 0 (by omega)
  rw [norm_iteratedFDeriv_zero] at hd
  have hpos := hf.positive t (paddedWindow_of_Icc hf.pad_pos ht) z
  refine ⟨hpos.le, ?_⟩
  have hnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hpos.le
  have h1 : f t z ≤ C * Real.exp (-c * (‖z.1‖+‖z.2‖)) := by rw [← hnorm]; exact hd
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)

/-- The one-particle law of a repulsive datum is a probability measure on phase space. -/
theorem repulsive_isProb {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (f t z)) := by
  have hw := paddedWindow_of_Icc hf.pad_pos ht
  have hint := (hf.probability t hw).1
  have hnn : 0 ≤ᵐ[volume] (f t) := Filter.Eventually.of_forall fun z => (hf.positive t hw z).le
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, (hf.probability t hw).2, ENNReal.ofReal_one]

/-- One-particle tail: the mass of `{N < ‖z.1‖+‖z.2‖}` is at most
`|C| e^{-cN/2}` times the weighted integral `∫ e^{-c s/2}`. -/
theorem repulsive_single_tail {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) {N : ℝ} :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)) {z : Phase | N < ‖z.1‖+‖z.2‖} ≤
      ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
  have hA : MeasurableSet {z : Phase | N < ‖z.1‖+‖z.2‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [withDensity_apply _ hA]
  have hpt : ∀ z ∈ {z : Phase | N < ‖z.1‖+‖z.2‖},
      ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
    intro z hz
    have hz' : N < ‖z.1‖+‖z.2‖ := hz
    have h1 := (repulsive_density_exp_bound hf ht z).2
    have h2 : Real.exp (-c * (‖z.1‖+‖z.2‖)) ≤
        Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [hf.c_pos])
    have h3 : f t z ≤ |C| * (Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
    have h4 : ENNReal.ofReal (|C| * (Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))) =
        ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
          ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le), mul_assoc]
    exact (ENNReal.ofReal_le_ofReal h3).trans h4.le
  calc ∫⁻ z in {z : Phase | N < ‖z.1‖+‖z.2‖}, ENNReal.ofReal (f t z)
      ≤ ∫⁻ z in {z : Phase | N < ‖z.1‖+‖z.2‖},
          ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
            ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
        setLIntegral_mono' hA hpt
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
            ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Real inequality behind the phase cap: `K N e^{-cN/2} ≤ e^{-a N^s}` for large `N` (`s ≤ 1/2`). -/
theorem real_exp_tail {K c a s : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hs : s ≤ 1/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (N:ℝ) * Real.exp (-(c/2)*(N:ℝ)) ≤
      Real.exp (-a * (N:ℝ)^s) := by
  refine ⟨⌈max (max (32*K/c^2) ((4*a/c)^2)) 1⌉₊, fun N hN => ?_⟩
  have hNM : max (max (32*K/c^2) ((4*a/c)^2)) 1 ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
  have h1 : 32*K/c^2 ≤ (N:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNM
  have h2 : (4*a/c)^2 ≤ (N:ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNM
  have h3 : 1 ≤ (N:ℝ) := le_trans (le_max_right _ _) hNM
  have hx0 : (0:ℝ) ≤ (N:ℝ) := by linarith
  set x : ℝ := (N:ℝ) with hx
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hsq : 4*a/c ≤ Real.sqrt x := (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have ha' : a ≤ c/4 * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ c/4)
    have e : c/4 * (4*a/c) = a := by field_simp
    linarith
  have hp : x^s ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h3 hs
  have hR : a * x^s ≤ c/4 * x := by
    calc a * x^s ≤ a * Real.sqrt x := mul_le_mul_of_nonneg_left hp ha
      _ ≤ (c/4 * Real.sqrt x) * Real.sqrt x := mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg _)
      _ = c/4 * x := by rw [mul_assoc, hsx]
  have hexp := Real.pow_div_factorial_le_exp (c*x/4) (by positivity) 2
  have h4 : 32*K ≤ c^2 * x := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < c^2)).1 h1
    linarith
  have hKx : K * x ≤ Real.exp (c*x/4) := by
    have e : (c*x/4)^2 / (Nat.factorial 2 : ℝ) = c^2 * x^2 / 32 := by
      norm_num [Nat.factorial]; ring
    have : K * x ≤ c^2 * x^2 / 32 := by nlinarith
    have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at hexp
    have e2 : (c*x/4)^2 / 2 = c^2 * x^2 / 32 := by ring
    linarith [e2 ▸ hexp]
  calc K * x * Real.exp (-(c/2)*x) ≤ Real.exp (c*x/4) * Real.exp (-(c/2)*x) :=
        mul_le_mul_of_nonneg_right hKx (Real.exp_pos _).le
    _ = Real.exp (-(c*x/4)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-a * x^s) := Real.exp_le_exp.2 (by linarith)

/-- (LG4) Phase cap tail: with probability at least `1 - exp(-a L)`, no mark leaves the cap
`‖Z_i‖+‖v_i‖ ≤ N`, where `L = likelihoodScale δ N`. Needs `0 ≤ δ` (see the report). -/
theorem phase_cap_tail (δ T pad Cdata cdata : ℝ) (hδ : 0 ≤ δ) :
    ∀ a : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T,
        productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ≤
          ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
  intro a
  by_cases hc : 0 < cdata
  · have hIt := phase_exp_lintegral_lt_top (κ := cdata/2) (by linarith)
    simp only [← neg_mul] at hIt
    set I := ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(cdata/2)*(‖z.1‖+‖z.2‖))) with hI
    obtain ⟨N₀, hN₀⟩ := real_exp_tail (K := |Cdata| * I.toReal) (c := cdata) (a := max a 0)
      (s := 1/6 - δ/8) hc (le_max_right _ _) (by linarith)
    refine ⟨N₀, fun f hf N hN t ht => ?_⟩
    have := repulsive_isProb hf ht
    unfold likelihoodScale
    have hNn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hE : {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ⊆
        ⋃ i : Fin N, {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} :=
      fun Z hZ => by
        obtain ⟨i, hi⟩ := hZ
        exact mem_iUnion.2 ⟨i, hi⟩
    have hsum : productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ≤
        ∑ i : Fin N, ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I := by
      calc productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖}
          ≤ productLaw f t N (⋃ i : Fin N, {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖}) :=
            measure_mono hE
        _ ≤ ∑ i : Fin N, productLaw f t N {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} :=
            measure_iUnion_fintype_le _ _
        _ = ∑ i : Fin N, (volume.withDensity fun z => ENNReal.ofReal (f t z))
              {z : Phase | (N:ℝ) < ‖z.1‖+‖z.2‖} :=
            Finset.sum_congr rfl fun i _ =>
              pi_coord_marginal (volume.withDensity fun z => ENNReal.ofReal (f t z)) i
                {z : Phase | (N:ℝ) < ‖z.1‖+‖z.2‖}
        _ ≤ ∑ i : Fin N, ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I :=
            Finset.sum_le_sum fun i _ => repulsive_single_tail hf ht
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hIt' : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIt.ne).symm
    have hB0 : (0:ℝ) ≤ |Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) :=
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hIr : (0:ℝ) ≤ I.toReal := ENNReal.toReal_nonneg
    have hx' : 0 ≤ (N:ℝ)^(1/6 - δ/8) := Real.rpow_nonneg hNn _
    have hbound : (N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal) ≤
        Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := by
      have hK := hN₀ N hN
      have hmono : Real.exp (-(max a 0) * (N:ℝ)^(1/6 - δ/8)) ≤
          Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right (le_max_left a 0) hx'
        linarith
      calc (N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal)
          = (|Cdata| * I.toReal) * (N:ℝ) * Real.exp (-(cdata/2)*(N:ℝ)) := by ring
        _ ≤ Real.exp (-(max a 0) * (N:ℝ)^(1/6 - δ/8)) := hK
        _ ≤ Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := hmono
    calc (N:ℝ≥0∞) * (ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I)
        = ENNReal.ofReal (N:ℝ) * (ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) *
            ENNReal.ofReal I.toReal) := by
          rw [ENNReal.ofReal_natCast, ← hIt']
      _ = ENNReal.ofReal ((N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal)) := by
          rw [ENNReal.ofReal_mul hNn, ENNReal.ofReal_mul hB0]
      _ ≤ ENNReal.ofReal (Real.exp (-a * (N:ℝ)^(1/6 - δ/8))) := ENNReal.ofReal_le_ofReal hbound
  · exact ⟨0, fun f hf => absurd hf.c_pos hc⟩

end RepulsiveChaos
