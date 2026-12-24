module
public import RepulsiveChaos.Restart.Rest.Remaining.Exponents
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel
public import RepulsiveChaos.Step.Exterior.Count

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter
open scoped ENNReal

/-- Dyadic shells: a value `g ∈ (r, 2^K r]` lies in some shell `(2^m r, 2^(m+1) r]` with `m < K`. -/
theorem dyadic_shell (r : ℝ) (hr : 0 < r) : ∀ K : ℕ, ∀ g : ℝ, r < g → g ≤ 2^K*r →
    ∃ m < K, 2^m*r < g ∧ g ≤ 2^(m+1)*r := by
  intro K
  induction K with
  | zero => intro g hg hK; simp at hK; linarith
  | succ K ih =>
    intro g hg hK
    by_cases h : g ≤ 2^K*r
    · obtain ⟨m, hm, h1, h2⟩ := ih g hg h
      exact ⟨m, by omega, h1, h2⟩
    · push_neg at h
      exact ⟨K, Nat.lt_succ_self K, h, hK⟩

/-- The number of dyadic shells needed to cover `(r, x r]`: some `K` with `x ≤ 2^K` and `2^K < 2x`. -/
theorem shell_exists (x : ℝ) (hx : 1 ≤ x) : ∃ K : ℕ, x ≤ 2^K ∧ (2:ℝ)^K < 2*x := by
  have hex : ∃ n : ℕ, x ≤ 2^n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; norm_num; linarith
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hnot : ¬ x ≤ 2^k := Nat.find_min hex (by omega)
    push_neg at hnot
    rw [hk, pow_succ]
    linarith

/-- Dyadic row sum: the sum of `g_j⁻²` over the labels with `r < g_j ≤ 2^K r` is bounded by the shell counts. -/
theorem dyadic_row_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ) (r : ℝ) (hr : 0 < r) (K : ℕ)
    (hK : ∀ j ∈ S, r < g j ∧ g j ≤ 2^K*r) :
    ∑ j ∈ S, (g j ^ 2)⁻¹ ≤
      ∑ m ∈ Finset.range K, ((2^m*r)^2)⁻¹ * ((S.filter (fun j => g j < 2^(m+2)*r)).card : ℝ) := by
  have hpt : ∀ j ∈ S, (g j ^ 2)⁻¹ ≤ ∑ m ∈ Finset.range K,
      ((2^m*r)^2)⁻¹ * (if g j < 2^(m+2)*r then (1:ℝ) else 0) := by
    intro j hj
    obtain ⟨m, hm, h1, h2⟩ := dyadic_shell r hr K (g j) (hK j hj).1 (hK j hj).2
    have hterm : (g j ^ 2)⁻¹ ≤ ((2^m*r)^2)⁻¹ * (if g j < 2^(m+2)*r then (1:ℝ) else 0) := by
      have hlt : g j < 2^(m+2)*r := by
        have : (2:ℝ)^(m+1)*r < 2^(m+2)*r := by
          apply mul_lt_mul_of_pos_right _ hr
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [if_pos hlt, mul_one]
      have hpos : 0 < 2^m*r := by positivity
      exact inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le h1.le 2)
    refine le_trans hterm (Finset.single_le_sum (f := fun m => ((2^m*r)^2)⁻¹ *
      (if g j < 2^(m+2)*r then (1:ℝ) else 0)) (fun m _ => ?_) (Finset.mem_range.2 hm))
    split_ifs
    · exact mul_nonneg (by positivity) zero_le_one
    · simp
  calc ∑ j ∈ S, (g j ^ 2)⁻¹ ≤ ∑ j ∈ S, ∑ m ∈ Finset.range K,
        ((2^m*r)^2)⁻¹ * (if g j < 2^(m+2)*r then (1:ℝ) else 0) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ Finset.range K, ∑ j ∈ S,
        ((2^m*r)^2)⁻¹ * (if g j < 2^(m+2)*r then (1:ℝ) else 0) := Finset.sum_comm
    _ = ∑ m ∈ Finset.range K, ((2^m*r)^2)⁻¹ * ((S.filter (fun j => g j < 2^(m+2)*r)).card : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]

/-- Geometric shell sums: `∑_{m<K} ((2^m r)²)⁻¹ = (4/3)(r²)⁻¹ - (4/3)((2^K r)²)⁻¹`. -/
theorem geom_shell_sum (r : ℝ) (hr : 0 < r) (K : ℕ) :
    ∑ m ∈ Finset.range K, ((2^m*r)^2)⁻¹ = (4/3)*(r^2)⁻¹ - (4/3)*((2^K*r)^2)⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hK : ((2^(K+1)*r)^2)⁻¹ = ((2^K*r)^2)⁻¹ / 4 := by
      rw [pow_succ]; field_simp; ring
    rw [hK]
    ring

/-- Partial sums of `2^m r` are bounded by the last power. -/
theorem sum_two_pow_le (r : ℝ) (hr : 0 ≤ r) (K : ℕ) :
    ∑ m ∈ Finset.range K, (2:ℝ)^m*r ≤ (2:ℝ)^K*r := by
  induction K with
  | zero => simpa using hr
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hK0 : (0:ℝ) ≤ 2^K*r := by positivity
    nlinarith [ih, hK0]


/-- Shell total: with `B m ≤ A0 + M (2^(m+2) r)^3` and `2^Ks r < 4R`, the weighted shell sum is bounded. -/
theorem row_shell_total (Ks : ℕ) (r R M A0 : ℝ) (hr : 0 < r) (hA0 : 0 ≤ A0) (hM : 0 ≤ M)
    (hKs : (2:ℝ)^Ks*r < 4*R) :
    ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ * (A0 + M*((2^(m+2)*r)^3)) ≤
      A0*((4/3)*(r^2)⁻¹) + M*(256*R) := by
  have hsplit : ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ * (A0 + M*((2^(m+2)*r)^3)) =
      A0 * ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ +
      M * ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ * ((2^(m+2)*r)^3) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hterm : ∀ m : ℕ, ((2^m*r)^2)⁻¹ * ((2^(m+2)*r)^3) = 64*(2^m*r) := by
    intro m
    have hm : (0:ℝ) < 2^m*r := by positivity
    rw [show (2:ℝ)^(m+2) = 2^m*4 by ring]
    field_simp
    ring
  have h2 : ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ * ((2^(m+2)*r)^3) ≤ 256*R := by
    simp only [hterm]
    rw [← Finset.mul_sum]
    have hs := sum_two_pow_le r hr.le Ks
    have hK0 : (0:ℝ) ≤ 2^Ks*r := by positivity
    nlinarith [hs, hKs, hK0]
  have h1 : ∑ m ∈ Finset.range Ks, ((2^m*r)^2)⁻¹ ≤ (4/3)*(r^2)⁻¹ := by
    rw [geom_shell_sum r hr Ks]
    have : 0 ≤ (4/3:ℝ)*((2^Ks*r)^2)⁻¹ := by positivity
    linarith
  rw [hsplit]
  have hMnn := mul_le_mul_of_nonneg_left h2 hM
  have hAnn := mul_le_mul_of_nonneg_left h1 hA0
  linarith

/-- Deterministic row bound for one label: the labels at distance in `[d, 2R]` with `d = 2r`
contribute at most `A0 (4/3) (r²)⁻¹ + M 256 R` to `∑ ‖x_i - x_j‖⁻²`, given the shell counts. -/
theorem row_label_bound {N : ℕ} (Z : Config N) (i : Fin N) {r d R : ℝ} (hr : 0 < r) (hd : d = 2*r)
    (K : ℕ) (hK1 : 2*R ≤ (2:ℝ)^K*r) (hK2 : (2:ℝ)^K*r < 4*R) {A0 M : ℝ} (hA0 : 0 ≤ A0) (hM : 0 ≤ M)
    (hcnt : ∀ m < K, ((Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r)).card : ℝ) ≤
      A0 + M*((2^(m+2)*r)^3)) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(Z i).1 - (Z j).1‖ ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2*R),
      (‖(Z i).1 - (Z j).1‖^2)⁻¹ ≤ A0*((4/3)*(r^2)⁻¹) + M*(256*R) := by
  have hmem : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(Z i).1 - (Z j).1‖ ∧
      ‖(Z i).1 - (Z j).1‖ ≤ 2*R), r < (fun j => ‖(Z i).1 - (Z j).1‖) j ∧
      (fun j => ‖(Z i).1 - (Z j).1‖) j ≤ 2^K*r := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨?_, ?_⟩
    · show r < ‖(Z i).1 - (Z j).1‖
      linarith [hj.2.1]
    · show ‖(Z i).1 - (Z j).1‖ ≤ 2^K*r
      linarith [hj.2.2]
  have hdyad := dyadic_row_bound _ (fun j => ‖(Z i).1 - (Z j).1‖) r hr K hmem
  beta_reduce at hdyad
  have hcard : ∀ m : ℕ, (((Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(Z i).1 - (Z j).1‖ ∧
      ‖(Z i).1 - (Z j).1‖ ≤ 2*R)).filter (fun j => ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r)).card : ℝ) ≤
      ((Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r)).card : ℝ) := by
    intro m
    have hsub : (Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(Z i).1 - (Z j).1‖ ∧
        ‖(Z i).1 - (Z j).1‖ ≤ 2*R)).filter (fun j => ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r) ⊆
        Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.1, hj.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hstep : ∑ m ∈ Finset.range K, ((2^m*r)^2)⁻¹ *
      (((Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(Z i).1 - (Z j).1‖ ∧
        ‖(Z i).1 - (Z j).1‖ ≤ 2*R)).filter (fun j => ‖(Z i).1 - (Z j).1‖ < 2^(m+2)*r)).card : ℝ) ≤
      ∑ m ∈ Finset.range K, ((2^m*r)^2)⁻¹ * (A0 + M*((2^(m+2)*r)^3)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_left ((hcard m).trans (hcnt m (Finset.mem_range.1 hm)))
      (by positivity)
  have htot := row_shell_total K r R M A0 hr hA0 hM hK2
  linarith [hdyad, hstep, htot]

/-- Scale facts at a fixed `N ≥ 2`: `ℓ ≥ 1`, `L ≥ 1`, and `log N ≤ L`. -/
theorem row_scale_facts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) {N : ℕ} (hN2 : 2 ≤ N) :
    1 ≤ likelihoodScale δ N ∧ 1 ≤ logScale N ∧ Real.log N ≤ logScale N := by
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2r : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold likelihoodScale; exact Real.one_le_rpow hNr (by linarith)
  · unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · unfold logScale
    have h1 : Real.log (2*N) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNpos.ne'
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- The log estimate for `P0 = a ℓ + log(2x(N+1))`: `P0 > 0` and `1 + log N + P0 ≤ Kc L ℓ`
with `Kc = 1 + |log(16/c₀)| + 3 + a`. -/
theorem row_P0_bound {δ a c₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ha : 0 < a) (hc₀ : 0 < c₀)
    {N : ℕ} (hN2 : 2 ≤ N) {x P0 : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 4*N/c₀)
    (hP0 : P0 = a * likelihoodScale δ N + Real.log (2*x*((N:ℝ)+1))) :
    0 < P0 ∧ 1 + Real.log N + P0 ≤
      (1 + |Real.log (16/c₀)| + 3 + a) * (logScale N * likelihoodScale δ N) := by
  obtain ⟨hℓ1, hL1, hlogN⟩ := row_scale_facts hδ hδ' hN2
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0:ℝ) < N := by linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hLℓ : 1 ≤ logScale N * likelihoodScale δ N := one_le_mul_of_one_le_of_one_le hL1 hℓ1
  have hy1 : 1 ≤ 2*x*((N:ℝ)+1) := by nlinarith
  have hpos : 0 < 2*x*((N:ℝ)+1) := by linarith
  have hylog0 : 0 ≤ Real.log (2*x*((N:ℝ)+1)) := Real.log_nonneg hy1
  have hP0pos : 0 < P0 := by
    rw [hP0]
    have : 0 < a * likelihoodScale δ N := mul_pos ha (by linarith)
    linarith
  have hlogy : Real.log (2*x*((N:ℝ)+1)) ≤ |Real.log (16/c₀)| + 2*Real.log N := by
    have hy_le : 2*x*((N:ℝ)+1) ≤ 16/c₀ * (N:ℝ)^2 := by
      have h1 : 2*x*((N:ℝ)+1) ≤ 2*(4*N/c₀)*((N:ℝ)+1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2*(4*(N:ℝ)/c₀)*((N:ℝ)+1) ≤ 16/c₀ * (N:ℝ)^2 := by
        have e1 : 2*(4*(N:ℝ)/c₀)*((N:ℝ)+1) = (8/c₀*N) * ((N:ℝ)+1) := by ring
        have e2 : 16/c₀ * (N:ℝ)^2 = (8/c₀*N) * (2*N) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (div_nonneg (by norm_num) hc₀.le) hNpos.le)
      linarith
    calc Real.log (2*x*((N:ℝ)+1)) ≤ Real.log (16/c₀ * (N:ℝ)^2) := Real.log_le_log hpos hy_le
      _ = Real.log (16/c₀) + 2 * Real.log N := by
          rw [Real.log_mul (div_pos (by norm_num) hc₀).ne' (pow_ne_zero 2 hNpos.ne'), Real.log_pow]
          push_cast; ring
      _ ≤ |Real.log (16/c₀)| + 2 * Real.log N := by linarith [le_abs_self (Real.log (16/c₀))]
  refine ⟨hP0pos, ?_⟩
  have hℓL : likelihoodScale δ N ≤ logScale N * likelihoodScale δ N :=
    le_mul_of_one_le_left (by linarith) hL1
  have hlogLℓ : Real.log N ≤ logScale N * likelihoodScale δ N :=
    hlogN.trans (le_mul_of_one_le_right (by linarith) hℓ1)
  have haℓ : a * likelihoodScale δ N ≤ a * (logScale N * likelihoodScale δ N) :=
    mul_le_mul_of_nonneg_left hℓL ha.le
  have habs : |Real.log (16/c₀)| ≤ |Real.log (16/c₀)| * (logScale N * likelihoodScale δ N) :=
    le_mul_of_one_le_right (abs_nonneg _) hLℓ
  rw [hP0]
  linarith [hlogy, hlogLℓ, haℓ, habs, hLℓ]

/-- The good set has failure probability at most `exp(-a ℓ)` when `K ≤ 2x` and the count
event has failure probability `K (N+1) exp(-P0)` with `P0 = a ℓ + log(2x(N+1))`. -/
theorem row_measure_le {N K : ℕ} {a ℓ x P0 : ℝ} (μ : Measure (Config N)) (G : Set (Config N))
    (hx : 0 < x) (hK : (K:ℝ) ≤ 2*x) (hP0 : P0 = a * ℓ + Real.log (2*x*((N:ℝ)+1)))
    (hGc : μ Gᶜ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (((N:ℝ)+1) * Real.exp (-P0))) :
    μ Gᶜ ≤ ENNReal.ofReal (1 * Real.exp (-a * ℓ)) := by
  have hNn : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
  have hpos : 0 < 2*x*((N:ℝ)+1) := by positivity
  refine hGc.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (-P0) = Real.exp (-a * ℓ) * (2*x*((N:ℝ)+1))⁻¹ := by
    rw [hP0, show -(a * ℓ + Real.log (2*x*((N:ℝ)+1))) =
      -a * ℓ + -Real.log (2*x*((N:ℝ)+1)) by ring, Real.exp_add,
      Real.exp_neg (Real.log (2*x*((N:ℝ)+1))), Real.exp_log hpos]
  rw [hexp, one_mul]
  have hKy : (K:ℝ) * ((N:ℝ)+1) ≤ 2*x*((N:ℝ)+1) :=
    mul_le_mul_of_nonneg_right hK hNn
  have hE : 0 ≤ Real.exp (-a * ℓ) := (Real.exp_pos _).le
  calc (K:ℝ) * (((N:ℝ)+1) * (Real.exp (-a * ℓ) * (2*x*((N:ℝ)+1))⁻¹))
      = Real.exp (-a * ℓ) * (((K:ℝ)*((N:ℝ)+1)) * (2*x*((N:ℝ)+1))⁻¹) := by ring
    _ ≤ Real.exp (-a * ℓ) * ((2*x*((N:ℝ)+1)) * (2*x*((N:ℝ)+1))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKy (inv_nonneg.2 hpos.le)) hE
    _ = Real.exp (-a * ℓ) := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

/-- (IP3-4) Row bound for the exterior labels at one time: outside an event of probability at most
`exp(-a ℓ)` (`SampleGood δ a 1`), every row of the pair sum over distances in `[c₀ D, 2R]` is at most
`C L^K (R + ℓ D)`. -/
theorem exterior_row_short (δ σ T pad Cdata cdata a c₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
        charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧ ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N),
          (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ C*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N) := by
  obtain ⟨N₁, hN₁⟩ := poly_ge_rest (c₀/4) (1/6 - δ/4) (div_nonneg hc₀.le (by norm_num)) (by linarith)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 16/(3*c₀^2) * (1 + |Real.log (16/c₀)| + 3 + a) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 256 * Real.exp 2 * (|rhoBound Cdata cdata| * ballVol) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    have := abs_nonneg (Real.log (16/c₀))
    exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) (by linarith)
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]; exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) ballVol_nonneg)
  refine ⟨C₁ + C₂ + 1, by linarith, 1, N₁ + 2, ?_⟩
  intro f hf N hN hN2 t ht
  have hN2' : 2 ≤ N := by omega
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2r : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2'
  have hNpos : (0:ℝ) < N := by linarith
  have hqN : c₀/4 ≤ (N:ℝ)^(1/6 - δ/4) := hN₁ N (by omega)
  have hq_eq : radiusR δ N / spacingD N = (N:ℝ)^(1/6 - δ/4) := by
    unfold radiusR spacingD
    rw [← Real.rpow_sub hNpos]
    congr 1
    ring
  have hq_le : (N:ℝ)^(1/6 - δ/4) ≤ N := by
    calc (N:ℝ)^(1/6 - δ/4) ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
      _ = N := Real.rpow_one _
  have hD_pos : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos hNpos _
  have hR_pos : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hNpos _
  have hD3 : spacingD N ^ 3 = (N:ℝ)⁻¹ := by
    unfold spacingD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg_one]
    norm_num
  obtain ⟨hℓ1, hL1, hlogN⟩ := row_scale_facts hδ hδ' hN2'
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hLℓ : 1 ≤ logScale N * likelihoodScale δ N := one_le_mul_of_one_le_of_one_le hL1 hℓ1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c₀ * spacingD N / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos (mul_pos hc₀ hD_pos) two_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * radiusR δ N / r := ⟨_, rfl⟩
  have hR_eq : 2 * radiusR δ N = x * r := by rw [hx]; field_simp
  have hxq : x = 4/c₀ * (radiusR δ N / spacingD N) := by
    rw [hx, hr]; field_simp; ring
  have hx1 : 1 ≤ x := by
    rw [hxq, hq_eq]
    calc (1:ℝ) = 4/c₀ * (c₀/4) := by field_simp
      _ ≤ 4/c₀ * (N:ℝ)^(1/6 - δ/4) := mul_le_mul_of_nonneg_left hqN (div_nonneg (by norm_num) hc₀.le)
  have hx2 : x ≤ 4 * N / c₀ := by
    rw [hxq, hq_eq]
    calc 4/c₀ * (N:ℝ)^(1/6 - δ/4) ≤ 4/c₀ * N :=
          mul_le_mul_of_nonneg_left hq_le (div_nonneg (by norm_num) hc₀.le)
      _ = 4 * N / c₀ := by ring
  have hx0 : 0 < x := by linarith
  obtain ⟨K, hKx, hK2x⟩ := shell_exists x hx1
  have hKlt : (K:ℝ) < 2^K := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
  have hKle : (K:ℝ) ≤ 2*x := by linarith
  have hK1 : 2*radiusR δ N ≤ (2:ℝ)^K*r := by rw [hR_eq]; exact mul_le_mul_of_nonneg_right hKx hr0.le
  have hK2 : (2:ℝ)^K*r < 4*radiusR δ N := by
    have := mul_lt_mul_of_pos_right hK2x hr0
    linarith [hR_eq]
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℝ, P0 = a * likelihoodScale δ N + Real.log (2*x*((N:ℝ)+1)) := ⟨_, rfl⟩
  obtain ⟨hP0pos, hA0le⟩ := row_P0_bound hδ hδ' ha hc₀ hN2' hx1 hx2 hP0
  have htw : t ∈ paddedWindow T pad := by
    obtain ⟨ht1, ht2⟩ := ht
    unfold paddedWindow
    exact ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos]⟩
  obtain ⟨G, hGm, hGc, hGcnt⟩ := count_good_event hf htw hN2 hr0.le K hP0pos
  refine ⟨G, ⟨hGm, row_measure_le (μ := productLaw f t N) G hx0 hKle hP0 hGc⟩, ?_⟩
  intro Z hZ i
  have hM : 0 ≤ Real.exp 2 * ((N:ℝ) * (rhoBound Cdata cdata * ballVol)) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hNpos.le (mul_nonneg (rhoBound_nonneg hf.C_pos.le) ballVol_nonneg))
  have hdet := row_label_bound Z i (d := c₀ * spacingD N) hr0 (by rw [hr]; ring) K hK1 hK2
    (A0 := 1 + Real.log N + P0) (M := Real.exp 2 * ((N:ℝ) * (rhoBound Cdata cdata * ballVol)))
    (by linarith) hM (fun m hm => le_of_le_of_eq (hGcnt Z hZ i m hm) (by ring))
  have hrinv : (N:ℝ)⁻¹ * (r^2)⁻¹ = 4 * spacingD N / c₀^2 := by
    rw [← hD3, hr]; field_simp; ring
  have hMterm : (N:ℝ)⁻¹ * (Real.exp 2 * ((N:ℝ) * (rhoBound Cdata cdata * ballVol)) * (256 * radiusR δ N))
      = Real.exp 2 * (rhoBound Cdata cdata * ballVol) * (256 * radiusR δ N) := by
    field_simp
  have hmain := mul_le_mul_of_nonneg_left hdet (inv_nonneg.2 hNpos.le)
  have hexpand : (N:ℝ)⁻¹ * ((1 + Real.log N + P0) * ((4/3)*(r^2)⁻¹) +
      Real.exp 2 * ((N:ℝ) * (rhoBound Cdata cdata * ballVol)) * (256 * radiusR δ N)) =
      (1 + Real.log N + P0) * ((4/3) * (4 * spacingD N / c₀^2)) +
        Real.exp 2 * (rhoBound Cdata cdata * ballVol) * (256 * radiusR δ N) := by
    rw [← hMterm, ← hrinv]; ring
  have hc : 0 ≤ (4/3:ℝ) * (4 * spacingD N / c₀^2) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
  have hT1 : (1 + Real.log N + P0) * ((4/3) * (4 * spacingD N / c₀^2)) ≤
      C₁ * (logScale N * likelihoodScale δ N * spacingD N) := by
    have e : C₁ * (logScale N * likelihoodScale δ N * spacingD N) =
        ((1 + |Real.log (16/c₀)| + 3 + a) * (logScale N * likelihoodScale δ N)) *
          ((4/3) * (4 * spacingD N / c₀^2)) := by
      rw [hC₁]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hA0le hc
  have hT2 : Real.exp 2 * (rhoBound Cdata cdata * ballVol) * (256 * radiusR δ N) ≤
      C₂ * (logScale N * radiusR δ N) := by
    have hρ : rhoBound Cdata cdata ≤ |rhoBound Cdata cdata| := le_abs_self _
    have h1 : Real.exp 2 * (rhoBound Cdata cdata * ballVol) * (256 * radiusR δ N) ≤
        Real.exp 2 * (|rhoBound Cdata cdata| * ballVol) * (256 * radiusR δ N) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ ballVol_nonneg)
          (Real.exp_pos _).le) (by linarith)
    have h2 : C₂ * radiusR δ N ≤ C₂ * (logScale N * radiusR δ N) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR_pos.le hL1) hC₂0
    have e : Real.exp 2 * (|rhoBound Cdata cdata| * ballVol) * (256 * radiusR δ N) =
        C₂ * radiusR δ N := by rw [hC₂]; ring
    linarith [h1, h2, e]
  have ha1 : 0 ≤ C₁ * (logScale N * radiusR δ N) :=
    mul_nonneg hC₁0 (mul_nonneg (by linarith) hR_pos.le)
  have ha2 : 0 ≤ C₂ * (logScale N * (likelihoodScale δ N * spacingD N)) :=
    mul_nonneg hC₂0 (mul_nonneg (by linarith) (mul_nonneg (by linarith) hD_pos.le))
  have hb : 0 ≤ logScale N * radiusR δ N := mul_nonneg (by linarith) hR_pos.le
  have hc' : 0 ≤ logScale N * (likelihoodScale δ N * spacingD N) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hD_pos.le)
  unfold charge
  rw [pow_one]
  linarith [hmain, hexpand, hT1, hT2, ha1, ha2, hb, hc']

end RepulsiveChaos.RestartRest
