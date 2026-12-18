module

public import CoulombCutoff.Long.S7Fluct.AdjointShear
public import CoulombCutoff.Long.S7Fluct.Repeat
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Infra.Fluct.Hoeffding

/-!
# Helpers for the Fourier pairings of rev3 §7

Generic estimates used in `Pairings.lean` for `pairing_bounds_sqrtN` and `pairing_sup_bounds`
(rev3 L2268-2281, R3.7.4; B.7.4):
* `norm_cutoffKernel_le`, `norm_particleForce_le`: `|K_ε| ≤ max(1, C₀) ε^{-2}`, hence the
  particle accelerations are bounded by the same constant;
* `abs_shearPairing_sub_le`: along a curve `y` with `ẏ = (y_v, a)`, `|a| ≤ B`, the sheared
  phase `ξ · S_u y(u)` is Lipschitz in `u ∈ [0, T]` with constant `(1 + T) B (|ξ_x| + |ξ_v|)`;
* `abs_fluctPairing_le`, `abs_fluctPairing_sub_le`: `|⟨𝒵_N, ζ⟩| ≤ 2 ‖ζ‖_∞ √N`, and the same for
  differences of pairings;
* `integral_vlasovMeasure_eq_char`: `∫ F f_t = ∫ F ∘ φ_{t,0} f_0`;
* `exists_mesh_point`: the mesh of `[0, T]`;
* `lintegral_iSup_le_of_good`: an expected supremum is bounded by its value off a bad event plus
  the uniform bound times the probability of the bad event; `measure_mesh_union_le` (union bound);
* `initialLaw_hoeffding`: Hoeffding's inequality (`hoeffding_sum_abs`, B.I7.6) for
  `∑_i (g(Z_i) - ∫ g f_in)`, `Z ~ f_in^{⊗N}`;
* numerical facts: `ε^{-2} ≤ N²`, `N^{-(5+a)} N³ N^a = N^{-2}`, `p ≥ 1`.

Differs from the paper: none in substance (the paper uses these facts without comment).

Main declarations: `norm_cutoffKernel_le`, `abs_shearPairing_sub_le`, `abs_fluctPairing_sub_le`,
`integral_vlasovMeasure_eq_char`, `exists_mesh_point`, `lintegral_iSup_le_of_good`,
`initialLaw_hoeffding`.
-/

@[expose] public section

namespace CoulombCutoff

namespace PairingsAux

open MeasureTheory

/-- `|K_ε(x)| ≤ max(1, C₀) ε^{-2}` for a cutoff kernel (`K_ε = K` outside the ball of radius `ε`,
and `K_ε(0) = 0`, `K_ε` is `C₀ ε^{-3}`-Lipschitz inside; B.7.4 helper). -/
theorem norm_cutoffKernel_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) : ‖Kε x‖ ≤ max 1 C₀ * ε⁻¹ ^ 2 := by
  have hK0 : Kε 0 = 0 := by
    have h := hK.odd 0
    rw [neg_zero] at h
    have h2 : (2 : ℝ) • Kε 0 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hM : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  by_cases hx : ε ≤ ‖x‖
  · rw [hK.eq_outside x hx, coulombKernel, norm_smul, Real.norm_eq_abs]
    have hxpos : 0 < ‖x‖ := hε.trans_le hx
    have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
    rw [abs_mul, hω1, one_mul, abs_inv, abs_pow, abs_norm]
    have e : (‖x‖ ^ 3)⁻¹ * ‖x‖ = ‖x‖⁻¹ ^ 2 := by field_simp
    rw [e]
    have h1 : ‖x‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hx
    calc ‖x‖⁻¹ ^ 2 ≤ ε⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ max 1 C₀ * ε⁻¹ ^ 2 := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · replace hx := (not_le.1 hx).le
    have h := hK.lipschitz x 0
    rw [hK0, sub_zero, sub_zero] at h
    have hC : C₀ ≤ max 1 C₀ := le_max_right _ _
    calc ‖Kε x‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x‖ := h
      _ ≤ max 1 C₀ * (ε ^ 3)⁻¹ * ‖x‖ := by gcongr
      _ ≤ max 1 C₀ * (ε ^ 3)⁻¹ * ε := by gcongr
      _ = max 1 C₀ * ε⁻¹ ^ 2 := by field_simp

/-- The particle accelerations are bounded by a bound on the kernel (B.7.4 helper). -/
theorem norm_particleForce_le {N : ℕ} {Kε : Pos → Pos} {B : ℝ} (hB : ∀ x, ‖Kε x‖ ≤ B)
    (Z : Config N) (i : Fin N) : ‖particleForce Kε Z i‖ ≤ B := by
  unfold particleForce
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hN : 0 < N := Fin.pos i
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hs : ‖∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hB _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    exact mul_le_mul_of_nonneg_right this hB0
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ)⁻¹ * (N * B) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = B := by field_simp

/-- `ξ · S_u z = A z - u B z` with `A = ξ · S_0`, `B z = ξ_x · z_v` (B.7.4 helper). -/
theorem shearPairingCLM_eq (u : ℝ) (ξ z : Phase) :
    shearPairingCLM u ξ z = shearPairingCLM 0 ξ z -
      u * ((innerSL ℝ ξ.1).comp (ContinuousLinearMap.snd ℝ Pos Pos)) z := by
  simp only [shearPairingCLM_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_snd', inner_add_right, real_inner_smul_right, neg_zero, zero_smul,
    add_zero]
  ring

/-- **Lipschitz bound for the sheared phase along a curve** (B.7.4 helper): if `ẏ = (y_v, a)`
with `|a| ≤ B` on `[0, T]`, then `u ↦ ξ · S_u y(u)` is Lipschitz on `[0, T]` with constant
`(1 + T) B (|ξ_x| + |ξ_v|)` (the derivative is `ξ_v · a - u ξ_x · a`). -/
theorem abs_shearPairing_sub_le {y : ℝ → Phase} {a : ℝ → Pos} {T B : ℝ}
    (hy : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt y ((y u).2, a u) u)
    (ha : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖a u‖ ≤ B) (ξ : Phase) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    |shearPairingCLM t ξ (y t) - shearPairingCLM s ξ (y s)| ≤
      (1 + T) * B * (‖ξ.1‖ + ‖ξ.2‖) * |t - s| := by
  set A : Phase →L[ℝ] ℝ := shearPairingCLM 0 ξ with hA
  set L : Phase →L[ℝ] ℝ := (innerSL ℝ ξ.1).comp (ContinuousLinearMap.snd ℝ Pos Pos) with hL
  have hg : ∀ u, shearPairingCLM u ξ (y u) = A (y u) - u * L (y u) := fun u =>
    shearPairingCLM_eq u ξ (y u)
  set g' : ℝ → ℝ := fun u => A ((y u).2, a u) - (1 * L (y u) + u * L ((y u).2, a u)) with hg'
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt (fun u => A (y u) - u * L (y u)) (g' u)
      (Set.Icc (0 : ℝ) T) u := fun u hu => by
    have h1 : HasDerivAt (fun u => A (y u)) (A ((y u).2, a u)) u :=
      A.hasFDerivAt.comp_hasDerivAt u (hy u hu)
    have h2 : HasDerivAt (fun u => L (y u)) (L ((y u).2, a u)) u :=
      L.hasFDerivAt.comp_hasDerivAt u (hy u hu)
    exact (h1.sub ((hasDerivAt_id u).mul h2)).hasDerivWithinAt
  have hval : ∀ u, g' u = inner ℝ ξ.2 (a u) - u * inner ℝ ξ.1 (a u) := fun u => by
    simp only [hg', hA, hL, shearPairingCLM_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_snd', neg_zero, zero_smul, add_zero]
    ring
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖g' u‖ ≤ (1 + T) * B * (‖ξ.1‖ + ‖ξ.2‖) := fun u hu => by
    rw [hval u, Real.norm_eq_abs]
    have hB : 0 ≤ B := (norm_nonneg _).trans (ha u hu)
    have i1 : |inner ℝ ξ.2 (a u)| ≤ ‖ξ.2‖ * B :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ha u hu) (norm_nonneg _))
    have i2 : |inner ℝ ξ.1 (a u)| ≤ ‖ξ.1‖ * B :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ha u hu) (norm_nonneg _))
    have hu0 : |u| ≤ T := by rw [abs_of_nonneg hu.1]; exact hu.2
    calc |inner ℝ ξ.2 (a u) - u * inner ℝ ξ.1 (a u)|
        ≤ |inner ℝ ξ.2 (a u)| + |u| * |inner ℝ ξ.1 (a u)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖ξ.2‖ * B + T * (‖ξ.1‖ * B) := by
          gcongr
      _ ≤ (1 + T) * B * (‖ξ.1‖ + ‖ξ.2‖) := by
          have := norm_nonneg ξ.1
          have := norm_nonneg ξ.2
          nlinarith [mul_nonneg hB (norm_nonneg ξ.1), mul_nonneg hB (norm_nonneg ξ.2),
            mul_nonneg (mul_nonneg hT hB) (norm_nonneg ξ.2)]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc 0 T) hs ht
  rw [hg t, hg s]
  simpa [Real.norm_eq_abs] using key

/-- `N^{-1/2} N = √N` (B.7.4 helper). -/
theorem rpow_neg_half_mul_self {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * N = Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  field_simp
  rw [Real.sq_sqrt hNpos.le]

/-- **Difference of two fluctuation pairings** (B.7.4 helper): if the particle terms and the
mean terms each differ by at most `δ`, the pairings differ by at most `2 δ √N`. -/
theorem abs_fluctPairing_sub_le {f : ℝ → Phase → ℝ} {t s : ℝ} {N : ℕ} (Z Z' : Config N)
    {F G : Phase → ℝ} {δ : ℝ} (hZ : ∀ i, |F (Z i) - G (Z' i)| ≤ δ)
    (hI : |∫ z, F z ∂(vlasovMeasure f t) - ∫ z, G z ∂(vlasovMeasure f s)| ≤ δ) :
    |fluctPairing f F t Z - fluctPairing f G s Z'| ≤ 2 * δ * Real.sqrt N := by
  simp only [fluctPairing, fluctSum]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)))]
  have hterm : ∀ i, |F (Z i) - ∫ z, F z ∂(vlasovMeasure f t) -
      (G (Z' i) - ∫ z, G z ∂(vlasovMeasure f s))| ≤ 2 * δ := fun i => by
    have e : F (Z i) - ∫ z, F z ∂(vlasovMeasure f t) - (G (Z' i) - ∫ z, G z ∂(vlasovMeasure f s)) =
        (F (Z i) - G (Z' i)) - (∫ z, F z ∂(vlasovMeasure f t) - ∫ z, G z ∂(vlasovMeasure f s)) := by
      ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [hZ i])
  have hsum : |∑ i, (F (Z i) - ∫ z, F z ∂(vlasovMeasure f t) -
      (G (Z' i) - ∫ z, G z ∂(vlasovMeasure f s)))| ≤ N * (2 * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * |∑ i, (F (Z i) - ∫ z, F z ∂(vlasovMeasure f t) -
        (G (Z' i) - ∫ z, G z ∂(vlasovMeasure f s)))|
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N * (2 * δ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * δ * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * N) := by ring
    _ = 2 * δ * Real.sqrt N := by rw [rpow_neg_half_mul_self hN]

/-- `|⟨𝒵_N, ζ⟩| ≤ 2 K √N` for `|ζ| ≤ K` and a probability measure `f_s dz` (B.7.4 helper). -/
theorem abs_fluctPairing_le {f : ℝ → Phase → ℝ} {s : ℝ} [IsProbabilityMeasure (vlasovMeasure f s)]
    {N : ℕ} (Z : Config N) {ζ : Phase → ℝ} {K : ℝ} (hζ : ∀ z, |ζ z| ≤ K) :
    |fluctPairing f ζ s Z| ≤ 2 * K * Real.sqrt N := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hζ 0)
  have h := abs_fluctPairing_sub_le (f := f) (t := s) (s := s) Z Z (F := ζ) (G := fun _ => 0)
    (δ := K) (fun i => by simpa using hζ (Z i)) (by
      have := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f s) (C := K)
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hζ z)
      simpa using this)
  have e : fluctPairing f (fun _ => (0 : ℝ)) s Z = 0 := by simp [fluctPairing, fluctSum]
  rwa [e, sub_zero] at h

/-- A continuous function bounded by `K` is integrable for a finite measure (B.7.4 helper). -/
theorem integrable_of_continuous_bdd {μ : Measure Phase} [IsFiniteMeasure μ] {F : Phase → ℝ}
    (hF : Continuous F) {K : ℝ} (h : ∀ z, |F z| ≤ K) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)

/-- `|∫ F - ∫ G| ≤ δ` for a probability measure and integrable `F, G` with `|F - G| ≤ δ` (B.7.4
helper). -/
theorem abs_integral_sub_le {μ : Measure Phase} [IsProbabilityMeasure μ] {F G : Phase → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) {δ : ℝ} (h : ∀ z, |F z - G z| ≤ δ) :
    |∫ z, F z ∂μ - ∫ z, G z ∂μ| ≤ δ := by
  rw [← integral_sub hF hG]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := δ)
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)
  simpa using this

/-- **Transport of `f_t dz` along the characteristics** (B.7.4 helper):
`∫ F f_t dz = ∫ F(φ_{t,0} z) f_0(z) dz` for continuous `F`. -/
theorem integral_vlasovMeasure_eq_char {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase} (h : IsVlasovCharacteristic ω f φ)
    (t : ℝ) {F : Phase → ℝ} (hF : Continuous F) :
    ∫ z, F z ∂(vlasovMeasure f t) = ∫ z, F (φ t 0 z) ∂(vlasovMeasure f 0) := by
  have hmap : (vlasovMeasure f 0).map (φ t 0) = vlasovMeasure f t := by
    unfold vlasovMeasure
    rw [map_withDensity_of_measurePreserving
      (IsVlasovCharacteristic.measurePreserving_of_classical hω hf h t 0)
      (IsVlasovCharacteristic.measurableEmbedding hω hf h t 0) (S := φ 0 t)
      (fun x => by rw [IsVlasovCharacteristic.comp hω hf h 0 t 0 x, h.self])]
    congr 1
    funext z
    simp only [Function.comp_apply]
    rw [vpSolution_comp_characteristic hω hf h 0 t z]
  rw [← hmap, integral_map (IsVlasovCharacteristic.measurableEmbedding hω hf h t 0).measurable.aemeasurable
    hF.aestronglyMeasurable]

/-- **Mesh of `[0, T]`** (B.7.4 helper): every `t ∈ [0, T]` is within `T/M` of a mesh point
`k T/M ∈ [0, T]`, `k ≤ M`. -/
theorem exists_mesh_point {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ k ∈ Finset.range (M + 1), (k : ℝ) * (T / M) ∈ Set.Icc (0 : ℝ) T ∧
      |t - k * (T / M)| ≤ T / M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set h := T / M with hh
  have hpos : 0 < h := div_pos hT hMpos
  have hfl := Nat.floor_le (div_nonneg ht.1 hpos.le)
  have h1 : (⌊t / h⌋₊ : ℝ) * h ≤ t :=
    calc (⌊t / h⌋₊ : ℝ) * h ≤ t / h * h := by gcongr
      _ = t := by field_simp
  have h2 : t < ((⌊t / h⌋₊ : ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one (t / h)
    calc t = t / h * h := by field_simp
      _ < _ := by gcongr
  refine ⟨⌊t / h⌋₊, ?_, ⟨by positivity, h1.trans ht.2⟩, ?_⟩
  · have : (⌊t / h⌋₊ : ℝ) ≤ M :=
      calc (⌊t / h⌋₊ : ℝ) ≤ t / h := hfl
        _ ≤ T / h := by gcongr; exact ht.2
        _ = M := by rw [hh]; field_simp
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast this))
  · rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Expected supremum off a bad event** (B.7.4 helper): if `F_t ≤ A` off `Bad` and `F_t ≤ B`
everywhere, for `t ∈ S`, then `E sup_{t ∈ S} F_t ≤ A + B P(Bad)`. -/
theorem lintegral_iSup_le_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set ℝ} (F : ℝ → Ω → ℝ) (Bad : Set Ω) {A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hgood : ∀ ω ∉ Bad, ∀ t ∈ S, F t ω ≤ A) (hall : ∀ ω, ∀ t ∈ S, F t ω ≤ B)
    (hBad : P Bad ≤ ENNReal.ofReal δ) :
    ∫⁻ ω, ⨆ t ∈ S, ENNReal.ofReal (F t ω) ∂P ≤ ENNReal.ofReal (A + B * δ) := by
  have hpt : ∀ ω, ⨆ t ∈ S, ENNReal.ofReal (F t ω) ≤
      ENNReal.ofReal A + Bad.indicator (fun _ => ENNReal.ofReal B) ω := fun ω => by
    refine iSup₂_le fun t ht => ?_
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω]
      exact (ENNReal.ofReal_le_ofReal (hall ω t ht)).trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact ENNReal.ofReal_le_ofReal (hgood ω hω t ht)
  calc ∫⁻ ω, ⨆ t ∈ S, ENNReal.ofReal (F t ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal A + Bad.indicator (fun _ => ENNReal.ofReal B) ω) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A + ∫⁻ ω, Bad.indicator (fun _ => ENNReal.ofReal B) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B * P Bad := by
        gcongr; exact lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B * ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (A + B * δ) := by
        rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add hA (by positivity)]

/-- Union bound over the `M + 1` mesh points and two events per point (B.7.4 helper). -/
theorem measure_mesh_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : ℕ)
    (U V : ℕ → Set Ω) {x : ℝ} (hx : 0 ≤ x)
    (hU : ∀ k ∈ Finset.range (M + 1), P (U k) ≤ ENNReal.ofReal x)
    (hV : ∀ k ∈ Finset.range (M + 1), P (V k) ≤ ENNReal.ofReal x) :
    P (⋃ k ∈ Finset.range (M + 1), (U k ∪ V k)) ≤ ENNReal.ofReal (2 * (M + 1) * x) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (M + 1), P (U k ∪ V k)
      ≤ ∑ k ∈ Finset.range (M + 1), ENNReal.ofReal (2 * x) := by
        refine Finset.sum_le_sum fun k hk => (measure_union_le _ _).trans ?_
        rw [show 2 * x = x + x by ring, ENNReal.ofReal_add hx hx]
        exact add_le_add (hU k hk) (hV k hk)
    _ = ENNReal.ofReal (2 * (M + 1) * x) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (2 : ℝ) * (M + 1) * x = ((M + 1 : ℕ) : ℝ) * (2 * x) by push_cast; ring,
          ENNReal.ofReal_mul (p := ((M + 1 : ℕ) : ℝ)) (by positivity), ENNReal.ofReal_natCast]

/-- Scaling a `C²_b` function (B.7.4 helper). -/
theorem isC2Bounded_smul {Λ : ℝ} {g : Phase → ℝ} (hg : IsC2Bounded Λ g) (c : ℝ) :
    IsC2Bounded (|c| * Λ) (c • g) := by
  refine ⟨hg.1.const_smul c, fun k hk z => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hg.1.contDiffAt.of_le (by exact_mod_cast hk)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg.2 k hk z) (abs_nonneg c)

/-- **Hoeffding's inequality for the initial configuration** (B.I7.6 applied to
`g(Z_i)`, `Z ~ f_in^{⊗N}`, `|g| ≤ K`): `P(θ ≤ |∑_i (g(Z_i) - ∫ g f_in)|) ≤ 2 e^{-θ²/(2 N K²)}`. -/
theorem initialLaw_hoeffding {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)] {N : ℕ}
    (hN : 0 < N) {g : Phase → ℝ} (hg : Continuous g) {K : ℝ} (hK : 0 < K)
    (hgK : ∀ z, |g z| ≤ K) {θ : ℝ} (hθ : 0 ≤ θ) :
    initialLaw fin N {Z | θ ≤ |∑ i, (g (Z i) - ∫ z, g z ∂(initialMeasure fin))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(θ ^ 2) / (2 * N * K ^ 2))) := by
  have hP : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  have hX : ProbabilityTheory.iIndepFun (fun (i : Fin N) (Z : Config N) => g (Z i))
      (initialLaw fin N) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => initialMeasure fin) (X := fun _ => g)
      (fun _ => hg.aemeasurable)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := hoeffding_sum_abs (P := initialLaw fin N) Finset.univ hX
    (a := fun _ => -K) (b := fun _ => K)
    (fun i _ => (hg.comp (continuous_apply i)).aemeasurable)
    (fun i _ => Filter.Eventually.of_forall fun Z => abs_le.1 (hgK (Z i)))
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : 0 < (K - -K) ^ 2 := by nlinarith
        positivity) hθ
  have hE : ∀ i : Fin N, ∫ Z, g (Z i) ∂(initialLaw fin N) = ∫ z, g z ∂(initialMeasure fin) :=
    fun i => integral_comp_eval hg.aestronglyMeasurable
  simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have e : -(2 * θ ^ 2) / (N * (K - -K) ^ 2) = -(θ ^ 2) / (2 * N * K ^ 2) := by
    field_simp
    ring
  rw [e] at h
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

/-- `p = L^a ≥ 1` (copy of `one_le_pLong`, which sits in another branch of the import graph;
B.2.12). -/
theorem one_le_pLong_aux {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ pLong β κ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ lScale N := Real.one_le_rpow hN1 (by norm_num)
  have ha : 0 ≤ aExp β κ := by
    unfold aExp aZero aStar yExp
    have : 0 ≤ (42 + 4 * (42 * β - 21)) / 11 := by
      apply div_nonneg _ (by norm_num); nlinarith
    have := le_max_left ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10)
    linarith
  exact Real.one_le_rpow hL ha

/-- `|⟨𝒵_N, g⟩| √N = |∑_i (g(Z_i) - ∫ g f_s)|` (B.7.4 helper). -/
theorem abs_fluctPairing_mul_sqrt (f : ℝ → Phase → ℝ) {N : ℕ} (hN : 0 < N) (g : Phase → ℝ)
    (s : ℝ) (Z : Config N) :
    |fluctPairing f g s Z| * Real.sqrt N = |∑ i, (g (Z i) - ∫ z, g z ∂(vlasovMeasure f s))| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  simp only [fluctPairing, fluctSum]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ))),
    Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
  field_simp

/-- `ε^{-2} = N^{2β} ≤ N²` for `β ≤ 1` (B.7.4 helper). -/
theorem inv_cutoffScale_sq_le {β : ℝ} (hβ : β ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (cutoffScale β N)⁻¹ ^ 2 ≤ (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold cutoffScale
  rw [Real.rpow_neg (by positivity), inv_inv]
  have : (N : ℝ) ^ β ≤ N := by
    calc (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hβ
      _ = N := Real.rpow_one _
  exact pow_le_pow_left₀ (by positivity) this 2

/-- `√(1 + |ξ|²) ≤ 1 + |ξ|` (B.7.4 helper). -/
theorem sqrt_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

/-- `N^{-(5+a)} (N³ N^a) = N^{-2}` (B.7.4 helper). -/
theorem rpow_count_eq {N : ℕ} (hN : 0 < N) (a : ℝ) :
    (N : ℝ) ^ (-(5 + a)) * ((N : ℝ) ^ 3 * (N : ℝ) ^ a) = ((N : ℝ) ^ 2)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_neg hNpos.le, Real.rpow_add hNpos]
  have h5 : (N : ℝ) ^ (5 : ℝ) = (N : ℝ) ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast (N : ℝ) 5
  rw [h5]
  have : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hNpos a
  field_simp

/-- `e^{-(5+a) log N} = N^{-(5+a)}` (B.7.4 helper). -/
theorem exp_neg_log_eq {N : ℕ} (hN : 0 < N) (a : ℝ) :
    Real.exp (-((5 + a) * Real.log N)) = (N : ℝ) ^ (-(5 + a)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos hNpos]
  ring_nf

end PairingsAux

end CoulombCutoff
