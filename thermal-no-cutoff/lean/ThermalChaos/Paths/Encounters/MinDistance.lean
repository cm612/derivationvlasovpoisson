module
public import ThermalChaos.Paths.Sharp
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Stop.Flux
public import ThermalChaos.Stop.Loss
public import ThermalChaos.Infra.Flow
public import ThermalChaos.Setting.GeometryProofs

/-! Proof of T6 (`min_distance_probability`, TeX L849-855).  Arithmetic lemma `md_arith`, containment
`md_cover` of the close-encounter event in the stop event and `closeEncounter`, and the assembly. -/

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Real-analysis bookkeeping: with `x = δ + 1/N ∈ (0, 2]`, `M = 1 + κ max(0, -log x)`, the three
exponential terms are bounded by `K x^α`. -/
theorem md_arith (P Q R c E D : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hc : 0 < c)
    (hE : 0 ≤ E) (hD : 0 ≤ D) :
    ∃ κ α K : ℝ, 0 < κ ∧ 0 < α ∧ 0 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ) (x M : ℝ), 0 < δ → δ ≤ 1 → 2 ≤ N →
      x = δ + (N:ℝ)⁻¹ → M = 1 + κ * max 0 (-Real.log x) →
      P * Real.exp (-c * M) + Q * Real.exp (E * M) / N + R * δ * Real.exp (D * M) ≤
        K * x ^ α := by
  set κ : ℝ := 1 / (2 * (E + D + 1)) with hκdef
  have hpos : (0:ℝ) < E + D + 1 := by linarith
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hEκ : E * κ ≤ 1 / 2 := by
    rw [hκdef, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hDκ : D * κ ≤ 1 / 2 := by
    rw [hκdef, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨κ, min (c * κ) (1 / 2), P + Q * Real.exp E + R * Real.exp D, hκ,
    lt_min (by positivity) (by norm_num), by positivity, ?_⟩
  intro δ N x M hδ hδ1 hN hx hM
  have hN1 : (1:ℝ) ≤ N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hinv : (0:ℝ) < (N:ℝ)⁻¹ := by positivity
  have hxpos : 0 < x := by rw [hx]; linarith
  have hδx : δ ≤ x := by rw [hx]; linarith
  have hNx : (N:ℝ)⁻¹ ≤ x := by rw [hx]; linarith
  set α := min (c * κ) (1 / 2) with hα
  have hαpos : 0 < α := lt_min (by positivity) (by norm_num)
  have hαle1 : α ≤ c * κ := min_le_left _ _
  have hαle2 : α ≤ 1 / 2 := min_le_right _ _
  have hexpc : Real.exp (-c) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hexpE : 0 < Real.exp E := Real.exp_pos _
  have hexpD : 0 < Real.exp D := Real.exp_pos _
  rcases le_or_gt x 1 with hx1 | hx1
  · set L : ℝ := -Real.log x with hL
    have hL0 : 0 ≤ L := by
      have := Real.log_nonpos hxpos.le hx1; linarith
    have hxL : x = Real.exp (-L) := by rw [hL, neg_neg, Real.exp_log hxpos]
    have hmax : max 0 (-Real.log x) = L := max_eq_right hL0
    rw [hM, hmax]
    have hxα : x ^ α = Real.exp (-α * L) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; rw [hL]; ring
    rw [hxα]
    have hMc : -c * (1 + κ * L) = -c + (-(c * κ) * L) := by ring
    have hME : E * (1 + κ * L) = E + E * κ * L := by ring
    have hMD : D * (1 + κ * L) = D + D * κ * L := by ring
    have t1 : P * Real.exp (-c * (1 + κ * L)) ≤ P * Real.exp (-α * L) := by
      apply mul_le_mul_of_nonneg_left _ hP
      rw [hMc, Real.exp_add]
      calc Real.exp (-c) * Real.exp (-(c * κ) * L) ≤ 1 * Real.exp (-(c * κ) * L) :=
            mul_le_mul_of_nonneg_right hexpc (Real.exp_pos _).le
        _ = Real.exp (-(c * κ) * L) := one_mul _
        _ ≤ Real.exp (-α * L) := Real.exp_le_exp.mpr (by nlinarith)
    have t2 : Q * Real.exp (E * (1 + κ * L)) / N ≤ Q * Real.exp E * Real.exp (-α * L) := by
      rw [hME, Real.exp_add, div_eq_mul_inv]
      have h1 : Q * (Real.exp E * Real.exp (E * κ * L)) * (N:ℝ)⁻¹ ≤
          Q * (Real.exp E * Real.exp (E * κ * L)) * x :=
        mul_le_mul_of_nonneg_left hNx (by positivity)
      have h2 : Real.exp (E * κ * L) * x ≤ Real.exp (-α * L) := by
        rw [hxL, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc Q * (Real.exp E * Real.exp (E * κ * L)) * (N:ℝ)⁻¹
          ≤ Q * (Real.exp E * Real.exp (E * κ * L)) * x := h1
        _ = Q * Real.exp E * (Real.exp (E * κ * L) * x) := by ring
        _ ≤ Q * Real.exp E * Real.exp (-α * L) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have t3 : R * δ * Real.exp (D * (1 + κ * L)) ≤ R * Real.exp D * Real.exp (-α * L) := by
      rw [hMD, Real.exp_add]
      have h2 : Real.exp (D * κ * L) * x ≤ Real.exp (-α * L) := by
        rw [hxL, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc R * δ * (Real.exp D * Real.exp (D * κ * L)) ≤
            R * x * (Real.exp D * Real.exp (D * κ * L)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hδx hR
        _ = R * Real.exp D * (Real.exp (D * κ * L) * x) := by ring
        _ ≤ R * Real.exp D * Real.exp (-α * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsum : P * Real.exp (-α * L) + Q * Real.exp E * Real.exp (-α * L) +
        R * Real.exp D * Real.exp (-α * L) =
          (P + Q * Real.exp E + R * Real.exp D) * Real.exp (-α * L) := by
      ring
    exact (add_le_add (add_le_add t1 t2) t3).trans hsum.le
  · have hlog : 0 < Real.log x := Real.log_pos hx1
    have hmax : max 0 (-Real.log x) = 0 := max_eq_left (by linarith)
    rw [hM, hmax, mul_zero, add_zero]
    have hx1α : 1 ≤ x ^ α := Real.one_le_rpow hx1.le hαpos.le
    have hK : 0 ≤ P + Q * Real.exp E + R * Real.exp D := by positivity
    have t1 : P * Real.exp (-c * 1) ≤ P := by
      have : Real.exp (-c * 1) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      nlinarith
    have t2 : Q * Real.exp (E * 1) / N ≤ Q * Real.exp E := by
      rw [mul_one, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hN1
    have t3 : R * δ * Real.exp (D * 1) ≤ R * Real.exp D := by
      rw [mul_one]
      have : R * δ ≤ R := by nlinarith
      nlinarith [Real.exp_pos D]
    calc P * Real.exp (-c * 1) + Q * Real.exp (E * 1) / N + R * δ * Real.exp (D * 1)
        ≤ P + Q * Real.exp E + R * Real.exp D := by linarith
      _ = (P + Q * Real.exp E + R * Real.exp D) * 1 := (mul_one _).symm
      _ ≤ (P + Q * Real.exp E + R * Real.exp D) * x ^ α :=
          mul_le_mul_of_nonneg_left hx1α hK

/-- A lifetime bound: if the flow does not survive `T` then the lifetime is at most `T`. -/
theorem md_life {N : ℕ} (g : Geometry) (s : Sign) (T : ℝ) (hT : 0 ≤ T) (Z : Config g N)
    (hs : ¬ survives g s T Z) : lifetime g s Z ≤ ENNReal.ofReal T := by
  unfold lifetime
  apply sSup_le
  rintro r ⟨S, rfl, γ, htr⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  exact hs ⟨hT, S, not_le.mp hlt, γ, htr⟩

/-- Containment: a close-pair event at scale `b` is contained in the stop event at `T` together with
the close-encounter event. -/
theorem md_cover (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA : 0 ≤ A)
    (M T b : ℝ) (hT : 0 < T) (Z : Config g N) (hZ : closeBad g s T b Z) :
    stopTime g s a ρ M A Z ≤ ENNReal.ofReal T ∨ Z ∈ closeEncounter g s a ρ M A T N b := by
  have hfacts := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).1 M Z
  by_cases hs : survives g s T Z
  · rcases hZ with hns | ⟨t, ht, i, j, hij, hd⟩
    · exact absurd hs hns
    · by_cases hst : ENNReal.ofReal t ≤ stopTime g s a ρ M A Z
      · by_cases h0 : 0 < stopTime g s a ρ M A Z
        · right
          refine ⟨h0, t, ht.1, ht.2, hst, ?_, ?_⟩
          · obtain ⟨_, S, hTS, γ, htr⟩ := hs
            exact ⟨ht.1, S, lt_of_le_of_lt ht.2 hTS, γ, htr⟩
          · rcases lt_or_gt_of_ne hij with hlt | hlt
            · exact ⟨i, j, hlt, hd⟩
            · refine ⟨j, i, hlt, ?_⟩
              unfold pairDist configPos at *
              rw [GreenProofs.gf_symm g]
              exact hd
        · left
          exact (le_of_not_gt h0).trans zero_le
      · left
        exact (le_of_lt (not_le.mp hst)).trans (ENNReal.ofReal_le_ofReal ht.2)
  · left
    exact hfacts.trans (md_life g s T hT.le Z hs)

/-- T6, `eq:min` (TeX L849-855, second clause of `theo:paths`): proof. -/
theorem min_distance_probability_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤
          ENNReal.ofReal (C * (δ + (N:ℝ)⁻¹)^α) := by
  obtain ⟨c, hc, hloss'⟩ := hloss
  obtain ⟨CL, hCL, N₀L, hLoss⟩ := hloss' T hT
  obtain ⟨Cc, hCc, N₀c, hCross⟩ := crossing_estimate g hg s β Cρ a hβ hCρ hrow A hA
  have h1T : 0 ≤ 1 + T := by linarith
  obtain ⟨κ, α, K, hκ, hα, hK, hari⟩ := md_arith CL CL (2 * Cc * (1 + T)) c CL
    (Cc * Real.exp (A * T)) hCL.le hCL.le (mul_nonneg (mul_nonneg (by norm_num) hCc.le) h1T)
    hc hCL.le (mul_nonneg hCc.le (Real.exp_pos _).le)
  set N₀ : ℕ := max N₀c N₀L with hN₀
  have hPpos : 0 < ((N₀:ℝ) + 1) ^ α := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K + ((N₀:ℝ) + 1) ^ α, α, add_pos_of_nonneg_of_pos hK hPpos, hα, ?_⟩
  intro ρ heq N hN δ hδ hδ1
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hinvpos : (0:ℝ) < (N:ℝ)⁻¹ := inv_pos.mpr hNpos
  have hxpos : 0 < δ + (N:ℝ)⁻¹ := by linarith
  have hNx : (N:ℝ)⁻¹ ≤ δ + (N:ℝ)⁻¹ := by linarith
  have hprob := (laws_probability g hg s β Cρ hβ hCρ ρ heq N hN).1
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  rcases lt_or_ge N N₀ with hsmall | hbig
  · -- small N: the probability is at most one and the constant dominates
    have hNle : (N:ℝ) ≤ (N₀:ℝ) + 1 := by
      have : N ≤ N₀ := hsmall.le
      have : (N:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast this
      linarith
    have h1 : (1:ℝ) ≤ ((N₀:ℝ) + 1) * (δ + (N:ℝ)⁻¹) := by
      calc (1:ℝ) = (N:ℝ) * (N:ℝ)⁻¹ := (mul_inv_cancel₀ hNpos.ne').symm
        _ ≤ ((N₀:ℝ) + 1) * (N:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hNle hinvpos.le
        _ ≤ ((N₀:ℝ) + 1) * (δ + (N:ℝ)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hP1 : 1 ≤ ((N₀:ℝ) + 1) ^ α * (δ + (N:ℝ)⁻¹) ^ α := by
      have := Real.rpow_le_rpow zero_le_one h1 hα.le
      rwa [Real.one_rpow, Real.mul_rpow (by positivity) hxpos.le] at this
    have hKx : 0 ≤ K * (δ + (N:ℝ)⁻¹) ^ α := mul_nonneg hK (Real.rpow_nonneg hxpos.le _)
    have hfin : 1 ≤ (K + ((N₀:ℝ) + 1) ^ α) * (δ + (N:ℝ)⁻¹) ^ α := by
      have : (K + ((N₀:ℝ) + 1) ^ α) * (δ + (N:ℝ)⁻¹) ^ α =
          K * (δ + (N:ℝ)⁻¹) ^ α + ((N₀:ℝ) + 1) ^ α * (δ + (N:ℝ)⁻¹) ^ α := by ring
      linarith
    exact (prob_le_one).trans (ENNReal.one_le_ofReal.mpr hfin)
  · -- large N
    have hNC : N₀c ≤ N := le_trans (le_max_left _ _) hbig
    have hNL : N₀L ≤ N := le_trans (le_max_right _ _) hbig
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + κ * max 0 (-Real.log (δ + (N:ℝ)⁻¹)) := ⟨_, rfl⟩
    have hMge : 1 ≤ M := by
      have : 0 ≤ κ * max 0 (-Real.log (δ + (N:ℝ)⁻¹)) := mul_nonneg hκ.le (le_max_left _ _)
      linarith
    have hLbd := hLoss ρ heq N hNL hN M hMge
    have hδN : 0 ≤ δ / N := div_nonneg hδ.le hNpos.le
    have hbpos : 0 < δ / (N:ℝ) := div_pos hδ hNpos
    have hbq : δ / (N:ℝ) ≤ q N := by
      unfold q
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left hinvpos.le hδ1
    have hCrossBd := hCross T hT.le ρ heq N hNC hN M hMge (δ / N) hbpos hbq
    have hcov : {Z | closeBad g s T (δ / N) Z} ⊆
        {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ∪
          closeEncounter g s a ρ M A T N (δ / N) := fun Z hZ =>
      (md_cover g hg s Cρ a hCρ ha ha' ρ heq.density N hN A hA M T (δ / N) hT Z hZ).elim
        Or.inl Or.inr
    have hX1 : 0 ≤ CL * Real.exp (-c * M) + CL * Real.exp (CL * M) / N :=
      add_nonneg (mul_nonneg hCL.le (Real.exp_pos _).le)
        (div_nonneg (mul_nonneg hCL.le (Real.exp_pos _).le) hNpos.le)
    have hX2 : 0 ≤ timeWeight Cc M A T * ((N:ℝ)^2 * (δ / N)^2 + N * (δ / N)) := by
      unfold timeWeight
      refine mul_nonneg (mul_nonneg (mul_nonneg hCc.le h1T) (Real.exp_pos _).le) ?_
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg hNpos.le hδN)
    have hX2b : timeWeight Cc M A T * ((N:ℝ)^2 * (δ / N)^2 + N * (δ / N)) ≤
        2 * Cc * (1 + T) * δ * Real.exp (Cc * Real.exp (A * T) * M) := by
      have hsimp : (N:ℝ)^2 * (δ / N)^2 + N * (δ / N) = δ^2 + δ := by
        field_simp
      rw [hsimp]
      unfold timeWeight
      have hexp : Real.exp (Cc * M * Real.exp (A * T)) = Real.exp (Cc * Real.exp (A * T) * M) := by
        congr 1; ring
      rw [hexp]
      have hE : 0 ≤ Cc * (1 + T) * Real.exp (Cc * Real.exp (A * T) * M) :=
        mul_nonneg (mul_nonneg hCc.le h1T) (Real.exp_pos _).le
      have hd : δ ^ 2 + δ ≤ 2 * δ := by nlinarith
      calc Cc * (1 + T) * Real.exp (Cc * Real.exp (A * T) * M) * (δ ^ 2 + δ)
          ≤ Cc * (1 + T) * Real.exp (Cc * Real.exp (A * T) * M) * (2 * δ) :=
            mul_le_mul_of_nonneg_left hd hE
        _ = 2 * Cc * (1 + T) * δ * Real.exp (Cc * Real.exp (A * T) * M) := by ring
    have hmd := hari δ N (δ + (N:ℝ)⁻¹) M hδ hδ1 hN rfl hMdef
    have hsum : CL * Real.exp (-c * M) + CL * Real.exp (CL * M) / N +
        timeWeight Cc M A T * ((N:ℝ)^2 * (δ / N)^2 + N * (δ / N)) ≤
          (K + ((N₀:ℝ) + 1) ^ α) * (δ + (N:ℝ)⁻¹) ^ α := by
      have hPx : 0 ≤ ((N₀:ℝ) + 1) ^ α * (δ + (N:ℝ)⁻¹) ^ α :=
        mul_nonneg hPpos.le (Real.rpow_nonneg hxpos.le _)
      have : (K + ((N₀:ℝ) + 1) ^ α) * (δ + (N:ℝ)⁻¹) ^ α =
          K * (δ + (N:ℝ)⁻¹) ^ α + ((N₀:ℝ) + 1) ^ α * (δ + (N:ℝ)⁻¹) ^ α := by ring
      linarith
    calc initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z}
        ≤ initialLaw g β ρ N ({Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ∪
            closeEncounter g s a ρ M A T N (δ / N)) := measure_mono hcov
      _ ≤ initialLaw g β ρ N {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} +
            initialLaw g β ρ N (closeEncounter g s a ρ M A T N (δ / N)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (CL * Real.exp (-c * M) + CL * Real.exp (CL * M) / N) +
            ENNReal.ofReal (timeWeight Cc M A T * ((N:ℝ)^2 * (δ / N)^2 + N * (δ / N))) :=
            add_le_add hLbd hCrossBd
      _ = ENNReal.ofReal ((CL * Real.exp (-c * M) + CL * Real.exp (CL * M) / N) +
            timeWeight Cc M A T * ((N:ℝ)^2 * (δ / N)^2 + N * (δ / N))) :=
            (ENNReal.ofReal_add hX1 hX2).symm
      _ ≤ ENNReal.ofReal ((K + ((N₀:ℝ) + 1) ^ α) * (δ + (N:ℝ)⁻¹) ^ α) :=
            ENNReal.ofReal_le_ofReal (by linarith)

end ThermalChaos.PathsProofs
