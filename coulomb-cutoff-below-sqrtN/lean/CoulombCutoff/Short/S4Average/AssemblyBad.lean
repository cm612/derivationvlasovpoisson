module

public import CoulombCutoff.Short.S4Average.AssemblyDefs
public import CoulombCutoff.Short.S4Average.AssemblyBadAux

/-!
# Assembly, clause 3: the exceptional set of `eq:fixed`

Realises "Combining `eq:pairs`, `eq:translation` and `eq:weights` gives `eq:fixed`" (rev4 L739-746;
node A.S4.23c, third clause of `averaging_core`): outside a measurable `G ⊆ ℝ × Config N` whose
time slices have `μ_t^{⊗N}`-measure `≤ e^{-Ap}`, `|P| ≤ δ p` and `|𝓡 - Q| ≤ C A p`. Route:
`pairs_bound` (eq:pairs), `DN_primitive_eq` and `time_change_rows` (eq:translation), `DN_weight_le`,
`DN_weight_eq_zero`, `long_sum_le` (only `O(p)` labels contribute: `goodSet_exists`),
`restrict_good_cost`, `last_sum_le`, `force_sq_sum_le`, the splitting `K_ε = K^τ + (K_ε - K^τ)`
(`UQ_add`); the exceptional sets are unions of finitely many `ParamExceptional` sets, made jointly
measurable in `(t, Z)`.

Main declaration: `fixed_bad_set`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Clause 3 of Proposition 3** (A.S4.23c): the exceptional set of `eq:fixed` for
`P = Pfixed`, `Q = Qfixed`; `C₂₃` depends only on `χ, ω, T, c', C, Ψ`, and `N₀` only on these
and `A, δ` (uniform over fitting contexts). -/
theorem fixed_bad_set :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₂₃ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
      ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ N : ℕ, N₀ ≤ N →
        ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
          FixedTimeBad c.ψ ω c.f (c.Pfixed N) (c.Qfixed N) C₂₃ A δ t ⊆ Prod.mk t ⁻¹' G ∧
          Measure.pi (fun _ : Fin N => vlasovMeasure c.f t) (Prod.mk t ⁻¹' G) ≤
            ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₆, hpairs⟩ := pairs_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₁₂, κ₁₂, hgood⟩ := goodSet_exists χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨10 * |C₆| + 1, fun A hA δ hδ => ?_⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = A + 9 := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by rw [hA']; linarith
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = min δ 1 := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; exact lt_min hδ one_pos
  have hδ₁δ : δ₁ ≤ δ := by rw [hδ₁]; exact min_le_left _ _
  have hδ₁1 : δ₁ ≤ 1 := by rw [hδ₁]; exact min_le_right _ _
  obtain ⟨⟨NU, hU⟩, hPB'⟩ := hpairs A' hA'1
  obtain ⟨NP, hPB⟩ := hPB' (δ₁ / 4) (by positivity)
  obtain ⟨CT, κT, NT, hTC⟩ := time_change_rows χ hχ ω hω T hT c' hc' C Ψ A' hA'1
  obtain ⟨CD, κD, ND, hDW⟩ := DN_weight_le χ hχ ω hω T hT c' hc' C Ψ A' hA'1
  obtain ⟨CL, κL, NL, hLS⟩ := long_sum_le χ hχ ω hω T hT c' hc' C Ψ A' hA'1
  obtain ⟨Ca, κa, NA, hAct⟩ := active_bound χ hχ ω hω T hT c' hc' C Ψ A' hA'1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max (max C₁₂ Ca) 1 := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = max κ₁₂ κa := ⟨_, rfl⟩
  have hC₀12 : C₁₂ ≤ C₀ := by rw [hC₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hC₀a : Ca ≤ C₀ := by rw [hC₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; exact le_max_right _ _
  have hκ₀12 : κ₁₂ ≤ κ₀ := by rw [hκ₀]; exact le_max_left _ _
  have hκ₀a : κa ≤ κ₀ := by rw [hκ₀]; exact le_max_right _ _
  obtain ⟨NG, hG⟩ := hgood C₀ hC₀12 κ₀ hκ₀12 A' hA'1
  obtain ⟨NS, hLast⟩ := last_sum_le χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ A' hA'1 (δ₁ / 4)
    (by positivity)
  obtain ⟨NF, CF, hF⟩ := force_row_bound c' C hc' ω hω A' hA'1
  -- the `o(1)` factors
  obtain ⟨-, -, -, -, h5, -, h7, -, h9, -, h11⟩ := averaging_exponent_inequalities
  have hT1 : ∀ a : ℝ, Filter.Tendsto (fun N : ℕ => Real.log N ^ a * tauScale N) Filter.atTop
      (nhds 0) := fun a =>
    tendsto_log_mul_of_eq_rpow_aux4 a (e := -(2 / 15)) (by norm_num) (fun N _ => rfl)
  have hlogpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log N := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ev1 : ∀ᶠ N : ℕ in Filter.atTop, C₀ * Real.log N ^ κ₀ * (4 * (|CT| * Real.log N ^ κT *
      (tauScale N + pScale N / (N * mScale N * shortCutoff N)))) ≤ δ₁ / 8 := by
    have h := ((hT1 (κ₀ + κT)).add ((h11 (κ₀ + κT)).1)).const_mul (4 * C₀ * |CT|)
    rw [add_zero, mul_zero] at h
    refine (h.congr' ?_).eventually (ge_mem_nhds (by positivity))
    filter_upwards [hlogpos] with N hN
    rw [Real.rpow_add hN]; ring
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop, C₀ * Real.log N ^ κ₀ *
      (2 * ((C₀ * Real.log N ^ κ₀ * D0Scale N * Mscale N) *
        (C₀ * Real.log N ^ κ₀ * D0Scale N * tauScale N * Mscale N))) ≤ δ₁ / 8 := by
    have h := ((h9 (κ₀ + κ₀ + κ₀)).2).const_mul (2 * C₀ ^ 3)
    rw [mul_zero] at h
    refine (h.congr' ?_).eventually (ge_mem_nhds (by positivity))
    filter_upwards [hlogpos] with N hN
    rw [Real.rpow_add hN, Real.rpow_add hN]; ring
  have ev3 : ∀ᶠ N : ℕ in Filter.atTop, C₀ * Real.log N ^ κ₀ *
      (2 * (|CF| * pScale N * Mscale N * (|CT| * Real.log N ^ κT * mScale N *
        (tauScale N + pScale N * Mscale N)))) ≤ δ₁ / 8 := by
    have h := (((h11 (κ₀ + κT)).2.2.1).add ((h11 (κ₀ + κT)).2.1)).const_mul
      (2 * C₀ * |CF| * |CT|)
    rw [add_zero, mul_zero] at h
    refine (h.congr' ?_).eventually (ge_mem_nhds (by positivity))
    filter_upwards [hlogpos] with N hN
    rw [Real.rpow_add hN]; ring
  have ev4 : ∀ᶠ N : ℕ in Filter.atTop, C₀ * Real.log N ^ κ₀ *
      ((|CD| * Real.log N ^ κD * (3 * (N : ℝ) ^ (474 / 1000 : ℝ))) *
        (2 * (|CL| * Real.log N ^ κL * (N : ℝ) ^ (-(485 / 1000 : ℝ))))) ≤ δ₁ / 8 := by
    have h := (h7 (κ₀ + κD + κL)).const_mul (6 * C₀ * |CD| * |CL|)
    rw [mul_zero] at h
    refine (h.congr' ?_).eventually (ge_mem_nhds (by positivity))
    filter_upwards [hlogpos] with N hN
    rw [Real.rpow_add hN, Real.rpow_add hN]; ring
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨max (max (max NU NP) (max NT ND)) (max (max NL NA) (max (max NG NS) (max NF (max Ne 3)))),
    fun c hc N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNU, hNP⟩, hNT, hND⟩, ⟨hNL, hNA⟩, ⟨hNG, hNS⟩, hNF, hNe', hN3⟩ := hN
  obtain ⟨e1, e2, e3, e4⟩ := hNe N hNe'
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hp1 := one_le_pScale hN1
  have hp0 : 0 < pScale N := by linarith
  have hτ0 := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hm0 := mScale_pos hN1
  have hmτ := mScale_le_tauScale hN1
  have hε := shortCutoff_pos hN1
  have hM0 : 0 ≤ Mscale N := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
  have hD0 : 0 ≤ D0Scale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hr0 := r0Scale_pos hN1
  have hcω : c.ω = ω := hc.2.1
  have hχc : IsCutoffProfile c.χ := hc.1 ▸ hχ
  have hK0 : 0 ≤ C₀ * Real.log N ^ κ₀ := mul_nonneg (by linarith) (Real.rpow_nonneg hlog0 _)
  -- a particle flow
  obtain ⟨C₀K, hC₀K, hKc⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  obtain ⟨Φ, hΦ⟩ := exists_particleFlow (N := N) hε hC₀K hKc
  have hΦ' : IsParticleFlow (maxCutoffKernel c.ω (shortCutoff N)) Φ := by rw [hcω]; exact hΦ
  refine ⟨{q : ℝ × Config N | q.1 ∈ Set.Icc (0 : ℝ) T ∧
      (δ * pScale N < |c.Pfixed N (clampT T q.1) q.2| ∨
        (10 * |C₆| + 1) * A * pScale N <
          |Rcal c.ψ ω c.f N (clampT T q.1) q.2 - c.Qfixed N (clampT T q.1) q.2|)}, ?_, ?_⟩
  · have h1 := measurable_Pfixed_clamp χ hχ ω hω T hT c' hc' C Ψ N hN1 c hc
    have h2 := measurable_Rcal_clamp χ hχ ω hω T hT c' hc' C Ψ N hN1 c hc
    have h3 := measurable_Qfixed_clamp χ hχ ω hω T hT c' hc' C Ψ N hN1 c hc
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_lt measurable_const h1.abs).union
        (measurableSet_lt measurable_const (h2.sub h3).abs))
  intro t ht
  have hclamp : clampT T t = t := clampT_of_mem ht
  refine ⟨fun Z hZ => ⟨ht, by rw [hclamp]; exact hZ⟩, ?_⟩
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSB : SlicedBounds ω c.f t c' C := hcω ▸ AvgCtx.slicedBounds_of_fits hc hmem
  have E1 := hU N hNU c hc t ht
  have E2 := hPB N hNP c hc t ht
  have E3 := hTC N hNT c hc t ht
  have E4 := hDW N hND c hc Φ hΦ t ht
  have E5 := hLS N hNL c hc t ht
  have E6 := hG N hNG hN3 c hc t ht
  have E7 := hAct N hNA c hc t ht
  have E8 := hLast N hNS c hc t ht
  have E9 : ParamExceptional A' N (vlasovMeasure c.f t)
      {Z | ∃ i : Fin N, CF * pScale N * Mscale N <
        ∑ k, (‖Cik ω c.f t Z i k‖ + ‖Cik ω c.f t Z k i‖)} := hF N hNF c.f t hSB
  have hE0 : 0 ≤ Real.exp (-(A' * pScale N)) := (Real.exp_pos _).le
  have hU9 := pi_union_le_ofReal hE0 (by positivity) E1
    (pi_union_le_ofReal hE0 (by positivity) E2
    (pi_union_le_ofReal hE0 (by positivity) E3
    (pi_union_le_ofReal hE0 (by positivity) E4
    (pi_union_le_ofReal hE0 (by positivity) E5
    (pi_union_le_ofReal hE0 (by positivity) E6
    (pi_union_le_ofReal hE0 (by positivity) E7
    (pi_union_le_ofReal hE0 hE0 E8 E9)))))))
  have h9 : 9 * Real.exp (-(A' * pScale N)) ≤ Real.exp (-(A * pScale N)) := by
    have hsplit : Real.exp (-(A' * pScale N)) =
        Real.exp (-(9 * pScale N)) * Real.exp (-(A * pScale N)) := by
      rw [← Real.exp_add, hA']; ring_nf
    rw [hsplit]
    have h9p : 9 * Real.exp (-(9 * pScale N)) ≤ 1 := by
      have h1 := Real.add_one_le_exp (9 * pScale N)
      have hpos := Real.exp_pos (9 * pScale N)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
      linarith
    have := mul_le_mul_of_nonneg_right h9p (Real.exp_pos (-(A * pScale N))).le
    linarith only [this]
  refine (measure_mono ?_).trans (hU9.trans (ENNReal.ofReal_le_ofReal (by linarith [h9])))
  -- the deterministic part
  intro Z hZ
  have hZ' : δ * pScale N < |c.Pfixed N t Z| ∨
      (10 * |C₆| + 1) * A * pScale N < |Rcal c.ψ c.ω c.f N t Z - c.Qfixed N t Z| := by
    have := hZ.2
    rw [hclamp, ← hcω] at this
    exact this
  by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hnot
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hnot
  have b1 := not_lt.1 n1
  have b2 := not_lt.1 n2
  obtain ⟨b3P, b3g⟩ := not_not.1 n3
  obtain ⟨-, b4⟩ := not_not.1 n4
  have b5 := not_not.1 n5
  have b6 := not_not.1 n6
  have b7 := not_not.1 n7
  have b9 : ∀ i, ∑ k, (‖Cik ω c.f t Z i k‖ + ‖Cik ω c.f t Z k i‖) ≤
      CF * pScale N * Mscale N := fun i => not_lt.1 fun h => n9 ⟨i, h⟩
  set K : ℝ := C₀ * Real.log N ^ κ₀ with hK
  set 𝒢 := c.goodSet N t K Z with h𝒢
  have hact : c.ActiveBounds N t Z K := by
    refine b7.mono ?_
    have hlogκ : Real.log N ^ κa ≤ Real.log N ^ κ₀ :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hκ₀a
    calc Ca * Real.log N ^ κa ≤ C₀ * Real.log N ^ κa :=
          mul_le_mul_of_nonneg_right hC₀a (Real.rpow_nonneg hlog0 _)
      _ ≤ K := mul_le_mul_of_nonneg_left hlogκ (by linarith)
  have b8 : |c.lastSum N t Z 𝒢| ≤ δ₁ / 4 * pScale N := not_lt.1 fun h => n8 ⟨hact, b6, h⟩
  have hw := weight_mem_Icc hχc N t Z
  have hw𝒢 : ∀ i ∈ 𝒢, c.weight N t Z i = 1 := fun i hi => (b6.2 i hi).1
  have hcardX : ∀ X : ℝ, 0 ≤ X → K * X ≤ δ₁ / 8 → (𝒢ᶜ.card : ℝ) * X ≤ δ₁ / 8 * pScale N := by
    intro X hX h
    calc (𝒢ᶜ.card : ℝ) * X ≤ (K * pScale N) * X := mul_le_mul_of_nonneg_right b6.1 hX
      _ = pScale N * (K * X) := by ring
      _ ≤ pScale N * (δ₁ / 8) := mul_le_mul_of_nonneg_left h hp0.le
      _ = δ₁ / 8 * pScale N := by ring
  -- rows of `P^l`, `B^l` (`time_change_rows`)
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = |CT| * Real.log N ^ κT *
      (tauScale N + pScale N / (N * mScale N * shortCutoff N)) := ⟨_, rfl⟩
  have hlogT0 : 0 ≤ |CT| * Real.log N ^ κT := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0 _)
  have hNmε : 0 < (N : ℝ) * mScale N * shortCutoff N := by positivity
  have hS10 : 0 ≤ S1 := by
    rw [hS1]; exact mul_nonneg hlogT0 (add_nonneg hτ0.le (div_nonneg hp0.le hNmε.le))
  have hlfacts : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      0 < l ∧ l ≤ 1 ∧ mScale N ≤ l := by
    rintro l (rfl | rfl)
    · exact ⟨hm0, hmτ.trans hτ1, le_rfl⟩
    · exact ⟨hτ0, hτ1, hmτ⟩
  have hrowl : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ i,
      ∑ j ∈ Finset.univ.erase i, |c.primP N l t (Z i) (Z j)| ≤ S1 ∧
      ∑ j ∈ Finset.univ.erase i, |c.primB N l t (Z i) (Z j)| ≤ S1 := by
    intro l hl i
    obtain ⟨hl0, hl1, hml⟩ := hlfacts l hl
    have hrow := (b3P l hl i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self CT) (Real.rpow_nonneg hlog0 _))
      (add_nonneg hτ0.le (div_nonneg hp0.le (by positivity))))
    have hNlε : (N : ℝ) * mScale N * shortCutoff N ≤ N * l * shortCutoff N := by
      have := mul_le_mul_of_nonneg_left hml hNpos.le
      exact mul_le_mul_of_nonneg_right this hε.le
    have hq : pScale N / (N * l * shortCutoff N) ≤ pScale N / (N * mScale N * shortCutoff N) :=
      div_le_div_of_nonneg_left hp0.le hNmε hNlε
    have hlq : l * (tauScale N + pScale N / (N * l * shortCutoff N)) ≤
        tauScale N + pScale N / (N * mScale N * shortCutoff N) := by
      have e : l * (pScale N / (N * l * shortCutoff N)) = pScale N / (N * shortCutoff N) := by
        field_simp
      have hq' : pScale N / (N * shortCutoff N) ≤ pScale N / (N * mScale N * shortCutoff N) := by
        refine div_le_div_of_nonneg_left hp0.le hNmε ?_
        have := mul_le_mul_of_nonneg_left (hmτ.trans hτ1) hNpos.le
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hε.le
      rw [mul_add, e]
      linarith only [hq', mul_le_of_le_one_left hτ0.le hl1]
    constructor
    · have e : ∑ j ∈ Finset.univ.erase i, |c.primP N l t (Z i) (Z j)| =
          l * ∑ j ∈ Finset.univ.erase i, |c.primP N l t (Z i) (Z j)| / l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
      rw [e]
      calc l * ∑ j ∈ Finset.univ.erase i, |c.primP N l t (Z i) (Z j)| / l
          ≤ l * ∑ j ∈ Finset.univ.erase i,
              (|c.primP N l t (Z i) (Z j)| / l + |c.primB N l t (Z i) (Z j)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              le_add_of_nonneg_right (abs_nonneg _)) hl0.le
        _ ≤ l * (|CT| * Real.log N ^ κT * (tauScale N + pScale N / (N * l * shortCutoff N))) :=
            mul_le_mul_of_nonneg_left hrow hl0.le
        _ = |CT| * Real.log N ^ κT * (l * (tauScale N + pScale N / (N * l * shortCutoff N))) := by
            ring
        _ ≤ S1 := by rw [hS1]; exact mul_le_mul_of_nonneg_left hlq hlogT0
    · calc ∑ j ∈ Finset.univ.erase i, |c.primB N l t (Z i) (Z j)|
          ≤ ∑ j ∈ Finset.univ.erase i,
              (|c.primP N l t (Z i) (Z j)| / l + |c.primB N l t (Z i) (Z j)|) :=
            Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hl0.le)
        _ ≤ |CT| * Real.log N ^ κT * (tauScale N + pScale N / (N * l * shortCutoff N)) := hrow
        _ ≤ S1 := by
            rw [hS1]; exact mul_le_mul_of_nonneg_left (by linarith) hlogT0
  have hmm : mScale N = mScale N ∨ mScale N = tauScale N := Or.inl rfl
  have hττ : tauScale N = mScale N ∨ tauScale N = tauScale N := Or.inr rfl
  have hoffP : |∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
      (c.primP N (mScale N) t (Z i) (Z j) - c.primP N (tauScale N) t (Z i) (Z j))| ≤
      δ₁ / 8 * pScale N := by
    refine (abs_sum_offGood_le (c.weight N t Z)
      (fun i j => c.primP N (tauScale N) t (Z i) (Z j))
      (fun i j => c.primP N (mScale N) t (Z i) (Z j)) 𝒢 (fun i => (hw i).1) (fun i => (hw i).2)
      hw𝒢 (fun i j => c.primP_symm N _ t _ _) (fun i j => c.primP_symm N _ t _ _)).trans ?_
    refine le_trans ?_ (hcardX (4 * S1) (by positivity) (by rw [hS1]; exact e1))
    have hr : ∀ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, 2 * (|c.primP N (tauScale N) t (Z a) (Z b)| +
        |c.primP N (mScale N) t (Z a) (Z b)|) ≤ 4 * S1 := fun a _ => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith [(hrowl _ hττ a).1, (hrowl _ hmm a).1]
    have := Finset.sum_le_card_nsmul 𝒢ᶜ _ (4 * S1) hr
    rw [nsmul_eq_mul] at this
    exact this
  have hoffB : |∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
      (c.primB N (mScale N) t (Z i) (Z j) - c.primB N (tauScale N) t (Z i) (Z j))| ≤
      δ₁ / 8 * pScale N := by
    refine (abs_sum_offGood_le (c.weight N t Z)
      (fun i j => c.primB N (tauScale N) t (Z i) (Z j))
      (fun i j => c.primB N (mScale N) t (Z i) (Z j)) 𝒢 (fun i => (hw i).1) (fun i => (hw i).2)
      hw𝒢 (fun i j => c.primB_symm N _ t _ _) (fun i j => c.primB_symm N _ t _ _)).trans ?_
    refine le_trans ?_ (hcardX (4 * S1) (by positivity) (by rw [hS1]; exact e1))
    have hr : ∀ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, 2 * (|c.primB N (tauScale N) t (Z a) (Z b)| +
        |c.primB N (mScale N) t (Z a) (Z b)|) ≤ 4 * S1 := fun a _ => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith [(hrowl _ hττ a).2, (hrowl _ hmm a).2]
    have := Finset.sum_le_card_nsmul 𝒢ᶜ _ (4 * S1) hr
    rw [nsmul_eq_mul] at this
    exact this
  -- `|P| ≤ δ p`
  have hPbound : |c.Pfixed N t Z| ≤ δ * pScale N := by
    rw [c.Pfixed_eq_decomp N t Z]
    have hPτ : |pairwiseSum (c.primP N (tauScale N) t) Z| ≤ δ₁ / 4 * pScale N := by
      linarith only [b2, abs_nonneg (pairwiseSum (c.primB N (tauScale N) t) Z)]
    calc _ ≤ |pairwiseSum (c.primP N (tauScale N) t) Z| + |∑ i, ∑ j ∈ Finset.Ioi i,
          (1 - c.weight N t Z i * c.weight N t Z j) *
            (c.primP N (mScale N) t (Z i) (Z j) - c.primP N (tauScale N) t (Z i) (Z j))| :=
          abs_add_le _ _
      _ ≤ δ₁ / 4 * pScale N + δ₁ / 8 * pScale N := add_le_add hPτ hoffP
      _ ≤ δ * pScale N := by
          linarith only [mul_le_mul_of_nonneg_right hδ₁δ hp0.le, mul_pos hδ₁0 hp0]
  -- `|𝓡 - Q| ≤ C A p`
  have hdecomp := c.Rcal_sub_Qfixed_eq N t Z
    (fun z z' => UQ_maxCutoff_split hχ hω hc hN1 hmem z z')
  have a1 : |(N : ℝ)⁻¹ * pairwiseSum (UQ (vlasovMeasure c.f t) (c.ψ t)
      (fun x => maxCutoffKernel c.ω (shortCutoff N) x - c.Ktau N x)) Z| ≤
      |C₆| * A' * pScale N := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
    refine b1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by linarith)) hp0.le)
  have a2 : |pairwiseSum (c.primB N (tauScale N) t) Z| ≤ δ₁ / 4 * pScale N := by
    linarith only [b2, abs_nonneg (pairwiseSum (c.primP N (tauScale N) t) Z)]
  -- the long sum (`restrict_good_cost`, `last_sum_le`)
  have a4 : |c.longSum N t Z| ≤ δ₁ / 8 * pScale N + δ₁ / 4 * pScale N := by
    have hr := restrict_good_cost χ hχ ω hω T hT c' hc' C Ψ N hN2 c hc t ht Z K hK0 hact 𝒢 hw𝒢
    have hY : 0 ≤ 2 * ((K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N)) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg hK0 hD0) hM0)
        (mul_nonneg (mul_nonneg (mul_nonneg hK0 hD0) hτ0.le) hM0)
      linarith only [this]
    have hc2 := hcardX _ hY e2
    have e : 2 * (𝒢ᶜ.card : ℝ) * ((K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N *
        Mscale N)) = (𝒢ᶜ.card : ℝ) * (2 * ((K * D0Scale N * Mscale N) *
          (K * D0Scale N * tauScale N * Mscale N))) := by ring
    rw [e] at hr
    have := abs_sub_abs_le_abs_sub (c.longSum N t Z) (c.lastSum N t Z 𝒢)
    linarith only [this, hr, hc2, b8]
  -- the short derivative terms
  have hFb : ∀ k, ‖forceDefect c.ω c.f t Z k‖ ≤ |CF| * pScale N * Mscale N := by
    intro k
    rw [forceDefect_eq_sum_Cik c.ω c.f hN2 t Z k, hcω]
    calc ‖∑ j ∈ Finset.univ.erase k, Cik ω c.f t Z k j‖
        ≤ ∑ j ∈ Finset.univ.erase k, ‖Cik ω c.f t Z k j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖Cik ω c.f t Z k j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ j, (‖Cik ω c.f t Z k j‖ + ‖Cik ω c.f t Z j k‖) :=
          Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ CF * pScale N * Mscale N := b9 k
      _ ≤ |CF| * pScale N * Mscale N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp0.le) hM0
  obtain ⟨Rg, hRg⟩ : ∃ Rg : ℝ, Rg = |CT| * Real.log N ^ κT * mScale N *
      (tauScale N + pScale N * Mscale N) := ⟨_, rfl⟩
  have hRg0 : 0 ≤ Rg := by
    rw [hRg]
    exact mul_nonneg (mul_nonneg hlogT0 hm0.le) (add_nonneg hτ0.le (mul_nonneg hp0.le hM0))
  have hF00 : 0 ≤ |CF| * pScale N * Mscale N := mul_nonneg (mul_nonneg (abs_nonneg _) hp0.le) hM0
  have a5 : |∑ i, ∑ j ∈ Finset.Ioi i, (1 - c.weight N t Z i * c.weight N t Z j) *
      (inner ℝ (c.gP N (mScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i) +
        inner ℝ (c.gP N (mScale N) t (Z j) (Z i)) (forceDefect c.ω c.f t Z j))| ≤
      δ₁ / 8 * pScale N := by
    refine (abs_sum_offGood_inner_le (c.weight N t Z)
      (fun i j => c.gP N (mScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z) 𝒢
      (fun i => (hw i).1) (fun i => (hw i).2) hw𝒢 hFb).trans ?_
    refine le_trans ?_ (hcardX (2 * (|CF| * pScale N * Mscale N * Rg))
      (mul_nonneg zero_le_two (mul_nonneg hF00 hRg0)) (by rw [hRg]; exact e3))
    have hr : ∀ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, 2 * (|CF| * pScale N * Mscale N *
        (‖c.gP N (mScale N) t (Z a) (Z b)‖ + ‖c.gP N (mScale N) t (Z b) (Z a)‖)) ≤
        2 * (|CF| * pScale N * Mscale N * Rg) := by
      intro a _
      have hb : ∑ b ∈ Finset.univ.erase a,
          (‖c.gP N (mScale N) t (Z a) (Z b)‖ + ‖c.gP N (mScale N) t (Z b) (Z a)‖) ≤ Rg := by
        refine (b3g a).trans ?_
        rw [hRg]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hlog0 _)) hm0.le)
          (add_nonneg hτ0.le (mul_nonneg hp0.le hM0))
      calc ∑ b ∈ Finset.univ.erase a, 2 * (|CF| * pScale N * Mscale N *
            (‖c.gP N (mScale N) t (Z a) (Z b)‖ + ‖c.gP N (mScale N) t (Z b) (Z a)‖))
          = 2 * (|CF| * pScale N * Mscale N * ∑ b ∈ Finset.univ.erase a,
            (‖c.gP N (mScale N) t (Z a) (Z b)‖ + ‖c.gP N (mScale N) t (Z b) (Z a)‖)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ 2 * (|CF| * pScale N * Mscale N * Rg) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hF00) zero_le_two
    have := Finset.sum_le_card_nsmul 𝒢ᶜ _ _ hr
    rw [nsmul_eq_mul] at this
    exact this
  -- the derivative of the weights (`DN_weight_le`, `DN_weight_eq_zero`, `long_sum_le`)
  choose d hd hdb using b4
  have hd01 : ∀ i, (c.weight N t Z i = 0 ∨ c.weight N t Z i = 1) → d i = 0 := fun i hi =>
    HasDerivAt.unique (hd i)
      (DN_weight_eq_zero χ hχ ω hω T hT c' hc' C Ψ N hN2 c hc Φ hΦ t ht Z i hi)
  obtain ⟨Dm, hDm⟩ : ∃ Dm : ℝ, Dm = |CD| * Real.log N ^ κD * (3 * (N : ℝ) ^ (474 / 1000 : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * (|CL| * Real.log N ^ κL * (N : ℝ) ^ (-(485 / 1000 : ℝ))) :=
    ⟨_, rfl⟩
  have hlogD0 : 0 ≤ |CD| * Real.log N ^ κD := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0 _)
  have hDm0 : 0 ≤ Dm := by
    rw [hDm]; exact mul_nonneg hlogD0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _))
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg hlog0 _)) (Real.rpow_nonneg hNpos.le _))
  have a6 : |∑ i, ∑ j ∈ Finset.Ioi i,
      (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
        (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))| ≤
      δ₁ / 8 * pScale N := by
    have hb : ∀ i, d i ≠ 0 → |d i| ≤ Dm ∧ |∑ j ∈ Finset.univ.erase i, c.weight N t Z j *
        (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))| ≤ L := by
      intro i hi
      have hwi : 0 < c.weight N t Z i :=
        lt_of_le_of_ne (hw i).1 (fun h => hi (hd01 i (Or.inl h.symm)))
      constructor
      · refine (hdb i).trans ?_
        have hX0 : 0 ≤ (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
            pScale N / mScale N :=
          add_nonneg (add_nonneg (inv_nonneg.2 hτ0.le) (div_nonneg (mul_nonneg
            (mul_nonneg hτ0.le hp0.le) hM0) hr0.le)) (div_nonneg hp0.le hm0.le)
        rw [hDm]
        calc CD * Real.log N ^ κD * ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N /
              r0Scale N + pScale N / mScale N)
            ≤ |CD| * Real.log N ^ κD * ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N /
              r0Scale N + pScale N / mScale N) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg hlog0 _)) hX0
          _ ≤ |CD| * Real.log N ^ κD * (3 * (N : ℝ) ^ (474 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (h5 N hN1) hlogD0
      · have hτb := b5 i hwi (tauScale N) hττ
        have hmb := b5 i hwi (mScale N) hmm
        have hCL : CL * Real.log N ^ κL * (N : ℝ) ^ (-(485 / 1000 : ℝ)) ≤
            |CL| * Real.log N ^ κL * (N : ℝ) ^ (-(485 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg hlog0 _)) (Real.rpow_nonneg hNpos.le _)
        have e : ∑ j ∈ Finset.univ.erase i, c.weight N t Z j *
            (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j)) =
            ∑ j ∈ Finset.univ.erase i, c.weight N t Z j * c.primP N (tauScale N) t (Z i) (Z j) -
            ∑ j ∈ Finset.univ.erase i, c.weight N t Z j * c.primP N (mScale N) t (Z i) (Z j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
        rw [e, hL, two_mul]
        exact (abs_sub _ _).trans ((add_le_add hτb hmb).trans (add_le_add hCL hCL))
    -- `𝔇_N w_i` is the flow derivative `d_i` or `0` (`DNop_weight_eq_or_zero`)
    have hed : ∀ i, DNop c.ω (fun s Y => c.weight N s Y i) t Z = d i ∨
        DNop c.ω (fun s Y => c.weight N s Y i) t Z = 0 := fun i =>
      DNop_weight_eq_or_zero hΦ' (hd i)
    have he𝒢 : ∀ i ∈ 𝒢, DNop c.ω (fun s Y => c.weight N s Y i) t Z = 0 := fun i hi => by
      rcases hed i with h | h
      · rw [h]; exact hd01 i (Or.inr (hw𝒢 i hi))
      · exact h
    have heb : ∀ i, DNop c.ω (fun s Y => c.weight N s Y i) t Z ≠ 0 →
        |DNop c.ω (fun s Y => c.weight N s Y i) t Z| ≤ Dm ∧
          |∑ j ∈ Finset.univ.erase i, c.weight N t Z j *
            (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))| ≤ L := by
      intro i hi
      rcases hed i with h | h
      · rw [h] at hi ⊢; exact hb i hi
      · exact absurd h hi
    have hXs : ∀ i j : Fin N, c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j)
        = c.primP N (tauScale N) t (Z j) (Z i) - c.primP N (mScale N) t (Z j) (Z i) := fun i j =>
      congrArg₂ HSub.hSub (c.primP_symm N (tauScale N) t (Z i) (Z j))
        (c.primP_symm N (mScale N) t (Z i) (Z j))
    have h : |∑ i, ∑ j ∈ Finset.Ioi i,
        (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
          c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
          (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))| ≤
        (𝒢ᶜ.card : ℝ) * (Dm * L) :=
      abs_sum_DNop_le (c.weight N t Z) (fun i => DNop c.ω (fun s Y => c.weight N s Y i) t Z)
        (fun i j => c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))
        (fun i j => DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
          c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) 𝒢 hDm0 hL0
        hXs (fun _ _ _ => rfl) he𝒢 heb
    refine h.trans (hcardX (Dm * L) (mul_nonneg hDm0 hL0) ?_)
    rw [hDm, hL]
    exact e4
  -- conclusion
  have hRQ : |Rcal c.ψ c.ω c.f N t Z - c.Qfixed N t Z| ≤ (10 * |C₆| + 1) * A * pScale N := by
    rw [hdecomp]
    obtain ⟨l1, r1⟩ := abs_le.1 a1
    obtain ⟨l2, r2⟩ := abs_le.1 a2
    obtain ⟨l3, r3⟩ := abs_le.1 hoffB
    obtain ⟨l4, r4⟩ := abs_le.1 a4
    obtain ⟨l5, r5⟩ := abs_le.1 a5
    obtain ⟨l6, r6⟩ := abs_le.1 a6
    have f1 : |C₆| * A' * pScale N ≤ 10 * |C₆| * A * pScale N := by
      have : A' ≤ 10 * A := by rw [hA']; linarith
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg C₆)) hp0.le
      linarith only [h]
    have f2 : δ₁ * pScale N ≤ A * pScale N :=
      mul_le_mul_of_nonneg_right (by linarith) hp0.le
    have f3 : (10 * |C₆| + 1) * A * pScale N = 10 * |C₆| * A * pScale N + A * pScale N := by ring
    rw [f3, abs_le]
    constructor
    · linarith only [l1, l2, l3, l4, l5, l6, r1, r2, r3, r4, r5, r6, f1, f2, mul_pos hδ₁0 hp0]
    · linarith only [l1, l2, l3, l4, l5, l6, r1, r2, r3, r4, r5, r6, f1, f2, mul_pos hδ₁0 hp0]
  rcases hZ' with h | h
  · exact absurd h (not_lt.2 hPbound)
  · exact absurd h (not_lt.2 hRQ)

end CoulombCutoff
