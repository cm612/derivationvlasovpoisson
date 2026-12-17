module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Short.S4Average.TwoTime
public import CoulombCutoff.Long.S3Shift.TwoAux

/-!
# Two estimates along characteristics: `eq:two` (rev3 §3.1)

Realises `eq:two` of rev3 (L913-930, R3.3.1; node B.3.1): for `z_s = (x_s, v_s) = φ_{t+s,t}(z)`,
`R_s = x_s - x'_s`, `k_j(s) = (ε + |R_s|)^{-j}`, `j, l ∈ {2, 3}`, `|s|, |s'| ≤ 2τ log² N`:
`∫ k_j(s) k_l(s') dμ(z') ≾ (ε + |s - s'|)^{3-j-l}`, `μ = μ_t = g_t dz`. It generalises rev4
A.S4.18 (`two_time_integral_le`: `μ = f_t dz`, `s ∈ [0, τ]`, `s' = 0`, `ε = N^{-51/100}`).

Lean form: the context `shiftCtx ω χ g f φ : AvgCtx` (Stage A bundle: sign, cutoff profile `χ`,
`ψ = score g`, solution `f`, characteristics `φ`) supplies the path `z_s` (`pathAt`) and
`R_s` (`relPos c t s z z'`); `μ_t = vlasovMeasure g t`. "`≾`" is "`≲_σ L^σ` for every `σ > 0`" (D16):
the constant `C_σ` and the threshold `N₀` are chosen after `σ` and before `f, φ, N, t, s, s', z`.
Differs from the paper: `t ∈ [0, T]` (the paper: a fixed time); the profile `χ` is carried by the
context only and plays no role here; `N ≥ N₀` is needed for `2 τ log² N ≤ 1`.

Main declarations: `shiftCtx`, `two_time_integral_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Stage A bundle `AvgCtx` for the long paper: sign `ω`, profile `χ`, `ψ = score g`
(the paper's `ψ_t = ∇_v log g_t`), solution `f` and its characteristics `φ` (B.3.1). -/
noncomputable def shiftCtx (ω : ℝ) (χ : ℝ → ℝ) (g f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : AvgCtx :=
  { ω := ω, χ := χ, ψ := score g, f := f, φ := φ }

/-- **`eq:two`** (rev3 L918-930, R3.3.1; B.3.1; generalises A.S4.18). -/
theorem two_time_integral_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ s s' : ℝ, |s| ≤ 2 * tauLong β κ N * Real.log N ^ 2 →
      |s'| ≤ 2 * tauLong β κ N * Real.log N ^ 2 → ∀ j l : ℕ, (j = 2 ∨ j = 3) → (l = 2 ∨ l = 3) →
    ∀ z : Phase,
      ∫ z', (cutoffScale β N + ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos
              t s z z'‖) ^ (-(j : ℝ)) *
          (cutoffScale β N + ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos
              t s' z z'‖) ^ (-(l : ℝ))
          ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
        Cσ * lScale N ^ σ * (cutoffScale β N + |s - s'|) ^ (3 - (j : ℝ) - l) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ σ hσ
  have hω := hD.sign
  have hT := hD.time_pos
  have hdat := hD.datum
  have hβ : 1 / 2 ≤ β := hD.beta_mem.1
  have hβ1 : β ≤ 1 := by linarith [hD.beta_mem.2]
  have hκ : 0 < κ := hD.kappa_mem.1
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hdat
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hω T hT W n fin hdat
  obtain ⟨Cr, Cs, Csα, hR⟩ :=
    referenceDensity_bounds hω hT hdat hD.mollifier hD.mollifierConstant
  obtain ⟨M, V, hM0, hV0, hOrd⟩ := two_time_ordered hdat.n_gt
  obtain ⟨Cl, hCl0, hCl⟩ := log_sq_le_lScale hσ
  set L : ℝ := |C1| with hLdef
  have hL0 : 0 ≤ L := abs_nonneg _
  set K : ℝ := |Cr| * Cw * Cw with hKdef
  have hK0 : 0 ≤ K := by positivity
  set Ccore : ℝ := 512 * (K * M + K * V) + 128 * (K * M + 1) + 8 with hCcore
  have hCcore0 : 0 ≤ Ccore := by positivity
  obtain ⟨N₁, hN₁⟩ := two_tau_log_sq_le hβ hκ (δ := 1 / (8 * (L + 1))) (by positivity)
  refine ⟨Ccore * 16 * Cl, max N₁ 3, ?_⟩
  intro f φ hsol N hN t ht s s' hs hs' j l hj hl z
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  have hRN := hR f hsol.solution hsol.initial φ hsol.characteristic N (by omega)
  obtain ⟨-, -, hRt⟩ := hRN
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  set c' := shiftCtx ω χ g f φ with hc'
  -- Lipschitz field
  have hlip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f σ x - selfField ω f σ y‖ ≤ L * ‖x - y‖ := by
    intro σ hσ x y
    have hd : Differentiable ℝ (selfField ω f σ) :=
      (hVB.field_contDiff σ hσ).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f σ) (s := Set.univ)
      (C := L) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le σ hσ x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  have hSH : ShiftHyp c' T L :=
    ⟨by simpa [hc', shiftCtx] using hω, hsol.solution, hsol.characteristic, hL0, hlip⟩
  -- pointwise and probability bounds on `g`
  have hgw : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
      g τ z ≤ K * angleBr z.2 ^ (-n) := by
    intro τ hτ z
    obtain ⟨-, -, -, -, -, -, hW, -, -⟩ := hRt τ hτ
    have h1 := hW z
    have h2 : g τ z ≤ Cr * transportedWeight W φ τ z := by
      have h3 : 0 ≤ ‖fderiv ℝ (g τ) z‖ := norm_nonneg _
      have h4 : 0 ≤ g τ z * ‖score g τ z‖ ^ 2 := by
        have := hRt τ hτ
        obtain ⟨-, hpos, -⟩ := this
        have := (hpos z).le
        positivity
      linarith
    obtain ⟨-, hwb1, hwb2⟩ := hCw f hsol.solution hsol.initial φ hsol.characteristic τ hτ z.1 z.2
    have hWt : transportedWeight W φ τ z ≤ Cw * (Cw * angleBr z.2 ^ (-n)) := by
      unfold transportedWeight
      have := mul_le_mul_of_nonneg_left hwb2 hCw0.le
      exact (by simpa using hwb1 : W (φ 0 τ z) ≤ Cw * W (z.1 - τ • z.2, z.2)).trans this
    have hWpos : 0 ≤ transportedWeight W φ τ z := (hdat.W_pos _).le
    calc g τ z ≤ Cr * transportedWeight W φ τ z := h2
      _ ≤ |Cr| * transportedWeight W φ τ z := by gcongr; exact le_abs_self _
      _ ≤ |Cr| * (Cw * (Cw * angleBr z.2 ^ (-n))) := by gcongr
      _ = K * angleBr z.2 ^ (-n) := by rw [hKdef]; ring
  have hprob : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), IsProbabilityMeasure (vlasovMeasure g τ) := by
    intro τ hτ
    obtain ⟨-, hpos, hint, -⟩ := hRt τ hτ
    exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  have hg : ∀ τ z, g τ z = initialReference ϕ Cg W fin N (c'.φ 0 τ z) := fun τ z => rfl
  -- parameters
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hε1 : cutoffScale β N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  obtain ⟨J, hJ, hJΛ⟩ := dyadic_count_long hβ1 (by linarith) hN3
  have hδ : 2 * tauLong β κ N * Real.log N ^ 2 ≤ 1 / (8 * (L + 1)) := hN₁ N hN1
  have hδ1 : 1 / (8 * (L + 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the ordered case
  have main : ∀ s s' : ℝ, |s| ≤ 2 * tauLong β κ N * Real.log N ^ 2 →
      |s'| ≤ 2 * tauLong β κ N * Real.log N ^ 2 → s ≤ s' → ∀ a b : ℕ, (a = 2 ∨ a = 3) →
      (b = 2 ∨ b = 3) →
      ∫ z', ((cutoffScale β N + ‖c'.relPos t s z z'‖) ^ a)⁻¹ *
          ((cutoffScale β N + ‖c'.relPos t s' z z'‖) ^ b)⁻¹ ∂(vlasovMeasure g t) ≤
        Ccore * 16 * Cl * lScale N ^ σ * ((cutoffScale β N + (s' - s)) ^ (a + b - 3))⁻¹ := by
    intro s s' hs hs' hss' a b ha hb
    have hsδ := (abs_le.1 (hs.trans hδ))
    have hs'δ := (abs_le.1 (hs'.trans hδ))
    have hd : s' - s ≤ 1 / (4 * (L + 1)) := by
      have : 1 / (8 * (L + 1)) + 1 / (8 * (L + 1)) = 1 / (4 * (L + 1)) := by field_simp; ring
      linarith [hsδ.1, hs'δ.2]
    have hd0 : 0 ≤ s' - s := by linarith
    have hd1 : s' - s ≤ 1 := by
      refine hd.trans ?_
      rw [div_le_one (by positivity)]; nlinarith
    have hLd : L * (s' - s) ^ 2 ≤ 1 / 4 := by
      have h1 : L * (s' - s) ≤ 1 / 4 := by
        calc L * (s' - s) ≤ L * (1 / (4 * (L + 1))) := by gcongr
          _ = L / (4 * (L + 1)) := by ring
          _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc L * (s' - s) ^ 2 = (L * (s' - s)) * (s' - s) := by ring
        _ ≤ (1 / 4) * 1 := by gcongr
        _ = 1 / 4 := by norm_num
    have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hOrd c' T L hSH g (initialReference ϕ Cg W fin N) hg K hK0 hgw hprob t s s' ht'
      (by linarith [ht.1, hsδ.1]) hss' (by linarith [ht.2, hs'δ.2]) hd1 hLd
      (cutoffScale β N) J (4 * Real.log N) a b ha hb hε hε1 hJ hJΛ z
    refine this.trans ?_
    have hX : 0 ≤ ((cutoffScale β N + (s' - s)) ^ (a + b - 3))⁻¹ := by positivity
    have hlog := hCl N (by omega)
    have h16 : (4 * Real.log N) ^ 2 ≤ 16 * (Cl * lScale N ^ σ) := by nlinarith
    calc Ccore * (4 * Real.log N) ^ 2 * ((cutoffScale β N + (s' - s)) ^ (a + b - 3))⁻¹ ≤
        Ccore * (16 * (Cl * lScale N ^ σ)) * ((cutoffScale β N + (s' - s)) ^ (a + b - 3))⁻¹ := by
          gcongr
      _ = _ := by ring
  -- conversion of the integrand and the exponent
  have hconv : ∀ (s : ℝ) (a : ℕ), ∀ z' : Phase,
      (cutoffScale β N + ‖c'.relPos t s z z'‖) ^ (-(a : ℝ)) =
        ((cutoffScale β N + ‖c'.relPos t s z z'‖) ^ a)⁻¹ := by
    intro s a z'
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hexp : ∀ (d : ℝ), 0 ≤ d → ∀ a b : ℕ, (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) →
      (cutoffScale β N + d) ^ (3 - (a : ℝ) - b) =
        ((cutoffScale β N + d) ^ (a + b - 3))⁻¹ := by
    intro d hd a b ha hb
    have h3 : (3 - (a : ℝ) - b) = -((a + b - 3 : ℕ) : ℝ) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    rw [h3, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [hconv]
  rcases le_total s s' with hss | hss
  · rw [hexp _ (abs_nonneg _) j l hj hl, abs_of_nonpos (by linarith : s - s' ≤ 0), neg_sub]
    have := main s s' hs hs' hss j l hj hl
    simpa only [mul_assoc] using this
  · rw [hexp _ (abs_nonneg _) j l hj hl, abs_of_nonneg (by linarith : 0 ≤ s - s')]
    have := main s' s hs' hs hss l j hl hj
    have e : l + j - 3 = j + l - 3 := by omega
    rw [e] at this
    refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun z' => mul_comm _ _)) ?_
    simpa only [mul_assoc] using this

end CoulombCutoff
