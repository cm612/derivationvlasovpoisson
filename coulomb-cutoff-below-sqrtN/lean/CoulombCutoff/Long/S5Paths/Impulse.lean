module

public import CoulombCutoff.Long.S5Paths.Connectivity
public import CoulombCutoff.Long.S5Paths.ImpulseAux

/-!
# rev3 §5.2: the group-level impulse argument (node B.5.4)

Realises L1611-1670 (the deterministic part).  Intervals of length `Δ`, `η_a = C_* 2^a η`; groups
formed by connecting initial marks within `200 L_T η_a`; at a contact `|X_i - X_j| ≤ b` between
groups the relative speed `w_*` is at least `100 η_a`; if `A` is the maximal variation of the
relative velocity from its contact value, comparison with the characteristics gives
`A ≤ 4η_a + ‖∇E‖_∞ Δ (b + 2η_a + Δ(w_* + A))`, whence `A ≤ w_*/4` for `Δ` small; projection
bounds the time within distance `l` by `C l/w_*`; the absolute impulse on a shell of radius
`l ≥ ε` is at most `C/(N l w_*)`, the total at most `C η²/w_*`; faster contacts cost `O(η²/N)`;
on `[0,T]` an extra factor `O(1 + T/Δ)`.

Lean form: two deterministic lemmas.  `contact_speed_stable`: for every `Λ ≥ 0` there is `Δ₀ > 0`
such that for `0 < Δ ≤ Δ₀`, `0 < η_a`, `0 ≤ b ≤ η_a`, `w ≥ 100 η_a` and `0 ≤ A` with
`A ≤ 4η_a + Λ Δ (b + 2η_a + Δ(w + A))` one has `A ≤ w/4` (`Λ = ‖∇E‖_∞`; the paper's "`b ≪ η_a`"
is `b ≤ η_a`).  `impulse_of_speed`: if `R` is differentiable on `J = [t_0, t_1]` with
`⟨Ṙ, e⟩ ≥ w/2` for a unit vector `e`, then (with `C'` depending only on `C`, `η² = 1/(Nε)`) the
time within distance `l` is `≤ C' l/w`, the impulse `∫ (C/N)(ε + |R|)⁻²` on the shell
`l ≤ |R| ≤ 2l` (`l ≥ ε`) is `≤ C'/(N l w)`, on the ball `|R| ≤ ε` it is `≤ C'/(N ε w)`, the total is
`≤ C' η²/w`, `≤ C' η²/η_a` at a contact between groups (`w ≥ 100 η_a`, the low-speed clause) and
`≤ C' η²/N²` for `w ≥ N²`; `faster_contacts`: per particle the contacts at speeds `≥ N²` cost
`O(η²/N)`.  The group-formation and bookkeeping steps (components of size `≤ m_D` and diameter
`O(η_a)`, `L_T`, the factor `O(1 + T/Δ)`) are covered by B.5.3 and the proof of Proposition 6
(B.5.11) and are not restated.
Differs from the paper: the projection lemma is stated with the sharp hypothesis `⟨Ṙ, e⟩ ≥ w/2`
instead of "`A ≤ w_*/4`" (equivalent for `e = Ṙ(contact)/w_*`).

Main declarations: `contact_speed_stable`, `impulse_of_speed`, `faster_contacts`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `A ≤ w/4` for small `Δ` (rev3 L1627-1634; B.5.4). -/
theorem contact_speed_stable (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
    ∀ Δ ηa b w A : ℝ, 0 < Δ → Δ ≤ Δ₀ → 0 < ηa → 0 ≤ b → b ≤ ηa → 100 * ηa ≤ w → 0 ≤ A →
      A ≤ 4 * ηa + Λ * Δ * (b + 2 * ηa + Δ * (w + A)) → A ≤ w / 4 := by
  refine ⟨1 / (10 * (Λ + 1)), by positivity, ?_⟩
  intro Δ ηa b w A hΔ hΔ₀ hηa hb hbη hw hA hAle
  have hΛ1 : 0 < Λ + 1 := by linarith
  have h1 : (Λ + 1) * Δ ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_left hΔ₀ hΛ1.le
    rwa [show (Λ + 1) * (1 / (10 * (Λ + 1))) = 1 / 10 by field_simp] at this
  have hx : Λ * Δ ≤ 1 / 10 := by nlinarith
  have hΔ1 : Δ ≤ 1 / 10 := by nlinarith
  have hY : 0 ≤ b + 2 * ηa + Δ * (w + A) := by
    have : 0 ≤ w := by linarith
    positivity
  have h2 : Λ * Δ * (b + 2 * ηa + Δ * (w + A)) ≤ 1 / 10 * (b + 2 * ηa + Δ * (w + A)) :=
    mul_le_mul_of_nonneg_right hx hY
  have h3 : Δ * (w + A) ≤ 1 / 10 * (w + A) :=
    mul_le_mul_of_nonneg_right hΔ1 (by linarith)
  linarith

/-- **Impulse of a sustained approach** (rev3 L1634-1641; B.5.4).  Let the relative position `R`
move on `I = [t_0, t_1]` with `⟨Ṙ, e⟩ ≥ w/2` for a unit vector `e` (the conclusion
`A ≤ w_*/4` of `contact_speed_stable`), and let the force be at most `C (ε + |R|)⁻²/N`.  Then, with
`C'` depending only on `C` and `η² = (Nε)⁻¹`:
1. the time spent within distance `l` is at most `C' l/w` ("projection bounds the time spent within
   distance `l` by `C l/w_*`");
2. the absolute impulse on the shell `l ≤ |R| ≤ 2l` of radius `l ≥ ε` is at most `C'/(N l w)`,
   and on the ball `|R| ≤ ε` at most `C'/(N ε w)` (the dyadic shells "including the ball at `ε`");
3. the total absolute impulse is at most `C' η²/w`;
4. (low speeds, L1656-1659) at a contact between groups, `w ≥ 100 η_a`, it is at most
   `C' η²/η_a`;
5. (faster contacts, L1638-1639) for `w ≥ N²` it is at most `C' η²/N²` (per particle `O(η²/N)`,
   `faster_contacts`). -/
theorem impulse_of_speed (C : ℝ) : ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε w : ℝ, 0 < ε → 0 < w →
    ∀ R R' : ℝ → Pos, ∀ e : Pos, ‖e‖ = 1 → ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s) →
      (∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) →
        (∀ l : ℝ, 0 ≤ l →
          volume {s | s ∈ Set.Icc t₀ t₁ ∧ ‖R s‖ ≤ l} ≤ ENNReal.ofReal (C' * l / w)) ∧
        (∀ l : ℝ, ε ≤ l →
          ∫ s in t₀..t₁, Set.indicator {s | l ≤ ‖R s‖ ∧ ‖R s‖ ≤ 2 * l}
            (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))) s ≤ C' / (N * l * w)) ∧
        (∫ s in t₀..t₁, Set.indicator {s | ‖R s‖ ≤ ε}
            (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))) s ≤ C' / (N * ε * w)) ∧
        (∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / w) ∧
        (∀ ηa : ℝ, 0 < ηa → 100 * ηa ≤ w →
          ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / ηa) ∧
        ((N : ℝ) ^ 2 ≤ w →
          ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / (N : ℝ) ^ 2) := by
  refine ⟨32 * (|C| + 1), ?_⟩
  intro N hN ε w hε hw R R' e he t₀ t₁ ht hR hsp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hNε : 0 < (N : ℝ) * ε := mul_pos hN0 hε
  have hK0 : 0 ≤ |C| / N := div_nonneg hC0 hN0.le
  have hp : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (fun t => inner ℝ (R t) e) (inner ℝ (R' s) e) s :=
    fun s hs => proj_hasDerivAt (hR s hs)
  have htot : ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤
      32 * (|C| + 1) * ((N : ℝ) * ε)⁻¹ / w := by
    refine (impulse_total_le (C := C) hN0 hε hw ht he hR hsp).trans ?_
    rw [show |C| / N * (4 / (w * ε)) = 4 * |C| * ((N : ℝ) * ε)⁻¹ / w by field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hNε.le)) hw.le
  have hX : 0 ≤ 32 * (|C| + 1) * ((N : ℝ) * ε)⁻¹ := by
    have := inv_nonneg.2 hNε.le
    positivity
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_, htot, fun ηa hηa hηw => ?_, fun hNw => ?_⟩
  · refine (proj_time_le hw he hR hsp).trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hw.le
  · have hl0 : 0 < l := hε.trans_le hl
    have hI := integral_le_of_le_proj
      (F := Set.indicator {s | l ≤ ‖R s‖ ∧ ‖R s‖ ≤ 2 * l}
        (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))))
      (K := |C| / N * 16) (δ := 2 * l) (mul_nonneg hK0 (by norm_num)) (by positivity) hw ht hp hsp
      (fun s _ => ?_)
    · refine hI.trans ?_
      rw [show |C| / N * 16 * (4 / (w * (2 * l))) = 32 * |C| / (N * l * w) by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hq : 0 ≤ ((2 * l + |inner ℝ (R s) e|) ^ 2)⁻¹ := by positivity
      by_cases hs : s ∈ {s | l ≤ ‖R s‖ ∧ ‖R s‖ ≤ 2 * l}
      · rw [Set.indicator_of_mem hs]
        have h1 := abs_inner_unit_le (x := R s) he
        have hR0 : 0 < ε + ‖R s‖ := by linarith [norm_nonneg (R s)]
        rw [mul_assoc]
        refine mul_le_abs_mul hN0 (Real.rpow_nonneg hR0.le _) ?_
        rw [rpow_neg_two_eq hR0]
        exact inv_sq_le_sixteen (by positivity) (by linarith [hs.1, hs.2])
      · rw [Set.indicator_of_notMem hs]
        exact mul_nonneg (mul_nonneg hK0 (by norm_num)) hq
  · have hI := integral_le_of_le_proj
      (F := Set.indicator {s | ‖R s‖ ≤ ε} (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))))
      (K := |C| / N) (δ := ε) hK0 hε hw ht hp hsp (fun s _ => ?_)
    · refine hI.trans ?_
      rw [show |C| / N * (4 / (w * ε)) = 4 * |C| / (N * ε * w) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · by_cases hs : s ∈ {s | ‖R s‖ ≤ ε}
      · rw [Set.indicator_of_mem hs]
        exact mul_le_abs_mul hN0 (Real.rpow_nonneg (by linarith [norm_nonneg (R s)]) _)
          (inv_sq_norm_le_proj he hε le_rfl)
      · rw [Set.indicator_of_notMem hs]
        have : 0 ≤ ((ε + |inner ℝ (R s) e|) ^ 2)⁻¹ := by positivity
        exact mul_nonneg hK0 this
  · exact htot.trans (div_le_div_of_nonneg_left hX hηa (by linarith))
  · exact htot.trans (div_le_div_of_nonneg_left hX (pow_pos hN0 2) hNw)

/-- **Faster contacts** (rev3 L1638-1639, "faster contacts cost `O(η²/N)` per particle"; B.5.4): the
contacts of one particle with the labels `j ∈ P` at relative speeds `w_j ≥ N²` (each a sustained
approach as in `impulse_of_speed`) have total absolute impulse at most `C' η²/N`, `C'` depending
only on `C`. -/
theorem faster_contacts (C : ℝ) : ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
    ∀ P : Finset (Fin N), ∀ w : Fin N → ℝ, ∀ R R' : Fin N → ℝ → Pos, ∀ e : Fin N → Pos,
    ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      (∀ j ∈ P, (N : ℝ) ^ 2 ≤ w j ∧ ‖e j‖ = 1 ∧
        (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (R j) (R' j s) s) ∧
        (∀ s ∈ Set.Icc t₀ t₁, w j / 2 ≤ inner ℝ (R' j s) (e j))) →
      ∑ j ∈ P, ∫ s in t₀..t₁, C / N * (ε + ‖R j s‖) ^ (-(2 : ℝ)) ≤
        C' * ((N : ℝ) * ε)⁻¹ / N := by
  refine ⟨4 * |C|, ?_⟩
  intro N hN ε hε P w R R' e t₀ t₁ ht hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2ε : 0 < (N : ℝ) ^ 2 * ε := mul_pos (pow_pos hN0 2) hε
  have hK0 : 0 ≤ |C| / N := div_nonneg (abs_nonneg C) hN0.le
  have hterm : ∀ j ∈ P, ∫ s in t₀..t₁, C / N * (ε + ‖R j s‖) ^ (-(2 : ℝ)) ≤
      |C| / N * (4 / ((N : ℝ) ^ 2 * ε)) := by
    intro j hj
    obtain ⟨hwj, hej, hRj, hspj⟩ := hP j hj
    have hw0 : 0 < w j := lt_of_lt_of_le (pow_pos hN0 2) hwj
    refine (impulse_total_le hN0 hε hw0 ht hej hRj hspj).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hN2ε
      (mul_le_mul_of_nonneg_right hwj hε.le)) hK0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.card : ℝ) ≤ N := by
    have := P.card_le_univ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc (P.card : ℝ) * (|C| / N * (4 / ((N : ℝ) ^ 2 * ε)))
      ≤ N * (|C| / N * (4 / ((N : ℝ) ^ 2 * ε))) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hK0 (div_nonneg (by norm_num) hN2ε.le))
    _ = 4 * |C| * ((N : ℝ) * ε)⁻¹ / N := by field_simp

end CoulombCutoff
