module

public import RepulsiveChaos.Step.Exterior.Asym
public import RepulsiveChaos.Step.Exterior.Row
public import RepulsiveChaos.Step.Exterior.Count

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory

/-- Numerical bound for the single-tuple Bernstein parameter `b = sepB`. -/
lemma sepB_le (Cd cd c₀ D p : ℝ) (q : ℕ) (hc₀ : 0 < c₀) (hD : 0 < D)
    (hp1 : 1 ≤ p) (hq2 : (q : ℝ) ≤ 2 * p) (hpD2 : p * D ^ 2 ≤ 1)
    (hrb : 0 ≤ rhoBound Cd cd) (hvol : 0 ≤ ballVol) :
    sepB Cd cd (c₀ * D / 4) (p * D) (D ^ 3) q ≤
      (16 / c₀ ^ 2 + 8 + 2 * (rhoBound Cd cd * (3 * ballVol) + 1)) * D := by
  unfold sepB
  have hM0nn : 0 ≤ rhoBound Cd cd * (3 * ballVol) + 1 := by
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hvol); linarith
  have hD3 : 0 < D ^ 3 := by positivity
  rw [abs_of_pos hD3]
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hp0 : 0 < p := by linarith
  have T1 : D ^ 3 * ((c₀ * D / 4) ^ 2)⁻¹ = 16 / c₀ ^ 2 * D := by
    field_simp <;> ring
  have T2 : D ^ 3 * ((q : ℝ) * ((p * D / 2) ^ 2)⁻¹) = 4 * q * D / p ^ 2 := by
    field_simp <;> ring
  have hqp2 : (q : ℝ) ≤ 2 * p ^ 2 := by nlinarith
  have hT2 : 4 * (q : ℝ) * D / p ^ 2 ≤ 8 * D := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hqp2 hD.le
    nlinarith
  have hq2' : (q : ℝ) * D ^ 2 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hq2 (sq_nonneg D)
    nlinarith
  have T3 : D ^ 3 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1)) ≤
      2 * (rhoBound Cd cd * (3 * ballVol) + 1) * D := by
    have e : D ^ 3 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1)) =
        ((q : ℝ) * D ^ 2) * (D * (rhoBound Cd cd * (3 * ballVol) + 1)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hq2' (mul_nonneg hD.le hM0nn)
    nlinarith
  rw [mul_add, mul_add]
  calc D ^ 3 * ((c₀ * D / 4) ^ 2)⁻¹ + D ^ 3 * ((q : ℝ) * ((p * D / 2) ^ 2)⁻¹) +
        D ^ 3 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1))
      ≤ 16 / c₀ ^ 2 * D + 8 * D + 2 * (rhoBound Cd cd * (3 * ballVol) + 1) * D := by
        rw [T1, T2]; linarith
    _ = (16 / c₀ ^ 2 + 8 + 2 * (rhoBound Cd cd * (3 * ballVol) + 1)) * D := by ring

/-- Numerical bound for `N · sepV`. -/
lemma sepV_le (Cd cd c₀ N D p : ℝ) (q : ℕ) (hc₀ : 0 < c₀) (hD : 0 < D)
    (hNc : N * D ^ 3 = 1) (hp1 : 1 ≤ p) (hq2 : (q : ℝ) ≤ 2 * p)
    (hrb : 0 ≤ rhoBound Cd cd) (hvol : 0 ≤ ballVol) :
    N * sepV Cd cd (c₀ * D / 4) (p * D) (D ^ 3) q ≤
      (12 / c₀ + 48) * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 := by
  unfold sepV
  have hN' : N = 1 / D ^ 3 := (eq_div_iff (by positivity)).2 hNc
  subst hN'
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hp0 : 0 < p := by linarith
  have hX : 0 ≤ rhoBound Cd cd * ballVol := mul_nonneg hrb hvol
  have hE : 1 / D ^ 3 * ((D ^ 3) ^ 2 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * (c₀ * D / 4)⁻¹)) +
      (q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / (p * D))))) =
      D ^ 3 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * (c₀ * D / 4)⁻¹))) +
      D ^ 3 * ((q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / (p * D)))) := by
    field_simp <;> ring
  have hA : D ^ 3 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * (c₀ * D / 4)⁻¹))) =
      12 / c₀ * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 := by
    field_simp <;> ring
  have hB : D ^ 3 * ((q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / (p * D)))) =
      24 * (rhoBound Cd cd * ballVol) * ((q : ℝ) ^ 2 / p) * D ^ 2 := by
    field_simp <;> ring
  have hqp : (q : ℝ) ^ 2 / p ≤ 2 * q := by
    rw [div_le_iff₀ hp0]
    nlinarith
  have hB2 : 24 * (rhoBound Cd cd * ballVol) * ((q : ℝ) ^ 2 / p) * D ^ 2 ≤
      48 * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 := by
    have := mul_le_mul_of_nonneg_left hqp
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hX) (sq_nonneg D))
    nlinarith
  rw [hE, hA, hB]
  have hfin : (12 / c₀ + 48) * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 =
      12 / c₀ * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 +
        48 * (rhoBound Cd cd * ballVol) * (q : ℝ) * D ^ 2 := by ring
  rw [hfin]
  linarith [hB2]

/-- Numerical bound for the row Bernstein threshold `rowThr` at `c = D³`, `r = c₀D/4`. -/
lemma rowThr_le (Cd cd c₀ a D p : ℝ) (n : ℕ) (N : ℝ) (hc₀ : 0 < c₀) (hD : 0 < D) (hD1 : D ≤ 1)
    (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hn : (n : ℝ) ≤ N) (hND : N * D ^ 3 = 1)
    (hrb : 0 ≤ rhoBound Cd cd) (hvol : 0 ≤ ballVol) :
    rowThr n Cd cd (c₀ * D / 4) (D ^ 3) ((a + 2) * p) ≤
      Real.sqrt 3 * ((2 * (24 * (rhoBound Cd cd) * ballVol / c₀ + 2 * (rhoBound Cd cd * (3 * ballVol) + 1) ^ 2) * (a + 2) + 1) +
        2 / 3 * (16 / c₀ ^ 2 + (rhoBound Cd cd * (3 * ballVol) + 1)) * (a + 2)) * (D * p) := by
  unfold rowThr
  set X := rhoBound Cd cd with hX
  set V := ballVol with hV
  set M0 := X * (3 * V) + 1 with hM0
  set Kv := 24 * X * V / c₀ + 2 * M0 ^ 2 with hKv
  have hM0nn : 0 ≤ M0 := by rw [hM0]; have := mul_nonneg hrb (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hvol); linarith
  have hKvnn : 0 ≤ Kv := by rw [hKv]; have := mul_nonneg (mul_nonneg hrb hvol) (by norm_num : (0:ℝ) ≤ 24); positivity
  have hD5 : D ^ 6 ≤ D ^ 5 := by
    have : D ^ 6 = D ^ 5 * D := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hD1
  have hcV : cVar Cd cd (c₀ * D / 4) (D ^ 3) ≤ D ^ 5 * Kv := by
    unfold cVar
    have e : (D ^ 3) ^ 2 * (2 * (X * (3 * V * (c₀ * D / 4)⁻¹)) + 2 * M0 ^ 2) =
        D ^ 5 * (24 * X * V / c₀) + D ^ 6 * (2 * M0 ^ 2) := by
      rw [hM0]; field_simp; ring
    rw [e, hKv]
    have h2 : D ^ 6 * (2 * M0 ^ 2) ≤ D ^ 5 * (2 * M0 ^ 2) :=
      mul_le_mul_of_nonneg_right hD5 (by positivity)
    nlinarith
  have hn_cV : (n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3) ≤ Kv * D ^ 2 := by
    have h0 : 0 ≤ cVar Cd cd (c₀ * D / 4) (D ^ 3) := by
      unfold cVar; positivity
    have h1 := mul_le_mul hn hcV h0 (by linarith)
    have e : N * (D ^ 5 * Kv) = Kv * D ^ 2 := by
      have : N * (D ^ 5 * Kv) = (N * D ^ 3) * (D ^ 2 * Kv) := by ring
      rw [this, hND]; ring
    linarith
  set t' := (a + 2) * p with ht'
  have ht'nn : 0 ≤ t' := by rw [ht']; nlinarith
  have hsq : Real.sqrt (2 * ((n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3)) * t') ≤
      D * (2 * Kv * (a + 2) * p + 1) := by
    have hY : 2 * ((n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3)) * t' ≤ D ^ 2 * (2 * Kv * (a + 2) * p) := by
      have := mul_le_mul_of_nonneg_right hn_cV (by linarith : (0:ℝ) ≤ 2 * t')
      rw [ht'] at this ⊢
      nlinarith
    have hY0 : 0 ≤ 2 * ((n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3)) * t' := by
      have : 0 ≤ cVar Cd cd (c₀ * D / 4) (D ^ 3) := by unfold cVar; positivity
      have : (0:ℝ) ≤ n := by positivity
      positivity
    have hrhs : 0 ≤ D * (2 * Kv * (a + 2) * p + 1) := by
      have : 0 ≤ Kv * (a + 2) * p := by
        have : 0 ≤ Kv * (a + 2) := mul_nonneg hKvnn (by linarith)
        nlinarith
      nlinarith
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hsqr : (D * (2 * Kv * (a + 2) * p + 1)) ^ 2 = D ^ 2 * (2 * Kv * (a + 2) * p + 1) ^ 2 := by ring
    rw [hsqr]
    have hYs : 2 * Kv * (a + 2) * p ≥ 0 := by nlinarith
    have : D ^ 2 * (2 * Kv * (a + 2) * p) ≤ D ^ 2 * (2 * Kv * (a + 2) * p + 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      nlinarith
    linarith
  have hcB : cBound Cd cd (c₀ * D / 4) (D ^ 3) ≤ (16 / c₀ ^ 2 + M0) * D := by
    unfold cBound
    rw [abs_of_pos (by positivity : (0:ℝ) < D ^ 3)]
    have e : D ^ 3 * ((c₀ * D / 4) ^ 2)⁻¹ = 16 / c₀ ^ 2 * D := by field_simp; ring
    have e2 : D ^ 3 * (M0) = M0 * D ^ 3 := by ring
    have hD3 : D ^ 3 ≤ D := by
      have : D ^ 3 = D * D ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg D]
    have : D ^ 3 * ((c₀ * D / 4) ^ 2)⁻¹ + D ^ 3 * M0 = 16 / c₀ ^ 2 * D + M0 * D ^ 3 := by
      rw [e]; ring
    nlinarith [mul_le_mul_of_nonneg_left hD3 hM0nn]
  have hfin : (2 / 3 : ℝ) * cBound Cd cd (c₀ * D / 4) (D ^ 3) * t' ≤
      2 / 3 * (16 / c₀ ^ 2 + M0) * (a + 2) * (D * p) := by
    have h1 := mul_le_mul_of_nonneg_right hcB ht'nn
    rw [ht'] at h1
    nlinarith
  have hsum : Real.sqrt (2 * ((n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3)) * t') +
      2 / 3 * cBound Cd cd (c₀ * D / 4) (D ^ 3) * t' ≤
      (2 * Kv * (a + 2) + 1) * (D * p) + 2 / 3 * (16 / c₀ ^ 2 + M0) * (a + 2) * (D * p) := by
    have hp1' : D * (2 * Kv * (a + 2) * p + 1) ≤ (2 * Kv * (a + 2) + 1) * (D * p) := by
      have : D * (2 * Kv * (a + 2) * p + 1) ≤ D * ((2 * Kv * (a + 2) + 1) * p) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hD.le
      nlinarith
    linarith
  have hr3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * cVar Cd cd (c₀ * D / 4) (D ^ 3)) * t') +
          2 / 3 * cBound Cd cd (c₀ * D / 4) (D ^ 3) * t')
      ≤ Real.sqrt 3 * ((2 * Kv * (a + 2) + 1) * (D * p) +
          2 / 3 * (16 / c₀ ^ 2 + M0) * (a + 2) * (D * p)) :=
        mul_le_mul_of_nonneg_left hsum hr3
    _ = _ := by ring

end RepulsiveChaos
