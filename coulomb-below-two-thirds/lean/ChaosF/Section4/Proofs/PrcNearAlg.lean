module

public import ChaosF.Section4.Proofs.PrcScaleFacts
public import ChaosF.Section4.Proofs.PrcNearB
public import ChaosF.Section4.Proofs.PrcInner

/-! # Part F, Section 4: the real-number algebra of the near prices (`S:prices`)

The bad cells of `prc_near_pairs_bad` and `prc_near_triples_bad` and the sums of
`prc_near_sum_pairs`, written as inequalities between the values `r, u, r', u'` and the scales
(`q = charge N = 1/N`, `s = N^{-9000η}`, `T = N^{18000η}`, `sc = scH N`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

/-- The bad pairs of `prc_near_pairs_bad`: `N² h r² u⁴ ≤ 2L² p` on a bad cell. -/
lemma prc_near_pair_alg {N : ℕ} (hN : 1 ≤ N) {h L p r u : ℝ} (hh : 0 < h) (hr : 0 < r) (hu : 0 < u)
    (hu2 : u ≤ 2 * L ^ 2) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hhs : h ≤ powScale (-9000) N * powScale (-9000) N)
    (hbad : h / p < (charge N / (r * u)) ^ 2 / u ∨ powScale (-9000) N < charge N / (r * u) / u) :
    (N : ℝ) ^ 2 * (h * r ^ 2 * u ^ 4) ≤ 2 * L ^ 2 * p := by
  have hp0 : 0 < p := by linarith
  have hNpos : (0 : ℝ) < N := prc_N_pos hN
  have hq : (N : ℝ) * charge N = 1 := prc_N_charge hN
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h1le : 1 ≤ 2 * L ^ 2 * p := by
    have : 1 ≤ L ^ 2 * p := one_le_mul_of_one_le_of_one_le hL2 hp
    linarith
  rcases hbad with h1 | h1
  · have e : (charge N / (r * u)) ^ 2 / u = charge N ^ 2 / (r ^ 2 * u ^ 3) := by
      rw [div_pow]
      field_simp
    rw [e] at h1
    have h2 : h * (r ^ 2 * u ^ 3) < charge N ^ 2 * p :=
      (div_lt_div_iff₀ hp0 (by positivity)).1 h1
    have h3 : r ^ 2 * u ^ 3 < charge N ^ 2 * p / h := (lt_div_iff₀ hh).2 (by linarith [mul_comm h (r ^ 2 * u ^ 3)])
    exact prc_near_bad_cell hNpos hh hp0.le hu.le hu2 (by rw [← prc_charge_eq]; exact h3)
  · have e : charge N / (r * u) / u = charge N / (r * u * u) := by rw [div_div]
    rw [e, lt_div_iff₀ (by positivity)] at h1
    have hs0 : 0 < powScale (-9000) N := prc_powScale_pos _ hN
    have hx0 : 0 ≤ (N : ℝ) * (r * u * u) := by positivity
    have hsx : powScale (-9000) N * ((N : ℝ) * (r * u * u)) < 1 := by
      calc powScale (-9000) N * ((N : ℝ) * (r * u * u))
          = (N : ℝ) * (powScale (-9000) N * (r * u * u)) := by ring
        _ < (N : ℝ) * charge N := mul_lt_mul_of_pos_left h1 hNpos
        _ = 1 := hq
    have hsx0 : 0 ≤ powScale (-9000) N * ((N : ℝ) * (r * u * u)) := by positivity
    have hsx2 : (powScale (-9000) N * ((N : ℝ) * (r * u * u))) ^ 2 < 1 := by
      nlinarith
    have hx2 : (N : ℝ) ^ 2 * (h * r ^ 2 * u ^ 4) = h * ((N : ℝ) * (r * u * u)) ^ 2 := by ring
    rw [hx2]
    have hhx : h * ((N : ℝ) * (r * u * u)) ^ 2 ≤
        powScale (-9000) N * powScale (-9000) N * ((N : ℝ) * (r * u * u)) ^ 2 :=
      mul_le_mul_of_nonneg_right hhs (by positivity)
    have e2 : powScale (-9000) N * powScale (-9000) N * ((N : ℝ) * (r * u * u)) ^ 2 =
        (powScale (-9000) N * ((N : ℝ) * (r * u * u))) ^ 2 := by ring
    linarith

/-- The pair sum `(q/(ru))²/u · N²(h r²u⁴) = h u`. -/
lemma prc_near_pair_hX {N : ℕ} (hN : 1 ≤ N) {h r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (charge N / (r * u)) ^ 2 / u * ((N : ℝ) ^ 2 * (h * r ^ 2 * u ^ 4)) = h * u := by
  have hN0 : (N : ℝ) ≠ 0 := (prc_N_pos hN).ne'
  rw [prc_charge_eq]
  field_simp

/-- The bad triples of the first kind in `prc_near_triples_bad`: with `s = N^{-9000η}`,
`T = N^{18000η}` and `N h³ sc T ≤ p`, the covering size is at most `64 L^{12} (h/sc) p`. -/
lemma prc_near_tri_bad1_alg {N : ℕ} (hN : 1 ≤ N) {h sc s T L p r u r' u' : ℝ} (hh : 0 < h)
    (hsc : 0 < sc) (hL : 1 ≤ L) (hp0 : 0 ≤ p) (hr : 0 < r) (hu : 0 < u) (hr' : 0 < r') (hu' : 0 < u')
    (hu2 : u ≤ 2 * L ^ 2) (hu2' : u' ≤ 2 * L ^ 2) (hs : 0 < s) (hsT : s * s * T = 1) (hT0 : 0 < T)
    (hpT : (N : ℝ) * h ^ 3 * sc * T ≤ p)
    (hbad : s < h * (charge N / (r' * u')) / r) :
    (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) ≤ 64 * L ^ 12 * (h / sc) * p := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (N : ℝ) * charge N = 1 := prc_N_charge hN
  have e1 : h * (charge N / (r' * u')) / r = h * charge N / (r * (r' * u')) := by
    field_simp
  rw [e1, lt_div_iff₀ (by positivity)] at hbad
  -- `y = N r r' u'` satisfies `s y < h`
  have hy0 : 0 ≤ (N : ℝ) * (r * (r' * u')) := by positivity
  have hsy : s * ((N : ℝ) * (r * (r' * u'))) < h := by
    calc s * ((N : ℝ) * (r * (r' * u'))) = (N : ℝ) * (s * (r * (r' * u'))) := by ring
      _ < (N : ℝ) * (h * charge N) := mul_lt_mul_of_pos_left hbad hNpos
      _ = h := by linear_combination h * hq
  have hsy2 : (s * ((N : ℝ) * (r * (r' * u')))) ^ 2 < h ^ 2 := by
    have h0 : 0 ≤ s * ((N : ℝ) * (r * (r' * u'))) := by positivity
    nlinarith
  have hy2 : ((N : ℝ) * (r * (r' * u'))) ^ 2 < h ^ 2 * T := by
    have e2 : ((N : ℝ) * (r * (r' * u'))) ^ 2 = (s * ((N : ℝ) * (r * (r' * u')))) ^ 2 * T := by
      linear_combination (-((N : ℝ) * (r * (r' * u'))) ^ 2) * hsT
    rw [e2]
    nlinarith
  have eX : (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) =
      (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * ((N : ℝ) * (r * (r' * u'))) ^ 2 := by
    ring
  have hu4 : u ^ 4 * u' ^ 2 ≤ 64 * L ^ 12 := by
    have a1 : u ^ 4 ≤ (2 * L ^ 2) ^ 4 := pow_le_pow_left₀ hu.le hu2 4
    have a2 : u' ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hu'.le hu2' 2
    calc u ^ 4 * u' ^ 2 ≤ (2 * L ^ 2) ^ 4 * (2 * L ^ 2) ^ 2 :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 64 * L ^ 12 := by ring
  have hX1 : (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * ((N : ℝ) * (r * (r' * u'))) ^ 2 ≤
      (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * (h ^ 2 * T) :=
    mul_le_mul_of_nonneg_left hy2.le (by positivity)
  have hX2 : (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * (h ^ 2 * T) =
      (u ^ 4 * u' ^ 2) * ((N : ℝ) * h ^ 4 * T) := by ring
  have hX3 : (u ^ 4 * u' ^ 2) * ((N : ℝ) * h ^ 4 * T) ≤ (64 * L ^ 12) * ((N : ℝ) * h ^ 4 * T) :=
    mul_le_mul_of_nonneg_right hu4 (by positivity)
  have hX4 : (N : ℝ) * h ^ 4 * T = (h / sc) * ((N : ℝ) * h ^ 3 * sc * T) := by
    field_simp
  have hX5 : (h / sc) * ((N : ℝ) * h ^ 3 * sc * T) ≤ (h / sc) * p :=
    mul_le_mul_of_nonneg_left hpT (by positivity)
  calc (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4))
      = (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * ((N : ℝ) * (r * (r' * u'))) ^ 2 := eX
    _ ≤ (N : ℝ) * h ^ 2 * (u ^ 4 * u' ^ 2) * (h ^ 2 * T) := hX1
    _ = (u ^ 4 * u' ^ 2) * ((N : ℝ) * h ^ 4 * T) := hX2
    _ ≤ (64 * L ^ 12) * ((N : ℝ) * h ^ 4 * T) := hX3
    _ = (64 * L ^ 12) * ((h / sc) * ((N : ℝ) * h ^ 3 * sc * T)) := by rw [hX4]
    _ ≤ (64 * L ^ 12) * ((h / sc) * p) := mul_le_mul_of_nonneg_left hX5 (by positivity)
    _ = 64 * L ^ 12 * (h / sc) * p := by ring

end ChaosF.Proofs
