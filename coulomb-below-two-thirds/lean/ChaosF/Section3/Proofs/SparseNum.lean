module

public import ChaosF.Section3.SparseDefs

/-! # Part F, Section 3: real-number bounds for the sparse part (prefix `sn_`)

Inequalities between the scales `R₁`, `R_flat`, `s_up`, `R₀`, `n(V)` of the sparse estimate, under the admissibility
hypotheses `P.Admissible`.  Constants depend only on `c`, `C₁` (and the exponent `m` through `sn_7`); the powers of `N`
are the exponents `ν`, `c` of the parameters. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real

lemma sn_sup (P : Params) (N : ℕ) : P.sup N = (N : ℝ) ^ (-P.ν) * P.W / Real.sqrt P.p := rfl

lemma sn_R1 (P : Params) (N : ℕ) : P.R1 N = (N : ℝ) ^ P.ν * P.W := rfl

lemma sn_Rmax (P : Params) (N : ℕ) : P.Rmax N = (N : ℝ) ^ P.ν * P.R0 N := rfl

lemma sn_R0 (P : Params) (N : ℕ) (hN : 0 < (N : ℝ)) (hp : 0 < P.p) (hWr : 0 < P.Wr) :
    P.R0 N = (N : ℝ) ^ (-P.ν) * P.k * P.W ^ 2 / (P.p * P.Wr) := by
  unfold Params.R0 Params.sup
  have hx : (N : ℝ) ^ P.ν ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hs : Real.sqrt P.p ^ 2 = P.p := Real.sq_sqrt hp.le
  simp only [Real.rpow_neg hN.le]
  rw [div_pow, mul_pow, hs]
  field_simp

/-- Algebra of `W_R0`: `a² W ≤ c (a⁻¹ k W²/(p W_r))` gives `a³ p W_r ≤ c k W`. -/
lemma sn_alg_key {a c k p W Wr : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hp : 0 < p) (hW : 0 < W) (hWr : 0 < Wr)
    (h : a ^ 2 * W ≤ c * (a⁻¹ * k * W ^ 2 / (p * Wr))) : a ^ 3 * p * Wr ≤ c * k * W := by
  have hpos : 0 < a * p * Wr := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hpos.le
  have e1 : c * (a⁻¹ * k * W ^ 2 / (p * Wr)) * (a * p * Wr) = c * k * W ^ 2 := by
    field_simp
  have e2 : a ^ 2 * W * (a * p * Wr) = (a ^ 3 * p * Wr) * W := by ring
  rw [e1, e2] at h1
  have h3 : (a ^ 3 * p * Wr) * W ≤ (c * k * W) * W := by nlinarith
  exact le_of_mul_le_mul_right h3 hW

/-- `p ≥ 1/C₁`, from `1 ≤ k ≤ C₁ p`. -/
lemma sn_p_lower (P : Params) (N : ℕ) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    1 ≤ C₁ * P.p :=
  le_trans hA.pos.2.1 hA.k_p.1

lemma sn_pow_pos {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : 0 < (N : ℝ) ^ a :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) a

lemma sn_pow_le_one {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : a ≤ 0) : (N : ℝ) ^ a ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N)) ha

lemma sn_pow_one_le {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ (N : ℝ) ^ a :=
  Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) ha

lemma sn_pow_mul_nat {N : ℕ} (hN : 2 ≤ N) (a : ℝ) (n : ℕ) : (N : ℝ) ^ (a * n) = ((N : ℝ) ^ a) ^ n :=
  Real.rpow_mul_natCast (by positivity) a n

/-- `C₁ ≥ 1` and `C₁ > 0`. -/
lemma sn_C1_ge (P : Params) (N : ℕ) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) : 1 ≤ C₁ := by
  have hp : 0 < P.p := hA.pos.1
  have hk : 1 ≤ P.k := hA.pos.2.1
  have h3 : P.k ≤ C₁ * P.p := hA.k_p.1
  have h4 : P.p ≤ C₁ * P.k := hA.k_p.2
  have hC : 0 < C₁ := by nlinarith
  nlinarith

/-- The ratio `W/W_r` through `R₀`: `N^{3ν} p W_r ≤ N^{-c} k W`. -/
lemma sn_key1 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    (N : ℝ) ^ (3 * P.ν) * P.p * P.Wr ≤ (N : ℝ) ^ (-c) * P.k * P.W := by
  obtain ⟨hp, hk, -, -, hWr, hW⟩ := hA.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < (N : ℝ) ^ P.ν := sn_pow_pos hN _
  have hy : 0 < (N : ℝ) ^ (-c) := sn_pow_pos hN _
  have hWR0 := hA.W_R0
  rw [sn_R0 P N hN0 hp hWr, Real.rpow_neg hN0.le P.ν] at hWR0
  have e2 : (N : ℝ) ^ (2 * P.ν) = ((N : ℝ) ^ P.ν) ^ 2 := by
    rw [← sn_pow_mul_nat hN]; congr 1; push_cast; ring
  have e3 : (N : ℝ) ^ (3 * P.ν) = ((N : ℝ) ^ P.ν) ^ 3 := by
    rw [← sn_pow_mul_nat hN]; congr 1; push_cast; ring
  rw [e2] at hWR0
  rw [e3]
  exact sn_alg_key hx hy (by linarith) hp hW hWr hWR0

/-- `N^{9ν} ≤ C₁³ √p`. -/
lemma sn_p_bound (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m) :
    (N : ℝ) ^ (9 * P.ν) ≤ C₁ ^ 3 * Real.sqrt P.p := by
  obtain ⟨hp, hk, -, -, hWr, hW⟩ := hA.pos
  have hkey := sn_key1 P N hN hA
  have hy : 0 < (N : ℝ) ^ (-c) := sn_pow_pos hN _
  have hy1 : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hC : 0 < C₁ := by linarith [sn_C1_ge P N hA]
  have hu : 0 < (N : ℝ) ^ (3 * P.ν) := sn_pow_pos hN _
  set u := (N : ℝ) ^ (3 * P.ν) with hu_def
  set y := (N : ℝ) ^ (-c) with hy_def
  -- u p Wr ≤ y C₁ p W, hence u Wr ≤ y C₁ W
  have h1 : u * P.Wr ≤ y * C₁ * P.W := by
    have h := mul_le_mul_of_nonneg_left hA.k_p.1 (mul_nonneg hy.le hW.le)
    have h2 : (u * P.Wr) * P.p ≤ (y * C₁ * P.W) * P.p := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hp
  have hratio := hA.ratio
  rw [div_pow, div_le_iff₀ (by positivity)] at hratio
  have h2 : (u * P.Wr) ^ 3 ≤ (y * C₁ * P.W) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (u * P.Wr) ^ 3 ≤ y ^ 3 * C₁ ^ 3 * (y * Real.sqrt P.p * P.Wr ^ 3) := by
    calc (u * P.Wr) ^ 3 ≤ (y * C₁ * P.W) ^ 3 := h2
      _ = y ^ 3 * C₁ ^ 3 * P.W ^ 3 := by ring
      _ ≤ y ^ 3 * C₁ ^ 3 * (y * Real.sqrt P.p * P.Wr ^ 3) := by
        apply mul_le_mul_of_nonneg_left hratio (by positivity)
  have hWr3 : 0 < P.Wr ^ 3 := by positivity
  have h4 : u ^ 3 ≤ y ^ 4 * C₁ ^ 3 * Real.sqrt P.p := by
    have : (u * P.Wr) ^ 3 = u ^ 3 * P.Wr ^ 3 := by ring
    rw [this] at h3
    have h5 : u ^ 3 * P.Wr ^ 3 ≤ (y ^ 4 * C₁ ^ 3 * Real.sqrt P.p) * P.Wr ^ 3 := by
      nlinarith
    exact le_of_mul_le_mul_right h5 hWr3
  have hu9 : u ^ 3 = (N : ℝ) ^ (9 * P.ν) := by
    rw [hu_def, ← sn_pow_mul_nat hN]; congr 1; ring
  rw [← hu9]
  have hy4 : y ^ 4 ≤ 1 := pow_le_one₀ hy.le hy1
  have hsq : 0 ≤ C₁ ^ 3 * Real.sqrt P.p := by positivity
  nlinarith

/-! ### Algebra of the scales in the variables `x = N^ν`, `r = √p` -/

lemma sn_neg_nu {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : (N : ℝ) ^ (-a) = ((N : ℝ) ^ a)⁻¹ :=
  Real.rpow_neg (by positivity) a

lemma sn_nu_pos {N : ℕ} (hN : 2 ≤ N) (P : Params) (hν : 0 ≤ P.ν) : 1 ≤ (N : ℝ) ^ P.ν :=
  sn_pow_one_le hN hν

lemma sn_sup_pos (P : Params) (N : ℕ) (hN : 2 ≤ N) (hp : 0 < P.p) (hW : 0 < P.W) :
    0 < P.sup N := by
  rw [sn_sup]
  have := sn_pow_pos hN (-P.ν)
  have h2 : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  positivity

lemma sn_R0_pos (P : Params) (N : ℕ) (hN : 2 ≤ N) (hp : 0 < P.p) (hk : 0 < P.k) (hW : 0 < P.W)
    (hWr : 0 < P.Wr) : 0 < P.R0 N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [sn_R0 P N hN0 hp hWr]
  have := sn_pow_pos hN (-P.ν)
  positivity

lemma sn_R1_pos (P : Params) (N : ℕ) (hN : 2 ≤ N) (hW : 0 < P.W) : 0 < P.R1 N := by
  rw [sn_R1]; exact mul_pos (sn_pow_pos hN _) hW

/-- `R₁² ≤ W R₀`, from `W_R0`. -/
lemma sn_R1sq_le (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m) :
    P.R1 N ^ 2 ≤ P.W * P.R0 N := by
  have hW := hA.pos.2.2.2.2.2
  have hR0 : 0 ≤ P.R0 N := by
    have hp := hA.pos.1
    have hk := hA.pos.2.1
    have hWr := hA.pos.2.2.2.2.1
    exact (sn_R0_pos P N hN hp (by linarith) hW hWr).le
  have hy := sn_pow_le_one hN (a := -c) (by linarith)
  have hWR0 := hA.W_R0
  have hyR : (N : ℝ) ^ (-c) * P.R0 N ≤ P.R0 N := mul_le_of_le_one_left hR0 hy
  have h1 : (N : ℝ) ^ (2 * P.ν) * P.W ≤ P.R0 N := le_trans hWR0 hyR
  rw [sn_R1]
  have e2 : (N : ℝ) ^ (2 * P.ν) = ((N : ℝ) ^ P.ν) ^ 2 := by
    rw [← sn_pow_mul_nat hN]; congr 1; push_cast; ring
  rw [mul_pow, ← e2]
  nlinarith

/-- `s·crowd/V ≤ N^{-ν}` for `V ≤ R₁` (first family). -/
lemma sn_1 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m)
    {V : ℝ} (hV : 0 < V) (hVR : V ≤ P.R1 N) :
    Real.sqrt (charge N / P.ε) * P.crowd N V / V ≤ (N : ℝ) ^ (-P.ν) := by
  have hW := hA.pos.2.2.2.2.2
  have hp := hA.pos.1
  have hS := sn_sup_pos P N hN hp hW
  have hsl := hA.s_le
  have hR1 := sn_R1sq_le P N hN hc hA
  have hR0 := sn_R0_pos P N hN hp (by linarith [hA.pos.2.1]) hW hA.pos.2.2.2.2.1
  have hQ : P.R1 N ^ 2 / (P.W * P.R0 N) ≤ 1 := (div_le_one (by positivity)).2 hR1
  have hs1 : Real.sqrt (charge N / P.ε) / P.sup N ≤ 1 := (div_le_one hS).2 hsl
  have ha : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  have key : Real.sqrt (charge N / P.ε) * P.crowd N V / V =
      (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N)) := by
    unfold Params.crowd
    rw [max_eq_right hVR]
    field_simp
  rw [key]
  have hQ0 : 0 ≤ P.R1 N ^ 2 / (P.W * P.R0 N) := by positivity
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) / P.sup N := by positivity
  calc (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N))
      ≤ (N : ℝ) ^ (-P.ν) * 1 * 1 := by gcongr
    _ = (N : ℝ) ^ (-P.ν) := by ring

/-- `1/√p ≤ C₁³ N^{-9ν}`. -/
lemma sn_inv_sqrt (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m) :
    1 / Real.sqrt P.p ≤ C₁ ^ 3 * (N : ℝ) ^ (-(9 * P.ν)) := by
  have hp := hA.pos.1
  have hsq : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  have hN9 := sn_pow_pos hN (9 * P.ν)
  rw [sn_neg_nu hN, ← div_eq_mul_inv, div_le_div_iff₀ hsq hN9]
  have := sn_p_bound P N hN hc hA
  linarith

/-- `N^{2ν} √p / k ≤ C₁⁴`. -/
lemma sn_x2r (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) :
    (N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p / P.k ≤ C₁ ^ 4 := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hsq : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : Real.sqrt P.p / P.k ≤ C₁ / Real.sqrt P.p := by
    rw [div_le_div_iff₀ hk hsq]
    have := Real.mul_self_sqrt hp.le
    nlinarith [hA.k_p.2]
  have h2 := sn_inv_sqrt P N hN hc hA
  have hpos : 0 ≤ (N : ℝ) ^ (2 * P.ν) := (sn_pow_pos hN _).le
  have hC : 0 ≤ C₁ := by linarith [sn_C1_ge P N hA]
  have e : (N : ℝ) ^ (2 * P.ν) * (N : ℝ) ^ (-(9 * P.ν)) = (N : ℝ) ^ (-(7 * P.ν)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hle : (N : ℝ) ^ (-(7 * P.ν)) ≤ 1 := sn_pow_le_one hN (by linarith)
  calc (N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p / P.k
      = (N : ℝ) ^ (2 * P.ν) * (Real.sqrt P.p / P.k) := by ring
    _ ≤ (N : ℝ) ^ (2 * P.ν) * (C₁ / Real.sqrt P.p) := by gcongr
    _ = (N : ℝ) ^ (2 * P.ν) * C₁ * (1 / Real.sqrt P.p) := by ring
    _ ≤ (N : ℝ) ^ (2 * P.ν) * C₁ * (C₁ ^ 3 * (N : ℝ) ^ (-(9 * P.ν))) := by
        gcongr
    _ = C₁ ^ 4 * ((N : ℝ) ^ (2 * P.ν) * (N : ℝ) ^ (-(9 * P.ν))) := by ring
    _ = C₁ ^ 4 * (N : ℝ) ^ (-(7 * P.ν)) := by rw [e]
    _ ≤ C₁ ^ 4 := by
        have : 0 ≤ C₁ ^ 4 := by positivity
        nlinarith

/-- `s ≤ C₁ W` where `s = √(q/ε)`. -/
lemma sn_s_W (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hν : 0 ≤ P.ν) (hA : P.Admissible N c C₁ m) :
    Real.sqrt (charge N / P.ε) ≤ C₁ * P.W := by
  have hp := hA.pos.1
  have hW := hA.pos.2.2.2.2.2
  have hsq : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  have hC1 := sn_C1_ge P N hA
  have hC1p := sn_p_lower P N hA
  have ht : 1 ≤ C₁ * Real.sqrt P.p := by
    have h0 : 0 ≤ C₁ * Real.sqrt P.p := by positivity
    have h2 : (C₁ * Real.sqrt P.p) ^ 2 = C₁ * (C₁ * P.p) := by
      rw [mul_pow, Real.sq_sqrt hp.le]; ring
    nlinarith
  have hinv : 1 / Real.sqrt P.p ≤ C₁ := by
    rw [div_le_iff₀ hsq]; linarith
  have hs := hA.s_le
  rw [sn_sup] at hs
  have hneg : (N : ℝ) ^ (-P.ν) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hpos : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  calc Real.sqrt (charge N / P.ε) ≤ (N : ℝ) ^ (-P.ν) * P.W / Real.sqrt P.p := hs
    _ = (N : ℝ) ^ (-P.ν) * P.W * (1 / Real.sqrt P.p) := by ring
    _ ≤ 1 * P.W * C₁ := by gcongr
    _ = C₁ * P.W := by ring

/-- `W ≤ R_flat`. -/
lemma sn_W_le_Rflat (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hν : 0 ≤ P.ν) (hA : P.Admissible N c C₁ m) :
    P.W ≤ P.Rflat N := by
  have hW := hA.pos.2.2.2.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : (N : ℝ) ^ (-P.ν / 4) * (N : ℝ) ^ P.ν = (N : ℝ) ^ (3 * P.ν / 4) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h1 : 1 ≤ (N : ℝ) ^ (3 * P.ν / 4) := sn_pow_one_le hN (by linarith)
  unfold Params.Rflat
  rw [sn_R1]
  calc P.W = 1 * P.W := by ring
    _ ≤ (N : ℝ) ^ (3 * P.ν / 4) * P.W := by gcongr
    _ = (N : ℝ) ^ (-P.ν / 4) * ((N : ℝ) ^ P.ν * P.W) := by rw [← e]; ring

/-- `s ≤ C₁ R_flat`. -/
lemma sn_s_Rflat (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hν : 0 ≤ P.ν) (hA : P.Admissible N c C₁ m) :
    Real.sqrt (charge N / P.ε) ≤ C₁ * P.Rflat N := by
  have h1 := sn_s_W P N hN hν hA
  have h2 := sn_W_le_Rflat P N hN hν hA
  have hC : 0 ≤ C₁ := by linarith [sn_C1_ge P N hA]
  nlinarith

/-- The identity `S Q = N^{2ν} √p W_r / k` with `S = s_up`, `Q = R₁²/(W R₀)`. -/
lemma sn_SQ (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    P.sup N * (P.R1 N ^ 2 / (P.W * P.R0 N)) = (N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p * P.Wr / P.k := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs2 : Real.sqrt P.p * Real.sqrt P.p = P.p := Real.mul_self_sqrt hp.le
  have e2 : (N : ℝ) ^ (2 * P.ν) = ((N : ℝ) ^ P.ν) ^ 2 := by
    rw [← sn_pow_mul_nat hN]; congr 1; push_cast; ring
  rw [sn_sup, sn_R1, sn_R0 P N hN0 hp hWr, sn_neg_nu hN, e2]
  have hx : (N : ℝ) ^ P.ν ≠ 0 := (sn_pow_pos hN _).ne'
  have hr : Real.sqrt P.p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  generalize Real.sqrt P.p = r at hs2 hr ⊢
  field_simp
  all_goals rw [← hs2]
  all_goals ring

/-- `s² crowd/V ≤ N^{-ν} (N^{2ν} √p/k) W_r` for `0 < V ≤ R₁`. -/
lemma sn_small (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m)
    {V : ℝ} (hV : 0 < V) (hVR : V ≤ P.R1 N) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ≤
      (N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p / P.k) * P.Wr := by
  have hW := hA.pos.2.2.2.2.2
  have hp := hA.pos.1
  have hS := sn_sup_pos P N hN hp hW
  have hsl := hA.s_le
  have hR1 := sn_R1sq_le P N hN hc hA
  have hR0 := sn_R0_pos P N hN hp (by linarith [hA.pos.2.1]) hW hA.pos.2.2.2.2.1
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
  have hsS : Real.sqrt (charge N / P.ε) ^ 2 / P.sup N ≤ P.sup N := by
    rw [div_le_iff₀ hS]; nlinarith
  have hQ0 : 0 ≤ P.R1 N ^ 2 / (P.W * P.R0 N) := by positivity
  have ha : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  have key : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V =
      (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N)) := by
    unfold Params.crowd
    rw [max_eq_right hVR]
    field_simp
  rw [key]
  have hSQ := sn_SQ P N hN hA
  calc (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N))
      ≤ (N : ℝ) ^ (-P.ν) * P.sup N * (P.R1 N ^ 2 / (P.W * P.R0 N)) := by gcongr
    _ = (N : ℝ) ^ (-P.ν) * (P.sup N * (P.R1 N ^ 2 / (P.W * P.R0 N))) := by ring
    _ = (N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p * P.Wr / P.k) := by rw [hSQ]
    _ = (N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (2 * P.ν) * Real.sqrt P.p / P.k) * P.Wr := by ring

/-- `s² crowd/V² ≤ C N^{-ν}` for `W_r ≤ V ≤ 2 R₀`, `C = C₁⁴ + 2C₁³` (second estimate of `sn_2`). -/
lemma sn_2 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hWV : P.Wr ≤ V) (hV2 : V ≤ 2 * P.R0 N) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2 ≤ (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-P.ν) := by
  have hW := hA.pos.2.2.2.2.2
  have hp := hA.pos.1
  have hWr := hA.pos.2.2.2.2.1
  have hS := sn_sup_pos P N hN hp hW
  have hR0 := sn_R0_pos P N hN hp (by linarith [hA.pos.2.1]) hW hWr
  have hx4 := sn_x2r P N hN hc hν hA
  have hC1 := sn_C1_ge P N hA
  have ha : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  have hCpos : 0 ≤ C₁ ^ 3 := by positivity
  have hC4 : 0 ≤ C₁ ^ 4 := by positivity
  rcases le_or_gt V (P.R1 N) with hVR | hVR
  · have h := sn_small P N hN hc hA hV hVR
    have h' : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ≤ (N : ℝ) ^ (-P.ν) * C₁ ^ 4 * P.Wr := by
      refine le_trans h ?_
      gcongr
    have e : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2 =
        Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V / V := by ring
    rw [e]
    have h2 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V / V ≤ (N : ℝ) ^ (-P.ν) * C₁ ^ 4 * P.Wr / V := by
      gcongr
    have h3 : (N : ℝ) ^ (-P.ν) * C₁ ^ 4 * P.Wr / V ≤ (N : ℝ) ^ (-P.ν) * C₁ ^ 4 := by
      have hpos : 0 ≤ (N : ℝ) ^ (-P.ν) * C₁ ^ 4 := by positivity
      rw [div_le_iff₀ hV]; nlinarith [mul_le_mul_of_nonneg_left hWV hpos]
    nlinarith
  · have hsq := hA.s_le
    have key2 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2 =
        (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * (V / (P.W * P.R0 N)) := by
      unfold Params.crowd
      rw [max_eq_left hVR.le]
      field_simp
    have hsS : Real.sqrt (charge N / P.ε) ^ 2 / P.sup N ≤ P.sup N := by
      rw [div_le_iff₀ hS]; nlinarith [Real.sqrt_nonneg (charge N / P.ε)]
    have hV' : V / (P.W * P.R0 N) ≤ 2 / P.W := by
      rw [div_le_div_iff₀ (by positivity) hW]; nlinarith
    have hSW : P.sup N / P.W = (N : ℝ) ^ (-P.ν) * (1 / Real.sqrt P.p) := by
      rw [sn_sup]; field_simp
    have hinv := sn_inv_sqrt P N hN hc hA
    have htu : (N : ℝ) ^ (-P.ν) * (N : ℝ) ^ (-(9 * P.ν)) ≤ 1 := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N))]
      exact sn_pow_le_one hN (by linarith)
    rw [key2]
    calc (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * (V / (P.W * P.R0 N))
        ≤ (N : ℝ) ^ (-P.ν) * P.sup N * (2 / P.W) := by gcongr
      _ = 2 * (N : ℝ) ^ (-P.ν) * (P.sup N / P.W) := by ring
      _ = 2 * (N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (-P.ν) * (1 / Real.sqrt P.p)) := by rw [hSW]
      _ ≤ 2 * (N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (-P.ν) * (C₁ ^ 3 * (N : ℝ) ^ (-(9 * P.ν)))) := by
          gcongr
      _ = 2 * C₁ ^ 3 * ((N : ℝ) ^ (-P.ν) * ((N : ℝ) ^ (-P.ν) * (N : ℝ) ^ (-(9 * P.ν)))) := by ring
      _ ≤ 2 * C₁ ^ 3 * ((N : ℝ) ^ (-P.ν) * 1) := by
          gcongr
      _ ≤ (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-P.ν) := by nlinarith

/-- `s² crowd/(W_r V) ≤ C₁⁴ N^{-ν}` for `W_r ≤ V ≤ R₁`. -/
lemma sn_3 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hVR : V ≤ P.R1 N) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) ≤ C₁ ^ 4 * (N : ℝ) ^ (-P.ν) := by
  have hWr := hA.pos.2.2.2.2.1
  have h := sn_small P N hN hc hA hV hVR
  have hx4 := sn_x2r P N hN hc hν hA
  have h' : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ≤ (N : ℝ) ^ (-P.ν) * C₁ ^ 4 * P.Wr := by
    refine le_trans h ?_
    gcongr
  have e : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) =
      Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V / P.Wr := by ring
  rw [e, div_le_iff₀ hWr]
  nlinarith [sn_pow_pos hN (-P.ν)]

end ChaosF.Proofs
