module

public import ChaosF.Section3.Proofs.SparseNum2

/-! # Part F, Section 3: polynomial size bounds for the scales of the sparse estimate (prefix `sn_`, `pb_`)

`PB N a x` says `N^{-a} ≤ x ≤ N^{a}` and `0 < x`.  The calculus `pb_*` propagates such bounds through products,
quotients, square roots, maxima and minima; `sn_7` applies it to the scales `ε, H, H_V, V, n(V)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real

/-- `N^{-a} ≤ x ≤ N^{a}` with `x > 0`. -/
def PB (N : ℕ) (a x : ℝ) : Prop := 0 < x ∧ (N : ℝ) ^ (-a) ≤ x ∧ x ≤ (N : ℝ) ^ a

lemma pb_mono {N : ℕ} (hN : 2 ≤ N) {a b x : ℝ} (h : PB N a x) (hab : a ≤ b) : PB N b x := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  exact ⟨h.1, le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) h.2.1,
    le_trans h.2.2 (Real.rpow_le_rpow_of_exponent_le h1 hab)⟩

lemma pb_mul {N : ℕ} (hN : 2 ≤ N) {a b x y : ℝ} (h : PB N a x) (h' : PB N b y) : PB N (a + b) (x * y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨mul_pos h.1 h'.1, ?_, ?_⟩
  · rw [show -(a + b) = -a + -b by ring, Real.rpow_add hN0]
    exact mul_le_mul h.2.1 h'.2.1 (sn_pow_pos hN _).le h.1.le
  · rw [Real.rpow_add hN0]
    exact mul_le_mul h.2.2 h'.2.2 h'.1.le (sn_pow_pos hN _).le

lemma pb_div {N : ℕ} (hN : 2 ≤ N) {a b x y : ℝ} (h : PB N a x) (h' : PB N b y) : PB N (a + b) (x / y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨div_pos h.1 h'.1, ?_, ?_⟩
  · have e : (N : ℝ) ^ (-(a + b)) = (N : ℝ) ^ (-a) / (N : ℝ) ^ b := by
      rw [show -(a + b) = -a + -b by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le b, div_eq_mul_inv]
    rw [e]
    exact div_le_div₀ h.1.le h.2.1 h'.1 h'.2.2
  · have e : (N : ℝ) ^ (a + b) = (N : ℝ) ^ a / (N : ℝ) ^ (-b) := by
      rw [Real.rpow_add hN0, Real.rpow_neg hN0.le, div_eq_mul_inv, inv_inv]
    rw [e]
    exact div_le_div₀ (sn_pow_pos hN _).le h.2.2 (sn_pow_pos hN _) h'.2.1

lemma sn_sqrt_rpow {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : Real.sqrt ((N : ℝ) ^ a) = (N : ℝ) ^ (a / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
  congr 1; ring

lemma pb_sqrt {N : ℕ} (hN : 2 ≤ N) {a x : ℝ} (h : PB N a x) : PB N (a / 2) (Real.sqrt x) := by
  refine ⟨Real.sqrt_pos.2 h.1, ?_, ?_⟩
  · have e : (N : ℝ) ^ (-a) = (N : ℝ) ^ (-a) := rfl
    have h1 := Real.sqrt_le_sqrt h.2.1
    rw [sn_sqrt_rpow hN] at h1
    rw [show -(a / 2) = (-a) / 2 by ring]
    exact h1
  · have h1 := Real.sqrt_le_sqrt h.2.2
    rw [sn_sqrt_rpow hN] at h1
    exact h1

lemma pb_max {N : ℕ} {a x y : ℝ} (h : PB N a x) (h' : PB N a y) : PB N a (max x y) :=
  ⟨lt_max_of_lt_left h.1, le_trans h.2.1 (le_max_left _ _), max_le h.2.2 h'.2.2⟩

lemma pb_min {N : ℕ} {a x y : ℝ} (h : PB N a x) (h' : PB N a y) : PB N a (min x y) :=
  ⟨lt_min h.1 h'.1, le_min h.2.1 h'.2.1, le_trans (min_le_left _ _) h.2.2⟩

lemma pb_add {N : ℕ} (hN : 2 ≤ N) {a x y : ℝ} (h : PB N a x) (h' : PB N a y) : PB N (a + 1) (x + y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨add_pos h.1 h'.1, ?_, ?_⟩
  · have e : (N : ℝ) ^ (-(a + 1)) ≤ (N : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith [h.2.1, h'.1]
  · have e : (N : ℝ) ^ (a + 1) = (N : ℝ) ^ a * N := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [e]
    nlinarith [h.2.2, h'.2.2, sn_pow_pos hN a]

lemma pb_one {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) : PB N a 1 :=
  ⟨one_pos, sn_pow_le_one hN (by linarith), sn_pow_one_le hN ha⟩

lemma pb_two {N : ℕ} (hN : 2 ≤ N) : PB N 1 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨by norm_num, ?_, ?_⟩
  · have := sn_pow_le_one hN (a := -1) (by norm_num)
    linarith
  · rw [Real.rpow_one]; exact hN2

lemma pb_rpow {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) : PB N a ((N : ℝ) ^ a) :=
  ⟨sn_pow_pos hN a, le_trans (sn_pow_le_one hN (by linarith)) (sn_pow_one_le hN ha), le_rfl⟩

lemma pb_rpow_neg {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) : PB N a ((N : ℝ) ^ (-a)) :=
  ⟨sn_pow_pos hN _, le_rfl, sn_pow_le_one hN (by linarith) |>.trans (sn_pow_one_le hN ha)⟩

lemma pb_pow {N : ℕ} (hN : 2 ≤ N) {a x : ℝ} (h : PB N a x) : PB N (2 * a) (x ^ 2) := by
  have := pb_mul hN h h
  rw [sq, show 2 * a = a + a by ring]
  exact this

/-- **Polynomial size bounds** (`sn_7`): for `W_r ≤ V ≤ 2R_max`, the quantities `ε, H, H_V, V, n(V)` lie between `N^{-m'}` and
`N^{m'}`, with `m' = ⌈9ν + 23m + 3⌉` (depends only on `ν`, `m`). -/
lemma sn_7 (ν c C₁ : ℝ) (m : ℕ) (hν : 0 ≤ ν) :
    ∃ m' : ℕ, ∀ N : ℕ, 2 ≤ N → ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m →
      ∀ V : ℝ, P.Wr ≤ V → V ≤ 2 * P.Rmax N →
        ∀ x ∈ ({P.ε, P.H, P.HV N V, V, P.crowd N V} : Set ℝ),
          (N : ℝ) ^ (-((⌈9 * ν + 23 * (m : ℝ) + 3⌉₊ : ℕ) : ℝ)) ≤ x ∧
            x ≤ (N : ℝ) ^ (((⌈9 * ν + 23 * (m : ℝ) + 3⌉₊ : ℕ) : ℝ)) := by
  refine ⟨⌈9 * ν + 23 * (m : ℝ) + 3⌉₊, ?_⟩
  intro N hN P hPν hA V hWV hV2 x hx
  set M : ℝ := ((⌈9 * ν + 23 * (m : ℝ) + 3⌉₊ : ℕ) : ℝ) with hMdef
  have hM : 9 * ν + 23 * (m : ℝ) + 3 ≤ M := Nat.le_ceil _
  have hmm : (0 : ℝ) ≤ m := by positivity
  have hPν0 : 0 ≤ P.ν := by rw [hPν]; exact hν
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp : PB N (m : ℝ) P.p := ⟨hA.pos.1, (hA.poly P.p (by simp)).1, (hA.poly P.p (by simp)).2⟩
  have hk : PB N (m : ℝ) P.k :=
    ⟨by linarith [hA.pos.2.1], (hA.poly P.k (by simp)).1, (hA.poly P.k (by simp)).2⟩
  have hε : PB N (m : ℝ) P.ε := ⟨hA.pos.2.2.1, (hA.poly P.ε (by simp)).1, (hA.poly P.ε (by simp)).2⟩
  have hH : PB N (m : ℝ) P.H := ⟨hA.pos.2.2.2.1, (hA.poly P.H (by simp)).1, (hA.poly P.H (by simp)).2⟩
  have hWr : PB N (m : ℝ) P.Wr :=
    ⟨hA.pos.2.2.2.2.1, (hA.poly P.Wr (by simp)).1, (hA.poly P.Wr (by simp)).2⟩
  have hW : PB N (m : ℝ) P.W :=
    ⟨hA.pos.2.2.2.2.2, (hA.poly P.W (by simp)).1, (hA.poly P.W (by simp)).2⟩
  have hNu : PB N P.ν ((N : ℝ) ^ P.ν) := pb_rpow hN hPν0
  have hNnu : PB N P.ν ((N : ℝ) ^ (-P.ν)) := pb_rpow_neg hN hPν0
  -- scales
  have hS : PB N (P.ν + m + m / 2) (P.sup N) := by
    rw [sn_sup]; exact pb_div hN (pb_mul hN hNnu hW) (pb_sqrt hN hp)
  have hR0 : PB N (P.ν + 5 * m) (P.R0 N) := by
    rw [sn_R0 P N hN0 hp.1 hWr.1]
    have := pb_div hN (pb_mul hN (pb_mul hN hNnu hk) (pb_pow hN hW)) (pb_mul hN hp hWr)
    exact pb_mono hN this (le_of_eq (by ring))
  have hRmax : PB N (2 * P.ν + 5 * m) (P.Rmax N) := by
    rw [sn_Rmax]
    exact pb_mono hN (pb_mul hN hNu hR0) (le_of_eq (by ring))
  have hR1 : PB N (P.ν + m) (P.R1 N) := by
    rw [sn_R1]; exact pb_mul hN hNu hW
  -- the upper size `V ≤ 2 R_max`
  have hVb : PB N (1 + (2 * P.ν + 5 * m)) V := by
    have hV2' := pb_mul hN (pb_two hN) hRmax
    refine ⟨lt_of_lt_of_le hWr.1 hWV, ?_, ?_⟩
    · have e1 : (N : ℝ) ^ (-(1 + (2 * P.ν + 5 * m))) ≤ (N : ℝ) ^ (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      exact le_trans e1 (le_trans hWr.2.1 hWV)
    · exact le_trans hV2 hV2'.2.2
  have hVR : PB N (1 + (2 * P.ν + 5 * m)) (P.R1 N) :=
    pb_mono hN hR1 (by linarith)
  have hHV : PB N (m + ((P.ν + m) + (1 + (2 * P.ν + 5 * m)))) (P.HV N V) := by
    have hmin := pb_min (pb_one hN (a := (P.ν + m) + (1 + (2 * P.ν + 5 * m))) (by linarith))
      (pb_div hN hR1 hVb)
    exact pb_mul hN hH hmin
  have hcr : PB N (9 * P.ν + 22.5 * m + 3) (P.crowd N V) := by
    unfold Params.crowd
    have hA1 := pb_rpow_neg hN hPν0
    have hB := pb_div hN hVb hS
    have hmx := pb_max hVb (pb_mono hN hVR (le_refl _))
    have hsq := pb_pow hN hmx
    have hden := pb_mul hN hW hR0
    have hQ := pb_div hN hsq hden
    have ht := pb_mul hN (pb_mul hN hA1 hB) hQ
    exact pb_mono hN ht (by linarith)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(pb_mono hN hε (by linarith)).2.1, (pb_mono hN hε (by linarith)).2.2⟩
  · exact ⟨(pb_mono hN hH (by linarith)).2.1, (pb_mono hN hH (by linarith)).2.2⟩
  · exact ⟨(pb_mono hN hHV (by linarith)).2.1, (pb_mono hN hHV (by linarith)).2.2⟩
  · exact ⟨(pb_mono hN hVb (by linarith)).2.1, (pb_mono hN hVb (by linarith)).2.2⟩
  · exact ⟨(pb_mono hN hcr (by linarith)).2.1, (pb_mono hN hcr (by linarith)).2.2⟩

end ChaosF.Proofs
