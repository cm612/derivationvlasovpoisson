module

public import ChaosF.Final.Proofs.TrjFarI1
public import ChaosF.Final.Proofs.TrjFarC
public import ChaosF.Final.Proofs.TrjFarH
public import ChaosF.Final.Proofs.TrjFarA
public import ChaosF.Final.Proofs.TrjLgA
public import ChaosF.Final.Proofs.TrjLgC
public import ChaosF.Final.Proofs.TrjNearA
public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `trj_far`: pointwise bounds between the grid times (prefix `tri_`)

For `u ∈ [s₀, s₀ + δ]` (grid time `s₀`), the far force at `u` differs from the centred field at `s₀`
by: the displacement terms (Lipschitz `K_D`, Lipschitz `E`, time modulus `tri_E_time`), and the
remainder `q (K_ε 1{r ≥ r_c} − K_D)(x(u))`, bounded by `q κ(x(s₀))` with `κ` as in `trf_abs`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma tri_D_cube {N : ℕ} (hN : 1 ≤ N) : trfD N ^ 3 = (N : ℝ)⁻¹ := by
  unfold trfD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  rw [show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- The cutoff kernel `K_D` is Lipschitz with constant `C₀ N` (uniform in `N`). -/
lemma tri_trfK_lip : ∃ C₀ : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ x y : ChaosF.Pos,
    ‖trfK N x - trfK N y‖ ≤ C₀ * (N : ℝ) * ‖x - y‖ := by
  obtain ⟨C₀, hC⟩ := CoulombCutoff.maxCutoffKernel_isCutoffKernel
  refine ⟨C₀, fun N hN x y => ?_⟩
  have hD := trfD_pos hN
  have h := (hC 1 (by simp) (trfD N) hD).lipschitz x y
  have e : ∀ z, trfK N z = CoulombCutoff.maxCutoffKernel 1 (trfD N) z := trfK_eq_maxCutoff N
  rw [e x, e y]
  refine h.trans (le_of_eq ?_)
  rw [tri_D_cube hN, inv_inv]

/-- The pair estimate: on a pair displaced by at most `r_c/4` from `a` to `b`, the far force
`q 1{r_c ≤ ‖b‖} K(b)` differs from `q K_D(b)` by at most `q κ(a)`, with `κ(a) = 8/max(r_c/2,‖a‖)²`
on `‖a‖ ≤ 2D` (and `0` beyond). -/
lemma tri_pair {N : ℕ} (hN : 1 ≤ N) (K : ChaosF.Pos → ChaosF.Pos) (rc q : ℝ) (hrc0 : 0 < rc)
    (hrcD : rc ≤ trfD N) (hq : 0 ≤ q)
    (hK : ∀ x : ChaosF.Pos, rc ≤ ‖x‖ → K x = (‖x‖ ^ 3)⁻¹ • x) (a b : ChaosF.Pos)
    (hab : ‖b - a‖ ≤ rc / 4) :
    ‖q • (if rc ≤ ‖b‖ then K b else 0) - q • trfK N b‖ ≤
      q * (if ‖a‖ ≤ 2 * trfD N then 8 / (max (rc / 2) ‖a‖) ^ 2 else 0) := by
  have hD : 0 < trfD N := trfD_pos hN
  have hκ0 : 0 ≤ (if ‖a‖ ≤ 2 * trfD N then 8 / (max (rc / 2) ‖a‖) ^ 2 else 0) := by
    split_ifs <;> positivity
  have hxy1 : ‖a‖ - ‖b‖ ≤ rc / 4 := by
    have h1 := norm_sub_norm_le a b
    rw [norm_sub_rev] at h1
    linarith
  have hxy2 : ‖b‖ - ‖a‖ ≤ rc / 4 := by
    have h1 := norm_sub_norm_le b a
    linarith
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg b
  have hx0 : 0 ≤ ‖a‖ := norm_nonneg a
  by_cases hb1 : rc ≤ ‖b‖
  · rw [if_pos hb1]
    by_cases hb2 : trfD N ≤ ‖b‖
    · have htr : trfK N b = (‖b‖ ^ 3)⁻¹ • b := by
        unfold trfK; rw [max_eq_left hb2]
      rw [hK b hb1, htr, sub_self, norm_zero]
      exact mul_nonneg hq hκ0
    · push_neg at hb2
      have hxa : ‖a‖ ≤ 2 * trfD N := by linarith
      rw [if_pos hxa, hK b hb1, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
      apply mul_le_mul_of_nonneg_left _ hq
      have hy : 0 < ‖b‖ := by linarith
      have hx : 0 < ‖a‖ := by linarith
      have hmax : max (rc / 2) ‖a‖ = ‖a‖ := max_eq_right (by linarith)
      rw [hmax]
      have hr1 : ‖(‖b‖ ^ 3)⁻¹ • b - trfK N b‖ ≤ ‖(‖b‖ ^ 3)⁻¹ • b‖ + ‖trfK N b‖ := norm_sub_le _ _
      have hr2 : ‖(‖b‖ ^ 3)⁻¹ • b‖ = (‖b‖ ^ 2)⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      have hr3 : ‖trfK N b‖ ≤ (trfD N ^ 2)⁻¹ := trfK_norm_le hN b
      have hy2 : 16 / 25 * ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith
      have hD2 : ‖a‖ ^ 2 / 4 ≤ trfD N ^ 2 := by nlinarith
      have e1 : (‖b‖ ^ 2)⁻¹ ≤ 25 / 16 * (‖a‖ ^ 2)⁻¹ := by
        have := inv_anti₀ (by positivity) hy2
        calc (‖b‖ ^ 2)⁻¹ ≤ (16 / 25 * ‖a‖ ^ 2)⁻¹ := this
          _ = 25 / 16 * (‖a‖ ^ 2)⁻¹ := by field_simp
      have e2 : (trfD N ^ 2)⁻¹ ≤ 4 * (‖a‖ ^ 2)⁻¹ := by
        have := inv_anti₀ (by positivity) hD2
        calc (trfD N ^ 2)⁻¹ ≤ (‖a‖ ^ 2 / 4)⁻¹ := this
          _ = 4 * (‖a‖ ^ 2)⁻¹ := by field_simp
      have e3 : (8 : ℝ) / ‖a‖ ^ 2 = 8 * (‖a‖ ^ 2)⁻¹ := by ring
      rw [e3]
      have hinv : 0 ≤ (‖a‖ ^ 2)⁻¹ := by positivity
      nlinarith [hr1, hr2, hr3, e1, e2, hinv]
  · rw [if_neg hb1, smul_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_left _ hq
    have hxa : ‖a‖ ≤ 2 * trfD N := by
      push_neg at hb1; linarith
    rw [if_pos hxa]
    have hr3 : ‖trfK N b‖ ≤ (trfD N ^ 2)⁻¹ := trfK_norm_le hN b
    have hmax1 : rc / 2 ≤ trfD N := by linarith
    have hmax2 : ‖a‖ ≤ 2 * trfD N := hxa
    have hM : max (rc / 2) ‖a‖ ^ 2 ≤ 4 * trfD N ^ 2 := by
      have hm : max (rc / 2) ‖a‖ ≤ 2 * trfD N := max_le (by linarith) hmax2
      have hm0 : 0 ≤ max (rc / 2) ‖a‖ := le_max_of_le_left (by linarith)
      nlinarith
    have hM0 : 0 < max (rc / 2) ‖a‖ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hD2 : max (rc / 2) ‖a‖ ^ 2 / 8 ≤ trfD N ^ 2 := by nlinarith
    have := inv_anti₀ (by positivity) hD2
    have e4 : (max (rc / 2) ‖a‖ ^ 2 / 8)⁻¹ = 8 / max (rc / 2) ‖a‖ ^ 2 := by
      rw [inv_div]
    rw [e4] at this
    exact hr3.trans this

/-- One pair: the difference of the far term at `X` and the centred term at `Y`. -/
lemma tri_pair_term {N : ℕ} (hN : 1 ≤ N) (K : ChaosF.Pos → ChaosF.Pos) (rc q L : ℝ)
    (hrc0 : 0 < rc) (hrcD : rc ≤ trfD N) (hq : 0 ≤ q)
    (hK : ∀ x : ChaosF.Pos, rc ≤ ‖x‖ → K x = (‖x‖ ^ 3)⁻¹ • x)
    (hL : ∀ x y : ChaosF.Pos, ‖trfK N x - trfK N y‖ ≤ L * ‖x - y‖) (a b : ChaosF.Pos)
    (hab : ‖b - a‖ ≤ rc / 4) :
    ‖(if rc ≤ ‖b‖ then q • K b else 0) - q • trfK N a‖ ≤
      q * (if ‖a‖ ≤ 2 * trfD N then 8 / (max (rc / 2) ‖a‖) ^ 2 else 0) + q * L * ‖b - a‖ := by
  have h1 := tri_pair hN K rc q hrc0 hrcD hq hK a b hab
  have hite : (if rc ≤ ‖b‖ then q • K b else 0) = q • (if rc ≤ ‖b‖ then K b else 0) := by
    split_ifs <;> simp
  have h2 : ‖q • trfK N b - q • trfK N a‖ ≤ q * L * ‖b - a‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    have := hL b a
    calc q * ‖trfK N b - trfK N a‖ ≤ q * (L * ‖b - a‖) := mul_le_mul_of_nonneg_left this hq
      _ = q * L * ‖b - a‖ := by ring
  rw [hite]
  calc ‖q • (if rc ≤ ‖b‖ then K b else 0) - q • trfK N a‖
      = ‖(q • (if rc ≤ ‖b‖ then K b else 0) - q • trfK N b) + (q • trfK N b - q • trfK N a)‖ := by
        congr 1; abel
    _ ≤ ‖q • (if rc ≤ ‖b‖ then K b else 0) - q • trfK N b‖ + ‖q • trfK N b - q • trfK N a‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- Sum over the labels: far term at `X` against centred term at `Y`. -/
lemma tri_sum {N : ℕ} (hN : 1 ≤ N) (K : ChaosF.Pos → ChaosF.Pos) (rc q L : ℝ)
    (hrc0 : 0 < rc) (hrcD : rc ≤ trfD N) (hq : 0 ≤ q)
    (hK : ∀ x : ChaosF.Pos, rc ≤ ‖x‖ → K x = (‖x‖ ^ 3)⁻¹ • x)
    (hL : ∀ x y : ChaosF.Pos, ‖trfK N x - trfK N y‖ ≤ L * ‖x - y‖)
    (X Y : Fin N → ChaosF.Pos) (F G : ChaosF.Pos → ChaosF.Pos)
    (hpair : ∀ i j : Fin N, i ≠ j → ‖(X i - X j) - (Y i - Y j)‖ ≤ rc / 4) :
    ∑ i, ‖(∑ j ∈ univ.erase i, (if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0)) - F (X i)‖ ≤
      ∑ i, ‖(∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)‖ +
        ∑ i, ∑ j ∈ univ.erase i, (q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) + q * L * ‖(X i - X j) - (Y i - Y j)‖) +
        ∑ i, ‖F (X i) - G (Y i)‖ := by
  have key : ∀ i : Fin N, ‖(∑ j ∈ univ.erase i, (if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0)) -
      F (X i)‖ ≤ ‖(∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)‖ +
        ∑ j ∈ univ.erase i, (q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) + q * L * ‖(X i - X j) - (Y i - Y j)‖) +
        ‖F (X i) - G (Y i)‖ := by
    intro i
    have hdec : (∑ j ∈ univ.erase i, (if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0)) - F (X i)
        = ((∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)) +
          (∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
            q • trfK N (Y i - Y j))) - (F (X i) - G (Y i)) := by
      rw [Finset.sum_sub_distrib]; abel
    have hB : ‖∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
        q • trfK N (Y i - Y j))‖ ≤ ∑ j ∈ univ.erase i, (q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) + q * L * ‖(X i - X j) - (Y i - Y j)‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hne : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 h.symm
      exact tri_pair_term hN K rc q L hrc0 hrcD hq hK hL (Y i - Y j) (X i - X j) (hpair i j hne)
    rw [hdec]
    calc ‖((∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)) +
          (∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
            q • trfK N (Y i - Y j))) - (F (X i) - G (Y i))‖
        ≤ ‖((∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)) +
          (∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
            q • trfK N (Y i - Y j)))‖ + ‖F (X i) - G (Y i)‖ := norm_sub_le _ _
      _ ≤ ‖(∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)‖ +
          ‖∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
            q • trfK N (Y i - Y j))‖ + ‖F (X i) - G (Y i)‖ := by
          have := norm_add_le ((∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i))
            (∑ j ∈ univ.erase i, ((if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0) -
              q • trfK N (Y i - Y j)))
          linarith
      _ ≤ _ := by linarith
  calc ∑ i, ‖(∑ j ∈ univ.erase i, (if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0)) - F (X i)‖
      ≤ ∑ i, (‖(∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)‖ +
        ∑ j ∈ univ.erase i, (q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) + q * L * ‖(X i - X j) - (Y i - Y j)‖) +
        ‖F (X i) - G (Y i)‖) := Finset.sum_le_sum fun i _ => key i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Between two grid times: velocities stay within `B` and positions move by at most `Bδ`. -/
lemma tri_path {N : ℕ} (hN : 1 ≤ N) {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {Z : ℝ → Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t)
    {s₀ u δ B : ℝ} (hs : s₀ ≤ u) (hd : u - s₀ ≤ δ) (hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1)
    (hB : ∀ i : Fin N, 1 + ‖(Z s₀ i).2‖ ≤ B) (i : Fin N) :
    ‖(Z u i).1 - (Z s₀ i).1‖ ≤ B * δ := by
  have hvw : ∀ w, s₀ ≤ w → w - s₀ ≤ δ → ‖(Z w i).2‖ ≤ B := by
    intro w hw1 hw2
    have h := lgc_vel_step hζ hβ0 hβ1 hN hZ i s₀ w
    rw [abs_of_nonneg (show (0 : ℝ) ≤ w - s₀ by linarith)] at h
    have h2 : 2 * (N : ℝ) ^ 2 * (w - s₀) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hw2 (by positivity)) hδ2
    have h3 := norm_sub_norm_le (Z w i).2 (Z s₀ i).2
    have := hB i
    linarith
  have hBpos : 0 ≤ B := le_trans (by positivity) (hB i)
  have key := lgc_pos_step hZ i hs (B := B) (fun w hw => hvw w hw.1 (by linarith [hw.2]))
  calc ‖(Z u i).1 - (Z s₀ i).1‖ ≤ B * (u - s₀) := key
    _ ≤ B * δ := mul_le_mul_of_nonneg_left hd hBpos

/-- The mean field: Lipschitz in `x` (constant `Cf`) and in time (constant `Ct`, `tri_E_time`). -/
lemma tri_E_all (T pad Cf cf : ℝ) : ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ f : ℝ → ChaosF.Phase → ℝ,
    BaseData T pad Cf cf f → ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ X Y : ChaosF.Pos,
      ‖ChaosF.E f u X - ChaosF.E f s Y‖ ≤ Cf * ‖X - Y‖ + Ct * |u - s| := by
  obtain ⟨Ct, hCt, hT⟩ := tri_E_time T pad Cf cf
  refine ⟨Ct, hCt.le, fun f hf u hu s hs X Y => ?_⟩
  have h1 := ChaosF.Tba.tba_field_lipschitz hf (tri_mem hf hu) X Y
  have h2 := hT f hf u hu s hs Y
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ChaosF.E f u X) (ChaosF.E f u Y) (ChaosF.E f s Y)
  linarith

/-- The pointwise bound between grid times, deterministic part. -/
lemma tri_point {N : ℕ} (hN : 1 ≤ N) (K : ChaosF.Pos → ChaosF.Pos) (rc q L : ℝ)
    (hrc0 : 0 < rc) (hrcD : rc ≤ trfD N) (hq : 0 ≤ q)
    (hK : ∀ x : ChaosF.Pos, rc ≤ ‖x‖ → K x = (‖x‖ ^ 3)⁻¹ • x) (hL0 : 0 ≤ L)
    (hL : ∀ x y : ChaosF.Pos, ‖trfK N x - trfK N y‖ ≤ L * ‖x - y‖)
    (X Y : Fin N → ChaosF.Pos) (F G : ChaosF.Pos → ChaosF.Pos) (B δ Cf Ct : ℝ)
    (hB0 : 0 ≤ B) (hδ : 0 ≤ δ) (hCt : 0 ≤ Ct) (hXY : ∀ i, ‖X i - Y i‖ ≤ B * δ)
    (hrc : 8 * (B * δ) ≤ rc)
    (hFG : ∀ i, ‖F (X i) - G (Y i)‖ ≤ Cf * (B * δ) + Ct * δ) :
    ∑ i, ‖(∑ j ∈ univ.erase i, (if rc ≤ ‖X i - X j‖ then q • K (X i - X j) else 0)) - F (X i)‖ ≤
      ∑ i, ‖(∑ j ∈ univ.erase i, q • trfK N (Y i - Y j)) - G (Y i)‖ +
        ∑ i, ∑ j ∈ univ.erase i, q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) +
        (N : ℝ) * (N : ℝ) * (q * L * (2 * (B * δ))) + (N : ℝ) * (Cf * (B * δ) + Ct * δ) := by
  have hpair2 : ∀ i j : Fin N, ‖(X i - X j) - (Y i - Y j)‖ ≤ 2 * (B * δ) := by
    intro i j
    have h1 : (X i - X j) - (Y i - Y j) = (X i - Y i) - (X j - Y j) := by abel
    rw [h1]
    linarith [norm_sub_le (X i - Y i) (X j - Y j), hXY i, hXY j]
  have hpair : ∀ i j : Fin N, i ≠ j → ‖(X i - X j) - (Y i - Y j)‖ ≤ rc / 4 := by
    intro i j _
    linarith [hpair2 i j]
  have hsum := tri_sum hN K rc q L hrc0 hrcD hq hK hL X Y F G hpair
  have hLsum : ∑ i, ∑ j ∈ univ.erase i, q * L * ‖(X i - X j) - (Y i - Y j)‖ ≤
      (N : ℝ) * (N : ℝ) * (q * L * (2 * (B * δ))) := by
    have hc : ∀ i : Fin N, ∑ j ∈ univ.erase i, q * L * (2 * (B * δ)) =
        ((N : ℝ) - 1) * (q * L * (2 * (B * δ))) := by
      intro i
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN]
      simp
    calc ∑ i, ∑ j ∈ univ.erase i, q * L * ‖(X i - X j) - (Y i - Y j)‖
        ≤ ∑ i, ∑ j ∈ univ.erase i, q * L * (2 * (B * δ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hpair2 i j) (mul_nonneg hq hL0)
      _ = ∑ i : Fin N, ((N : ℝ) - 1) * (q * L * (2 * (B * δ))) := Finset.sum_congr rfl fun i _ => hc i
      _ = (N : ℝ) * (((N : ℝ) - 1) * (q * L * (2 * (B * δ)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (N : ℝ) * (q * L * (2 * (B * δ))) := by
          have hc0 : 0 ≤ q * L * (2 * (B * δ)) :=
            mul_nonneg (mul_nonneg hq hL0) (by positivity)
          have hN0 : (0 : ℝ) ≤ N := by positivity
          have : ((N : ℝ) - 1) * (q * L * (2 * (B * δ))) ≤ (N : ℝ) * (q * L * (2 * (B * δ))) :=
            mul_le_mul_of_nonneg_right (by linarith) hc0
          calc (N : ℝ) * (((N : ℝ) - 1) * (q * L * (2 * (B * δ))))
              ≤ (N : ℝ) * ((N : ℝ) * (q * L * (2 * (B * δ)))) := mul_le_mul_of_nonneg_left this hN0
            _ = (N : ℝ) * (N : ℝ) * (q * L * (2 * (B * δ))) := by ring
  have hsplit : ∑ i, ∑ j ∈ univ.erase i, (q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0) + q * L * ‖(X i - X j) - (Y i - Y j)‖) =
      (∑ i, ∑ j ∈ univ.erase i, q * (if ‖Y i - Y j‖ ≤ 2 * trfD N then
            8 / (max (rc / 2) ‖Y i - Y j‖) ^ 2 else 0)) +
        ∑ i, ∑ j ∈ univ.erase i, q * L * ‖(X i - X j) - (Y i - Y j)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  have hE : ∑ i, ‖F (X i) - G (Y i)‖ ≤ (N : ℝ) * (Cf * (B * δ) + Ct * δ) := by
    calc ∑ i, ‖F (X i) - G (Y i)‖ ≤ ∑ _i : Fin N, (Cf * (B * δ) + Ct * δ) :=
          Finset.sum_le_sum fun i _ => hFG i
      _ = (N : ℝ) * (Cf * (B * δ) + Ct * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit] at hsum
  linarith [hsum, hLsum, hE]

/-- `K_D` is Lipschitz with a nonnegative constant `L₀ N`. -/
lemma tri_trfK_lip' : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ N : ℕ, 1 ≤ N → ∀ x y : ChaosF.Pos,
    ‖trfK N x - trfK N y‖ ≤ L₀ * (N : ℝ) * ‖x - y‖ := by
  obtain ⟨C₀, h⟩ := tri_trfK_lip
  refine ⟨|C₀|, abs_nonneg _, fun N hN x y => (h N hN x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
    (norm_nonneg _)

end ChaosF.Proofs
