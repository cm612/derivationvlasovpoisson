module

public import ChaosF.Section3.Proofs.LnTot
public import ChaosF.Section3.Proofs.LnE1e

/-! # Part F, Section 3: the pointwise line bound (prefix `e3_`, file LnE3a)

Steps i1 to i5 of the plan of `la_line_total`: the identities `g_Gp = la_GpS` and `α_i = Σ_l F_il n_il + f_i`,
the bounds `la_g ≤ (2m+2) L`, the neighbourhood and tail estimates, and `e3_point`, the bound at one time
obtained from `la_sum`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

lemma e3_sum_erase {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (A : Finset ι) (i : ι) (g : ι → M) :
    ∑ j ∈ A.erase i, g j = ∑ j ∈ A, if i ≠ j then g j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, Ne.symm h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨Ne.symm h1, h2⟩

theorem e3_Gp {ζ : ℝ → ℝ} (ε H V a : ℝ) (c : Phase) (t : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) :
    g_Gp ζ ε H V a c A γ f t = la_GpS H V a c t ε (γ t) (g_acc ζ ε A γ f t) A := by
  unfold g_Gp la_GpS
  simp only [e3_sum_erase, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j
  · simp only [if_pos h, la_cw, la_Bj, g_B, la_DT, la_T]
  · simp only [if_neg h, mul_zero, add_zero]

theorem e3_acc {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (t : ℝ) (i : Fin N) (hi : i ∈ A)
    (hd : ∀ j ∈ A, i ≠ j → (γ t i).1 ≠ (γ t j).1) :
    g_acc ζ ε A γ f t i = ∑ l ∈ A, (if l ≠ i then la_F ζ (charge N) ε ((γ t i).1 - (γ t l).1)
      • (‖(γ t i).1 - (γ t l).1‖⁻¹ • ((γ t i).1 - (γ t l).1)) else 0) + f t i := by
  unfold g_acc
  rw [e3_sum_erase, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases h : l = i
  · subst h; simp
  · have hx : (γ t i).1 - (γ t l).1 ≠ 0 := sub_ne_zero.mpr (hd l hl (Ne.symm h))
    have h1 : l ≠ i := h
    have h2 : i ≠ l := Ne.symm h
    rw [if_pos h1, if_pos h2]
    unfold la_F
    conv_lhs => rw [e_coreForce_eq hζ hε hx]
    rw [mul_smul]

theorem e3_one_le_L (hN : 2 ≤ N) : 1 ≤ logScale N := by
  show 1 ≤ Real.log (2 * (N : ℝ))
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
  apply Real.log_le_log (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  linarith

theorem e3_la_g_le {m : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hε : (N : ℝ) ^ (-(m : ℝ)) ≤ ε) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * (N : ℝ) ^ (m : ℝ)) : la_g ε r ≤ (2 * m + 2) * logScale N := by
  have hL := e3_one_le_L hN
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLdef : logScale N = Real.log (2 * (N : ℝ)) := rfl
  rw [Real.rpow_natCast] at hr
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at hε
  have hP1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hPε : 1 ≤ (N : ℝ) ^ m * ε := by
    have := mul_le_mul_of_nonneg_left hε (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ m)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hrε : r / ε ≤ 2 * ((N : ℝ) ^ m) ^ 2 := by
    rw [div_le_iff₀ hεpos]
    nlinarith
  have hQ : (N : ℝ) ^ m ≤ (2 * (N : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hpow : 1 + 2 * ((N : ℝ) ^ m) ^ 2 ≤ (2 * (N : ℝ)) ^ (2 * m + 1) := by
    have e : (2 * (N : ℝ)) ^ (2 * m + 1) = 2 * (N : ℝ) * ((2 * (N : ℝ)) ^ m) ^ 2 := by ring
    rw [e]
    nlinarith
  have hlog : Real.log (1 + r / ε) ≤ (2 * m + 1) * logScale N := by
    have h0 : 1 + r / ε ≤ 1 + 2 * ((N : ℝ) ^ m) ^ 2 := by linarith [hrε]
    have hx : 1 + r / ε ≤ (2 * (N : ℝ)) ^ (2 * m + 1) := le_trans h0 hpow
    have h1 := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    rw [hLdef]
    push_cast at h1
    linarith
  unfold la_g
  linarith

theorem e3_fst_diff_le {M : ℝ} {z : Config N} {i j : Fin N} (hi : ‖z i‖ ≤ M) (hj : ‖z j‖ ≤ M) :
    ‖(z i).1 - (z j).1‖ ≤ 2 * M := by
  calc ‖(z i).1 - (z j).1‖ ≤ ‖(z i).1‖ + ‖(z j).1‖ := norm_sub_le _ _
    _ ≤ ‖z i‖ + ‖z j‖ := add_le_add (norm_fst_le _) (norm_fst_le _)
    _ ≤ 2 * M := by linarith

lemma e3_mark_diff {H V a t : ℝ} (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) {x y : Phase}
    (hr : relSize H x y ≤ V) : ‖mark H a t x - mark H a t y‖ ≤ 4 * V := by
  have h1 : ‖x.2 - y.2‖ ≤ V := le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hH.le)) hr
  have h2 : ‖x.1 - y.1‖ / H ≤ V := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hr
  have hw : ‖(x.1 - y.1) - (t - a) • (x.2 - y.2)‖ ≤ ‖x.1 - y.1‖ + 3 * H * ‖x.2 - y.2‖ := by
    calc ‖(x.1 - y.1) - (t - a) • (x.2 - y.2)‖ ≤ ‖x.1 - y.1‖ + ‖(t - a) • (x.2 - y.2)‖ := norm_sub_le _ _
      _ = ‖x.1 - y.1‖ + |t - a| * ‖x.2 - y.2‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x.1 - y.1‖ + 3 * H * ‖x.2 - y.2‖ := by gcongr
  have hfst : ‖(mark H a t x - mark H a t y).1‖ ≤ 4 * V := by
    have e : (mark H a t x - mark H a t y).1 = H⁻¹ • ((x.1 - y.1) - (t - a) • (x.2 - y.2)) := by
      simp only [mark, Prod.fst_sub, smul_sub, sub_smul]
      abel
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hH.le]
    have e2 : H⁻¹ * (‖x.1 - y.1‖ + 3 * H * ‖x.2 - y.2‖) = ‖x.1 - y.1‖ / H + 3 * ‖x.2 - y.2‖ := by
      field_simp
    have := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hH.le)
    rw [e2] at this
    linarith
  have hsnd : ‖(mark H a t x - mark H a t y).2‖ ≤ 4 * V := by
    simp only [mark, Prod.snd_sub]
    linarith [norm_nonneg (x.2 - y.2)]
  rw [Prod.norm_def]
  exact max_le hfst hsnd

theorem e3_near_sub {H V a t : ℝ} {c : Phase} {A : Finset (Fin N)} {Z : Config N} {L : ℝ} (hH : 0 < H)
    (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hL : 1 ≤ L) {i l : Fin N} (hi : i ∈ near A H a t (50 * L ^ 2 * V) c Z)
    (hl : l ∈ A) (hrel : relSize H (Z i) (Z l) ≤ V) :
    l ∈ near A H a t (100 * L ^ 2 * V) c Z := by
  simp only [near, Finset.mem_filter] at hi ⊢
  refine ⟨hl, ?_⟩
  have hd := e3_mark_diff hH hV hκ hrel
  rw [norm_sub_rev] at hd
  have htri : mark H a t (Z l) - c = (mark H a t (Z i) - c) + (mark H a t (Z l) - mark H a t (Z i)) := by abel
  rw [htri]
  have := norm_add_le (mark H a t (Z i) - c) (mark H a t (Z l) - mark H a t (Z i))
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  nlinarith [hi.2]

theorem e3_cw_le_one (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : la_cw H V a c t z ≤ 1 := by
  unfold la_cw la_chi
  apply Real.exp_le_one_iff.mpr
  linarith [la_Sig_ge_one H V a c t z]

theorem e3_cw_small {H V a t : ℝ} {c : Phase} {L : ℝ} (hV : 0 < V) (hL : 0 ≤ L) {z : Phase}
    (h : ¬ ‖mark H a t z - c‖ ≤ 50 * L ^ 2 * V) : la_cw H V a c t z ≤ Real.exp (-50 * L ^ 2) := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ √(1 + x ^ 2 + y ^ 2) := fun x y hx hy => by
    have := Real.sqrt_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 + y ^ 2 by nlinarith [sq_nonneg y])
    rwa [Real.sqrt_sq hx] at this
  have hP : ‖la_P H V a c t z‖ = ‖(mark H a t z).1 - c.1‖ / V := by
    unfold la_P
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hV.le, div_eq_inv_mul]
  have hQ : ‖la_Q V c z‖ = ‖z.2 - c.2‖ / V := by
    unfold la_Q
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hV.le, div_eq_inv_mul]
  have hmax : ‖mark H a t z - c‖ = max ‖(mark H a t z).1 - c.1‖ ‖z.2 - c.2‖ := by
    rw [Prod.norm_def]
    simp [mark]
  have hcase : 50 * L ^ 2 * V < ‖(mark H a t z).1 - c.1‖ ∨ 50 * L ^ 2 * V < ‖z.2 - c.2‖ := by
    by_contra hc
    push_neg at hc
    apply h
    rw [hmax]
    exact max_le hc.1 hc.2
  have hS : 50 * L ^ 2 ≤ la_Sig H V a c t z := by
    unfold la_Sig
    rcases hcase with hc | hc
    · have h1 : 50 * L ^ 2 ≤ ‖la_P H V a c t z‖ := by
        rw [hP, le_div_iff₀ hV]; linarith
      have h2 := key _ _ (norm_nonneg (la_P H V a c t z)) (norm_nonneg (la_Q V c z))
      linarith
    · have h1 : 50 * L ^ 2 ≤ ‖la_Q V c z‖ := by
        rw [hQ, le_div_iff₀ hV]; linarith
      have h2 := key (‖la_Q V c z‖) (‖la_P H V a c t z‖) (norm_nonneg _) (norm_nonneg _)
      have e : 1 + ‖la_Q V c z‖ ^ 2 + ‖la_P H V a c t z‖ ^ 2
          = 1 + ‖la_P H V a c t z‖ ^ 2 + ‖la_Q V c z‖ ^ 2 := by ring
      rw [e] at h2
      linarith
  unfold la_cw la_chi
  apply Real.exp_le_exp.mpr
  linarith

theorem e3_TS_le {H V a t ε M L : ℝ} {c : Phase} (hε : 0 < ε) (hV : 0 < V) (hL : 0 ≤ L)
    {A : Finset (Fin N)} {z : Config N} (hz : ∀ i ∈ A, ‖z i‖ ≤ M) :
    la_TS H V a c t ε z (near A H a t (50 * L ^ 2 * V) c z) A
      ≤ (A.card : ℝ) ^ 2 * (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε)) := by
  have hK0 : 0 ≤ Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε) := by positivity
  unfold la_TS
  have hterm : ∀ i ∈ A, (if i ∉ near A H a t (50 * L ^ 2 * V) c z then
      ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
        * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) else 0)
      ≤ (A.card : ℝ) * (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε)) := by
    intro i hiA
    by_cases hi : i ∉ near A H a t (50 * L ^ 2 * V) c z
    · rw [if_pos hi]
      have hnot : ¬ ‖mark H a t (z i) - c‖ ≤ 50 * L ^ 2 * V := fun h =>
        hi (Finset.mem_filter.2 ⟨hiA, h⟩)
      have hc1 := e3_cw_small (H := H) (a := a) (t := t) (c := c) hV hL hnot
      calc ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
            * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
          ≤ ∑ j ∈ A, (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            by_cases hij : i ≠ j
            · rw [if_pos hij]
              have hjA := hj
              have hwi : ‖(z i).2‖ ≤ M := le_trans (norm_snd_le _) (hz i hiA)
              have hwj : ‖(z j).2‖ ≤ M := le_trans (norm_snd_le _) (hz j hjA)
              have hw : ‖(z i).2 - (z j).2‖ ≤ 2 * M := by
                have := norm_sub_le (z i).2 (z j).2
                linarith
              have hw0 : 0 ≤ ‖(z i).2 - (z j).2‖ := norm_nonneg _
              have hsq : ‖(z i).2 - (z j).2‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith
              have hx0 : 0 ≤ ‖(z i).1 - (z j).1‖ := norm_nonneg _
              have hQ : ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖) ≤ 4 * M ^ 2 / ε := by
                calc ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)
                    ≤ ‖(z i).2 - (z j).2‖ ^ 2 / ε := by
                      apply div_le_div_of_nonneg_left (sq_nonneg _) hε (by linarith)
                  _ ≤ 4 * M ^ 2 / ε := by
                      apply div_le_div_of_nonneg_right hsq hε.le
              have hc2 := e3_cw_le_one H V a c t (z j)
              have hc3 := la_chi_nonneg 1 H V a c t (z j)
              have hc4 := la_chi_nonneg 1 H V a c t (z i)
              have hq0 : 0 ≤ ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖) := by positivity
              have hA : la_cw H V a c t (z i) * la_cw H V a c t (z j) ≤ Real.exp (-50 * L ^ 2) * 1 :=
                mul_le_mul hc1 hc2 hc3 (Real.exp_pos _).le
              calc la_cw H V a c t (z i) * la_cw H V a c t (z j) * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))
                  ≤ Real.exp (-50 * L ^ 2) * 1 * (4 * M ^ 2 / ε) :=
                    mul_le_mul hA (le_trans hQ le_rfl) hq0 (by positivity)
                _ = Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε) := by ring
            · rw [if_neg hij]; exact hK0
          _ = (A.card : ℝ) * (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hi]
      exact mul_nonneg (Nat.cast_nonneg _) hK0
  calc ∑ i ∈ A, (if i ∉ near A H a t (50 * L ^ 2 * V) c z then
      ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
        * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) else 0)
      ≤ ∑ i ∈ A, ((A.card : ℝ) * (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε))) :=
        Finset.sum_le_sum hterm
    _ = (A.card : ℝ) ^ 2 * (Real.exp (-50 * L ^ 2) * (4 * M ^ 2 / ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma e3_DS (ζ : ℝ → ℝ) (ε H V a t : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N) :
    la_DS ζ (charge N) ε H V a c t (γ t) A = e_Dsum ζ ε H V a c A γ t := by
  unfold la_DS e_Dsum
  simp only [e3_sum_erase]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j
  · simp only [if_pos h, e_term, pairF, la_ew, la_F]
  · simp only [if_neg h]

theorem e3_point {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {m : ℕ} {ε H V a t₁ t₂ t : ℝ} (hN : 2 ≤ N)
    (hε : (N : ℝ) ^ (-(m : ℝ)) ≤ ε) (hH : 0 < H) (hV : (N : ℝ) ^ (-(m : ℝ)) ≤ V)
    (ha : a ≤ t) (hκ : t ≤ a + 3 * H)
    {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A t₁ t₂ γ f)
    (ht : t ∈ Icc t₁ t₂) (hγ : ∀ i ∈ A, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) (c : Phase) {n₁ : ℕ}
    (hcard : (near A H a t (bigRadius N V) c (γ t)).card ≤ n₁)
    (hn : 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (n₁ : ℝ) ≤ 1 / 4)
    (hT : 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (N : ℝ)
        * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε)))
        ≤ V * Real.exp (-4 * logScale N ^ 2))
    (hm1 : ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) ≤ 400 * budget 1 ζ ε A H a V c γ f t₁ t₂) :
    1 / 2 * (la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
        + la_PrS ζ (charge N) ε H V a c t (γ t) A)
      ≤ g_Gp ζ ε H V a c A γ f t
        + 500 * ((2 * m + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t)
        + V * Real.exp (-4 * logScale N ^ 2) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := e3_one_le_L hN
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hq : 0 < charge N := by unfold RepulsiveChaos.charge; positivity
  have hm0 : (0 : ℝ) ≤ 2 * m + 2 := by positivity
  have hΛ1 : 1 ≤ (2 * m + 2) * logScale N := by nlinarith
  have hΛ0 : 0 ≤ (2 * m + 2) * logScale N := by linarith
  have hκ' : |t - a| ≤ 3 * H := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (γ t i).1 ≠ (γ t j).1 := fun i hi j hj hne =>
    hsys.distinct t ht i hi j hj hne
  have hinj : ∀ i ∈ A, ∀ j ∈ A, (γ t i).1 = (γ t j).1 → i = j := fun i hi j hj h => by
    by_contra hne
    exact hd i hi j hj hne h
  have hα : ∀ i ∈ A, g_acc ζ ε A γ f t i = ∑ l ∈ A, (if l ≠ i then la_F ζ (charge N) ε
      ((γ t i).1 - (γ t l).1) • (‖(γ t i).1 - (γ t l).1‖⁻¹ • ((γ t i).1 - (γ t l).1)) else 0) + f t i :=
    fun i hi => e3_acc hζ hε0 A γ f t i hi (fun j hj hne => hd i hi j hj hne)
  have hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(γ t i).1 - (γ t j).1‖ ≤ (2 * m + 2) * logScale N :=
    fun i hi j hj _ => e3_la_g_le hN hε (norm_nonneg _) (e3_fst_diff_le (hγ i hi) (hγ j hj))
  have hW : ∀ i ∈ A, i ∈ near A H a t (50 * logScale N ^ 2 * V) c (γ t) →
      (A.filter (fun l => relSize H (γ t i) (γ t l) ≤ V)).card ≤ n₁ := by
    intro i _ hi'
    refine le_trans (Finset.card_le_card ?_) hcard
    intro l hl
    obtain ⟨hlA, hrel⟩ := Finset.mem_filter.1 hl
    exact e3_near_sub hH hV0 hκ' hL hi' hlA hrel
  have hsum := la_sum (ι := Fin N) hζ c hq hε0 hH hV0 hκ' hinj hα hΛ1 hg hW hn
  have hG := e3_Gp (ζ := ζ) ε H V a c t A γ f
  have hFS : la_FS H V a c t (γ t) (f t) A = e_Esum H V a c A γ f t := rfl
  have hm1S : la_m1S H V a c t (γ t) A = ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) := rfl
  have hM : ∀ i ∈ A, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ) := hγ
  have hTS := e3_TS_le (H := H) (V := V) (a := a) (t := t) (c := c) (M := (N : ℝ) ^ (m : ℝ))
    (L := logScale N) hε0 hV0 (by linarith) hM
  rw [← hG, e3_DS ζ ε H V a t c A γ, hFS, hm1S] at hsum
  have hAN : (A.card : ℝ) ≤ N := by
    have := Finset.card_le_univ A
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hK0 : 0 ≤ 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 := by positivity
  have hX : (A.card : ℝ) * la_TS H V a c t ε (γ t) (near A H a t (50 * logScale N ^ 2 * V) c (γ t)) A
      ≤ (N : ℝ) * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε))) := by
    have h3 : (A.card : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ hA0 hAN 3
    have hK' : (0 : ℝ) ≤ Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε) := by positivity
    calc (A.card : ℝ) * la_TS H V a c t ε (γ t) (near A H a t (50 * logScale N ^ 2 * V) c (γ t)) A
        ≤ (A.card : ℝ) * ((A.card : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε))) :=
          mul_le_mul_of_nonneg_left hTS hA0
      _ = (A.card : ℝ) ^ 3 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε)) := by ring
      _ ≤ (N : ℝ) ^ 3 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε)) :=
          mul_le_mul_of_nonneg_right h3 hK'
      _ = (N : ℝ) * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε))) := by ring
  have hTSfin : 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (A.card : ℝ)
      * la_TS H V a c t ε (γ t) (near A H a t (50 * logScale N ^ 2 * V) c (γ t)) A
      ≤ V * Real.exp (-4 * logScale N ^ 2) := by
    calc 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (A.card : ℝ)
          * la_TS H V a c t ε (γ t) (near A H a t (50 * logScale N ^ 2 * V) c (γ t)) A
        = 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2
          * ((A.card : ℝ) * la_TS H V a c t ε (γ t) (near A H a t (50 * logScale N ^ 2 * V) c (γ t)) A) := by ring
      _ ≤ 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2
          * ((N : ℝ) * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε)))) :=
          mul_le_mul_of_nonneg_left hX hK0
      _ = 10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (N : ℝ)
          * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε))) := by ring
      _ ≤ V * Real.exp (-4 * logScale N ^ 2) := hT
  have hDF : 0 ≤ e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t :=
    add_nonneg (e_Dsum_nonneg hH hV0 c A γ t) (e_Esum_nonneg H V a c A γ f t)
  have hm1' : 500 * ((2 * m + 2) * logScale N) * (∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i))
      * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t)
      ≤ 500 * ((2 * m + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
        * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t) := by
    have h5 : (0 : ℝ) ≤ 500 * ((2 * m + 2) * logScale N) := by positivity
    calc 500 * ((2 * m + 2) * logScale N) * (∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i))
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t)
        = (500 * ((2 * m + 2) * logScale N)) * ((∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i))
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t)) := by ring
      _ ≤ (500 * ((2 * m + 2) * logScale N)) * ((400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 hDF) h5
      _ = _ := by ring
  linarith [hsum, hm1', hTSfin]

end ChaosF.Proofs
