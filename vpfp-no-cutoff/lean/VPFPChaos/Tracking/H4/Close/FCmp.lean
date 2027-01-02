module

public import VPFPChaos.Tracking.H4.H4ComparisonBridge

/-!
# H4 closing: the comparison clause for arbitrary constants

`trkH4_comparison_interface` needs `hsmallA` and `hU_bound` for the given constants
`C1, C2`, while the smallness parameter `L₀` is chosen before them. Here `C1* = min(C1, 3C+1)`
and `C2* = min(C2, K2)` with `K2` fixed before `L₀`; the comparison is run with `(C1*, C2*)` and
the functions `l* = log C + C1* r + (C2*/C2)(l - log C - C1 r)`, `j* = j(0) + (C2*/C2)(j - j(0))`,
which solve the ODEs with the starred constants and satisfy `l* ≤ l`, `j* ≤ j` on `[0,t]`.

Main declaration: `trkH4f_cmp_reduce`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Monotonicity of `r ↦ l r - C1 r` on `[0,t]` when its derivative is nonnegative. -/
lemma trkH4f_mono_of_deriv_nonneg {f f' : ℝ → ℝ} {t : ℝ}
    (hd : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt f (f' r) r) (hnn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ f' r) :
    MonotoneOn f (Icc (0 : ℝ) t) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
  · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    exact (hd r (Ioo_subset_Icc_self hr)).hasDerivWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    exact hnn r (Ioo_subset_Icc_self hr)


/-- The comparison conjunct of `trkH4All` for arbitrary `C1, C2`, from `trkH4_comparison_interface`
applied with the starred constants; the smallness inputs are those for `3C+1` and `K2`. -/
theorem trkH4f_cmp_reduce
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (M0 : ℝ) (hM0 : 0 < M0)
    (C : ℝ) (hC1 : 1 ≤ C)
    (b : ℝ) (hb : 0 < b) (L0 : ℝ) (hL0 : 2 * b + 1 < L0)
    (N : ℕ) (hN : 2 ≤ N) (ν : ℝ) (hRange : InRange L0 ν N)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    {C₀' : ℝ} (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (n : ℕ) (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hnhi : (n : ℝ) ≤ (N : ℝ))
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    (q : ℕ) (hq4 : 4 ≤ q) (hqeq : q = trkH4_q N)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (hlam0 : lam 0 < min (κ / 2) (1 / 2))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (hBck : trkH4_Backward ν t E u Gfun)
    (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ)
    (hu : ∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0)
    (hmf : ∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0)
    (k₀ : ℕ) (hk₀ : k₀ ≤ n) (α : ℝ)
    (hαdisj : α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2))
    (hYineqAll : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Yineq φ m N ν b M0 T E k' hk' q α C u Gfun mfun fIn W Z lam t)
    (hInitAll : ∀ (k' : ℕ) (hk' : k' ≤ n),
      trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k' * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N))
    (hsmallB : (q : ℝ) * (trkH4_B b N) ^ 2 / ν ≤ 1)
    (K2 : ℝ)
    (hK2 : 3 * C * Real.exp (2 * (Real.log C + (3 * C + 1) * T + 1)) < K2)
    (hsmallA3 : (q : ℝ) * (trkH4_a N) ^ 2 *
      Real.exp (2 * (Real.log C + (3 * C + 1) * T + 1)) / ν ≤ 1)
    (hU_bound3 : K2 * |α| * (trkH4_B b N + trkH4_a N) *
      (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) ≤ 1)
    (C1 C2 : ℝ)
    (h3C : 3 * C < C1)
    (hC1cond : C * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) < C2)
    (lfun jfun : ℝ → ℝ)
    (hl0 : lfun 0 = Real.log C)
    (hj0 : jfun 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N)
    (hODE : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivAt lfun (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) *
        trkH4_U Gfun r) r ∧
      HasDerivAt jfun (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r)
    (hU_int : IntervalIntegrable (trkH4_U Gfun) volume 0 t)
    (hFint : ∀ (k' : ℕ) (hk' : k' ≤ n),
      IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α
        (trkH4_a N) (trkH4_B b N) q (trkH4_U Gfun)
        (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun)
        (fun k'' r' => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r')
        k' v) volume 0 t) :
    ∀ (k' : ℕ) (hk' : k' ≤ n), ∀ r ∈ Icc (0 : ℝ) t,
      trkH4_Y φ m N b M0 T E k' hk' q α u Gfun mfun fIn W Z lam t r ≤
        Real.exp ((k' : ℝ) * lfun r + jfun r) := by
  classical
  have hCpos : 0 < C := by linarith
  have hT0 : 0 ≤ T := hT.le
  have hνpos : 0 < ν := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpow : 0 < (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hexp : 0 < Real.exp (L0 * (trkH4_L N) ^ (1 / 3 : ℝ)) := Real.exp_pos _
    exact lt_of_lt_of_le (mul_pos hpow hexp) hRange.1
  have ha_nn : 0 ≤ trkH4_a N := by
    unfold trkH4_a
    exact Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ trkH4_B b N := by
    unfold trkH4_B
    exact mul_nonneg ha_nn (Real.exp_pos _).le
  have hBa_nn : 0 ≤ trkH4_B b N + trkH4_a N := add_nonneg hB_nn ha_nn
  have hAbs : 0 ≤ |α| := abs_nonneg α
  have hC2pos : 0 < C2 := by
    have : 0 < 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) := by positivity
    linarith
  have hC2nn : 0 ≤ C2 := hC2pos.le
  have hU_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_U Gfun r := by
    intro r _
    unfold trkH4_U
    refine Real.sSup_nonneg ?_
    intro x hx
    rcases hx with ⟨z, rfl⟩
    exact norm_nonneg _
  have hg1_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 1 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hg2_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 2 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  -- the starred constants
  obtain ⟨C1s, hC1s⟩ : ∃ x : ℝ, x = min C1 (3 * C + 1) := ⟨_, rfl⟩
  obtain ⟨C2s, hC2s⟩ : ∃ x : ℝ, x = min C2 K2 := ⟨_, rfl⟩
  have hC1s_le : C1s ≤ C1 := by rw [hC1s]; exact min_le_left _ _
  have hC1s_le' : C1s ≤ 3 * C + 1 := by rw [hC1s]; exact min_le_right _ _
  have hC2s_le : C2s ≤ C2 := by rw [hC2s]; exact min_le_left _ _
  have hC2s_le' : C2s ≤ K2 := by rw [hC2s]; exact min_le_right _ _
  have hE3 : 0 < 3 * C * Real.exp (2 * (Real.log C + (3 * C + 1) * T + 1)) := by positivity
  have hK2pos : 0 < K2 := lt_trans hE3 hK2
  have hC2s_pos : 0 < C2s := by rw [hC2s]; exact lt_min hC2pos hK2pos
  have hexpC1s : Real.exp (2 * (Real.log C + C1s * T + 1)) ≤
      Real.exp (2 * (Real.log C + (3 * C + 1) * T + 1)) := by
    apply Real.exp_le_exp.mpr
    have : C1s * T ≤ (3 * C + 1) * T := mul_le_mul_of_nonneg_right hC1s_le' hT0
    linarith
  have hexpC1s' : Real.exp (2 * (Real.log C + C1s * T + 1)) ≤
      Real.exp (2 * (Real.log C + C1 * T + 1)) := by
    apply Real.exp_le_exp.mpr
    have : C1s * T ≤ C1 * T := mul_le_mul_of_nonneg_right hC1s_le hT0
    linarith
  have hlt1 : 3 * C < C1s := by rw [hC1s]; exact lt_min h3C (by linarith)
  have hcond1 : C * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν) < C1s := by
    rw [hC1s]
    apply lt_min hC1cond
    have := mul_le_mul_of_nonneg_left hsmallB hCpos.le
    linarith
  have hC2cond' : 3 * C * Real.exp (2 * (Real.log C + C1s * T + 1)) < C2s := by
    rw [hC2s]
    apply lt_min
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexpC1s' (by linarith)) hC2cond
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexpC1s (by linarith)) hK2
  have hsmallA' : (q : ℝ) * (trkH4_a N) ^ 2 *
      Real.exp (2 * (Real.log C + C1s * T + 1)) / ν ≤ 1 := by
    refine le_trans ?_ hsmallA3
    apply div_le_div_of_nonneg_right _ hνpos.le
    exact mul_le_mul_of_nonneg_left hexpC1s (by positivity)
  -- integrals of U
  have hI_nn : 0 ≤ ∫ v in (0 : ℝ)..t, trkH4_U Gfun v :=
    intervalIntegral.integral_nonneg ht.1 (fun v hv => hU_nn v hv)
  have hX_nn : 0 ≤ |α| * (trkH4_B b N + trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) :=
    mul_nonneg (mul_nonneg hAbs hBa_nn) hI_nn
  have hU_bound : C2s * |α| * (trkH4_B b N + trkH4_a N) *
      (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) ≤ 1 := by
    calc C2s * |α| * (trkH4_B b N + trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_U Gfun v)
        = C2s * (|α| * (trkH4_B b N + trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_U Gfun v)) := by
          ring
      _ ≤ K2 * (|α| * (trkH4_B b N + trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_U Gfun v)) :=
          mul_le_mul_of_nonneg_right hC2s_le' hX_nn
      _ = K2 * |α| * (trkH4_B b N + trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) := by
          ring
      _ ≤ 1 := hU_bound3
  have hODEt : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt lfun (C1 + C2 * |α| *
      (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r ∧ HasDerivAt jfun
      (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r :=
    fun r hr => hODE r ⟨hr.1, hr.2.trans ht.2⟩
  -- monotonicity of l - C1 r and j
  have hf1 : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt (fun r => lfun r - C1 * r)
      (C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r := by
    intro r hr
    have := (hODEt r hr).1.sub ((hasDerivAt_id' r).const_mul C1)
    convert this using 1
    ring
  have hf1nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r :=
    fun r hr => mul_nonneg (mul_nonneg (mul_nonneg hC2nn hAbs) hBa_nn) (hU_nn r hr)
  have hmono1 := trkH4f_mono_of_deriv_nonneg (f := fun r => lfun r - C1 * r) hf1 hf1nn
  have hD_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ lfun r - Real.log C - C1 * r := by
    intro r hr
    have h := hmono1 ⟨le_rfl, ht.1⟩ hr hr.1
    simp only [hl0] at h
    linarith
  have hj_d : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt jfun
      (C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r := fun r hr => (hODEt r hr).2
  have hj_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ C2 * (N : ℝ) * (|α| * trkH4_a N *
      trkH4_gj m q 1 (lam T) Gfun r + ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r) := by
    intro r hr
    refine mul_nonneg (mul_nonneg hC2nn (Nat.cast_nonneg N)) (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hAbs ha_nn) (hg1_nn r hr)
    · exact mul_nonneg (mul_nonneg hνpos.le (sq_nonneg α)) (hg2_nn r hr)
  have hmono2 := trkH4f_mono_of_deriv_nonneg hj_d hj_nn
  have hJ_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ jfun r - jfun 0 := by
    intro r hr
    have h := hmono2 ⟨le_rfl, ht.1⟩ hr hr.1
    linarith
  -- the starred functions
  obtain ⟨lstar, hlstar⟩ : ∃ f : ℝ → ℝ, f = fun r => Real.log C + C1s * r +
      (C2s / C2) * (lfun r - Real.log C - C1 * r) := ⟨_, rfl⟩
  obtain ⟨jstar, hjstar⟩ : ∃ f : ℝ → ℝ, f = fun r => jfun 0 + (C2s / C2) * (jfun r - jfun 0) :=
    ⟨_, rfl⟩
  have hratio_le : C2s / C2 ≤ 1 := (div_le_one hC2pos).mpr hC2s_le
  have hratio_nn : 0 ≤ C2s / C2 := div_nonneg hC2s_pos.le hC2nn
  have hl_d : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt lstar
      (C1s + C2s * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun r) r := by
    intro r hr
    rw [hlstar]
    have h1 : HasDerivAt (fun r => C1s * r) C1s r := by
      simpa using (hasDerivAt_id' r).const_mul C1s
    have h2 := (((hODE r hr).1.sub_const (Real.log C)).sub ((hasDerivAt_id' r).const_mul C1))
    have h3 := (hasDerivAt_const r (Real.log C)).add h1
    have h4 := h3.add (h2.const_mul (C2s / C2))
    convert h4 using 1
    field_simp
    ring
  have hj_d' : ∀ r ∈ Icc (0 : ℝ) T, HasDerivAt jstar
      (C2s * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun r +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun r)) r := by
    intro r hr
    rw [hjstar]
    have h2 := (((hODE r hr).2).sub_const (jfun 0)).const_mul (C2s / C2)
    have h4 := (hasDerivAt_const r (jfun 0)).add h2
    convert h4 using 1
    field_simp
    ring
  have hl0s : lstar 0 = Real.log C := by
    rw [hlstar]; simp [hl0]
  have hj0s : jstar 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N := by
    rw [hjstar]; simp [hj0]
  have hl_le : ∀ r ∈ Icc (0 : ℝ) t, lstar r ≤ lfun r := by
    intro r hr
    rw [hlstar]
    have e1 : (C1s - C1) * r ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hr.1⟩)
    have e2 : (C2s / C2 - 1) * (lfun r - Real.log C - C1 * r) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hD_nn r hr⟩)
    simp only
    nlinarith [e1, e2]
  have hj_le : ∀ r ∈ Icc (0 : ℝ) t, jstar r ≤ jfun r := by
    intro r hr
    rw [hjstar]
    have e2 : (C2s / C2 - 1) * (jfun r - jfun 0) ≤ 0 :=
      mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hJ_nn r hr⟩)
    simp only
    nlinarith [e2]
  have hcmp := trkH4_comparison_interface T C0 m κ hT hm hκ φ hφ M0 hM0 C hC1 b hb L0 hL0
    N hN ν hRange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq lam hlam hlam0 t ht u Gfun hBck
    y0 jc0 mfun hu hmf k₀ hk₀ α hαdisj hYineqAll hInitAll hsmallB C1s C2s hlt1 hcond1
    hC2cond' hsmallA' lstar jstar hl0s hj0s
    (fun r hr => ⟨hl_d r hr, hj_d' r hr⟩) hU_int hU_bound hFint
  intro k' hk' r hr
  refine (hcmp k' hk' r hr).trans (Real.exp_le_exp.mpr ?_)
  have hk'nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
  have h1 := mul_le_mul_of_nonneg_left (hl_le r hr) hk'nn
  linarith [hj_le r hr]

end VPFPChaos.Tracking.H4.Close
