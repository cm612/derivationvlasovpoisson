module

public import ChaosF.Section3.Proofs.MxLineC

/-! # Part F, Section 3: line test, file E (statement b2x)

The `x`-derivative of `mx_ga` is the explicit formula `mx_lc_fderiv_x`. Each of its summands is a
product of a function of the `mx_ln_base` form with a weight (a derivative of `σ`, `p` or of `O`
in the direction `y`). The `v`-derivatives of order `≤ 3` of such products are bounded through the
local Leibniz framework `mx_Good` of MxLineA2. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Bounds of order `≤ 3` for a smooth compactly supported function. -/
lemma mx_le_cs_bdd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ K := by
  have h : ∀ i : ℕ, ∃ K : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ K := fun i =>
    (hg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose K hK using h
  refine ⟨|K 0| + |K 1| + |K 2| + |K 3|, fun i hi y => ?_⟩
  have a0 := abs_nonneg (K 0)
  have a1 := abs_nonneg (K 1)
  have a2 := abs_nonneg (K 2)
  have a3 := abs_nonneg (K 3)
  interval_cases i
  · exact (hK 0 y).trans (by linarith [le_abs_self (K 0)])
  · exact (hK 1 y).trans (by linarith [le_abs_self (K 1)])
  · exact (hK 2 y).trans (by linarith [le_abs_self (K 2)])
  · exact (hK 3 y).trans (by linarith [le_abs_self (K 3)])

lemma mx_le_mono_bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {K K' : ℝ}
    (h : ∀ i : ℕ, i ≤ 3 → ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ K) (hK : K ≤ K') :
    ∀ i : ℕ, i ≤ 3 → ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ K' :=
  fun i hi y => (h i hi y).trans hK

/-- The `y`-th summand of `fderiv O`: `O z := mx_h (‖z‖²/50²)`, `Dc c z := ∂_c O z`. -/
noncomputable def mx_le_Dc (c : Fin 3) (z : Pos) : ℝ :=
  fderiv ℝ (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) z (EuclideanSpace.single c 1)

lemma mx_le_O_cs : HasCompactSupport (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 100)
  intro w hw
  apply mx_h_zero
  have hw' : (100 : ℝ) < ‖w‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    exact hw
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [norm_nonneg w]

lemma mx_le_Dc_contDiff (c : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (mx_le_Dc c) :=
  (mx_O_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma mx_le_Dc_cs (c : Fin 3) : HasCompactSupport (mx_le_Dc c) :=
  HasCompactSupport.fderiv_apply (𝕜 := ℝ) mx_le_O_cs (EuclideanSpace.single c 1)

lemma mx_le_Dc_zero (c : Fin 3) {z : Pos} (hz : 100 < ‖z‖) : mx_le_Dc c z = 0 := by
  have hev : (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    have hlt : ∀ᶠ w in 𝓝 z, (100 : ℝ) < ‖w‖ :=
      continuousAt_const.eventually_lt continuous_norm.continuousAt hz
    filter_upwards [hlt] with w hw
    apply mx_h_zero
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg w]
  unfold mx_le_Dc
  rw [hev.fderiv_eq]
  simp

lemma mx_le_fderiv_decomp (z w : Pos) :
    fderiv ℝ (fun u : Pos => mx_h (‖u‖ ^ 2 / 50 ^ 2)) z w = ∑ c : Fin 3, w c * mx_le_Dc c z := by
  have hw : w = ∑ c : Fin 3, w c • (EuclideanSpace.single c (1 : ℝ) : Pos) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, mx_le_Dc, smul_eq_mul, mul_comm]

/-- Local Leibniz: sum of two `mx_Good` functions. -/
lemma mx_le_good_add {φ ψ : Pos → ℝ} {v : Pos} {A B D : ℝ} (hv : v ≠ 0)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ {w : Pos | w ≠ 0}) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ {w : Pos | w ≠ 0})
    (hφG : mx_Good φ v A D) (hψG : mx_Good ψ v B D) :
    mx_Good (fun y => φ y + ψ y) v (A + B) D := by
  have hφa : ContDiffAt ℝ (⊤ : ℕ∞) φ v := hφ.contDiffAt (isOpen_ne.mem_nhds hv)
  have hψa : ContDiffAt ℝ (⊤ : ℕ∞) ψ v := hψ.contDiffAt (isOpen_ne.mem_nhds hv)
  intro i hi
  have hφi : ContDiffAt ℝ ((i : ℕ∞) : WithTop ℕ∞) φ v := hφa.of_le (by exact_mod_cast le_top)
  have hψi : ContDiffAt ℝ ((i : ℕ∞) : WithTop ℕ∞) ψ v := hψa.of_le (by exact_mod_cast le_top)
  have e : iteratedFDeriv ℝ i (fun y => φ y + ψ y) v =
      iteratedFDeriv ℝ i φ v + iteratedFDeriv ℝ i ψ v :=
    iteratedFDeriv_add_apply hφi hψi
  rw [e]
  calc ‖iteratedFDeriv ℝ i φ v + iteratedFDeriv ℝ i ψ v‖
      ≤ ‖iteratedFDeriv ℝ i φ v‖ + ‖iteratedFDeriv ℝ i ψ v‖ := norm_add_le _ _
    _ ≤ A * D ^ i + B * D ^ i := add_le_add (hφG i hi) (hψG i hi)
    _ = (A + B) * D ^ i := by ring

/-- Local Leibniz: constant multiple of an `mx_Good` function. -/
lemma mx_le_good_smul {φ : Pos → ℝ} {v : Pos} {A D : ℝ} (c : ℝ)
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ v) (hφG : mx_Good φ v A D) :
    mx_Good (fun y => c * φ y) v (|c| * A) D := by
  intro i hi
  have e : (fun y => c * φ y) = fun y => c • φ y := by
    funext y
    simp [smul_eq_mul]
  rw [e, mx_smul_norm hφ c i]
  calc |c| * ‖iteratedFDeriv ℝ i φ v‖ ≤ |c| * (A * D ^ i) :=
        mul_le_mul_of_nonneg_left (hφG i hi) (abs_nonneg c)
    _ = |c| * A * D ^ i := by ring

lemma mx_le_good_mono {φ : Pos → ℝ} {v : Pos} {A A' D : ℝ} (hφG : mx_Good φ v A D)
    (hAA : A ≤ A') (hD : 0 ≤ D) : mx_Good φ v A' D := by
  intro i hi
  exact (hφG i hi).trans (mul_le_mul_of_nonneg_right hAA (pow_nonneg hD i))

lemma mx_le_good_of_ln {φ : Pos → ℝ} {v : Pos} {C D : ℝ} (hD : 0 ≤ D)
    (h : ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ v‖ ≤ C * D ^ m) : mx_Good φ v |C| D := by
  intro m hm
  exact (h m hm).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hD m))

lemma mx_le_good_congr {φ ψ : Pos → ℝ} {v : Pos} {A D : ℝ} (h : ∀ w, φ w = ψ w)
    (hG : mx_Good φ v A D) : mx_Good ψ v A D := by
  have e : φ = ψ := funext h
  rw [← e]
  exact hG

/-- Weight `κ · σ(y, ·)`. -/
lemma mx_le_wt_sig : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y v : Pos) (U D κ : ℝ), v ≠ 0 → 0 < U →
    U / 4 ≤ ‖v‖ → 4 / U ≤ D → 0 ≤ D →
    mx_Good (fun w => κ * mx_sig y w) v (|κ| * (K * ‖y‖)) D := by
  obtain ⟨C, hC⟩ := mx_ln_sp_bound
  refine ⟨|C|, abs_nonneg C, fun y v U D κ hv hU hvU hD hD0 => ?_⟩
  have hσ : mx_Good (fun w => mx_sig y w) v (|C| * ‖y‖) D := by
    intro i hi
    have h1 := (hC y v hv i hi).1
    have h2 : (‖v‖ ^ i)⁻¹ ≤ (4 / U) ^ i := mx_vinv_le hU hvU i
    have h3 : (4 / U) ^ i ≤ D ^ i := pow_le_pow_left₀ (by positivity) hD i
    have hy := norm_nonneg y
    have hinv : 0 ≤ (‖v‖ ^ i)⁻¹ := by positivity
    calc ‖iteratedFDeriv ℝ i (fun w => mx_sig y w) v‖ ≤ C * ‖y‖ * (‖v‖ ^ i)⁻¹ := h1
      _ ≤ |C| * ‖y‖ * (‖v‖ ^ i)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hy) hinv
      _ ≤ |C| * ‖y‖ * (4 / U) ^ i := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ |C| * ‖y‖ * D ^ i := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact mx_le_good_smul κ (mx_sig_contDiffAt y hv) hσ

/-- Weight `κ · p(y, ·)_c` (coordinate `c`). -/
lemma mx_le_wt_p : ∃ K : Fin 3 → ℝ, (∀ c, 0 ≤ K c) ∧ ∀ (c : Fin 3) (y v : Pos) (U D κ : ℝ),
    v ≠ 0 → 0 < U → U / 4 ≤ ‖v‖ → 4 / U ≤ D → 0 ≤ D →
    mx_Good (fun w => κ * mx_p y w c) v (|κ| * (K c * ‖y‖)) D := by
  obtain ⟨C, hC⟩ := mx_ln_sp_bound
  refine ⟨fun c => |C| * ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖,
    fun c => mul_nonneg (abs_nonneg C) (norm_nonneg _), fun c y v U D κ hv hU hvU hD hD0 => ?_⟩
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => mx_p y w c) v :=
    (EuclideanSpace.proj c : Pos →L[ℝ] ℝ).contDiff.contDiffAt.comp v (mx_p_contDiffAt y hv)
  have hp : mx_Good (fun w => mx_p y w c) v (|C| * ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * ‖y‖) D := by
    intro i hi
    have hcomp := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
      (EuclideanSpace.proj c : Pos →L[ℝ] ℝ) (mx_p_contDiffAt y hv) (n := i)
      (by exact_mod_cast le_top)
    have e : iteratedFDeriv ℝ i (fun w => mx_p y w c) v =
        iteratedFDeriv ℝ i ((EuclideanSpace.proj c : Pos →L[ℝ] ℝ) ∘ (fun w => mx_p y w)) v := rfl
    have h1 := (hC y v hv i hi).2
    have h2 : (‖v‖ ^ i)⁻¹ ≤ (4 / U) ^ i := mx_vinv_le hU hvU i
    have h3 : (4 / U) ^ i ≤ D ^ i := pow_le_pow_left₀ (by positivity) hD i
    have hy := norm_nonneg y
    have hinv : 0 ≤ (‖v‖ ^ i)⁻¹ := by positivity
    have hn := norm_nonneg (EuclideanSpace.proj c : Pos →L[ℝ] ℝ)
    rw [e]
    calc ‖iteratedFDeriv ℝ i ((EuclideanSpace.proj c : Pos →L[ℝ] ℝ) ∘ (fun w => mx_p y w)) v‖
        ≤ ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ i (fun w => mx_p y w) v‖ := hcomp
      _ ≤ ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * (C * ‖y‖ * (‖v‖ ^ i)⁻¹) :=
          mul_le_mul_of_nonneg_left h1 hn
      _ ≤ ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * (|C| * ‖y‖ * (‖v‖ ^ i)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self C) hy) hinv) hn
      _ ≤ ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * (|C| * ‖y‖ * (4 / U) ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hn
      _ ≤ ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * (|C| * ‖y‖ * D ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hn
      _ = |C| * ‖(EuclideanSpace.proj c : Pos →L[ℝ] ℝ)‖ * ‖y‖ * D ^ i := by ring
  exact mx_le_good_smul κ hL hp

set_option maxHeartbeats 600000 in
/-- (b2x) mixed `x`-`v` derivatives of `mx_ga` in the direction `y`, order `≤ 1` in `v`. -/
theorem mx_ga_b2x : ∃ C : ℝ, ∀ (U hh B' s2 : ℝ) (x y v : Pos), 0 < U → 0 < B' →
    1000 * B' ≤ hh → 0 ≤ s2 → ∀ m : ℕ, m ≤ 1 →
    ‖iteratedFDeriv ℝ m (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x y) v‖ ≤
      C * (s2 / U) * ((hh / B') / U) ^ m * (‖y‖ / B') *
        (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  -- constants of the profiles and of the derivatives of `O`
  obtain ⟨Kr, hKr⟩ := mx_bdd_all mx_r_contDiff mx_r_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_r_bounds y).1]; exact (mx_r_bounds y).2)
  obtain ⟨K1, hK1⟩ := mx_bdd_all mx_t1_contDiff mx_t1_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t1_bounds y).1]; exact (mx_t1_bounds y).2)
  obtain ⟨K2, hK2⟩ := mx_bdd_all mx_t2_contDiff mx_t2_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t2_bounds y).1]; exact (mx_t2_bounds y).2)
  obtain ⟨KO, hKO⟩ := mx_O_bound
  obtain ⟨Kd1, hKd1⟩ := mx_le_cs_bdd (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2 mx_t1_deriv_compact
  obtain ⟨Kd2, hKd2⟩ := mx_le_cs_bdd (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2 mx_t2_deriv_compact
  have hdc : ∀ c : Fin 3, ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ z : Pos,
      ‖iteratedFDeriv ℝ i (mx_le_Dc c) z‖ ≤ K :=
    fun c => mx_le_cs_bdd (mx_le_Dc_contDiff c) (mx_le_Dc_cs c)
  choose Kdc hKdc using hdc
  obtain ⟨KA, hKA⟩ : ∃ KA : ℝ, KA = |Kr| + |K1| + |K2| + |KO| + |Kd1| + |Kd2| + ∑ c : Fin 3, |Kdc c| :=
    ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ c : Fin 3, |Kdc c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hdcle : ∀ c : Fin 3, |Kdc c| ≤ ∑ c : Fin 3, |Kdc c| := fun c =>
    Finset.single_le_sum (f := fun c => |Kdc c|) (fun c _ => abs_nonneg _) (Finset.mem_univ c)
  have a1 := abs_nonneg Kr
  have a2 := abs_nonneg K1
  have a3 := abs_nonneg K2
  have a4 := abs_nonneg KO
  have a5 := abs_nonneg Kd1
  have a6 := abs_nonneg Kd2
  have hKAr : Kr ≤ KA := by rw [hKA]; linarith [le_abs_self Kr]
  have hKA1 : K1 ≤ KA := by rw [hKA]; linarith [le_abs_self K1]
  have hKA2 : K2 ≤ KA := by rw [hKA]; linarith [le_abs_self K2]
  have hKAO : KO ≤ KA := by rw [hKA]; linarith [le_abs_self KO]
  have hKAd1 : Kd1 ≤ KA := by rw [hKA]; linarith [le_abs_self Kd1]
  have hKAd2 : Kd2 ≤ KA := by rw [hKA]; linarith [le_abs_self Kd2]
  have hKAc : ∀ c : Fin 3, Kdc c ≤ KA := fun c => by
    rw [hKA]; linarith [le_abs_self (Kdc c), hdcle c]
  have hrK := mx_le_mono_bd hKr hKAr
  have hK1K := mx_le_mono_bd hK1 hKA1
  have hK2K := mx_le_mono_bd hK2 hKA2
  have hOK := mx_le_mono_bd hKO hKAO
  have hd1K := mx_le_mono_bd hKd1 hKAd1
  have hd2K := mx_le_mono_bd hKd2 hKAd2
  have hDK : ∀ c : Fin 3, ∀ i : ℕ, i ≤ 3 → ∀ z : Pos, ‖iteratedFDeriv ℝ i (mx_le_Dc c) z‖ ≤ KA :=
    fun c => mx_le_mono_bd (hKdc c) (hKAc c)
  have hOK' : ∀ i : ℕ, i ≤ 3 → ∀ z : Pos,
      ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) z‖ ≤ KA := hOK
  obtain ⟨CA, hCA⟩ : ∃ CA : Fin 3 → ℝ, ∀ c : Fin 3, ∀ (U B' hh R : ℝ), 0 < U → 0 < B' → B' ≤ hh →
      B' ≤ R → ∀ (x v : Pos), ‖x‖ ≤ R → U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U → ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) * mx_le_Dc c (B'⁻¹ • mx_p x v') *
          mx_t1 (mx_sig x v' / hh) * mx_t2 (mx_sig x v' / B')) v‖ ≤ CA c * (R / (B' * U)) ^ m := by
    choose CA hCA using fun c => mx_le_lnA (mx_le_Dc c) (mx_le_Dc_contDiff c) KA hrK hK1K hK2K (hDK c)
    exact ⟨CA, hCA⟩
  obtain ⟨CB, hCB⟩ := mx_le_lnB KA hrK hd1K hK2K hOK'
  obtain ⟨CC, hCC⟩ := mx_le_lnC KA hrK hK1K hd2K hOK'
  obtain ⟨KS, hKS0, hKS⟩ := mx_le_wt_sig
  obtain ⟨KP, hKP0, hKP⟩ := mx_le_wt_p
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = 8 * |CA 0| * KP 0 + 8 * |CA 1| * KP 1 + 8 * |CA 2| * KP 2 +
      8 * |CB| * KS + 8 * |CC| * KS := ⟨_, rfl⟩
  have hKt0 : 0 ≤ Kt := by
    rw [hKt]
    have := hKP0 0
    have := hKP0 1
    have := hKP0 2
    have h0 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg (CA 0))) (hKP0 0)
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg (CA 1))) (hKP0 1)
    have h2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg (CA 2))) (hKP0 2)
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg CB)) hKS0
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (abs_nonneg CC)) hKS0
    linarith
  refine ⟨27 * Kt, fun U hh B' s2 x y v hU hB hhB hs m hm => ?_⟩
  have hh0 : 0 < hh := by linarith
  have hB_hh : B' ≤ hh := by linarith
  by_cases hS : U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
      -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B'
  swap
  · -- outside the indicator: the derivative vanishes near `v`
    rw [if_neg hS, mul_zero]
    have hz : ∀ᶠ w in 𝓝 v, fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x y = 0 := by
      filter_upwards [mx_le_nS_ev hU x v hS] with w hw
      rw [mx_lc_fderiv_x U hh B' s2 x y w hB]
      rcases hw with h | h | h | h | h
      · have hr : mx_r (‖w‖ ^ 2 / U ^ 2) = 0 :=
          mx_r_zero_of_le (by rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w])
        rw [hr]; simp
      · have hr : mx_r (‖w‖ ^ 2 / U ^ 2) = 0 :=
          mx_r_zero_of_ge (by rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg w])
        rw [hr]; simp
      · have hz' : 100 < ‖B'⁻¹ • mx_p x w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le), ← div_eq_inv_mul, lt_div_iff₀ hB]
          linarith
        have hO0 : mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) = 0 :=
          mx_h_zero (by rw [le_div_iff₀ (by norm_num)]; nlinarith)
        simp only [mx_le_fderiv_decomp, Fin.sum_univ_three, mx_le_Dc_zero 0 hz', mx_le_Dc_zero 1 hz',
          mx_le_Dc_zero 2 hz', hO0]
        simp
      · have hl : mx_sig x w / hh < -2 := by rw [div_lt_iff₀ hh0]; linarith
        simp [mx_t1_zero hl.le, mx_t1_deriv_zero (Or.inl hl)]
      · have hl : 60 ≤ mx_sig x w / B' := by rw [le_div_iff₀ hB]; linarith
        simp [mx_t2_zero hl, mx_t2_deriv, mx_bp_zero (Or.inr hl)]
    exact (mx_iter_norm_zero hz m).le
  -- inside the indicator
  have hSc := hS
  obtain ⟨hv1, hv2, hp, hσ1, hσ2⟩ := hS
  have hvne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv1
    linarith
  have hxR : ‖x‖ ≤ 3 * hh := by
    have hxdec : x = mx_p x v + mx_sig x v • mx_N v := by simp [mx_p]
    have hxn : ‖x‖ ≤ ‖mx_p x v‖ + |mx_sig x v| := by
      calc ‖x‖ = ‖mx_p x v + mx_sig x v • mx_N v‖ := by rw [← hxdec]
        _ ≤ ‖mx_p x v‖ + ‖mx_sig x v • mx_N v‖ := norm_add_le _ _
        _ = ‖mx_p x v‖ + |mx_sig x v| := by
            rw [norm_smul, mx_N_norm hvne, mul_one, Real.norm_eq_abs]
    have habs : |mx_sig x v| ≤ 2 * hh := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hD0 : 0 ≤ 3 * hh / (B' * U) := div_nonneg (by linarith) (mul_pos hB hU).le
  have hD4 : 4 / U ≤ 3 * hh / (B' * U) := by
    rw [div_le_div_iff₀ hU (by positivity)]
    have h4 : 4 * B' ≤ 3 * hh := by linarith
    have := mul_le_mul_of_nonneg_right h4 hU.le
    linarith
  have hv1' := hv1
  -- ContDiffOn facts on `{w ≠ 0}`
  have hpOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_p x w) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_p_contDiffAt x hw).contDiffWithinAt
  have hpYon : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_p y w) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_p_contDiffAt y hw).contDiffWithinAt
  have hsOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_sig x w) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_sig_contDiffAt x hw).contDiffWithinAt
  have hsYon : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_sig y w) {w : Pos | w ≠ 0} :=
    fun w hw => (mx_sig_contDiffAt y hw).contDiffWithinAt
  have hrOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_r (‖w‖ ^ 2 / U ^ 2)) {w : Pos | w ≠ 0} :=
    (mx_r_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).contDiffOn
  have hOOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2))
      {w : Pos | w ≠ 0} :=
    mx_O_contDiff.comp_contDiffOn (hpOn.const_smul B'⁻¹)
  have hDcOn : ∀ c : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_le_Dc c (B'⁻¹ • mx_p x w))
      {w : Pos | w ≠ 0} := fun c => (mx_le_Dc_contDiff c).comp_contDiffOn (hpOn.const_smul B'⁻¹)
  have ht1On : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_t1 (mx_sig x w / hh)) {w : Pos | w ≠ 0} :=
    mx_t1_contDiff.comp_contDiffOn (hsOn.div_const hh)
  have ht2On : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_t2 (mx_sig x w / B')) {w : Pos | w ≠ 0} :=
    mx_t2_contDiff.comp_contDiffOn (hsOn.div_const B')
  have hdt1On : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => deriv mx_t1 (mx_sig x w / hh)) {w : Pos | w ≠ 0} :=
    (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2.comp_contDiffOn (hsOn.div_const hh)
  have hdt2On : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => deriv mx_t2 (mx_sig x w / B')) {w : Pos | w ≠ 0} :=
    (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2.comp_contDiffOn (hsOn.div_const B')
  have hwpOn : ∀ c : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => B'⁻¹ * mx_p y w c) {w : Pos | w ≠ 0} :=
    fun c => contDiffOn_const.mul ((EuclideanSpace.proj c : Pos →L[ℝ] ℝ).contDiff.comp_contDiffOn hpYon)
  have hσhOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => hh⁻¹ * mx_sig y w) {w : Pos | w ≠ 0} :=
    contDiffOn_const.mul hsYon
  have hσBOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => B'⁻¹ * mx_sig y w) {w : Pos | w ≠ 0} :=
    contDiffOn_const.mul hsYon
  -- the three families of summands, each a product of an `mx_ln_base` function and a weight
  have hF : ∀ c : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_le_Dc c (B'⁻¹ • mx_p x w) * mx_t1 (mx_sig x w / hh) *
        mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_p y w c)) {w : Pos | w ≠ 0} :=
    fun c => ((hrOn.mul (hDcOn c)).mul ht1On |>.mul ht2On).mul (hwpOn c)
  have hG : ∀ c : Fin 3, mx_Good (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_le_Dc c (B'⁻¹ • mx_p x w) *
        mx_t1 (mx_sig x w / hh) * mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_p y w c)) v
      (8 * |CA c| * (|B'⁻¹| * (KP c * ‖y‖))) (3 * hh / (B' * U)) := fun c =>
    mx_good_mul hvne (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (hKP0 c) (norm_nonneg y)))
      hD0 ((hrOn.mul (hDcOn c)).mul ht1On |>.mul ht2On) (hwpOn c)
      (mx_le_good_of_ln hD0 (fun m hm => hCA c U B' hh (3 * hh) hU hB hB_hh (by linarith) x v hxR hv1 hv2 m hm))
      (hKP c y v U _ B'⁻¹ hvne hU hv1 hD4 hD0)
  have hF2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) *
        deriv mx_t1 (mx_sig x w / hh) * mx_t2 (mx_sig x w / B')) * (hh⁻¹ * mx_sig y w)) {w : Pos | w ≠ 0} :=
    ((hrOn.mul hOOn).mul hdt1On |>.mul ht2On).mul hσhOn
  have hG2 : mx_Good (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) *
        deriv mx_t1 (mx_sig x w / hh) * mx_t2 (mx_sig x w / B')) * (hh⁻¹ * mx_sig y w)) v
      (8 * |CB| * (|hh⁻¹| * (KS * ‖y‖))) (3 * hh / (B' * U)) :=
    mx_good_mul hvne (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hKS0 (norm_nonneg y)))
      hD0 ((hrOn.mul hOOn).mul hdt1On |>.mul ht2On) hσhOn
      (mx_le_good_of_ln hD0 (fun m hm => hCB U B' hh (3 * hh) hU hB hB_hh (by linarith) x v hxR hv1 hv2 m hm))
      (hKS y v U _ hh⁻¹ hvne hU hv1 hD4 hD0)
  have hF3 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) *
        mx_t1 (mx_sig x w / hh) * deriv mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_sig y w)) {w : Pos | w ≠ 0} :=
    ((hrOn.mul hOOn).mul ht1On |>.mul hdt2On).mul hσBOn
  have hG3 : mx_Good (fun w : Pos => (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) *
        mx_t1 (mx_sig x w / hh) * deriv mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_sig y w)) v
      (8 * |CC| * (|B'⁻¹| * (KS * ‖y‖))) (3 * hh / (B' * U)) :=
    mx_good_mul hvne (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hKS0 (norm_nonneg y)))
      hD0 ((hrOn.mul hOOn).mul ht1On |>.mul hdt2On) hσBOn
      (mx_le_good_of_ln hD0 (fun m hm => hCC U B' hh (3 * hh) hU hB hB_hh (by linarith) x v hxR hv1 hv2 m hm))
      (hKS y v U _ B'⁻¹ hvne hU hv1 hD4 hD0)
  have hpt : ∀ w : Pos, fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' w) x y = -(s2 / U) * (
      (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_le_Dc 0 (B'⁻¹ • mx_p x w) * mx_t1 (mx_sig x w / hh) *
          mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_p y w 0) +
      (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_le_Dc 1 (B'⁻¹ • mx_p x w) * mx_t1 (mx_sig x w / hh) *
          mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_p y w 1) +
      (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_le_Dc 2 (B'⁻¹ • mx_p x w) * mx_t1 (mx_sig x w / hh) *
          mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_p y w 2) +
      (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) * deriv mx_t1 (mx_sig x w / hh) *
          mx_t2 (mx_sig x w / B')) * (hh⁻¹ * mx_sig y w) +
      (mx_r (‖w‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x w‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x w / hh) *
          deriv mx_t2 (mx_sig x w / B')) * (B'⁻¹ * mx_sig y w)) := by
    intro w
    rw [mx_lc_fderiv_x U hh B' s2 x y w hB, mx_le_fderiv_decomp, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have cd01 := (hF 0).add (hF 1)
  have cd012 := cd01.add (hF 2)
  have cdAll := (cd012.add hF2).add hF3
  have hS1 := mx_le_good_add hvne (hF 0) (hF 1) (hG 0) (hG 1)
  have hS2 := mx_le_good_add hvne cd01 (hF 2) hS1 (hG 2)
  have hS3 := mx_le_good_add hvne cd012 hF2 hS2 hG2
  have hS4 := mx_le_good_add hvne (cd012.add hF2) hF3 hS3 hG3
  have hSm := mx_le_good_smul (-(s2 / U)) (cdAll.contDiffAt (isOpen_ne.mem_nhds hvne)) hS4
  have hX : 0 ≤ s2 / U := div_nonneg hs hU.le
  have hfin := mx_le_good_mono hSm (A' := (s2 / U) * (Kt * (‖y‖ / B'))) (by
    rw [abs_neg, abs_of_nonneg hX, abs_of_pos (inv_pos.2 hB)]
    have hle : hh⁻¹ ≤ B'⁻¹ := inv_anti₀ hB hB_hh
    have k3 : hh⁻¹ * (KS * ‖y‖) ≤ B'⁻¹ * (KS * ‖y‖) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg hKS0 (norm_nonneg y))
    rw [abs_of_pos (inv_pos.2 hh0)]
    have k3' : 8 * |CB| * (hh⁻¹ * (KS * ‖y‖)) ≤ 8 * |CB| * KS * (‖y‖ / B') := by
      calc 8 * |CB| * (hh⁻¹ * (KS * ‖y‖)) ≤ 8 * |CB| * (B'⁻¹ * (KS * ‖y‖)) :=
            mul_le_mul_of_nonneg_left k3 (by positivity)
        _ = 8 * |CB| * KS * (‖y‖ / B') := by ring
    have e0 : 8 * |CA 0| * (B'⁻¹ * (KP 0 * ‖y‖)) = 8 * |CA 0| * KP 0 * (‖y‖ / B') := by ring
    have e1 : 8 * |CA 1| * (B'⁻¹ * (KP 1 * ‖y‖)) = 8 * |CA 1| * KP 1 * (‖y‖ / B') := by ring
    have e2 : 8 * |CA 2| * (B'⁻¹ * (KP 2 * ‖y‖)) = 8 * |CA 2| * KP 2 * (‖y‖ / B') := by ring
    have e4 : 8 * |CC| * (B'⁻¹ * (KS * ‖y‖)) = 8 * |CC| * KS * (‖y‖ / B') := by ring
    have ekt : Kt * (‖y‖ / B') = 8 * |CA 0| * KP 0 * (‖y‖ / B') + 8 * |CA 1| * KP 1 * (‖y‖ / B') +
        8 * |CA 2| * KP 2 * (‖y‖ / B') + 8 * |CB| * KS * (‖y‖ / B') + 8 * |CC| * KS * (‖y‖ / B') := by
      rw [hKt]; ring
    apply mul_le_mul_of_nonneg_left _ hX
    rw [ekt]
    linarith [e0, e1, e2, e4, k3'])
    hD0
  have hDX : (3 * hh / (B' * U)) ^ m ≤ 27 * ((hh / B') / U) ^ m := by
    have e : 3 * hh / (B' * U) = 3 * ((hh / B') / U) := by
      field_simp
    rw [e, mul_pow]
    have h3 : (3 : ℝ) ^ m ≤ 27 := by
      interval_cases m <;> norm_num
    have : 0 ≤ ((hh / B') / U) ^ m := pow_nonneg (div_nonneg (div_nonneg hh0.le hB.le) hU.le) m
    nlinarith
  have hmain : ‖iteratedFDeriv ℝ m (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x y) v‖
      ≤ ((s2 / U) * (Kt * (‖y‖ / B'))) * (3 * hh / (B' * U)) ^ m := by
    have hG' := mx_le_good_congr (ψ := fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x y)
      (fun w => by beta_reduce; rw [hpt w]) hfin
    exact hG' m (hm.trans (by norm_num))
  rw [if_pos hSc, mul_one]
  calc ‖iteratedFDeriv ℝ m (fun v' : Pos => fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v') x y) v‖
      ≤ ((s2 / U) * (Kt * (‖y‖ / B'))) * (3 * hh / (B' * U)) ^ m := hmain
    _ ≤ ((s2 / U) * (Kt * (‖y‖ / B'))) * (27 * ((hh / B') / U) ^ m) :=
        mul_le_mul_of_nonneg_left hDX (mul_nonneg hX (mul_nonneg hKt0 (div_nonneg (norm_nonneg y) hB.le)))
    _ = 27 * Kt * (s2 / U) * ((hh / B') / U) ^ m * (‖y‖ / B') := by ring

end ChaosF.Proofs
