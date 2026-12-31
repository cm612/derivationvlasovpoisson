module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Pre
public import RieszChaos.ProofsB.ZeroSub.Zsp11Sup
public import RieszChaos.ProofsB.ZeroSub.Zsp11Grad
public import RieszChaos.ProofsB.ZeroSub.Zsp11Trunc
public import RieszChaos.ProofsB.ZeroSub.Zsp11Bnd

/-!
# zsp_11: the truncated kernel `Q~` has the bounds needed for `ZspStaticBdd`

With `φ = zsp11_h(N^8 F)`, `a = F^(-1/512)`, `k = N^(1/64)`, `m = N^(1/32)`, `T = N^(3/64)`, the
sup and `beG` bounds of `Q~` are `≤ W·C3·T` with `C3 = 1 + 4 Ca + Dc (1 + Ca)`, `Dc = 2 Mh Cv`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- Exponent algebra for the `Q~` bounds. -/
theorem zsp11_alg {W Ca Dc D2 k m T : ℝ} (hW : 0 ≤ W) (hCa : 0 ≤ Ca) (hDc : 0 ≤ Dc)
    (hT : 0 ≤ T) (hkk : k * k = m) (hkm : k * m = T) (hmT : m ≤ T) (hkT : k ≤ T)
    (hDD : D2 = Dc * m) :
    W * (m + 3 * Ca * k) ≤ W * (1 + 4 * Ca + Dc * (1 + Ca)) * T ∧
    W * k * k + W * D2 * k + W * Ca * k + W * Ca * D2 ≤ W * (1 + 4 * Ca + Dc * (1 + Ca)) * T := by
  have h1 : W * m ≤ W * T := mul_le_mul_of_nonneg_left hmT hW
  have h3 : W * Ca * k ≤ W * Ca * T := mul_le_mul_of_nonneg_left hkT (mul_nonneg hW hCa)
  have h4 : W * Ca * m ≤ W * Ca * T := mul_le_mul_of_nonneg_left hmT (mul_nonneg hW hCa)
  have hWT : 0 ≤ W * Ca * T := mul_nonneg (mul_nonneg hW hCa) hT
  have hWT' : 0 ≤ W * T := mul_nonneg hW hT
  have e1 : W * k * k = W * m := by rw [mul_assoc, hkk]
  have e2 : W * D2 * k = W * Dc * T := by
    rw [hDD, show W * (Dc * m) * k = W * Dc * (k * m) by ring, hkm]
  have e3 : W * Ca * D2 = W * Ca * Dc * m := by rw [hDD]; ring
  have h5 : W * Ca * Dc * m ≤ W * Ca * Dc * T := by
    have hd : 0 ≤ W * Ca * Dc := mul_nonneg (mul_nonneg hW hCa) hDc
    exact mul_le_mul_of_nonneg_left hmT hd
  constructor
  · nlinarith [mul_nonneg hW hCa]
  · rw [e1, e2, e3]
    nlinarith [mul_nonneg hW hDc]

theorem zsp11_Qt_pack {α : ℝ} {F : ℕ → ℝ → RieszChaos.Phase → ℝ} {I : Set ℝ}
    (hS : Zsp11Setting α F I) {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : s ∈ I)
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hQs : ∀ z z', Q z z' = Q z' z)
    (hQC : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQb : ∀ z z', |Q z z'| ≤
      W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)))
    (hgb : ∀ z z', ‖RieszChaos.Proofs.beG Q z z'‖ ≤
      W * F N s z ^ (-(1 / 512 : ℝ)) * F N s z' ^ (-(1 / 512 : ℝ)))
    (hai : Integrable (fun u => F N s u ^ (-(1 / 512 : ℝ))) (vlasovMeasure (F N) s))
    {Ca Mh Cv A0 : ℝ} (hCa0 : 0 ≤ Ca)
    (hCa : ∫ u, F N s u ^ (-(1 / 512 : ℝ)) ∂(vlasovMeasure (F N) s) ≤ Ca)
    (hMh : ∀ y : ℝ, |deriv zsp11_h y| ≤ Mh) (hMh0 : 0 ≤ Mh) (hCv0 : 0 ≤ Cv)
    (hV : ∀ z : RieszChaos.Phase,
      ‖gradient (fun w : Pos => Real.log (F N s (z.1, w))) z.2‖ ≤
        Cv * F N s z ^ (-(1 / 512 : ℝ)))
    (hdec : ∀ z : RieszChaos.Phase, (1 + ‖z‖) ^ (4 : ℕ) * F N s z ≤ A0) :
    ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase =>
        zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q p.1 p.2) ∧
    (∀ z z', zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q z z' =
      zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q z' z) ∧
    (∀ z, ∫ z', zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q
      z z' ∂(vlasovMeasure (F N) s) = 0) ∧
    (∀ z z', |zsp11_Qt (vlasovMeasure (F N) s) (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q z z'|
        ≤ W * (1 + 4 * Ca + 2 * Mh * Cv * (1 + Ca)) * (N : ℝ) ^ (3 / 64 : ℝ) ∧
      ‖RieszChaos.Proofs.beG (zsp11_Qt (vlasovMeasure (F N) s)
        (fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u)) Q) z z'‖ ≤
        W * (1 + 4 * Ca + 2 * Mh * Cv * (1 + Ca)) * (N : ℝ) ^ (3 / 64 : ℝ)) := by
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N (by omega) s hs
  have hGC : ContDiff ℝ 1 (F N s) := hS.smooth N (by omega) s hs
  have hGpos : ∀ z, 0 < F N s z := fun z => hS.pos N (by omega) s hs z
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  set μ := vlasovMeasure (F N) s with hμ
  set a : RieszChaos.Phase → ℝ := fun u => F N s u ^ (-(1 / 512 : ℝ)) with ha_def
  set φ : RieszChaos.Phase → ℝ := fun u => zsp11_h ((N : ℝ) ^ 8 * F N s u) with hφ_def
  have ha0 : ∀ u, 0 ≤ a u := fun u => Real.rpow_nonneg (hGpos u).le _
  have hφC : ContDiff ℝ 1 φ :=
    zsp11_h_contDiff.comp (contDiff_const.mul hGC)
  have hφc : Continuous φ := hφC.continuous
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => zsp11_h_nonneg _
  have hφ1 : ∀ u, φ u ≤ 1 := fun u => zsp11_h_le_one _
  have hφabs : ∀ u, |φ u| ≤ 1 := fun u => by rw [abs_of_nonneg (hφ0 u)]; exact hφ1 u
  have hφR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ A0 * (N : ℝ) ^ 8 := fun u hu =>
    zsp11_supp_R hN (hGpos) hdec u hu
  have hK : ∀ z, φ z * a z ≤ (N : ℝ) ^ (1 / 64 : ℝ) := fun z =>
    zsp11_phi_a_le (by omega) (hGpos z)
  have hK' : ∀ z, |φ z| * a z ≤ (N : ℝ) ^ (1 / 64 : ℝ) := fun z => by
    rw [abs_of_nonneg (hφ0 z)]; exact hK z
  have hK0 : 0 ≤ (N : ℝ) ^ (1 / 64 : ℝ) := Real.rpow_nonneg hN0 _
  have hQb' : ∀ z u, |Q z u| ≤ W * a z * a u := fun z u => hQb z u
  have hgb' : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * a z * a u := fun z u => hgb z u
  have hQcont : ∀ z, Continuous (fun u => Q z u) := fun z =>
    hQC.continuous.comp (continuous_const.prodMk continuous_id)
  have hQi : ∀ z, Integrable (fun u => Q z u) μ := by
    intro z
    refine Integrable.mono' (hai.const_mul (W * a z)) (hQcont z).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hQb' z u
  have hIc := (zsp11_I_contDiff hφc hφ0 hφ1 hφR hQC hQi).1
  have hI : ContDiff ℝ 1 (zsp11_I μ φ Q) := hIc
  have hQt1 : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase =>
      zsp11_Qt μ φ Q p.1 p.2) := zsp11_Qt_contDiff hφC hQC hI
  have hQt2 : ∀ z z', zsp11_Qt μ φ Q z z' = zsp11_Qt μ φ Q z' z :=
    fun z z' => zsp11_Qt_symm hQs z z'
  -- centring
  have hcont_c : Continuous (zsp11_c μ φ Q) := hφc.mul hIc.continuous
  have hci : Integrable (zsp11_c μ φ Q) μ := by
    refine Integrable.mono' (integrable_const (W * Ca * (N : ℝ) ^ (1 / 64 : ℝ)))
      hcont_c.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact zsp11_c_bound hW ha0 hai hCa hφabs hQb' hK' z
  have hcent : ∀ z, ∫ z', zsp11_Qt μ φ Q z z' ∂μ = 0 := fun z =>
    zsp11_Qt_centred hφc hφ0 hφ1 hQcont hQi hci z
  -- sup and beG bounds
  have hsup : ∀ z z', |zsp11_Qt μ φ Q z z'| ≤
      W * (((N : ℝ) ^ (1 / 64 : ℝ)) ^ 2 + 3 * Ca * (N : ℝ) ^ (1 / 64 : ℝ)) := fun z z' =>
    zsp11_Qt_sup hW ha0 hai hCa hφabs hQb' hK' hK0 z z'
  have hD2nn : 0 ≤ 2 * Mh * Cv * (N : ℝ) ^ (1 / 32 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMh0) hCv0) (Real.rpow_nonneg hN0 _)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hA2 : ∀ (x v : Pos), ‖fderiv ℝ (fun v' : Pos => φ (x, v')) v‖ * a (x, v) ≤
      2 * Mh * Cv * (N : ℝ) ^ (1 / 32 : ℝ) := by
    intro x v
    have hgf := zsp11_phi_grad_facts (G2 := F N s) (p := 1 / 512) (C_V := Cv) (Mh := Mh)
      (M := (N : ℝ) ^ 8) hGC hGpos hMh (by positivity) hMh0 hCv0 hV (x, v)
    obtain ⟨hdisj, hbd⟩ := hgf
    dsimp only at hdisj hbd
    rw [← zsp11_norm_gradient]
    rcases hdisj with h0 | ⟨hlo1, _⟩
    · rw [h0, norm_zero, zero_mul]
      exact hD2nn
    · have hg : 0 < F N s (x, v) := hGpos (x, v)
      have hlo : (N : ℝ) ^ (-(8 : ℝ)) ≤ F N s (x, v) := by
        rw [zsp11_rp8 hN0]
        calc ((N : ℝ) ^ 8)⁻¹ ≤ ((N : ℝ) ^ 8)⁻¹ * ((N : ℝ) ^ 8 * F N s (x, v)) :=
              le_mul_of_one_le_right (by positivity) hlo1
          _ = F N s (x, v) := by field_simp
      have hpow0 := zsp11_rpow_N (x := F N s (x, v)) (N := (N : ℝ)) (p := 1 / 256)
        hN1 hlo (by norm_num)
      rw [show (8 : ℝ) * (1 / 256) = 1 / 32 by norm_num] at hpow0
      have hc0 : 0 ≤ 2 * Mh * Cv := mul_nonneg (mul_nonneg (by norm_num) hMh0) hCv0
      calc ‖gradient (fun w : Pos => zsp11_h ((N : ℝ) ^ 8 * F N s (x, w))) v‖ *
            a (x, v)
          ≤ (2 * Mh * Cv * F N s (x, v) ^ (-(1 / 512 : ℝ))) * a (x, v) :=
            mul_le_mul_of_nonneg_right hbd (ha0 _)
        _ = 2 * Mh * Cv * (F N s (x, v) ^ (-(1 / 512 : ℝ)) * F N s (x, v) ^ (-(1 / 512 : ℝ))) := by
            rw [ha_def]; ring
        _ = 2 * Mh * Cv * F N s (x, v) ^ (-(1 / 256 : ℝ)) := by
            rw [← Real.rpow_add hg]; norm_num
        _ ≤ 2 * Mh * Cv * (N : ℝ) ^ (1 / 32 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow0 hc0
  have hbeG := fun z y => zsp11_beG_Qt_bound (μ := μ) hφC hφ0 hφ1 hφR hQC hQi hW ha0 hai hCa
    hK hK0 hQb' hgb' hA2 hD2nn z y
  have hDc0 : 0 ≤ 2 * Mh * Cv := mul_nonneg (mul_nonneg (by norm_num) hMh0) hCv0
  set k : ℝ := (N : ℝ) ^ (1 / 64 : ℝ) with hk_def
  set m : ℝ := (N : ℝ) ^ (1 / 32 : ℝ) with hm_def
  set T : ℝ := (N : ℝ) ^ (3 / 64 : ℝ) with hT_def
  have hk0 : 0 ≤ k := Real.rpow_nonneg hN0 _
  have hT0 : 0 ≤ T := Real.rpow_nonneg hN0 _
  have hkk : k * k = m := by
    rw [hk_def, hm_def, ← Real.rpow_add hNpos]; norm_num
  have hkm : k * m = T := by
    rw [hk_def, hm_def, hT_def, ← Real.rpow_add hNpos]; norm_num
  have hmT : m ≤ T := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hm1 : 1 ≤ m := Real.one_le_rpow hN1 (by norm_num)
  have hkT : k ≤ T := by
    rw [← hkm]; exact le_mul_of_one_le_right hk0 hm1
  have hal := zsp11_alg (W := W) (Ca := Ca) (Dc := 2 * Mh * Cv) (D2 := 2 * Mh * Cv * m)
    (k := k) (m := m) (T := T) hW hCa0 hDc0 hT0 hkk hkm hmT hkT rfl
  have hk2 : k ^ 2 = m := by rw [sq]; exact hkk
  refine ⟨hQt1, hQt2, hcent, fun z z' => ⟨?_, ?_⟩⟩
  · calc |zsp11_Qt μ φ Q z z'| ≤ W * (k ^ 2 + 3 * Ca * k) := hsup z z'
      _ = W * (m + 3 * Ca * k) := by rw [hk2]
      _ ≤ _ := hal.1
  · have hb := hbeG z z'
    linarith [hal.2, hb]

end RieszChaos.ProofsB
