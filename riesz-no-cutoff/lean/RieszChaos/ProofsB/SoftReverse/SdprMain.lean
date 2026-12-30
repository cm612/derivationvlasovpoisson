module

public import RieszChaos.ProofsB.SoftReverse.SdprCen
public import RieszChaos.ProofsB.SoftReverse.SdfcFam
public import RieszChaos.ProofsB.SoftReverse.SdyKer

/-! # `sdpr_hR`: the difference of the pulled-back linearised kernels (prefix `sdpr_`)

For `d = softCutoffScale σ N`, `a = Φ N s 0 z`, `a₀ = Φ0 s 0 z`, `X = sdyX (Φ N) s z z'`, `X₀ = sdyX Φ0 s z z'`:
`sdyW_N - sdyW_0 = ⟪ψ_N(a) - ψ(a₀), F_N⟫ + ⟪ψ(a₀), F_N - F_0⟫` with `F = K_d(X) - E`.
The score difference is `≤ K √d + 2 L K d`, `‖F_N‖ ≤ C(E₂(X) + 1)`, the kernel difference is
`≤ C (1+2K)^3 2K d E₃(X)`, and the centring difference is `≤ Cf √d` (`sdpr_centre`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdpr_W_eq (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z z' : Phase) :
    sdyW χ d g Φ s z z' = ⟪velocityScore g s (Φ s 0 z),
      regularisedKernel 2 χ d (sdyX Φ s z z') - regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ :=
  rfl

/-- Pure real inequality closing the estimate. -/
lemma sdpr_arith (Ks C L Kf Bs Ck Cf a d p q : ℝ) (hKs : 0 ≤ Ks) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hKf : 0 ≤ Kf) (hBs : 0 ≤ Bs) (hCk : 0 ≤ Ck) (hCf : 0 ≤ Cf) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hda : d ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Ks * a + 2 * L * Kf * d) * (C * p + C) + Bs * (Ck * d * q + Cf * a) ≤
      (Ks * C + 2 * L * Kf * C + Bs * Ck + Bs * Cf) * (d * q + a * p + a) := by
  have hLK : 0 ≤ 2 * L * Kf * C := by positivity
  have h1 : 0 ≤ (Ks * C) * (d * q) := mul_nonneg (mul_nonneg hKs hC) (mul_nonneg hd hq)
  have h2 : 0 ≤ (2 * L * Kf * C) * (d * q) := mul_nonneg hLK (mul_nonneg hd hq)
  have h3 : 0 ≤ (2 * L * Kf * C) * p * (a - d) := mul_nonneg (mul_nonneg hLK hp) (by linarith)
  have h4 : 0 ≤ (2 * L * Kf * C) * (a - d) := mul_nonneg hLK (by linarith)
  have h5 : 0 ≤ (Bs * Ck) * (a * p + a) := mul_nonneg (mul_nonneg hBs hCk) (by positivity)
  have h6 : 0 ≤ (Bs * Cf) * (d * q + a * p) := mul_nonneg (mul_nonneg hBs hCf) (by positivity)
  nlinarith [h1, h2, h3, h4, h5, h6]

theorem sdpr_hR {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {Φ0 : ℝ → ℝ → Phase → Phase} (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) {T : ℝ} (hT : 0 < T) (hTT0 : T ≤ T0) (C : ℝ)
    (hD : ∀ N : ℕ, 1 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))
    (hflow : ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      dist (Φ N s 0 z) (Φ0 s 0 z) ≤ K * softCutoffScale σ N)
    (hscore : ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ‖velocityScore (fd N) s z - velocityScore f s z‖ ≤ K * Real.sqrt (softCutoffScale σ N)) :
    ∃ C₁ : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' -
          sdyW χ (softCutoffScale σ N) f Φ0 s z z'| ≤
        C₁ * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') +
          Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z') +
          Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨Kf0, hKf0⟩ := hflow
  obtain ⟨Ks0, hKs0⟩ := hscore
  obtain ⟨c3, hc3nn, hc3⟩ := sdt_row3 C
  have hC0 : 0 ≤ C := le_trans zero_le_one (hD 1 le_rfl).C_one
  obtain ⟨Kf, hKfdef⟩ : ∃ K : ℝ, K = max Kf0 0 := ⟨_, rfl⟩
  obtain ⟨Ks, hKsdef⟩ : ∃ K : ℝ, K = max Ks0 0 := ⟨_, rfl⟩
  have hKf0' : 0 ≤ Kf := by rw [hKfdef]; exact le_max_right _ _
  have hKs0' : 0 ≤ Ks := by rw [hKsdef]; exact le_max_right _ _
  have hKfge : Kf0 ≤ Kf := by rw [hKfdef]; exact le_max_left _ _
  have hKsge : Ks0 ≤ Ks := by rw [hKsdef]; exact le_max_left _ _
  obtain ⟨Ck, hCkdef⟩ : ∃ K : ℝ, K = C * (1 + 2 * Kf) ^ 3 * (2 * Kf) := ⟨_, rfl⟩
  have hCk0 : 0 ≤ Ck := by
    rw [hCkdef]; exact mul_nonneg (mul_nonneg hC0 (pow_nonneg (by linarith) 3)) (by linarith)
  obtain ⟨Cf, hCfdef⟩ : ∃ K : ℝ, K = 3 * (c3 * Ck) := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCfdef]; exact mul_nonneg (by norm_num) (mul_nonneg hc3nn hCk0)
  obtain ⟨L, hLdef⟩ : ∃ K : ℝ, K = B.score_lipschitz := ⟨_, rfl⟩
  obtain ⟨Bs, hBsdef⟩ : ∃ K : ℝ, K = B.score_bound := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact B.score_lipschitz_nonneg
  have hBs0 : 0 ≤ Bs := by rw [hBsdef]; exact B.score_bound_nonneg
  have hKs : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ‖velocityScore (fd N) s z - velocityScore f s z‖ ≤
        Ks * Real.sqrt (softCutoffScale σ N) := fun N hN s hs z =>
    (hKs0 N hN s hs z).trans (mul_le_mul_of_nonneg_right hKsge (Real.sqrt_nonneg _))
  have hKf : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      dist (Φ N s 0 z) (Φ0 s 0 z) ≤ Kf * softCutoffScale σ N := fun N hN s hs z =>
    (hKf0 N hN s hs z).trans (mul_le_mul_of_nonneg_right hKfge (le_of_lt (hD N hN).d_pos))
  have hc3N : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ z', sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') ∂(vlasovMeasure (fd N) 0) ≤
        c3 * (1 + Real.log (1 / softCutoffScale σ N)) :=
    fun N hN s hs z => hc3 _ T χ (fd N) (Φ N) (hD N hN) s hs z
  refine ⟨Ks * C + 2 * L * Kf * C + Bs * Ck + Bs * Cf, fun N hN s hs z z' => ?_⟩
  have hDN := hD N hN
  have hd : 0 < softCutoffScale σ N := hDN.d_pos
  have hd1 : softCutoffScale σ N ≤ 1 := hDN.d_le
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hTT0⟩
  have hsa0 : 0 ≤ Real.sqrt (softCutoffScale σ N) := Real.sqrt_nonneg _
  have hdsq : softCutoffScale σ N ≤ Real.sqrt (softCutoffScale σ N) := by
    have hsq : softCutoffScale σ N = Real.sqrt (softCutoffScale σ N) ^ 2 :=
      (Real.sq_sqrt hd.le).symm
    have hsa1 : Real.sqrt (softCutoffScale σ N) ≤ 1 := by
      have := Real.sqrt_le_sqrt hd1
      rwa [Real.sqrt_one] at this
    nlinarith [mul_nonneg hsa0 (sub_nonneg.2 hsa1)]
  -- the difference of the two inner products
  have hW : sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' -
      sdyW χ (softCutoffScale σ N) f Φ0 s z z' =
      ⟪velocityScore (fd N) s (Φ N s 0 z) - velocityScore f s (Φ0 s 0 z),
        regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))⟫_ℝ +
      ⟪velocityScore f s (Φ0 s 0 z),
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))) -
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z)))⟫_ℝ := by
    simp only [sdpr_W_eq, inner_sub_left, inner_sub_right]
    ring
  have hWb : |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' -
      sdyW χ (softCutoffScale σ N) f Φ0 s z z'| ≤
      ‖velocityScore (fd N) s (Φ N s 0 z) - velocityScore f s (Φ0 s 0 z)‖ *
        ‖regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))‖ +
      ‖velocityScore f s (Φ0 s 0 z)‖ *
        ‖(regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))) -
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z)))‖ := by
    rw [hW]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _))
  -- score difference
  have hpsi : ‖velocityScore (fd N) s (Φ N s 0 z) - velocityScore f s (Φ0 s 0 z)‖ ≤
      Ks * Real.sqrt (softCutoffScale σ N) + 2 * L * Kf * softCutoffScale σ N := by
    have h1 := hKs N hN s hs (Φ N s 0 z)
    have h2 : ‖velocityScore f s (Φ N s 0 z) - velocityScore f s (Φ0 s 0 z)‖ ≤
        B.score_lipschitz * (2 * dist (Φ N s 0 z) (Φ0 s 0 z)) :=
      (h.limiting.score_lipschitz s hsT0 _ _).trans
        (mul_le_mul_of_nonneg_left (sdy_phaseDist_le_two _ _) B.score_lipschitz_nonneg)
    rw [← hLdef] at h2
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKf N hN s hs z)
      zero_le_two) hL0
    have hsplit := norm_sub_le_norm_sub_add_norm_sub (velocityScore (fd N) s (Φ N s 0 z))
      (velocityScore f s (Φ N s 0 z)) (velocityScore f s (Φ0 s 0 z))
    have hring : L * (2 * (Kf * softCutoffScale σ N)) =
        2 * L * Kf * softCutoffScale σ N := by ring
    linarith
  -- bound on `F_N`
  have hFN : ‖regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
      regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))‖ ≤
      C * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z') + C :=
    (norm_sub_le _ _).trans (add_le_add (hDN.ker _)
      (hDN.field s hs (position (Φ N s 0 z))))
  -- bound on the f-score
  have hψ0 : ‖velocityScore f s (Φ0 s 0 z)‖ ≤ Bs := by
    rw [hBsdef]; exact h.limiting.score_bound s hsT0 _
  -- kernel and centring difference
  have hXd : ‖sdyX (Φ N) s z z' - sdyX Φ0 s z z'‖ ≤ 2 * Kf * softCutoffScale σ N := by
    unfold sdyX
    have h1 : ‖position (Φ N s 0 z) - position (Φ0 s 0 z)‖ ≤
        dist (Φ N s 0 z) (Φ0 s 0 z) := sdy_norm_position_sub_le _ _
    have h2 : ‖position (Φ N s 0 z') - position (Φ0 s 0 z')‖ ≤
        dist (Φ N s 0 z') (Φ0 s 0 z') := sdy_norm_position_sub_le _ _
    have hrw : (position (Φ N s 0 z) - position (Φ N s 0 z')) -
        (position (Φ0 s 0 z) - position (Φ0 s 0 z')) =
        (position (Φ N s 0 z) - position (Φ0 s 0 z)) -
          (position (Φ N s 0 z') - position (Φ0 s 0 z')) := by abel
    rw [hrw]
    have h5 := norm_sub_le (position (Φ N s 0 z) - position (Φ0 s 0 z))
      (position (Φ N s 0 z') - position (Φ0 s 0 z'))
    have h6 := hKf N hN s hs z
    have h7 := hKf N hN s hs z'
    have hring : 2 * Kf * softCutoffScale σ N =
        Kf * softCutoffScale σ N + Kf * softCutoffScale σ N := by ring
    linarith
  have hkd := sdpr_ker_diff hDN.cutoff hd hKf0' hC0 hDN.ker_deriv
    (sdyX (Φ N) s z z') (sdyX Φ0 s z z') hXd
  rw [norm_sub_rev] at hkd
  have hcent := sdpr_centre h hΦ0 Φ hT hTT0 C hD hKf0' hKf hc3nn hc3N N hN hs z
  rw [← hCkdef, ← hCfdef] at hcent
  have hFdiff : ‖(regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))) -
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z)))‖ ≤
      Ck * softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') +
        Cf * Real.sqrt (softCutoffScale σ N) := by
    have hrw : (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z))) -
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z') -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z))) =
        (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z')) -
        (regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z)) -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z))) := by abel
    rw [hrw]
    have h8 := norm_sub_le (regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
          regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z'))
        (regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) s (position (Φ N s 0 z)) -
          regularisedRieszField 2 χ (softCutoffScale σ N) f s (position (Φ0 s 0 z)))
    have hkd' : ‖regularisedKernel 2 χ (softCutoffScale σ N) (sdyX (Φ N) s z z') -
        regularisedKernel 2 χ (softCutoffScale σ N) (sdyX Φ0 s z z')‖ ≤
        Ck * softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') := by
      refine hkd.trans (le_of_eq ?_)
      rw [hCkdef]; ring
    linarith
  -- the final estimate
  have hp : 0 ≤ sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z') :=
    sdpr_E_nonneg 2 _ hd _
  have hq : 0 ≤ sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') :=
    sdpr_E_nonneg 3 _ hd _
  have hstep : |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' -
      sdyW χ (softCutoffScale σ N) f Φ0 s z z'| ≤
      (Ks * Real.sqrt (softCutoffScale σ N) + 2 * L * Kf * softCutoffScale σ N) *
        (C * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z') + C) +
      Bs * (Ck * softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z') +
        Cf * Real.sqrt (softCutoffScale σ N)) := by
    refine hWb.trans (add_le_add (mul_le_mul hpsi hFN (norm_nonneg _) ?_)
      (mul_le_mul hψ0 hFdiff (norm_nonneg _) hBs0))
    exact add_nonneg (mul_nonneg hKs0' hsa0)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL0) hKf0') hd.le)
  have harith := sdpr_arith Ks C L Kf Bs Ck Cf (Real.sqrt (softCutoffScale σ N))
    (softCutoffScale σ N) (sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z'))
    (sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z'))
    hKs0' hC0 hL0 hKf0' hBs0 hCk0 hCf0 hsa0 hd.le hdsq hp hq
  exact hstep.trans harith

end RieszChaos.ProofsB
