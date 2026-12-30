module
public import RieszChaos.ProofsB.Lead.LimMassAbs
public import RieszChaos.ProofsB.Lead.LimMassReal
public import RieszChaos.ProofsB.Lead.LimJ
public import RieszChaos.ProofsB.Lead.SplFam
public import RieszChaos.ProofsB.Lead.KrnJ
public import RieszChaos.ProofsB.Lead.KrnA
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

lemma lim_L_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => σ * Real.log (N : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold softLogScale softCutoffScale
  rw [one_div, Real.log_inv, Real.log_rpow hNpos]
  ring

lemma lim_d_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softCutoffScale σ N) atTop (𝓝 0) := by
  unfold softCutoffScale
  exact (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop

lemma lim_d_le_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    softCutoffScale σ N ≤ 1 := by
  unfold softCutoffScale
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

set_option maxHeartbeats 800000 in
theorem lim_point {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    (M C : ℝ) (hM : 1 ≤ M) (hC : 0 ≤ C) :
    ∃ G c X KJ : ℝ, 0 ≤ G ∧ 1 ≤ c ∧ c ≤ X ∧ 0 ≤ KJ ∧
      ∀ N : ℕ, 2 ≤ N → ∀ K w t : ℝ, 0 ≤ K → 0 ≤ w → w ≤ C → 1 ≤ softLogScale σ N →
        G * (K * T0 ^ 3 + T0 ^ 4) ≤ softLogScale σ N →
        LeadFamily (D.ops.Td N) (fun s => D.ops.Ud N s 0) T0 M K w →
        0 ≤ t → t ≤ RieszChaos.LimJ.limT T0 B →
        |exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t|
          ≤ G * (K * t ^ 3 + w * t ^ 2 * ((X + c) * √(softLogScale σ N)) + t ^ 4)
            + KJ * (t * (1 + |Real.log t|)) / 4 := by
  obtain ⟨G, hG0, hG⟩ := limA_pointwise (H := ExactCoulombSpace f) M
  obtain ⟨KJ, hKJ0, hKJ⟩ := RieszChaos.LimJ.lim_J h D
  have hT0 : 0 < T0 := h.hT0
  obtain ⟨Bβ, hBβ⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) T0)).exists_bound_of_continuousOn
    (continuousOn_softBeta D.base.limiting)
  have hBβ0 : 0 ≤ Bβ := le_trans (norm_nonneg _) (hBβ 0 ⟨le_rfl, hT0.le⟩)
  set S : ℝ := T0 + 1 + T0 ^ 2 with hSdef
  have hS0 : 0 ≤ S := by rw [hSdef]; nlinarith [sq_nonneg T0]
  set c : ℝ := 4 * Bβ + KJ * S + 1 with hcdef
  have hc1 : 1 ≤ c := by
    have : 0 ≤ KJ * S := mul_nonneg hKJ0 hS0
    rw [hcdef]; linarith
  set X : ℝ := c + 1 + G * C * T0 ^ 2 * c with hXdef
  have hGC : 0 ≤ G * C * T0 ^ 2 * c := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hG0 hC) (sq_nonneg T0)) (by linarith : (0:ℝ) ≤ c)
    exact this
  refine ⟨G, c, X, KJ, hG0, hc1, by rw [hXdef]; linarith, hKJ0, ?_⟩
  intro N hN2 K w t hK0 hw0 hwC hL1 hLK hF ht0 htT
  have hN1 : 1 ≤ N := by omega
  have htT0' : t ≤ T0 := htT.trans (RieszChaos.LimJ.limT_le_T0 T0 B)
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht0, htT0'⟩
  have hmass : exactCoulombLeadingMass D N t = RieszChaos.m (famA (fun s => D.ops.Ud N s 0) t) := by
    unfold exactCoulombLeadingMass
    rw [← (krn_A D hN1 htT0).1]
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  set L : ℝ := softLogScale σ N with hLdef
  have hL0 : 0 ≤ L := by linarith
  set s : ℝ := √L with hsdef
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := by nlinarith
  have hsL : s ≤ L := by nlinarith
  obtain ⟨hrep, hmem, hJt⟩ := krn_J_rep D hN1 htT0
  set nJ : ℝ := hsNorm (famJ (D.ops.Td N) t) hJt with hnJdef
  have hJsq : nJ ^ 2 = ∫ p : Phase × Phase,
      (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2) *
      (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    rw [hnJdef, krn_hsNorm_sq_eq hmem hrep hJt]
    congr 1
    funext p
    ring
  have hJb := hKJ N hN2 t t hpos le_rfl htT
  have hJb' : |nJ ^ 2 - 4 * L * softBeta f t| ≤ KJ * (t * (1 + |Real.log t|)) := by
    rw [hJsq]
    have h3 := hJb
    have e1 : KJ * t * (1 + |Real.log t|) = KJ * (t * (1 + |Real.log t|)) := by ring
    have e2 : 4 * L * softBeta f t = 4 * softLogScale σ N * softBeta f t := by
      rw [hLdef]; try ring
    rw [e1] at h3
    rw [e2]
    exact h3
  have hF1 : t * (1 + |Real.log t|) ≤ S := by
    rcases ht0.eq_or_lt with h0 | hp
    · rw [← h0]; simp; exact hS0
    · exact lim_tlog_bound hp htT0'
  have hβ : |softBeta f t| ≤ Bβ := by
    have := hBβ t htT0
    rwa [Real.norm_eq_abs] at this
  have hβ' : softBeta f t ≤ Bβ := (abs_le.mp hβ).2
  have hKJS : KJ * (t * (1 + |Real.log t|)) ≤ KJ * S := mul_le_mul_of_nonneg_left hF1 hKJ0
  have hnJsq : nJ ^ 2 ≤ c * L := by
    have h4 : 4 * L * softBeta f t ≤ 4 * L * Bβ := by
      apply mul_le_mul_of_nonneg_left hβ' (by linarith)
    have hKS0 : 0 ≤ KJ * S := mul_nonneg hKJ0 hS0
    have hKSL : KJ * S ≤ KJ * S * L := by
      have := mul_le_mul_of_nonneg_left hL1 hKS0
      linarith
    have hJ2 := (abs_le.mp hJb').2
    have hcL : c * L = 4 * Bβ * L + KJ * S * L + L := by rw [hcdef]; ring
    linarith
  have hnJ : nJ ≤ c * s := by
    have hc0 : 0 ≤ c := by linarith
    by_contra hcon
    push_neg at hcon
    have h1 : (c * s) ^ 2 = c ^ 2 * L := by rw [mul_pow, hs2]
    have h2 : c * L ≤ c ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) hL0
    nlinarith [mul_self_lt_mul_self (mul_nonneg hc0 hs0) hcon]
  obtain ⟨hA, hm1, hm2⟩ := hG _ _ _ _ _ _ hF htT0 hJt
  set nA : ℝ := hsNorm (famA (fun s => D.ops.Ud N s 0) t) hA with hnAdef
  have hnA0 : 0 ≤ nA := hsNorm_nonneg _ _
  have hnJ0 : 0 ≤ nJ := hsNorm_nonneg _ _
  have hGK : G * (K * t ^ 3 + t ^ 4) ≤ L := by
    have h1 : K * t ^ 3 + t ^ 4 ≤ K * T0 ^ 3 + T0 ^ 4 := by
      have a1 : t ^ 3 ≤ T0 ^ 3 := pow_le_pow_left₀ ht0 htT0' 3
      have a2 : t ^ 4 ≤ T0 ^ 4 := pow_le_pow_left₀ ht0 htT0' 4
      nlinarith [mul_le_mul_of_nonneg_left a1 hK0]
    have := mul_le_mul_of_nonneg_left h1 hG0
    linarith
  have hnA2 : nA ^ 2 ≤ X * L := by
    have hm2' := (abs_le.mp hm2).2
    have hw2 : w * t ^ 2 * nJ ≤ C * T0 ^ 2 * (c * s) := by
      have a1 : w * t ^ 2 ≤ C * T0 ^ 2 := by
        apply mul_le_mul hwC (pow_le_pow_left₀ ht0 htT0' 2) (sq_nonneg t) hC
      exact mul_le_mul a1 hnJ hnJ0 (mul_nonneg hC (sq_nonneg T0))
    have hGw : G * (w * t ^ 2 * nJ) ≤ G * (C * T0 ^ 2 * (c * s)) :=
      mul_le_mul_of_nonneg_left hw2 hG0
    have hGw' : G * (C * T0 ^ 2 * (c * s)) ≤ G * C * T0 ^ 2 * c * L := by
      have : G * (C * T0 ^ 2 * (c * s)) = G * C * T0 ^ 2 * c * s := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsL hGC
    have : G * (K * t ^ 3 + w * t ^ 2 * nJ + t ^ 4) ≤ L + G * C * T0 ^ 2 * c * L := by
      have e : G * (K * t ^ 3 + w * t ^ 2 * nJ + t ^ 4) = G * (K * t ^ 3 + t ^ 4) + G * (w * t ^ 2 * nJ) := by ring
      rw [e]; linarith
    have hX : X * L = c * L + L + G * C * T0 ^ 2 * c * L := by rw [hXdef]; ring
    rw [hX]
    linarith [(abs_le.mp hm2).2, hnJsq, this]
  have hnA : nA ≤ X * s := by
    have hX1 : 1 ≤ X := by rw [hXdef]; linarith [hGC, hc1]
    have hXX : X ≤ X ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hX1
    have hsq : (X * s) ^ 2 = X ^ 2 * L := by rw [← hs2]; ring
    have hXL : X * L ≤ X ^ 2 * L := mul_le_mul_of_nonneg_right hXX hL0
    have hsq2 : nA ^ 2 ≤ (X * s) ^ 2 := by rw [hsq]; linarith
    have hXs0 : 0 ≤ X * s := mul_nonneg (by linarith) hs0
    calc nA = √(nA ^ 2) := (Real.sqrt_sq hnA0).symm
      _ ≤ √((X * s) ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = X * s := Real.sqrt_sq hXs0
  have hwYs : w * t ^ 2 * (nA + nJ) ≤ w * t ^ 2 * ((X + c) * s) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw0 (sq_nonneg t))
    have : (X + c) * s = X * s + c * s := by ring
    rw [this]; linarith
  have hmG : |RieszChaos.m (famA (fun s => D.ops.Ud N s 0) t) - nJ ^ 2 / 4|
      ≤ G * (K * t ^ 3 + w * t ^ 2 * ((X + c) * s) + t ^ 4) := by
    refine hm1.trans ?_
    apply mul_le_mul_of_nonneg_left _ hG0
    linarith [hwYs]
  have e : RieszChaos.m (famA (fun s => D.ops.Ud N s 0) t) - L * softBeta f t
      = (RieszChaos.m (famA (fun s => D.ops.Ud N s 0) t) - nJ ^ 2 / 4)
        + (nJ ^ 2 - 4 * L * softBeta f t) / 4 := by ring
  have hq : |(nJ ^ 2 - 4 * L * softBeta f t) / 4| ≤ KJ * (t * (1 + |Real.log t|)) / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [hJb']
  rw [hmass, e]
  refine (abs_add_le _ _).trans ?_
  linarith [hmG, hq]

set_option maxHeartbeats 800000 in
theorem lim_mass_scaled {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0:ℝ) (RieszChaos.LimJ.limT T0 B),
      |exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t|
        ≤ ε * √(softLogScale σ N) := by
  intro ε hε
  have hσ : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := h.hT0
  obtain ⟨M, C, κ, hM, hC, hκ, hfam⟩ := lead_family D
  obtain ⟨G, c, X, KJ, hG0, hc1, hcX, hKJ0, hpt⟩ := lim_point h D M C hM hC
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = T0 + 1 + T0 ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; nlinarith [sq_nonneg T0]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = G * C * T0 ^ 2 * (X + c) := ⟨_, rfl⟩
  have hXc0 : 0 ≤ X + c := by linarith
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hG0 hC) (sq_nonneg T0)) hXc0
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε / (2 * (Q + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; exact div_pos hε (by linarith)
  have hθQ : θ * (Q + 1) = ε / 2 := by
    rw [hθdef]; field_simp
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (θ ^ κ⁻¹) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min one_pos (Real.rpow_pos_of_pos hθ0 _)
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδκ : δ ^ κ ≤ θ := by
    calc δ ^ κ ≤ (θ ^ κ⁻¹) ^ κ := Real.rpow_le_rpow hδ0.le (by rw [hδdef]; exact min_le_right _ _) hκ.le
      _ = θ := Real.rpow_inv_rpow hθ0.le hκ.ne'
  obtain ⟨K, hK0, hKF⟩ := hfam δ hδ0 hδ1
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 = 2 * (G * (K * T0 ^ 3 + T0 ^ 4) + KJ * S / 4) / ε :=
    ⟨_, rfl⟩
  have hd : ∀ᶠ N in atTop, softCutoffScale σ N < δ :=
    (tendsto_order.1 (lim_d_tendsto hσ)).2 δ hδ0
  have hLev := (lim_L_tendsto hσ).eventually_ge_atTop
    (max (G * (K * T0 ^ 3 + T0 ^ 4)) (max (A0 ^ 2) 1))
  filter_upwards [eventually_ge_atTop 2, hd, hLev] with N hN2 hdN hLN
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  have htT0' : t ≤ T0 := htT.trans (RieszChaos.LimJ.limT_le_T0 T0 B)
  have hthr : G * (K * T0 ^ 3 + T0 ^ 4) ≤ softLogScale σ N := le_trans (le_max_left _ _) hLN
  have hA2 : A0 ^ 2 ≤ softLogScale σ N :=
    (le_max_left (A0 ^ 2) 1).trans ((le_max_right _ _).trans hLN)
  have hL1 : 1 ≤ softLogScale σ N :=
    (le_max_right (A0 ^ 2) 1).trans ((le_max_right _ _).trans hLN)
  have hFam := hKF N (by omega) hdN.le
  have hwC : C * δ ^ κ ≤ C := mul_le_of_le_one_right hC (Real.rpow_le_one hδ0.le hδ1 hκ.le)
  have hw0 : 0 ≤ C * δ ^ κ := mul_nonneg hC (Real.rpow_nonneg hδ0.le _)
  have key := hpt N hN2 K (C * δ ^ κ) t hK0 hw0 hwC hL1 hthr hFam ht0 htT
  have hL0 : 0 ≤ softLogScale σ N := by linarith
  have hsA : A0 ≤ √(softLogScale σ N) := by
    calc A0 ≤ |A0| := le_abs_self _
      _ = √(A0 ^ 2) := (Real.sqrt_sq_eq_abs A0).symm
      _ ≤ √(softLogScale σ N) := Real.sqrt_le_sqrt hA2
  have hs0 : 0 ≤ √(softLogScale σ N) := Real.sqrt_nonneg _
  have ht3 : t ^ 3 ≤ T0 ^ 3 := pow_le_pow_left₀ ht0 htT0' 3
  have ht2 : t ^ 2 ≤ T0 ^ 2 := pow_le_pow_left₀ ht0 htT0' 2
  have ht4 : t ^ 4 ≤ T0 ^ 4 := pow_le_pow_left₀ ht0 htT0' 4
  have hYs0 : 0 ≤ (X + c) * √(softLogScale σ N) := mul_nonneg hXc0 hs0
  have hterm : G * (K * t ^ 3 + C * δ ^ κ * t ^ 2 * ((X + c) * √(softLogScale σ N)) + t ^ 4)
      ≤ G * (K * T0 ^ 3 + C * δ ^ κ * T0 ^ 2 * ((X + c) * √(softLogScale σ N)) + T0 ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ hG0
    have a1 : K * t ^ 3 ≤ K * T0 ^ 3 := mul_le_mul_of_nonneg_left ht3 hK0
    have a2 : C * δ ^ κ * t ^ 2 * ((X + c) * √(softLogScale σ N))
        ≤ C * δ ^ κ * T0 ^ 2 * ((X + c) * √(softLogScale σ N)) := by
      have := mul_le_mul_of_nonneg_right ht2 (mul_nonneg hw0 hYs0)
      linarith [this]
    linarith
  have hQterm : G * (K * T0 ^ 3 + C * δ ^ κ * T0 ^ 2 * ((X + c) * √(softLogScale σ N)) + T0 ^ 4)
      = G * K * T0 ^ 3 + G * T0 ^ 4 + Q * δ ^ κ * √(softLogScale σ N) := by
    rw [hQdef]; ring
  have hQδ : Q * δ ^ κ * √(softLogScale σ N) ≤ ε / 2 * √(softLogScale σ N) := by
    have h1 : Q * δ ^ κ ≤ Q * θ := mul_le_mul_of_nonneg_left hδκ hQ0
    have h2 : Q * θ ≤ ε / 2 := by nlinarith [hθQ, hθ0]
    have h3 : Q * δ ^ κ * √(softLogScale σ N) ≤ Q * θ * √(softLogScale σ N) :=
      mul_le_mul_of_nonneg_right h1 hs0
    have h4 : Q * θ * √(softLogScale σ N) ≤ ε / 2 * √(softLogScale σ N) :=
      mul_le_mul_of_nonneg_right h2 hs0
    linarith
  have hconst : G * K * T0 ^ 3 + G * T0 ^ 4 + KJ * S / 4 ≤ ε / 2 * √(softLogScale σ N) := by
    have hA0e : ε / 2 * A0 = G * K * T0 ^ 3 + G * T0 ^ 4 + KJ * S / 4 := by
      rw [hA0def]; field_simp
    have := mul_le_mul_of_nonneg_left hsA (by linarith : (0:ℝ) ≤ ε / 2)
    linarith
  have hF : KJ * (t * (1 + |Real.log t|)) / 4 ≤ KJ * S / 4 := by
    have h1 : t * (1 + |Real.log t|) ≤ S := by
      rw [hSdef]
      rcases ht0.eq_or_lt with h0 | hp
      · rw [← h0]; simp only [zero_mul]; nlinarith [sq_nonneg T0]
      · exact lim_tlog_bound hp htT0'
    have := mul_le_mul_of_nonneg_left h1 hKJ0
    linarith
  have hgoal : |exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t| ≤
      G * (K * t ^ 3 + C * δ ^ κ * t ^ 2 * ((X + c) * √(softLogScale σ N)) + t ^ 4)
        + KJ * (t * (1 + |Real.log t|)) / 4 := key
  linarith [hgoal, hterm, hQterm, hQδ, hconst, hF]

set_option maxHeartbeats 800000 in
theorem lim_mass_layer {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∀ M' > 0, ∀ ε > 0, ∀ᶠ N in atTop, ∀ u ∈ Icc (0:ℝ) M',
      |exactCoulombLeadingMass D N (u / softLogScale σ N) - softKappa f * u| ≤ ε := by
  intro M' hM' ε hε
  have hσ : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := h.hT0
  obtain ⟨M, C, κ, hM, hC, hκ, hfam⟩ := lead_family D
  obtain ⟨G, c, X, KJ, hG0, hc1, hcX, hKJ0, hpt⟩ := lim_point h D M C hM hC
  obtain ⟨K1, hK1, hF1⟩ := hfam 1 one_pos le_rfl
  have hC1 : C * (1:ℝ) ^ κ ≤ C := by rw [Real.one_rpow, mul_one]
  have hw0 : 0 ≤ C * (1:ℝ) ^ κ := by rw [Real.one_rpow, mul_one]; exact hC
  have hXc0 : 0 ≤ X + c := by linarith
  obtain ⟨Q1, hQ1def⟩ : ∃ Q1 : ℝ, Q1 = G * (K1 + 1 + C * (X + c) * M') := ⟨_, rfl⟩
  have hQ1 : 0 ≤ Q1 := by
    rw [hQ1def]
    apply mul_nonneg hG0
    have := mul_nonneg (mul_nonneg hC hXc0) hM'.le
    linarith
  obtain ⟨ηI, hηIdef⟩ : ∃ η : ℝ, η = ε / (4 * (Real.pi * M' + 1)) := ⟨_, rfl⟩
  have hPM : 0 < Real.pi * M' + 1 := by have := mul_pos Real.pi_pos hM'; linarith
  have hηI0 : 0 < ηI := by rw [hηIdef]; exact div_pos hε (by linarith)
  have hηIeq : ηI * (4 * (Real.pi * M' + 1)) = ε := by
    rw [hηIdef]; field_simp
  obtain ⟨ηF, hηFdef⟩ : ∃ η : ℝ, η = ε / (KJ + 1) := ⟨_, rfl⟩
  have hηF0 : 0 < ηF := by rw [hηFdef]; exact div_pos hε (by linarith)
  have hηFeq : KJ * ηF ≤ ε := by
    rw [hηFdef, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hIc : ContinuousOn (fun r => landauCoefficient f r) (Icc 0 T0) := by
    have := continuousOn_landauCoefficientAux D.base.limiting hT0
    exact this.congr (fun r _ => lim_landau_bridge f r)
  obtain ⟨τI, hτI, hτIT, hτIb⟩ := lim_small_right hT0 hIc hηI0
  have hFc : ContinuousOn (fun r : ℝ => r + |r * Real.log r|) (Icc 0 T0) :=
    (continuous_id.add (Real.continuous_mul_log.abs)).continuousOn
  obtain ⟨τF, hτF, hτFT, hτFb⟩ := lim_small_right hT0 hFc hηF0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min 1 (ε / (4 * (Q1 + 1))))
      (min (min τI τF) (RieszChaos.LimJ.limT T0 B)) := ⟨_, rfl⟩
  have hlimT := RieszChaos.LimJ.limT_pos B hT0
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (lt_min one_pos (div_pos hε (by linarith)))
      (lt_min (lt_min hτI hτF) hlimT)
  have hρ1 : ρ ≤ 1 := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρQ : ρ * Q1 ≤ ε / 4 := by
    have h1 : ρ ≤ ε / (4 * (Q1 + 1)) := by
      rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : ρ * (4 * (Q1 + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp h1
    have e : ρ * (4 * (Q1 + 1)) = 4 * (ρ * Q1) + 4 * ρ := by ring
    linarith
  have hρI : ρ ≤ τI := by
    rw [hρdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρF : ρ ≤ τF := by
    rw [hρdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρT : ρ ≤ RieszChaos.LimJ.limT T0 B := by
    rw [hρdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [eventually_ge_atTop 2,
    (lim_L_tendsto hσ).eventually_ge_atTop (max (M' / ρ) (max 1 (G * (K1 * T0 ^ 3 + T0 ^ 4))))]
    with N hN2 hLN
  intro u hu
  obtain ⟨hu0, huM⟩ := hu
  have hML : M' / ρ ≤ softLogScale σ N := (le_max_left _ _).trans hLN
  have hL1 : 1 ≤ softLogScale σ N :=
    ((le_max_left 1 _).trans (le_max_right _ _)).trans hLN
  have hthr : G * (K1 * T0 ^ 3 + T0 ^ 4) ≤ softLogScale σ N :=
    ((le_max_right 1 _).trans (le_max_right _ _)).trans hLN
  have hL0 : 0 < softLogScale σ N := by linarith
  have hML' : M' ≤ softLogScale σ N * ρ := by
    have := hML
    rw [div_le_iff₀ hρ0] at this
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = softLogScale σ N := ⟨_, rfl⟩
  rw [← hLdef] at hL0 hML'
  rw [← hLdef]
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = u / L := ⟨_, rfl⟩
  rw [← htdef]
  have ht0 : 0 ≤ t := by rw [htdef]; exact div_nonneg hu0 hL0.le
  have htρ : t ≤ ρ := by
    rw [htdef, div_le_iff₀ hL0]
    linarith [mul_comm L ρ]
  have htT : t ≤ RieszChaos.LimJ.limT T0 B := htρ.trans hρT
  have htI : t ≤ τI := htρ.trans hρI
  have htF : t ≤ τF := htρ.trans hρF
  have htLu : t * L = u := by rw [htdef]; field_simp
  have hs2 : √L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs0 : 0 ≤ √L := Real.sqrt_nonneg _
  have hs1 : 1 ≤ √L := by nlinarith
  have hsL : √L ≤ L := by nlinarith
  have ht1 : t ≤ 1 := htρ.trans hρ1
  have hts : t * √L ≤ M' := by
    have h1 : t * √L ≤ t * L := mul_le_mul_of_nonneg_left hsL ht0
    linarith [htLu]
  have hFN := hF1 N (by omega) (lim_d_le_one hσ (by omega))
  have hmain := hpt N hN2 K1 (C * (1:ℝ) ^ κ) t hK1 hw0 hC1 hL1 hthr hFN ht0 htT
  rw [← hLdef] at hmain
  have ht3t : t ^ 3 ≤ t := by nlinarith
  have ht4t : t ^ 4 ≤ t := by nlinarith
  have hA : C * (1:ℝ) ^ κ * t ^ 2 * ((X + c) * √L) ≤ C * (X + c) * M' * t := by
    have hnn : 0 ≤ t ^ 2 * ((X + c) * √L) := mul_nonneg (sq_nonneg t) (mul_nonneg hXc0 hs0)
    have e2 : t * ((X + c) * (t * √L)) ≤ t * ((X + c) * M') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts hXc0) ht0
    calc C * (1:ℝ) ^ κ * t ^ 2 * ((X + c) * √L)
        = C * (1:ℝ) ^ κ * (t ^ 2 * ((X + c) * √L)) := by ring
      _ ≤ C * (t ^ 2 * ((X + c) * √L)) := mul_le_mul_of_nonneg_right hC1 hnn
      _ = C * (t * ((X + c) * (t * √L))) := by ring
      _ ≤ C * (t * ((X + c) * M')) := mul_le_mul_of_nonneg_left e2 hC
      _ = C * (X + c) * M' * t := by ring
  have hinner : K1 * t ^ 3 + C * (1:ℝ) ^ κ * t ^ 2 * ((X + c) * √L) + t ^ 4
      ≤ (K1 + 1 + C * (X + c) * M') * t := by
    have a1 : K1 * t ^ 3 ≤ K1 * t := mul_le_mul_of_nonneg_left ht3t hK1
    have e : (K1 + 1 + C * (X + c) * M') * t = K1 * t + t + C * (X + c) * M' * t := by ring
    linarith
  have hGA : G * (K1 * t ^ 3 + C * (1:ℝ) ^ κ * t ^ 2 * ((X + c) * √L) + t ^ 4) ≤ Q1 * t := by
    have := mul_le_mul_of_nonneg_left hinner hG0
    rw [hQ1def]
    linarith [this]
  have hQt : Q1 * t ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left htρ hQ1
    linarith
  have hgt : t + |t * Real.log t| ≤ ηF := by
    have := hτFb t ht0 htF
    simp only [zero_mul, abs_zero, add_zero, sub_zero] at this
    exact le_trans (le_abs_self _) this
  have heqF : t * (1 + |Real.log t|) = t + |t * Real.log t| := by
    rw [abs_mul, abs_of_nonneg ht0]; ring
  have hPart2 : KJ * (t * (1 + |Real.log t|)) / 4 ≤ ε / 4 := by
    rw [heqF]
    have := mul_le_mul_of_nonneg_left hgt hKJ0
    linarith only [this, hηFeq]
  have htT0' : t ≤ T0 := htT.trans (RieszChaos.LimJ.limT_le_T0 T0 B)
  have hint : L * softBeta f t - softKappa f * u
      = L * Real.pi * ∫ r in (0:ℝ)..t, (landauCoefficient f r - landauCoefficient f 0) := by
    have hIi : IntervalIntegrable (fun r => landauCoefficient f r) volume 0 t :=
      ContinuousOn.intervalIntegrable (hIc.mono (by
        rw [uIcc_of_le ht0]
        exact Icc_subset_Icc le_rfl htT0'))
    rw [intervalIntegral.integral_sub hIi intervalIntegrable_const, intervalIntegral.integral_const]
    unfold softBeta softKappa
    rw [← htLu]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hkey : ∀ r ∈ Ioc (0:ℝ) t, ‖landauCoefficient f r - landauCoefficient f 0‖ ≤ ηI := by
    intro r hr
    rw [Real.norm_eq_abs]
    exact hτIb r hr.1.le (hr.2.trans htI)
  have hI : |∫ r in (0:ℝ)..t, (landauCoefficient f r - landauCoefficient f 0)| ≤ ηI * t := by
    have hmem : ∀ x ∈ Set.uIoc (0:ℝ) t, ‖(fun r => landauCoefficient f r - landauCoefficient f 0) x‖ ≤ ηI := by
      intro r hr
      have hr' : r ∈ Ioc (0:ℝ) t := by
        rw [Set.uIoc_of_le ht0] at hr
        exact hr
      exact hkey r hr'
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hmem
    have htabs : |t - 0| = t := by rw [sub_zero, abs_of_nonneg ht0]
    calc |∫ r in (0:ℝ)..t, (landauCoefficient f r - landauCoefficient f 0)|
        = ‖∫ r in (0:ℝ)..t, (landauCoefficient f r - landauCoefficient f 0)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ηI * |t - 0| := hnorm
      _ = ηI * t := by rw [htabs]
  have hbound : |L * softBeta f t - softKappa f * u| ≤ ε / 4 := by
    rw [hint, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos Real.pi_pos]
    have h1 := mul_le_mul_of_nonneg_left hI (mul_nonneg hL0.le Real.pi_pos.le)
    have h2 : L * Real.pi * (ηI * t) = Real.pi * ηI * u := by rw [← htLu]; ring
    have h3 : Real.pi * ηI * u ≤ Real.pi * ηI * M' :=
      mul_le_mul_of_nonneg_left huM (mul_nonneg Real.pi_pos.le hηI0.le)
    have e : ηI * (4 * (Real.pi * M' + 1)) = 4 * (Real.pi * ηI * M') + 4 * ηI := by ring
    have h4 : Real.pi * ηI * M' ≤ ε / 4 := by linarith only [hηIeq, e, hηI0]
    have h5 : |(1:ℝ)| = 1 := abs_one
    linarith only [h1, h2, h3, h4]
  have hmass : |exactCoulombLeadingMass D N t - L * softBeta f t| ≤ ε / 4 + ε / 4 := by
    linarith only [hmain, hGA, hQt, hPart2]
  have e : exactCoulombLeadingMass D N t - softKappa f * u
      = (exactCoulombLeadingMass D N t - L * softBeta f t) + (L * softBeta f t - softKappa f * u) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hmass, hbound, hε]

end RieszChaos.ProofsB
