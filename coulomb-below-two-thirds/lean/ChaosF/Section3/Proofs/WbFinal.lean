module

public import ChaosF.Section3.Proofs.WbDefs

/-! # Part F: the score and the transported bumps, assembly (prefix `wb_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

theorem wb_beta_pos (a : Pos) : 0 < wb_beta a := Real.exp_pos _

theorem wb_Window.mono {w : Pos → ℝ} {K K' : ℝ} (h : wb_Window w K) (hK : K ≤ K') : wb_Window w K' :=
  ⟨h.smooth, fun j hj a => (h.bound j hj a).trans (mul_le_mul_of_nonneg_right hK (wb_beta_pos a).le)⟩

theorem wb_beta_le (a : Pos) : wb_beta a ≤ Real.exp (-‖a‖) := by
  have : ‖a‖ ≤ Real.sqrt (1 + ‖a‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  exact Real.exp_le_exp.2 (neg_le_neg this)

theorem wb_beta_le_one (a : Pos) : wb_beta a ≤ 1 :=
  (wb_beta_le a).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _)))

theorem wb_beta_mul_le (z : Phase) : wb_beta z.1 * wb_beta z.2 ≤ Real.exp (-‖z‖) := by
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · have : ‖z‖ = ‖z.2‖ := by rw [Prod.norm_def, max_eq_right h]
    rw [this]
    calc wb_beta z.1 * wb_beta z.2 ≤ 1 * wb_beta z.2 := mul_le_mul_of_nonneg_right (wb_beta_le_one _) (wb_beta_pos _).le
      _ = wb_beta z.2 := one_mul _
      _ ≤ _ := wb_beta_le _
  · have : ‖z‖ = ‖z.1‖ := by rw [Prod.norm_def, max_eq_left h]
    rw [this]
    calc wb_beta z.1 * wb_beta z.2 ≤ wb_beta z.1 * 1 := mul_le_mul_of_nonneg_left (wb_beta_le_one _) (wb_beta_pos _).le
      _ = wb_beta z.1 := mul_one _
      _ ≤ _ := wb_beta_le _

/-- The majorant of separated centres is bounded. -/
theorem wb_pack_val (hpack : wb_packStmt) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (ℓ V : ℝ), 0 < ℓ → 0 < V → ∀ (n : ℕ) (c : Fin n → Phase) (spatial : Prop),
    (spatial → ∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (2 * ℓ)) (‖(c α).2 - (c α').2‖ / V)) →
    (¬spatial → ∀ α α', α ≠ α' → 100 * V ≤ ‖(c α).2 - (c α').2‖) →
    ∀ u z, ∑ α, wb_val wb_beta ℓ V c spatial α u z ≤ B := by
  obtain ⟨B₁, hB₁, h₁⟩ := hpack Phase
  obtain ⟨B₂, hB₂, h₂⟩ := hpack Pos
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun ℓ V hℓ hV n c spatial hs hns u z => ?_⟩
  have h2ℓ : (0:ℝ) < 2 * ℓ := by linarith
  have hnorm : ∀ (a : ℝ), 0 < a → ∀ x y : Pos, ‖a⁻¹ • x - a⁻¹ • y‖ = ‖x - y‖ / a := fun a ha x y => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_eq_div]
  by_cases hsp : spatial
  · set p : Fin n → Phase := fun α => ((2 * ℓ)⁻¹ • (c α).1, V⁻¹ • (c α).2) with hp
    set q : Phase := ((2 * ℓ)⁻¹ • (z.1 - u • z.2), V⁻¹ • z.2) with hq
    have hsep : ∀ α α', α ≠ α' → 1 ≤ ‖p α - p α'‖ := by
      intro α α' h
      have e : ‖p α - p α'‖ = max (‖(c α).1 - (c α').1‖ / (2 * ℓ)) (‖(c α).2 - (c α').2‖ / V) := by
        rw [Prod.norm_def, ← hnorm _ h2ℓ, ← hnorm _ hV]; rfl
      rw [e]; exact le_trans (by norm_num) (hs hsp α α' h)
    refine le_trans (sum_le_sum (fun α _ => ?_)) ((h₁ n p hsep q).trans (le_add_of_nonneg_right hB₂))
    have h3 := wb_beta_mul_le (q - p α)
    have e1 : (q - p α).1 = (2 * ℓ)⁻¹ • (z.1 - u • z.2 - (c α).1) := by rw [hq, hp]; exact (smul_sub _ _ _).symm
    have e2 : (q - p α).2 = V⁻¹ • (z.2 - (c α).2) := by rw [hq, hp]; exact (smul_sub _ _ _).symm
    rw [e1, e2] at h3
    unfold wb_val; rw [ite_eq_left hsp]; exact h3
  · have hsep : ∀ α α', α ≠ α' → 1 ≤ ‖V⁻¹ • (c α).2 - V⁻¹ • (c α').2‖ := by
      intro α α' h
      rw [hnorm _ hV, le_div_iff₀ hV]
      have := hns hsp α α' h
      nlinarith
    refine le_trans (sum_le_sum (fun α _ => ?_)) ((h₂ n (fun α => V⁻¹ • (c α).2) hsep (V⁻¹ • z.2)).trans (le_add_of_nonneg_left hB₁))
    unfold wb_val; rw [ite_eq_right hsp, one_mul, smul_sub]; exact wb_beta_le _

/-- Powers of the logarithm are eventually below every power of `N`. -/
theorem wb_log_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, logScale N ^ m ≤ (N : ℝ) ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (half_pos hδ)).bound one_pos
  have h2 : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [h2.eventually h, eventually_ge_atTop 2] with N hN hN2
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hL : 0 ≤ Real.log (2 * (N:ℝ)) := Real.log_nonneg (by linarith)
  rw [one_mul, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  have e : (N : ℝ) ^ δ = ((N:ℝ) ^ (2:ℕ)) ^ (δ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hlog : logScale N = Real.log (2 * (N:ℝ)) := rfl
  rw [hlog, e]
  exact hN.trans (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity))

/-- The free derivative of the Hessian costs the price of the pairs. -/
theorem wb_dh_pairs (hprice : wb_priceStmt) {N : ℕ} {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {tf Λ Dm : ℝ} (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hΛ : 0 ≤ Λ) (hF : FixedBounds ζ P A γ tf Λ) (g : ℝ → Phase → ℝ)
    (J : Finset ℝ) (hDm : 0 ≤ Dm) (hdh : ∀ u ∈ Ioo 0 tf, u ∉ J → ∀ x v, ‖DHg g u x v‖ ≤ Dm) :
    pairs (Sparse.members A entry) tf (fun u i l => s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) ≤
      Dm * (Λ * P.k ^ 2 * s P N ^ 2 * tf) := by
  obtain ⟨hint, hle⟩ := hprice hd hΛ hF
  have htf := hd.horizon.1
  have hμ : ∀ u i l, 0 ≤ s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
    intro u i l
    have := hd.pos.2.1
    unfold Sparse.mu; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hDm)
  unfold pairs
  rw [← intervalIntegral.integral_const_mul]
  refine le_trans (Real.le_norm_self _) (intervalIntegral.norm_integral_le_of_norm_le htf ?_ (hint.const_mul Dm))
  have hfin : ∀ᵐ u : ℝ, u ∉ insert tf J := (insert tf J).countable_toSet.ae_notMem volume
  filter_upwards [hfin] with u hu huI
  have hu' : u ∈ Ioo 0 tf := ⟨huI.1, lt_of_le_of_ne huI.2 (fun h => hu (h ▸ mem_insert_self _ _))⟩
  rw [Real.norm_of_nonneg ?pos, mul_sum]
  case pos => exact sum_nonneg (fun i _ => sum_nonneg (fun l _ => mul_nonneg (hμ u i l) (ContinuousLinearMap.opNorm_nonneg _)))
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun l _ => ?_)
  rw [mul_comm Dm]
  exact mul_le_mul_of_nonneg_left (hdh u hu' (fun h => hu (mem_insert_of_mem h)) _ _) (hμ u i l)

/-- The jump sum is paid by the removed values of the majorant. -/
theorem wb_jsum {N n : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : Fin n → ℝ) (μ J : ℝ → Fin N → Fin N → ℝ)
    (val : Fin n → ℝ → Fin N → ℝ) (G k σ : ℝ) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hcard : (A.card : ℝ) ≤ k)
    (hμ : ∀ τ i l, 0 ≤ μ τ i l ∧ μ τ i l ≤ σ) (hval : ∀ α τ l, 0 ≤ val α τ l)
    (hJ : ∀ τ ∈ Finset.univ.image t, ∀ i l, J τ i l ≤ G * ∑ α ∈ Finset.univ.filter (fun α => t α = τ), val α τ l)
    (hJ0 : ∀ τ i l, 0 ≤ J τ i l) :
    ∑ τ ∈ Finset.univ.image t, ∑ i ∈ Sparse.members A entry τ, ∑ l ∈ (Sparse.members A entry τ).filter (fun l => i < l), μ τ i l * J τ i l ≤
      G * σ * k * ∑ α, ∑ l ∈ Sparse.members A entry (t α), val α (t α) l := by
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans hcard
  have key : ∀ τ ∈ Finset.univ.image t, ∑ i ∈ Sparse.members A entry τ, ∑ l ∈ (Sparse.members A entry τ).filter (fun l => i < l), μ τ i l * J τ i l ≤
      G * σ * k * ∑ α ∈ Finset.univ.filter (fun α => t α = τ), ∑ l ∈ Sparse.members A entry (t α), val α (t α) l := by
    intro τ hτ
    set M := Sparse.members A entry τ with hM
    set V : Fin N → ℝ := fun l => ∑ α ∈ Finset.univ.filter (fun α => t α = τ), val α τ l with hV
    have hV0 : ∀ l, 0 ≤ V l := fun l => sum_nonneg (fun α _ => hval α τ l)
    have e : ∑ α ∈ Finset.univ.filter (fun α => t α = τ), ∑ l ∈ Sparse.members A entry (t α), val α (t α) l = ∑ l ∈ M, V l := by
      rw [hV]; simp only
      rw [sum_comm]
      refine sum_congr rfl (fun α hα => ?_)
      rw [(mem_filter.1 hα).2]
    rw [e]
    have h1 : ∀ i ∈ M, ∑ l ∈ M.filter (fun l => i < l), μ τ i l * J τ i l ≤ G * σ * ∑ l ∈ M, V l := by
      intro i _
      rw [mul_sum]
      refine le_trans (sum_le_sum (fun l _ => ?_)) (sum_le_sum_of_subset_of_nonneg (filter_subset (fun l => i < l) M)
        (fun l _ _ => mul_nonneg (mul_nonneg hG hσ) (hV0 l)))
      calc μ τ i l * J τ i l ≤ σ * (G * V l) := mul_le_mul (hμ τ i l).2 (hJ τ hτ i l) (hJ0 τ i l) hσ
        _ = G * σ * V l := by ring
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hMk : (M.card : ℝ) ≤ k := le_trans (by exact_mod_cast Finset.card_le_card (filter_subset _ A)) hcard
    have h0 : 0 ≤ G * σ * ∑ l ∈ M, V l := mul_nonneg (mul_nonneg hG hσ) (sum_nonneg (fun l _ => hV0 l))
    calc (M.card : ℝ) * (G * σ * ∑ l ∈ M, V l) ≤ k * (G * σ * ∑ l ∈ M, V l) := mul_le_mul_of_nonneg_right hMk h0
      _ = G * σ * k * ∑ l ∈ M, V l := by ring
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [← mul_sum, sum_fiberwise_of_maps_to (fun α _ => mem_image_of_mem t (mem_univ α))]

/-- The two absorptions of `III:cor:bumps`. -/
theorem wb_absorb {Z Zp Q X E c M₁ k y : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) (hX : 0 ≤ X) (hM : 0 ≤ M₁) (hQ0 : 0 ≤ Q) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (hZ : Z ≤ E * X + c * (k * y) * Q) (hZp : Zp ≤ E * X + c * (k * y) * Q) (hQ : Q ≤ M₁ * k + Zp)
    (hsmall : c * (k * y) ≤ 1 / 2) (hX2 : k ^ 2 * y ≤ X) : Z ≤ (2 * E + 2 * c * M₁) * X := by
  set e := c * (k * y) with he
  have he0 : 0 ≤ e := mul_nonneg hc (mul_nonneg hk hy)
  have h1 : Q ≤ 2 * (M₁ * k + E * X) := by
    have := mul_le_mul_of_nonneg_right hsmall hQ0
    linarith
  have h2 : e * Q ≤ e * (2 * (M₁ * k + E * X)) := mul_le_mul_of_nonneg_left h1 he0
  have h3 : e * (M₁ * k) ≤ c * M₁ * X := by
    have : e * (M₁ * k) = c * M₁ * (k ^ 2 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hX2 (mul_nonneg hc hM)
  have h4 : e * (E * X) ≤ 1 / 2 * (E * X) := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hE hX)
  nlinarith

/-- `signed_score_bumps_unif` from the fixed set, the signed estimate and the pieces. -/
theorem wb_score_of (hwin : wb_winStmt) (hpack : wb_packStmt) (hprice : wb_priceStmt) (hsplit : wb_splitStmt) (hmass : wb_massStmt)
    (hbump : wb_bumpStmt) (hscore : wb_scoreStmt) (hF : Work.FixedUnif) (hS : Work.SignedUnif) : Work.ScoreBumpsUnif := by
  intro Cz T pad Cf cf Δ C₀ δ' hΔ hC₀ hδ D ψ hψ hψ1 hψ0 hψr
  have hσ : (0:ℝ) < sigmaStar := by unfold sigmaStar eta; norm_num
  have hδ'0 : 0 < δ' := lt_trans (half_pos hσ) hδ
  have hΔ0 : 0 < Δ := hσ.trans hΔ
  set d₀ := (sigmaStar / 2 + δ') / 2 with hd₀
  have h1 : sigmaStar / 2 < d₀ := by rw [hd₀]; linarith
  have h2 : d₀ ≤ δ' := by rw [hd₀]; linarith
  obtain ⟨CF, hCF, m, NF, hFix⟩ := hF Cz Δ C₀ hΔ hC₀ D
  obtain ⟨CS, hCS, NS, hSig⟩ := hS Cz Δ C₀ d₀ hΔ hC₀ h1 D
  obtain ⟨⟨Kβ, hKβ0, hKβ⟩, hwinψ⟩ := hwin
  obtain ⟨Kψ, hKψ0, hKψ⟩ := hwinψ ψ hψ hψ1 hψ0 hψr
  obtain ⟨B, hB, hpk⟩ := wb_pack_val hpack
  obtain ⟨Cb, hCb, hbf⟩ := hbump (max Kβ Kψ) B (hKβ0.trans (le_max_left _ _)) hB
  obtain ⟨Cs, hCs, hsc⟩ := hscore T pad Cf cf
  set Es := Cs * (1 + CS * CF + 4 * CF) with hEs
  set E := Cb * (1 + CS * CF + 4 * CF) with hE
  set M₁ := B + Cb * B * C₀ with hM₁
  set Cbu := 2 * E + 2 * (CS * Cb) * M₁ with hCbu
  have hEs0 : 0 < Es := by rw [hEs]; positivity
  have hE0 : 0 < E := by rw [hE]; positivity
  have hM0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  have hCbu0 : 0 < Cbu := by
    have : 0 ≤ 2 * (CS * Cb) * M₁ := by positivity
    rw [hCbu]; linarith
  have hsmall_ev : ∀ᶠ N : ℕ in atTop, CS * Cb * (N : ℝ) ^ (-Δ) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_neg_atTop hΔ0).comp tendsto_natCast_atTop_atTop).const_mul (CS * Cb)
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hsmall_ev.and (wb_log_le m hδ'0))
  refine ⟨Es + Cbu, add_pos hEs0 hCbu0, max (max NF NS) N₁, fun ζ hζ hζ' N hN hN2 P A entry γ tf hd hU1 hTh => ?_⟩
  have hNF : NF ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNS : NS ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨hsm, hlog⟩ := hN₁ N ((le_max_right _ _).trans hN)
  have hFB := hFix ζ hζ hζ' N hNF hN2 P A entry γ tf hd
  set Λ := CF * logScale N ^ m with hΛ
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ logScale N := Real.log_nonneg (by linarith)
  have hΛ0 : 0 ≤ Λ := mul_nonneg hCF.le (pow_nonneg hL0 _)
  have hΛle : Λ ≤ CF * (N : ℝ) ^ δ' := mul_le_mul_of_nonneg_left hlog hCF.le
  set Nd := (N : ℝ) ^ δ' with hNd
  have hNd1 : 1 ≤ Nd := Real.one_le_rpow hN1 hδ'0.le
  have hNd0 : (N : ℝ) ^ d₀ ≤ Nd := Real.rpow_le_rpow_of_exponent_le hN1 h2
  have hUpos : 0 < P.U := hd.pos.1
  have hεpos : 0 < P.ε := hd.pos.2.1
  have hk1 : 1 ≤ P.k := hd.pos.2.2.1
  have hk0 : 0 ≤ P.k := zero_le_one.trans hk1
  have htf : 0 ≤ tf := hd.horizon.1
  have hs0 : 0 ≤ s P N := Real.sqrt_nonneg _
  have hcharge : 0 ≤ charge N := by
    unfold RepulsiveChaos.charge; positivity
  have hs2 : s P N ^ 2 = charge N / P.ε := Real.sq_sqrt (div_nonneg hcharge hεpos.le)
  have hgain0 : 0 ≤ gain P N := by
    unfold gain
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hUpos.le) hs0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hgain2 : P.k ^ 2 * s P N ^ 2 ≤ gain P N :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hUpos.le) hs0)
  have hΛgain : Λ * (P.k ^ 2 * s P N ^ 2) ≤ CF * (Nd * gain P N) := by
    calc Λ * (P.k ^ 2 * s P N ^ 2) ≤ (CF * Nd) * gain P N := mul_le_mul hΛle hgain2 (by positivity) (by positivity)
      _ = _ := by ring
  have hΛks : 0 ≤ Λ * (P.k ^ 2 * s P N ^ 2) := mul_nonneg hΛ0 (by positivity)
  refine ⟨?_, ?_⟩
  · intro f hf t₀ ht₀ htfT
    obtain ⟨g, hg, hbox, hmix, hdh, hgrad⟩ := hsc f hf t₀ ht₀ tf P.U htf htfT hUpos.le hU1
    have hZB : ZB ζ P A entry γ tf (fun u z => score f (t₀ + u) z) = ZB ζ P A entry γ tf (wb_grad g) := by
      unfold ZB pairs
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le htf] at hu
      simp only [hgrad u hu]
    rw [hZB]
    have htf1 : tf ≤ 1 := hd.horizon.2.1.trans hTh
    have hsp := hsplit hζ hd hΛ0 hFB g ∅ hg hCs.le hmix
    have hsg := hSig ζ hζ hζ' N hNS hN2 P A entry γ tf hd g ∅ Cs hg (fun u hu x v _ => hbox u hu x v)
    rw [sum_empty, add_zero] at hsg
    have hdhp := wb_dh_pairs hprice hd hΛ0 hFB g ∅ hCs.le (fun u hu _ => hdh u hu)
    have hb : Cs * (Λ * P.k ^ 2 * s P N ^ 2 * tf) ≤ Cs * (CF * (Nd * gain P N)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCs.le
      calc Λ * P.k ^ 2 * s P N ^ 2 * tf = (Λ * (P.k ^ 2 * s P N ^ 2)) * tf := by ring
        _ ≤ (Λ * (P.k ^ 2 * s P N ^ 2)) * 1 := mul_le_mul_of_nonneg_left htf1 hΛks
        _ ≤ _ := by rw [mul_one]; exact hΛgain
    have ha : (N : ℝ) ^ d₀ * Cs * gain P N ≤ Cs * (Nd * gain P N) := by
      calc (N : ℝ) ^ d₀ * Cs * gain P N = Cs * ((N : ℝ) ^ d₀ * gain P N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNd0 hgain0) hCs.le
    have htot : |ZB ζ P A entry γ tf (wb_grad g)| ≤ Es * (Nd * gain P N) := by
      have h3 := mul_le_mul_of_nonneg_left (hdhp.trans hb) hCS.le
      have e : Es * (Nd * gain P N) = Cs * (Nd * gain P N) + CS * (Cs * (CF * (Nd * gain P N))) + 4 * (Cs * (CF * (Nd * gain P N))) := by
        rw [hEs]; ring
      have e' : 4 * Cs * Λ * P.k ^ 2 * s P N ^ 2 * tf = 4 * (Cs * (Λ * P.k ^ 2 * s P N ^ 2 * tf)) := by ring
      rw [e'] at hsp
      rw [e]
      linarith
    refine htot.trans ?_
    rw [mul_assoc (Es + Cbu)]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hgain0)
  · intro n c t hnk ht
    -- one bound for both kinds of bumps
    have core : ∀ (ℓ V : ℝ) (spatial : Prop), 0 < ℓ → P.U ≤ V → (spatial → tf ≤ 2 * ℓ / V) →
        (∀ u z, ∑ α, wb_val wb_beta ℓ V c spatial α u z ≤ B) →
        |ZB ζ P A entry γ tf (wb_grad (bumps ψ ℓ V c t spatial))| ≤ (Es + Cbu) * (N : ℝ) ^ δ' * gain P N / V ^ 2 := by
      intro ℓ V spatial hℓ hUV htfs hpack'
      have hV : 0 < V := hUpos.trans_le hUV
      have fψ := hbf ψ (hKψ.mono (le_max_right _ _)) ℓ V P.U tf spatial hℓ hUpos hUV htf htfs n c t ht hpack'
      have fβ := hbf wb_beta (hKβ.mono (le_max_left _ _)) ℓ V P.U tf spatial hℓ hUpos hUV htf htfs n c t ht hpack'
      set Dm : ℝ := if spatial then Cb / (2 * ℓ * V) else 0 with hDm
      have hDm0 : 0 ≤ Dm := by rw [hDm]; split_ifs <;> positivity
      have hDmtf : Dm * tf ≤ Cb / V ^ 2 := by
        rw [hDm]; split_ifs with h
        · calc Cb / (2 * ℓ * V) * tf ≤ Cb / (2 * ℓ * V) * (2 * ℓ / V) := mul_le_mul_of_nonneg_left (htfs h) (by positivity)
            _ = Cb / V ^ 2 := by field_simp
        · rw [zero_mul]; positivity
      set Q := ∑ α, ∑ l ∈ Sparse.members A entry (t α), wb_val wb_beta ℓ V c spatial α (t α) (γ (t α) l) with hQ
      have hval : ∀ α u z, 0 ≤ wb_val wb_beta ℓ V c spatial α u z := by
        intro α u z
        unfold wb_val
        refine mul_nonneg ?_ (wb_beta_pos _).le
        split_ifs
        exacts [(wb_beta_pos _).le, zero_le_one]
      have hQ0 : 0 ≤ Q := sum_nonneg (fun α _ => sum_nonneg (fun l _ => hval _ _ _))
      set X := Nd * gain P N / V ^ 2 with hX
      have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg (by positivity) hgain0) (sq_nonneg _)
      set y := s P N ^ 2 / V ^ 2 with hy
      have hy0 : 0 ≤ y := by rw [hy]; positivity
      have any : ∀ w : Pos → ℝ, wb_BumpFacts w ℓ V P.U tf Cb c t spatial →
          |ZB ζ P A entry γ tf (wb_grad (bumps w ℓ V c t spatial))| ≤ E * X + CS * Cb * (P.k * y) * Q := by
        intro w fw
        have hsp := hsplit hζ hd hΛ0 hFB _ _ fw.test hDm0 fw.mixed
        have hsg := hSig ζ hζ hζ' N hNS hN2 P A entry γ tf hd _ _ (Cb / V ^ 2) fw.test (fun u hu x v _ => fw.hess u hu x v)
        have hdhp := wb_dh_pairs hprice hd hΛ0 hFB (bumps w ℓ V c t spatial) (Finset.univ.image t) hDm0 fw.dh
        have hjs := wb_jsum A entry t (fun τ i l => s P N ^ 2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε))
          (fun τ _ l => ‖Work.jump (bumps w ℓ V c t spatial) τ (γ τ l).1 (γ τ l).2‖)
          (fun α τ l => wb_val wb_beta ℓ V c spatial α τ (γ τ l)) (Cb / V ^ 2) P.k (s P N ^ 2) (by positivity) (sq_nonneg _) hd.card
          (fun τ i l => by
            have h0 : (0:ℝ) ≤ ‖(γ τ i).1 - (γ τ l).1‖ / P.ε := by positivity
            unfold Sparse.mu
            exact ⟨mul_nonneg (sq_nonneg _) (inv_nonneg.2 (by linarith)),
              mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith))⟩)
          (fun α τ l => hval _ _ _) (fun τ hτ _ l => fw.jumps τ hτ _ _) (fun _ _ _ => ContinuousLinearMap.opNorm_nonneg _)
        have hb : Dm * (Λ * P.k ^ 2 * s P N ^ 2 * tf) ≤ Cb * CF * X := by
          have e : Dm * (Λ * P.k ^ 2 * s P N ^ 2 * tf) = (Dm * tf) * (Λ * (P.k ^ 2 * s P N ^ 2)) := by ring
          have e' : Cb * CF * X = (Cb / V ^ 2) * (CF * (Nd * gain P N)) := by rw [hX]; ring
          rw [e, e']
          exact mul_le_mul hDmtf hΛgain hΛks (by positivity)
        have ha : (N : ℝ) ^ d₀ * (Cb / V ^ 2) * gain P N ≤ Cb * X := by
          have e : (N : ℝ) ^ d₀ * (Cb / V ^ 2) * gain P N = (Cb / V ^ 2) * ((N : ℝ) ^ d₀ * gain P N) := by ring
          have e' : Cb * X = (Cb / V ^ 2) * (Nd * gain P N) := by rw [hX]; ring
          rw [e, e']
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNd0 hgain0) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add (hdhp.trans hb) hjs) hCS.le
        have h4 : 4 * Dm * Λ * P.k ^ 2 * s P N ^ 2 * tf ≤ 4 * (Cb * CF * X) := by
          have e : 4 * Dm * Λ * P.k ^ 2 * s P N ^ 2 * tf = 4 * (Dm * (Λ * P.k ^ 2 * s P N ^ 2 * tf)) := by ring
          rw [e]; linarith
        have e : E * X + CS * Cb * (P.k * y) * Q =
            Cb * X + CS * (Cb * CF * X + Cb / V ^ 2 * s P N ^ 2 * P.k * Q) + 4 * (Cb * CF * X) := by
          rw [hE, hy]; ring
        rw [e]
        linarith
      have hQle : Q ≤ M₁ * P.k + ZB ζ P A entry γ tf (wb_grad (bumps wb_beta ℓ V c t spatial)) := by
        have h := hmass hζ hd ℓ V B Cb spatial hℓ hV hB hCb.le n c t ht hpack' fβ.grad
        refine h.trans (add_le_add ?_ le_rfl)
        have h5 : B * (A.card : ℝ) ≤ B * P.k := mul_le_mul_of_nonneg_left hd.card hB
        have h6 : Cb * B / V * (C₀ * P.k * P.U) ≤ Cb * B * C₀ * P.k := by
          have e : Cb * B / V * (C₀ * P.k * P.U) = (Cb * B * C₀ * P.k) * (P.U / V) := by ring
          rw [e]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one hV).2 hUV)
        rw [hM₁, add_mul]
        exact add_le_add h5 h6
      have hsmall : CS * Cb * (P.k * y) ≤ 1 / 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsm
        have h7 : y ≤ charge N / P.ε / P.U ^ 2 := by
          rw [hy, hs2]
          exact div_le_div_of_nonneg_left (div_nonneg hcharge hεpos.le) (pow_pos hUpos 2) (pow_le_pow_left₀ hUpos.le hUV 2)
        exact (mul_le_mul_of_nonneg_left h7 hk0).trans hd.small
      have hX2 : P.k ^ 2 * y ≤ X := by
        have e : P.k ^ 2 * y = (P.k ^ 2 * s P N ^ 2) / V ^ 2 := by rw [hy]; ring
        rw [e, hX]
        refine div_le_div_of_nonneg_right (hgain2.trans ?_) (sq_nonneg _)
        exact le_mul_of_one_le_left hgain0 hNd1
      have hfin := wb_absorb (mul_nonneg hCS.le hCb.le) hE0.le hX0 hM0 hQ0 hk0 hy0
        (any ψ fψ) ((le_abs_self _).trans (any wb_beta fβ)) hQle hsmall hX2
      refine hfin.trans ?_
      have e : (Es + Cbu) * Nd * gain P N / V ^ 2 = (Es + Cbu) * X := by rw [hX]; ring
      rw [e, ← hCbu]
      exact mul_le_mul_of_nonneg_right (by linarith) hX0
    have hTh1 : 1 ≤ P.Th := hk1.trans hd.horizon.2.2.1
    have hℓ : 0 < P.Th * P.ε / 2 := by have := mul_pos (lt_of_lt_of_le one_pos hTh1) hεpos; positivity
    have h2ℓ : 2 * (P.Th * P.ε / 2) = P.Th * P.ε := by ring
    refine ⟨fun hsep => ?_, fun U' hUU' _ hsep => ?_⟩
    · refine core (P.Th * P.ε / 2) P.U True hℓ le_rfl (fun _ => ?_) ?_
      · rw [h2ℓ, mul_div_assoc]; exact hd.horizon.2.1
      · exact hpk _ _ hℓ hUpos n c True (fun _ α α' h => by rw [h2ℓ]; exact hsep α α' h) (fun h => absurd trivial h)
    · refine core 1 U' False one_pos hUU' False.elim ?_
      exact hpk _ _ one_pos (hUpos.trans_le hUU') n c False False.elim (fun _ => hsep)

end ChaosF.Proofs
