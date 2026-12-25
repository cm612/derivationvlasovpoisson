module

public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.CpPreC
public import ChaosF.Section3.Proofs.CpPreD

/-! # Part F, Section 3: numerical facts and the rows of `rf_q_pre` (FILE RfQC, prefix `rf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

/-- Every power of the logarithm is eventually dominated by every positive power of `N`. -/
lemma rf_polylog (K δ : ℝ) (m : ℕ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * logScale N ^ m ≤ (N : ℝ) ^ δ := by
  have hc : 0 < ((|K| + 1) * (2 : ℝ) ^ δ)⁻¹ :=
    inv_pos.2 (mul_pos (by positivity) (Real.rpow_pos_of_pos two_pos _))
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hδ).bound hc
  have ht : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht.eventually (h.and (eventually_ge_atTop (1 : ℝ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have hx : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have hl : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2
  have e : logScale N = Real.log (2 * (N : ℝ)) := rfl
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg hx _),
    Real.rpow_natCast, Real.mul_rpow two_pos.le (Nat.cast_nonneg N)] at h1
  rw [e]
  have h2δ : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos two_pos _
  have h3 : ((|K| + 1) * (2 : ℝ) ^ δ)⁻¹ * ((2 : ℝ) ^ δ * (N : ℝ) ^ δ) = (N : ℝ) ^ δ / (|K| + 1) := by
    field_simp
  rw [h3, le_div_iff₀ (by positivity)] at h1
  refine le_trans ?_ h1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self K).trans (by linarith)) (pow_nonneg hl _)

/-- The logarithm is eventually large. -/
lemma rf_logbig (c : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ logScale N := by
  have ht : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht.eventually_ge_atTop c)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

lemma rf_one_le_log {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  change 1 ≤ Real.log (2 * (N : ℝ))
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith [Real.exp_one_lt_d9]

/-- The gain is at most `2 k W² y`. -/
lemma rf_gain_alg {k W s y : ℝ} (hk : 1 ≤ k) (hW : 0 < W) (hs : 0 ≤ s) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hsm : k * (s ^ 2 / W ^ 2) ≤ y ^ 2) :
    k ^ (3 / 2 : ℝ) * W * s + k ^ 2 * s ^ 2 ≤ 2 * k * W ^ 2 * y := by
  have hk0 : 0 < k := by linarith
  have hr2 : (k ^ (1 / 2 : ℝ)) ^ 2 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hr0 : 0 ≤ k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hk0.le _
  have hk32 : k ^ (3 / 2 : ℝ) = k * k ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
  set r := k ^ (1 / 2 : ℝ) with hr
  have hu0 : 0 ≤ r * s / W := by positivity
  have hu2 : (r * s / W) ^ 2 = k * (s ^ 2 / W ^ 2) := by
    rw [div_pow, mul_pow, hr2]; ring
  have huy : r * s / W ≤ y := (sq_le_sq₀ hu0 hy0).1 (hu2.le.trans hsm)
  have hrs : r * s ≤ y * W := (div_le_iff₀ hW).1 huy
  have h1 : k * r * W * s ≤ k * W ^ 2 * y := by
    have := mul_le_mul_of_nonneg_left hrs (mul_nonneg hk0.le hW.le)
    nlinarith
  have h2 : k ^ 2 * s ^ 2 ≤ k * W ^ 2 * y := by
    have h3 : k * s ^ 2 ≤ y ^ 2 * W ^ 2 := by
      rw [mul_div_assoc'] at hsm
      exact (div_le_iff₀ (pow_pos hW 2)).1 hsm
    have h4 : y ^ 2 * W ^ 2 ≤ y * W ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg W)
    have := mul_le_mul_of_nonneg_left (h3.trans h4) hk0.le
    nlinarith
  rw [hk32]
  linarith

/-- The speeds `Uc` of the two classes are far above the width `W`. -/
lemma rf_Uc_W : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (r : Bool) (g U : ℝ), cStar ≤ g → g ≤ EStar →
    Uc N r g / 2 ≤ U → 0 < U ∧ 8 * sc eW N ≤ U ∧ (logScale N) ^ 2 * sc eW N ≤ U / 16 := by
  obtain ⟨N₁, h₁⟩ := rf_polylog 32 (1 / 100) 2 (by norm_num)
  refine ⟨N₁, fun N hN hN2 r g U hg1 hg2 hU => ?_⟩
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 := rf_one_le_log hN2
  have hd : (0 : ℝ) < EStar - cStar := by unfold EStar cStar; norm_num
  have l0 : 0 ≤ (g - cStar) / (EStar - cStar) := div_nonneg (by linarith) hd.le
  have l1 : (g - cStar) / (EStar - cStar) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hv : (if r then v1 g else v2 g) ≤ 33 / 10 := by
    unfold v1 v2 affineLevel
    cases r <;> simp <;> nlinarith
  have hP : (0 : ℝ) < eP := by unfold eP eta; norm_num
  have hUc : (N : ℝ) ^ (1 / 100 : ℝ) * sc eW N ≤ Uc N r g := by
    unfold Uc sc
    rw [← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have h1 : (if r then v1 g else v2 g) * eP ≤ 33 / 10 * eP := mul_le_mul_of_nonneg_right hv hP.le
    have h2 : 1 / 100 + eW ≤ -(33 / 10 * eP) := by unfold eW eP eta; norm_num
    linarith
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hx _
  have h32 : 32 * (logScale N) ^ 2 * sc eW N ≤ Uc N r g :=
    (mul_le_mul_of_nonneg_right (h₁ N hN) hW.le).trans hUc
  have hL2 : 1 ≤ (logScale N) ^ 2 := one_le_pow₀ hL1
  have hLW : (logScale N) ^ 2 * sc eW N ≤ U / 16 := by linarith
  have h8 : sc eW N ≤ (logScale N) ^ 2 * sc eW N := le_mul_of_one_le_left hW.le hL2
  exact ⟨by linarith, by linarith, hLW⟩

/-- The density `(U/s²) Q_i + Σ_active a⁻¹` of the label `i`. -/
noncomputable def rf_dens {N : ℕ} (ε s w U : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X : ℕ → cp_Lat → ℝ → Pos) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : ℝ :=
  U / s ^ 2 * cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
    ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹

/-- The rows integrated against the densities, plus the rows at the endpoints of the slabs. -/
noncomputable def rf_R {N : ℕ} (P : Work.Pars) (A : Finset (Fin N)) (γ : ℝ → Config N) (t w U : ℝ) (M : Finset ℕ)
    (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat) (X : ℕ → cp_Lat → ℝ → Pos) : ℝ :=
  ∑ i ∈ A, ((∫ u in (0 : ℝ)..t, (Work.s P N) ^ 2 / P.U ^ 2 * rf_L P.ε A γ i u *
      rf_dens P.ε (Work.s P N) w U M σ σ' a 𝒞 X γ i u) +
    ∑ τ ∈ M.image σ ∪ M.image σ', (Work.s P N) ^ 2 / P.U ^ 2 * rf_L P.ε A γ i τ)

lemma rf_L_nonneg {N : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    0 ≤ rf_L ε A γ i u := by
  unfold rf_L Sparse.mu
  refine Finset.sum_nonneg fun l _ => inv_nonneg.2 ?_
  have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
  linarith

lemma rf_L_le_card {N : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    rf_L ε A γ i u ≤ A.card := by
  unfold rf_L Sparse.mu
  refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans ?_
  · have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
    exact inv_le_one_of_one_le₀ (by linarith)
  · rw [nsmul_one]
    exact_mod_cast Finset.card_erase_le

lemma rf_L_contOn {N : ℕ} {ε t : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t)) (i : Fin N) :
    ContinuousOn (fun u => rf_L ε A γ i u) (Icc 0 t) := by
  unfold rf_L Sparse.mu
  refine continuousOn_finsetSum _ fun l _ => ContinuousOn.inv₀ ?_ fun u _ => ?_
  · exact continuousOn_const.add (((hγ i).sub (hγ l)).norm.div_const ε)
  · have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
    exact (by linarith : (0:ℝ) < 1 + ‖(γ u i).1 - (γ u l).1‖ / ε).ne'

lemma rf_dens_nonneg {N : ℕ} {ε s w U : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ} {𝒞 : ℕ → Finset cp_Lat}
    {X : ℕ → cp_Lat → ℝ → Pos} {γ : ℝ → Config N} (hε : 0 < ε) (hU : 0 ≤ U) (ha : ∀ m ∈ M, 0 < a m)
    (i : Fin N) (u : ℝ) : 0 ≤ rf_dens ε s w U M σ σ' a 𝒞 X γ i u := by
  unfold rf_dens
  refine add_nonneg (mul_nonneg (div_nonneg hU (sq_nonneg _)) (cp_Qp_nonneg hε _ _ _))
    (Finset.sum_nonneg fun m hm => inv_nonneg.2 (ha m (Finset.mem_filter.1 hm).1).le)

lemma rf_dens_PC {N : ℕ} {ε s w U t : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ} {𝒞 : ℕ → Finset cp_Lat}
    {X : ℕ → cp_Lat → ℝ → Pos} {γ : ℝ → Config N} (hε : 0 < ε)
    (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e))
    (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧ ContinuousOn (fun u => (γ u i).2) (Icc 0 t))
    (i : Fin N) : cp_PC t (fun u => rf_dens ε s w U M σ σ' a 𝒞 X γ i u) := by
  unfold rf_dens
  refine cp_PC_add (cp_PC_mul (cp_PC_const _)
    (cp_PC_Qp hε M σ σ' a 𝒞 X hX _ _ (hγ i).1 (hγ i).2)) ?_
  simp only [Finset.sum_filter]
  exact cp_PC_sum M (fun m u => if u ∈ Ico (σ m) (σ' m) then (a m)⁻¹ else 0)
    (fun m _ => cp_PC_ite_Ico (σ m) (σ' m) (cp_PC_const _))

end ChaosF.Proofs
