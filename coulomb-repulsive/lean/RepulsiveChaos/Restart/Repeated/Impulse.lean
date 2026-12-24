module
public import RepulsiveChaos.Restart.Shells

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Classical
open scoped ENNReal

/-- Decay of the core force: `‖coreForce ε σ x‖ ≤ 4 (ε+‖x‖)^{-2}`. -/
theorem coreForce_decay {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ 4*(ε+‖x‖)^(-2:ℝ) := by
  have hsq : ∀ y : ℝ, 0 < y → y^(-2:ℝ) = (y^2)⁻¹ := fun y hy => by
    rw [Real.rpow_neg hy.le, Real.rpow_two]
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpos : 0 < ε + ‖x‖ := by linarith
  rw [hsq _ hpos]
  by_cases hx : ‖x‖ < ε
  · have h1 := (coreForce_bound_proof hε hσ hσ').2 x
    rw [hsq ε hε] at h1
    have h3 : ((2*ε)^2)⁻¹ ≤ ((ε+‖x‖)^2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    have h4 : ((2*ε)^2)⁻¹ = (ε^2)⁻¹/4 := by field_simp; ring
    linarith
  · push Not at hx
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; linarith
    have hcore : ‖coreForce ε σ x‖ ≤ (‖x‖^2)⁻¹ := by
      rw [coreForce, if_neg hx0, if_pos hx, CoulombCutoff.coulombKernel, one_mul, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hn' : 0 < ‖x‖ := by linarith
      have : (‖x‖^3)⁻¹ * ‖x‖ = (‖x‖^2)⁻¹ := by field_simp
      exact le_of_eq this
    have h3 : (‖x‖^2)⁻¹ ≤ 4*((ε+‖x‖)^2)⁻¹ := by
      have h5 : ((2*‖x‖)^2)⁻¹ ≤ ((ε+‖x‖)^2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      have h6 : ((2*‖x‖)^2)⁻¹ = (‖x‖^2)⁻¹/4 := by
        have : 0 < ‖x‖ := by linarith
        field_simp; ring
      linarith
    linarith

/-- A vector of the form `(c • v, v)` has norm at most `‖v‖` when `|c| ≤ 1`. -/
lemma pair_norm_le_of_scalar (c : ℝ) (hc : |c| ≤ 1) (v : Pos) :
    ‖(c • v, v)‖ ≤ ‖v‖ := by
  rw [Prod.norm_def]
  apply max_le _ le_rfl
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg v, abs_nonneg c]

/-- The scalar `(finish - u)/D` of the impulse has modulus at most one on `(a, b]`. -/
lemma impulse_scalar_le_one {s u a b D : ℝ} (hab : a ≤ b) (hD : 0 < D) (hba : b - a ≤ D)
    (hs : s = a ∨ s = b) (hu : u ∈ Ioc a b) : |(s - u)/D| ≤ 1 := by
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  rcases hs with rfl | rfl
  · rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  · rw [abs_le]; constructor <;> linarith [hu.1, hu.2]

/-- Interval integral of a pointwise-dominated function, in either orientation. -/
lemma norm_integral_le_oriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t a b : ℝ}
    (F : ℝ → E) (G : ℝ → ℝ) (hab : a ≤ b)
    (hst : (s = a ∧ t = b) ∨ (s = b ∧ t = a))
    (hF : ∀ u ∈ Ioc a b, ‖F u‖ ≤ G u) (hG : IntervalIntegrable G volume a b) :
    ‖∫ u in s..t, F u‖ ≤ ∫ u in a..b, G u := by
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun u hu => hF u hu) hG
  · rw [intervalIntegral.integral_symm, norm_neg]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun u hu => hF u hu) hG

/-- Continuity of the reference position in the base time, on a window interval. -/
lemma flow_continuousOn_time {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a b : ℝ}
    (hW : Icc a b ⊆ paddedWindow T pad) (hbW : b ∈ paddedWindow T pad) (z : Phase) :
    ContinuousOn (fun u => φ u b z) (Icc a b) := by
  have h : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := hφ.joint_continuous
  refine h.comp (f := fun u => (u, b, z)) ?_ ?_
  · exact (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
  · intro u hu
    exact ⟨hW hu, hbW, mem_univ _⟩


/-- The reciprocal of `N-1` is at most `2/N` for `N ≥ 2`. -/
lemma inv_sub_one_le_charge {N : ℕ} (hN : (2:ℝ) ≤ N) :
    ((N:ℝ)-1)⁻¹ ≤ 2*charge N := by
  unfold charge
  calc ((N:ℝ)-1)⁻¹ ≤ ((N:ℝ)/2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2*((N:ℝ))⁻¹ := by field_simp

/-- The velocity part of one impulse, bounded by the core decay and the self-field bound. -/
lemma impulse_vector_norm_le {N : ℕ} (hN : (2:ℝ) ≤ N) {ε σ Cd : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hσ1 : σ < 1) (r e : Pos) (he : ‖e‖ ≤ |Cd|) :
    ‖charge N • coreForce ε σ r - ((N:ℝ)-1)⁻¹ • e‖ ≤
      charge N * (4*(ε+‖r‖)^(-2:ℝ)) + charge N * (2*|Cd|) := by
  have hch : 0 ≤ charge N := by
    unfold charge
    exact inv_nonneg.2 (by linarith)
  have hinv : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : ‖charge N • coreForce ε σ r - ((N:ℝ)-1)⁻¹ • e‖ ≤
      ‖charge N • coreForce ε σ r‖ + ‖((N:ℝ)-1)⁻¹ • e‖ := norm_sub_le _ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hch, Real.norm_of_nonneg hinv] at h1
  have h2 : charge N * ‖coreForce ε σ r‖ ≤ charge N * (4*(ε+‖r‖)^(-2:ℝ)) :=
    mul_le_mul_of_nonneg_left (coreForce_decay hε hσ hσ1 r) hch
  have h3 : ((N:ℝ)-1)⁻¹ * ‖e‖ ≤ 2*charge N * |Cd| :=
    mul_le_mul (inv_sub_one_le_charge hN) he (norm_nonneg _) (by positivity)
  nlinarith


/-- (RS1) Size of one pair impulse: `‖A_ij‖ ≤ C (q (b-a) + q ∫_a^b (core + |rel_u|)^{-2} du)`. -/
theorem impulse_norm_le (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool, ∀ z z' : Phase,
      ‖impulseAtEnd δ σ N back f φ a b z z'‖ ≤
        C*(charge N*(b-a) + charge N*∫ u in a..b,
          (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ)) := by
  refine ⟨4 + 2*|Cdata|, by positivity, 2, fun N hN f hf φ hφ a b ha hb hD back z z' => ?_⟩
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hε : 0 < coreRadius δ N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  have hDpos : 0 < spacingD N := by
    unfold spacingD; exact Real.rpow_pos_of_pos hNpos _
  have hch : 0 ≤ charge N := by unfold charge; exact inv_nonneg.2 hNpos.le
  have hσ1 : σ < 1 := by linarith
  have hab : a ≤ b := hb.1
  have hpad := hf.pad_pos
  have hT := hf.T_pos
  have hWu : ∀ u ∈ Icc a b, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [ha.1, hu.1], by linarith [hb.2, hu.2]⟩
  have hbW : b ∈ paddedWindow T pad := hWu b ⟨hab, le_rfl⟩
  have hWIcc : Icc a b ⊆ paddedWindow T pad := hWu
  have hcz := flow_continuousOn_time hφ.1 hWIcc hbW z
  have hcz' := flow_continuousOn_time hφ.1 hWIcc hbW z'
  have hgc : ContinuousOn (fun u => (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))
      (Icc a b) := by
    apply ContinuousOn.rpow_const
    · exact (continuousOn_const.add
        ((continuous_fst.comp_continuousOn hcz).sub
          (continuous_fst.comp_continuousOn hcz')).norm)
    · intro u _; left; exact ne_of_gt (by have := norm_nonneg ((φ u b z).1-(φ u b z').1); linarith)
  have hgi : IntervalIntegrable (fun u => (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))
      volume a b := hgc.intervalIntegrable_of_Icc (μ := volume) hab
  have hGi : IntervalIntegrable (fun u => charge N * (4*(coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))
      + charge N * (2*|Cdata|)) volume a b :=
    ((hgi.const_mul 4).const_mul (charge N)).add intervalIntegrable_const
  -- pointwise bound on the integrand
  have hst : ((if back then b else a) = a ∧ (if back then a else b) = b) ∨
      ((if back then b else a) = b ∧ (if back then a else b) = a) := by
    cases back <;> simp
  have hpt : ∀ u ∈ Ioc a b, ‖((((if back then a else b) - u)/spacingD N) •
        (charge N • coreForce (coreRadius δ N) σ ((φ u b z).1-(φ u b z').1) -
          ((N:ℝ)-1)⁻¹ • E f u (φ u b z).1),
        charge N • coreForce (coreRadius δ N) σ ((φ u b z).1-(φ u b z').1) -
          ((N:ℝ)-1)⁻¹ • E f u (φ u b z).1)‖ ≤
      charge N * (4*(coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ)) + charge N * (2*|Cdata|) := by
    intro u hu
    have hsc : |(((if back then a else b) - u)/spacingD N)| ≤ 1 := by
      apply impulse_scalar_le_one hab hDpos hD _ hu
      cases back <;> simp
    have hEu : ‖E f u (φ u b z).1‖ ≤ |Cdata| := by
      have := (score_E_bounds hf (hWu u ⟨hu.1.le, hu.2⟩) (φ u b z)).2
      linarith [le_abs_self Cdata]
    refine (pair_norm_le_of_scalar _ hsc _).trans ?_
    exact impulse_vector_norm_le hN2 hε hσ hσ1 _ _ hEu
  have hIg : 0 ≤ ∫ u in a..b, (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) :=
    intervalIntegral.integral_nonneg hab fun u _ =>
      Real.rpow_nonneg (by have := norm_nonneg ((φ u b z).1-(φ u b z').1); linarith) _
  have hG_eq : ∫ u in a..b, (charge N * (4*(coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))
      + charge N * (2*|Cdata|)) =
      charge N * (4 * ∫ u in a..b, (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ))
        + (charge N * (2*|Cdata|)) * (b-a) := by
    rw [intervalIntegral.integral_add ((hgi.const_mul 4).const_mul (charge N)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  unfold impulseAtEnd
  dsimp only
  refine le_trans (norm_integral_le_oriented _ _ hab hst hpt hGi) ?_
  rw [hG_eq]
  nlinarith [mul_nonneg hch (sub_nonneg.2 hab), mul_nonneg (abs_nonneg Cdata) (mul_nonneg hch hIg),
    mul_nonneg hch hIg, mul_nonneg (abs_nonneg Cdata) (mul_nonneg hch (sub_nonneg.2 hab))]

end RepulsiveChaos
