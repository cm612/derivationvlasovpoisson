module

public import ChaosF.Final.Proofs.SmcXRep

/-! # Part F, flux correction (F3): the duality bound `||J_N(t)||_1 <= N^-1 A_t + B_t`.

`psi = J/|J|` (with `psi = 0` where `J = 0`) tests the flux: `||J||_1 = <psi, J>`. The representation of `smx_Rep`
turns `<psi, J>` into the particle expectation `E <psi(Z_1), F_1>` minus the field term; exchangeability of the
particle law turns the first into `N^-1 E sum_i |F_i - E_t(X_i)|` (lemma `smx_d_pair_particle`, `smx_d_gap_eq`). -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

lemma smx_d_newton_perm {K : Pos → Pos} {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) (i : Fin N) :
    CoulombCutoff.particleForce K (fun j => Z (σ j)) i = CoulombCutoff.particleForce K Z (σ i) :=
  congrArg Prod.snd (fin_field_perm (K := K) σ Z i)

lemma smx_d_newton_meas {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Measurable (fun Z : Config N => CoulombCutoff.particleForce K Z i) := by
  unfold CoulombCutoff.particleForce
  have hsum : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)) :=
    Finset.measurable_sum _ (fun j _ => (smx_r_cf_meas hK).comp
      ((measurable_fst.comp (measurable_pi_apply i)).sub (measurable_fst.comp (measurable_pi_apply j))))
  exact hsum.const_smul ((N : ℝ)⁻¹)

lemma smx_d_newton_bound {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN : 0 < N) (i : Fin N)
    (Z : Config N) : ‖CoulombCutoff.particleForce K Z i‖ ≤ CK / ε ^ 2 := by
  have hc0 : (0 : ℝ) ≤ CK / ε ^ 2 := (norm_nonneg _).trans (hK.bound 0)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (Finset.univ.erase i).card ≤ N := (Finset.card_erase_le).trans (by simp)
  have hS : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * (CK / ε ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => smx_r_cf_bound hK _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc0
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (CK / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = CK / ε ^ 2 := by
        have hN' : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp

/-- The particle deviation `F_i - E_t(X_i)` (`F_i = newtonForce`, `E_t = E f t`). -/
noncomputable def smx_d_dev (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (i : Fin N)
    (Z : Config N) : Pos :=
  CoulombCutoff.particleForce K Z i - E f t (Z i).1

lemma smx_d_dev_perm {K : Pos → Pos} {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i : Fin N) (Z : Config N) :
    smx_d_dev K f t i (fun j => Z (σ j)) = smx_d_dev K f t (σ i) Z := by
  unfold smx_d_dev
  rw [smx_d_newton_perm σ Z i]

lemma smx_d_E_meas (f : ℝ → Phase → ℝ) (t : ℝ) (hfm : Measurable (f t)) :
    Measurable (fun x : Pos => E f t x) := by
  have hρ : Measurable (fun y : Pos => CoulombCutoff.spatialDensity f t y) :=
    (hfm.stronglyMeasurable.integral_prod_right').measurable
  have hG : Measurable (fun p : Pos × Pos =>
      CoulombCutoff.spatialDensity f t p.2 • CoulombCutoff.coulombKernel 1 (p.1 - p.2)) :=
    (hρ.comp measurable_snd).smul (smx_r_K_meas.comp (measurable_fst.sub measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

lemma smx_d_dev_meas {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {f : ℝ → Phase → ℝ} {t : ℝ} (hfm : Measurable (f t))
    {N : ℕ} (hN : 0 < N) (i : Fin N) : Measurable (smx_d_dev K f t i) := by
  unfold smx_d_dev
  exact (smx_d_newton_meas hK hN i).sub
    ((smx_d_E_meas f t hfm).comp (measurable_fst.comp (measurable_pi_apply i)))

/-! ## Pushing integrals to the particle law -/

lemma smx_d_first_integral (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (φ : Phase → ℝ) (hφ : Measurable φ) :
    ∫ z, φ z ∂(General.firstMarginal (N := N) K f t (by omega)) =
      ∫ Z, φ (Z ⟨0, by omega⟩) ∂(General.particleLaw (N := N) K f t) := by
  unfold General.firstMarginal
  exact integral_map (measurable_pi_apply _).aemeasurable hφ.aestronglyMeasurable

lemma smx_d_pair_integral (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (φ : Phase × Phase → ℝ) (hφ : Measurable φ) :
    ∫ w, φ w ∂(General.pairMarginal (N := N) K f t (by omega)) =
      ∫ Z, φ (Z ⟨0, by omega⟩, Z ⟨1, by omega⟩) ∂(General.particleLaw (N := N) K f t) := by
  unfold General.pairMarginal
  exact integral_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable
    hφ.aestronglyMeasurable

lemma smx_d_exch_lintegral (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (σ : Equiv.Perm (Fin N))
    (g : Config N → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ Z, g Z ∂(General.particleLaw (N := N) K f t) =
      ∫⁻ Z, g (fun j => Z (σ j)) ∂(General.particleLaw (N := N) K f t) := by
  have h := smx_exch β hK hf hN t σ
  have hm : Measurable (fun Z : Config N => fun j => Z (σ j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (σ j))
  calc ∫⁻ Z, g Z ∂(General.particleLaw (N := N) K f t)
      = ∫⁻ Z, g Z ∂((General.particleLaw (N := N) K f t).map (fun Z : Config N => fun j => Z (σ j))) := by
        rw [h]
    _ = ∫⁻ Z, g (fun j => Z (σ j)) ∂(General.particleLaw (N := N) K f t) := lintegral_map hg hm

lemma smx_d_exch_integral (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (σ : Equiv.Perm (Fin N))
    (g : Config N → ℝ) (hg : Measurable g) :
    ∫ Z, g Z ∂(General.particleLaw (N := N) K f t) =
      ∫ Z, g (fun j => Z (σ j)) ∂(General.particleLaw (N := N) K f t) := by
  have h := smx_exch β hK hf hN t σ
  have hm : Measurable (fun Z : Config N => fun j => Z (σ j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (σ j))
  calc ∫ Z, g Z ∂(General.particleLaw (N := N) K f t)
      = ∫ Z, g Z ∂((General.particleLaw (N := N) K f t).map (fun Z : Config N => fun j => Z (σ j))) := by
        rw [h]
    _ = ∫ Z, g (fun j => Z (σ j)) ∂(General.particleLaw (N := N) K f t) :=
        integral_map hm.aemeasurable hg.aestronglyMeasurable


/-- Duality identity at the particle level: `(1 - N^-1) E <psi(Z_1), K_eps(Z_1 - Z_2)> = E <psi(Z_1), F_1>`. -/
theorem smx_d_pair_particle (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : Phase → Pos) (hψ : Measurable ψ) {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) :
    (1 - (N : ℝ)⁻¹) * ∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1))
        ∂(General.pairMarginal (N := N) K f t (by omega)) =
      ∫ Z, inner ℝ (ψ (Z ⟨0, by omega⟩)) (CoulombCutoff.particleForce K Z ⟨0, by omega⟩)
        ∂(General.particleLaw (N := N) K f t) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN1' : 1 < N := by omega
  have hε : 0 < coreRadius β N := smx_hr β hN0
  haveI := smx_prob β hK hf hN1 ht
  set i0 : Fin N := ⟨0, hN0⟩ with hi0
  set i1 : Fin N := ⟨1, hN1'⟩ with hi1
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [hi0, hi1] at this
  have hcm : Measurable (fun w : Phase × Phase =>
      inner ℝ (ψ w.1) (K (w.1.1 - w.2.1))) :=
    (hψ.comp measurable_fst).inner ((smx_r_cf_meas hK).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hL : ∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1))
        ∂(General.pairMarginal (N := N) K f t (by omega)) =
      ∫ Z, inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z i1).1))
        ∂(General.particleLaw (N := N) K f t) :=
    smx_d_pair_integral K f t hN _ hcm
  have hR : ∀ Z : Config N, inner ℝ (ψ (Z i0)) (CoulombCutoff.particleForce K Z i0) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i0,
        inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z j).1)) := by
    intro Z
    unfold CoulombCutoff.particleForce
    rw [real_inner_smul_right, inner_sum]
  have hc_int : ∀ j : Fin N, Integrable (fun Z : Config N =>
      inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z j).1)))
        (General.particleLaw (N := N) K f t) := by
    intro j
    refine Integrable.mono' (integrable_const (B * (CK / ε ^ 2))) ?_
      (ae_of_all _ fun Z => ?_)
    · exact ((hψ.comp (measurable_pi_apply i0)).inner ((smx_r_cf_meas hK).comp
        ((measurable_fst.comp (measurable_pi_apply i0)).sub
          (measurable_fst.comp (measurable_pi_apply j))))).aestronglyMeasurable
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hB (Z i0)) (smx_r_cf_bound hK _) (norm_nonneg _) ((norm_nonneg _).trans (hB (Z i0))))
  have hswap : ∀ j ∈ Finset.univ.erase i0,
      ∫ Z, inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z j).1))
          ∂(General.particleLaw (N := N) K f t) =
        ∫ Z, inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z i1).1))
          ∂(General.particleLaw (N := N) K f t) := by
    intro j hj
    have hj0 : i0 ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hm : Measurable (fun Z : Config N =>
        inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z j).1))) :=
      (hψ.comp (measurable_pi_apply i0)).inner ((smx_r_cf_meas hK).comp
        ((measurable_fst.comp (measurable_pi_apply i0)).sub (measurable_fst.comp (measurable_pi_apply j))))
    rw [smx_d_exch_integral β hK hf hN1 t (Equiv.swap i1 j) _ hm]
    congr 1
    funext Z
    dsimp only
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj0, Equiv.swap_apply_right]
  have hsum : ∫ Z, inner ℝ (ψ (Z i0)) (CoulombCutoff.particleForce K Z i0) ∂(General.particleLaw (N := N) K f t) =
      (N : ℝ)⁻¹ * (((Finset.univ.erase i0).card : ℝ) *
        ∫ Z, inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z i1).1))
          ∂(General.particleLaw (N := N) K f t)) := by
    have hfun : (fun Z : Config N => inner ℝ (ψ (Z i0)) (CoulombCutoff.particleForce K Z i0)) =
        fun Z => (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i0,
          inner ℝ (ψ (Z i0)) (K ((Z i0).1 - (Z j).1)) := funext hR
    rw [hfun, integral_const_mul, integral_finsetSum _ (fun j _ => hc_int j), Finset.sum_congr rfl hswap,
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i0).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN1, Nat.cast_one]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN' : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [hL, hsum, hcard]
  field_simp

/-- The particle gap: `smx_A = N * E|F_1 - E_t(X_1)|`, by exchangeability. -/
lemma smx_d_gap_eq (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (hfm : Measurable (f t)) :
    smx_A K f N t = (N : ℝ≥0∞) *
      ∫⁻ Z, ((‖smx_d_dev K f t (⟨0, by omega⟩ : Fin N) Z‖₊ : NNReal) : ℝ≥0∞)
        ∂(General.particleLaw (N := N) K f t) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin N)), Measurable (fun Z : Config N =>
      ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ℝ≥0∞)) := fun i _ =>
    measurable_coe_nnreal_ennreal.comp (smx_d_dev_meas hK hfm hN0 i).nnNorm
  have hex : ∀ i : Fin N, ∫⁻ Z, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ℝ≥0∞)
        ∂(General.particleLaw (N := N) K f t) =
      ∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ℝ≥0∞)
        ∂(General.particleLaw (N := N) K f t) := by
    intro i
    have hσ : Equiv.swap (⟨0, hN0⟩ : Fin N) i (⟨0, hN0⟩ : Fin N) = i := Equiv.swap_apply_left _ _
    have hg : Measurable (fun Z : Config N =>
        ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (smx_d_dev_meas hK hfm hN0 _).nnNorm
    calc ∫⁻ Z, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ℝ≥0∞)
          ∂(General.particleLaw (N := N) K f t)
        = ∫⁻ Z, ((‖smx_d_dev K f t i Z‖₊ : NNReal) : ℝ≥0∞) ∂(General.particleLaw (N := N) K f t) := rfl
      _ = ∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N)
            (fun j => Z (Equiv.swap (⟨0, hN0⟩ : Fin N) i j))‖₊ : NNReal) : ℝ≥0∞)
            ∂(General.particleLaw (N := N) K f t) := by
          congr 1
          funext Z
          rw [smx_d_dev_perm, hσ]
      _ = ∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ℝ≥0∞)
            ∂(General.particleLaw (N := N) K f t) :=
          (smx_d_exch_lintegral β hK hf hN1 t (Equiv.swap (⟨0, hN0⟩ : Fin N) i) _ hg).symm
  unfold smx_A smx_gap
  rw [lintegral_finsetSum _ hmeas, Finset.sum_congr rfl (fun i _ => hex i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


lemma smx_d_ft_meas {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Measurable (f t) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hmem : t ∈ paddedWindow T pad := smx_htp hf ht
  have hmap : MapsTo (fun z : Phase => ((t, z) : ℝ × Phase)) univ
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => Set.mk_mem_prod hmem (Set.mem_univ z)
  have h2 : ContinuousOn (fun z : Phase => f t z) univ :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  exact (continuousOn_univ.mp h2).measurable

lemma smx_d_unit_norm (x : Pos) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · exact le_of_eq (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h])

lemma smx_d_unit_inner (x : Pos) : inner ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma smx_d_abs (p x : Pos) (hp : ‖p‖ ≤ 1) : |inner ℝ p x| ≤ ‖x‖ :=
  (abs_real_inner_le_norm p x).trans (mul_le_of_le_one_left (norm_nonneg x) hp)

lemma smx_d_pt (p a b : Pos) (hp : ‖p‖ ≤ 1) : inner ℝ p (a - b) ≤ ‖a‖ + ‖b‖ := by
  rw [inner_sub_right]
  linarith [le_abs_self (inner ℝ p a), neg_le_abs (inner ℝ p b), smx_d_abs p a hp, smx_d_abs p b hp]

/-- Duality bound for the flux, assuming `fluxField` is bounded (the density bound F5/F6 is not
available from the hypotheses of `smx_F3`). -/
theorem smx_F3_of_bound (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T) (J : Phase → Pos)
    (hJ : smx_Rep K f N hN t J)
    (hFB : ∃ Cf : ℝ, ∀ x : Pos, ‖General.fluxField (N := N) K f t (by omega) x‖ ≤ Cf) :
    ∫⁻ z, ((‖J z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t + smx_B K f N hN t := by
  obtain ⟨Cf, hCf⟩ := hFB
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN0ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hNnn : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hc0 : ENNReal.ofReal ((N : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by exact_mod_cast hN0))).ne'
  by_cases hA : smx_A K f N t = ⊤
  · rw [hA, ENNReal.mul_top hc0, top_add]; exact le_top
  by_cases hB : smx_B K f N hN t = ⊤
  · rw [hB, add_top]; exact le_top
  haveI := smx_r_fin1 β hK hf hN ht
  haveI := smx_prob β hK hf hN1 ht
  have hfm : Measurable (f t) := smx_d_ft_meas hf ht
  have hfluxm : Measurable (fun x : Pos => General.fluxField (N := N) K f t (by omega) x) :=
    (smx_r_field_meas _).measurable
  have hEm : Measurable (fun x : Pos => E f t x) := smx_d_E_meas f t hfm
  have hJi : AEStronglyMeasurable J volume := hJ.1.aestronglyMeasurable
  obtain ⟨Jm, hJm_meas, hJm_ae⟩ : ∃ Jm : Phase → Pos, StronglyMeasurable Jm ∧ J =ᵐ[volume] Jm :=
    ⟨hJi.mk J, hJi.stronglyMeasurable_mk, hJi.ae_eq_mk⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Phase → Pos, ∀ z, ψ z = ‖Jm z‖⁻¹ • Jm z :=
    ⟨fun z => ‖Jm z‖⁻¹ • Jm z, fun z => rfl⟩
  have hψm : Measurable ψ := by
    have hfun : ψ = fun z => ‖Jm z‖⁻¹ • Jm z := funext hψdef
    rw [hfun]
    exact (hJm_meas.measurable.norm.inv).smul hJm_meas.measurable
  have hψb : ∀ z, ‖ψ z‖ ≤ 1 := fun z => by rw [hψdef]; exact smx_d_unit_norm (Jm z)
  have hψi : ∀ z, inner ℝ (ψ z) (Jm z) = ‖Jm z‖ := fun z => by
    rw [hψdef]; exact smx_d_unit_inner (Jm z)
  have hLHS : ∫ z, ‖Jm z‖ = ∫ z, inner ℝ (ψ z) (J z) := by
    calc ∫ z, ‖Jm z‖ = ∫ z, inner ℝ (ψ z) (Jm z) :=
          integral_congr_ae (ae_of_all _ fun z => (hψi z).symm)
      _ = ∫ z, inner ℝ (ψ z) (J z) := integral_congr_ae (hJm_ae.mono fun z hz => by dsimp only; rw [hz])
  have hRep := hJ.2.2 ψ hψm ⟨1, hψb⟩
  have hPair := smx_d_pair_particle β hK hf hN ht ψ hψm hψb
  have hFlux : ∫ z, inner ℝ (ψ z) (General.fluxField (N := N) K f t (by omega) z.1)
      ∂(General.firstMarginal (N := N) K f t (by omega)) =
      ∫ Z, inner ℝ (ψ (Z ⟨0, hN0⟩)) (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1)
        ∂(General.particleLaw (N := N) K f t) :=
    smx_d_first_integral K f t hN (fun z => inner ℝ (ψ z) (General.fluxField (N := N) K f t (by omega) z.1))
      (hψm.inner (hfluxm.comp measurable_fst))
  have hgmeas : Measurable (fun Z : Config N => inner ℝ (ψ (Z ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Z ⟨0, hN0⟩)) :=
    (hψm.comp (measurable_pi_apply _)).inner (smx_d_newton_meas hK hN0 _)
  have hgI : Integrable (fun Z : Config N => inner ℝ (ψ (Z ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Z ⟨0, hN0⟩))
      (General.particleLaw (N := N) K f t) :=
    Integrable.mono' (integrable_const (CK / ε ^ 2)) hgmeas.aestronglyMeasurable
      (ae_of_all _ fun Z => by
        have h1 := hψb (Z ⟨0, hN0⟩)
        have h2 := smx_d_newton_bound hK hN0 ⟨0, hN0⟩ Z
        refine (norm_inner_le_norm _ _).trans ?_
        nlinarith [norm_nonneg (CoulombCutoff.particleForce K Z ⟨0, hN0⟩), norm_nonneg (ψ (Z ⟨0, hN0⟩))])
  have hhmeas : Measurable (fun Z : Config N => inner ℝ (ψ (Z ⟨0, hN0⟩))
      (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1)) :=
    (hψm.comp (measurable_pi_apply _)).inner (hfluxm.comp (measurable_fst.comp (measurable_pi_apply _)))
  have hhI : Integrable (fun Z : Config N => inner ℝ (ψ (Z ⟨0, hN0⟩))
      (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1)) (General.particleLaw (N := N) K f t) :=
    Integrable.mono' (integrable_const Cf) hhmeas.aestronglyMeasurable
      (ae_of_all _ fun Z => by
        have h1 := hψb (Z ⟨0, hN0⟩)
        have h2 := hCf (Z ⟨0, hN0⟩).1
        refine (norm_inner_le_norm _ _).trans ?_
        nlinarith [norm_nonneg (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1),
          norm_nonneg (ψ (Z ⟨0, hN0⟩))])
  -- the particle gap `a = F_0 - E`, and the field error `b = flux - E` at the first marginal
  have hWm : Measurable (fun z : Phase =>
      ‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖) :=
    ((hfluxm.comp measurable_fst).sub (hEm.comp measurable_fst)).norm
  have hWnn : Measurable (fun z : Phase =>
      ((‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖₊ : NNReal) : ENNReal)) :=
    measurable_coe_nnreal_ennreal.comp
      (((hfluxm.comp measurable_fst).sub (hEm.comp measurable_fst)).nnNorm)
  have hWint1 : Integrable (fun z : Phase => ‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖)
      (General.firstMarginal (N := N) K f t (by omega)) := by
    have h := integrable_toReal_of_lintegral_ne_top hWnn.aemeasurable hB
    simpa using h
  have hWP : Integrable (fun Z : Config N =>
      ‖General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1‖)
      (General.particleLaw (N := N) K f t) := by
    have hπ : Measurable (fun Z : Config N => Z ⟨0, hN0⟩) := measurable_pi_apply _
    have h' : Integrable (fun z : Phase => ‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖)
        (Measure.map (fun Z : Config N => Z ⟨0, hN0⟩) (General.particleLaw (N := N) K f t)) := hWint1
    exact (integrable_map_measure hWm.aestronglyMeasurable hπ.aemeasurable).mp h'
  have hWint_eq : ∫ Z : Config N, ‖General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1‖
      ∂(General.particleLaw (N := N) K f t) = (smx_B K f N hN t).toReal := by
    have e1 := smx_d_first_integral K f t hN
      (fun z : Phase => ‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖) hWm
    rw [← e1]
    have e2 : ∫ z, ‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖
        ∂(General.firstMarginal (N := N) K f t (by omega)) =
        ∫ z, (((‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖₊ : NNReal) : ENNReal)).toReal
          ∂(General.firstMarginal (N := N) K f t (by omega)) :=
      integral_congr_ae (ae_of_all _ fun z => by simp)
    rw [e2, integral_toReal hWnn.aemeasurable (ae_of_all _ fun z => ENNReal.coe_lt_top)]
    unfold smx_B
    rfl
  have hmeasX : Measurable (fun Z : Config N => ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ENNReal)) :=
    measurable_coe_nnreal_ennreal.comp (smx_d_dev_meas hK hfm hN0 _).nnNorm
  have hgap := smx_d_gap_eq β hK hf hN t hfm
  have hXne : ∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ENNReal)
      ∂(General.particleLaw (N := N) K f t) ≠ ⊤ := by
    intro h; apply hA; rw [hgap, h, ENNReal.mul_top hNnn]
  have hu_int : Integrable (fun Z : Config N => ‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖)
      (General.particleLaw (N := N) K f t) := by
    have h := integrable_toReal_of_lintegral_ne_top hmeasX.aemeasurable hXne
    simpa using h
  have hUint : ∫ Z : Config N, ‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖ ∂(General.particleLaw (N := N) K f t) =
      (∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ENNReal)
        ∂(General.particleLaw (N := N) K f t)).toReal := by
    have e : ∫ Z : Config N, ‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖ ∂(General.particleLaw (N := N) K f t) =
        ∫ Z : Config N, (((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ENNReal)).toReal
          ∂(General.particleLaw (N := N) K f t) :=
      integral_congr_ae (ae_of_all _ fun Z => by simp)
    rw [e, integral_toReal hmeasX.aemeasurable (ae_of_all _ fun Z => ENNReal.coe_lt_top)]
  have hXA : (N : ℝ)⁻¹ * (smx_A K f N t).toReal =
      (∫⁻ Z, ((‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖₊ : NNReal) : ENNReal)
        ∂(General.particleLaw (N := N) K f t)).toReal := by
    rw [hgap, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← mul_assoc, inv_mul_cancel₀ hN0ne, one_mul]
  have hpt : ∀ Z : Config N,
      inner ℝ (ψ (Z ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Z ⟨0, hN0⟩) -
        inner ℝ (ψ (Z ⟨0, hN0⟩)) (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1) ≤
      ‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖ +
        ‖General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1‖ := by
    intro Z
    have hab : CoulombCutoff.particleForce K Z ⟨0, hN0⟩ - General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 =
        smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z -
          (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1) := by
      unfold smx_d_dev; abel
    rw [← inner_sub_right, hab]
    exact smx_d_pt _ _ _ (hψb _)
  have hmain : ∫ z, ‖Jm z‖ ≤ (N : ℝ)⁻¹ * (smx_A K f N t).toReal + (smx_B K f N hN t).toReal := by
    calc ∫ z, ‖Jm z‖ = ∫ z, inner ℝ (ψ z) (J z) := hLHS
      _ = (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1))
            ∂(General.pairMarginal (N := N) K f t (by omega))) -
          ∫ z, inner ℝ (ψ z) (General.fluxField (N := N) K f t (by omega) z.1)
            ∂(General.firstMarginal (N := N) K f t (by omega)) := hRep
      _ = (∫ Z, inner ℝ (ψ (Z ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Z ⟨0, hN0⟩) ∂(General.particleLaw (N := N) K f t)) -
          ∫ Z, inner ℝ (ψ (Z ⟨0, hN0⟩)) (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1)
            ∂(General.particleLaw (N := N) K f t) := by rw [hPair, hFlux]
      _ = ∫ Z, (inner ℝ (ψ (Z ⟨0, hN0⟩)) (CoulombCutoff.particleForce K Z ⟨0, hN0⟩) -
            inner ℝ (ψ (Z ⟨0, hN0⟩)) (General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1))
            ∂(General.particleLaw (N := N) K f t) := (integral_sub hgI hhI).symm
      _ ≤ ∫ Z, (‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖ +
            ‖General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1‖)
            ∂(General.particleLaw (N := N) K f t) :=
          integral_mono (hgI.sub hhI) (hu_int.add hWP) hpt
      _ = (∫ Z : Config N, ‖smx_d_dev K f t (⟨0, hN0⟩ : Fin N) Z‖ ∂(General.particleLaw (N := N) K f t)) +
          ∫ Z : Config N, ‖General.fluxField (N := N) K f t (by omega) (Z ⟨0, hN0⟩).1 - E f t (Z ⟨0, hN0⟩).1‖
            ∂(General.particleLaw (N := N) K f t) := integral_add hu_int hWP
      _ = (N : ℝ)⁻¹ * (smx_A K f N t).toReal + (smx_B K f N hN t).toReal := by
          rw [hUint, hWint_eq, hXA]
  have hL : ∫⁻ z, ((‖J z‖₊ : NNReal) : ENNReal) = ENNReal.ofReal (∫ z, ‖J z‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hJ.1]
    rfl
  have hJnorm : ∫ z, ‖J z‖ = ∫ z, ‖Jm z‖ :=
    integral_congr_ae (hJm_ae.mono fun z hz => by dsimp only; rw [hz])
  rw [hL, hJnorm]
  calc ENNReal.ofReal (∫ z, ‖Jm z‖)
      ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * (smx_A K f N t).toReal + (smx_B K f N hN t).toReal) :=
        ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t + smx_B K f N hN t := by
        rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
          ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]

end ChaosF.Proofs.SmcX
