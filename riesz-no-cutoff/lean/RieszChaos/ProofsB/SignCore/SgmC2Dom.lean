module

public import RieszChaos.ProofsB.SignCore.SgmC2Ibp
public import RieszChaos.ProofsB.SignCore.SgmC2Dom0
public import RieszChaos.ProofsB.SignCore.SgmB6

/-! C2.6: the domination of the integral by functions of the configuration. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

theorem sgmc2d_sum_const (r : ℕ) (y : ℝ) (hy : 0 ≤ y) (I : ℝ≥0∞) :
    ∑ _a : Fin r → Fin 3, ENNReal.ofReal y * I = ENNReal.ofReal ((3 : ℝ) ^ r * y) * I := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 ^ r), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  push_cast
  ring

/-- C2.6 From C2.2-C2.5 to the domination by functions of the configuration. -/
theorem sgmc2_dominate {D : CutTrial} {r n m N₀ : ℕ} {κ δ δ₀ : ℝ}
    (P : SgmcPack D r n m κ δ δ₀ N₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : SgmPar D r N₀,
      SgmcMult D p.blocks →
      ‖∫ x, sgmcX D n p.blocks p.s p.u (sgmZ p x) * Real.exp (sgmL p x)‖ₑ ≤
        ∫⁻ x, (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x)) *
          ENNReal.ofReal (Real.exp (sgmL p x)) := by
  obtain ⟨Cp, q, hCp0, hpot⟩ : ∃ C q : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ z, |sgmPot D N z| ≤ C * (N : ℝ) ^ q := by
    obtain ⟨-, hb, -⟩ := sgm_potential D
    exact hb
  have hδ : 0 < δ := P.pos.2.1
  let _ : MeasurableSpace (SgmPar D r N₀) := ⊤
  obtain ⟨ψ, hψd, hψ01, hψ1, hψts, hψcpt, hψcl, -⟩ :=
    sgq_cutoff hδ (sgmGset (D := D) (r := r) (N₀ := N₀) δ₀)
  obtain ⟨C₁, hC₁0, hC₁⟩ := sgmc2i_core P ψ hψ1 (hψcl _ _)
    (fun p => hψcpt p (sgmc2_bdd δ₀ p)) hψts
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (max ((3 : ℝ) ^ r * C₁) ((3 : ℝ) ^ r * C₁ * Cp ^ r))
      (max ((κ + |(D.row.bPrime : ℝ)| + |q|) * (r : ℝ)) 0) := ⟨_, rfl⟩
  have hCA : (3 : ℝ) ^ r * C₁ ≤ C := by
    rw [hCdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCA0 : (3 : ℝ) ^ r * C₁ * Cp ^ r ≤ C := by
    rw [hCdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hCE : (κ + |(D.row.bPrime : ℝ)| + |q|) * (r : ℝ) ≤ C := by
    rw [hCdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := by
    rw [hCdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC0, fun p hmult => ?_⟩
  have hN1 : 1 ≤ p.N := p.hN.2
  have hNr : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (p.N : ℝ) := by linarith
  obtain ⟨hb', -⟩ := sgmc2b_pos D hN1
  have hbb0 : 0 ≤ ((signBPrime D.row p.N)⁻¹) ^ r := pow_nonneg (inv_nonneg.2 hb'.le) r
  have hcκ0 : 0 ≤ ((p.N : ℝ) ^ κ) ^ r := pow_nonneg (Real.rpow_nonneg hNpos.le κ) r
  have hOm : MeasurableSet (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p) :=
    isOpen_thickening.measurableSet
  have hOcm : MeasurableSet (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ := hOm.compl
  have hOU : ∀ x ∈ sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p,
      x ∈ sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p :=
    fun x hx => thickening_mono (by linarith) _ hx
  have hUo : IsOpen (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) := isOpen_thickening
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (sgmG (r := r) D p.N) := sgmc2i_smooth hN1
  have hΦ : ∀ a : Fin r → Fin 3, ContinuousOn (fun x =>
      ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd (sgmG D p.N))
        (sgmY n p x)) (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) := fun a =>
    ((sgmc2d_foldr_contDiff hsmooth (List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK))).comp_contDiffOn
      (P.smooth p)).continuousOn
  have hS : ∀ (a : Fin r → Fin 3) (e : Fin r), ContinuousOn (fun x => sgmSym n a e p x)
      (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) := by
    intro a e
    obtain ⟨hc, -⟩ := (P.factor a).cls 0 (Nat.zero_le _) e
    have hc' : ContinuousOn (fun x => ((p.N : ℝ) ^ κ)⁻¹ * sgmSym n a e p x)
        (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) := (hc p).continuousOn
    have hk : ((p.N : ℝ) ^ κ) ≠ 0 := (Real.rpow_pos_of_pos hNpos κ).ne'
    refine ((continuousOn_const (c := ((p.N : ℝ) ^ κ))).mul hc').congr fun x _ => ?_
    show sgmSym n a e p x = ((p.N : ℝ) ^ κ) * (((p.N : ℝ) ^ κ)⁻¹ * sgmSym n a e p x)
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hP : ∀ a : Fin r → Fin 3, ContinuousOn (fun x => ∏ e, sgmSym n a e p x)
      (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) := fun a =>
    continuousOn_finsetProd Finset.univ fun e _ => hS a e
  have hE : ContinuousOn (fun x => Real.exp (sgmL p x))
      (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀ p) :=
    Real.continuous_exp.comp_continuousOn (P.data.smooth_l p).continuousOn
  have hint : ∀ a : Fin r → Fin 3, Integrable (fun x =>
      ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd (sgmG D p.N))
        (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x)) := by
    intro a
    refine sgmc2d_integrable hUo (hψcpt p (sgmc2_bdd δ₀ p)) (hψts p)
      ((((hΦ a).mul (hP a)).mul (hψd p).continuous.continuousOn).mul hE) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨F, hFx⟩ : ∃ F : SgmX r → ℝ, ∀ x,
      F x = sgmcX D n p.blocks p.s p.u (sgmZ p x) * Real.exp (sgmL p x) :=
    ⟨_, fun x => rfl⟩
  have hFeq : (fun x => sgmcX D n p.blocks p.s p.u (sgmZ p x) * Real.exp (sgmL p x)) = F :=
    funext fun x => (hFx x).symm
  rw [hFeq]
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (∏ e, (p.blocks e).multiplierApply p.Z) *
      ((signBPrime D.row p.N)⁻¹) ^ r := ⟨_, rfl⟩
  have hpsi : ∀ x, ψ p x * F x = ∑ a : Fin r → Fin 3, K0 *
      (((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd (sgmG D p.N))
        (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x)) := by
    intro x
    rw [hFx, (sgmc2_X p x).1, sgm_raw p x, hK0]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hψI : Integrable (fun x => ψ p x * F x) :=
    (integrable_finsetSum Finset.univ fun a _ => (hint a).const_mul K0).congr
      (ae_of_all _ fun x => (hpsi x).symm)
  obtain ⟨J, hJ⟩ : ∃ J : (Fin r → Fin 3) → ℝ, ∀ a, J a =
      ∫ x, ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd
        (sgmG D p.N)) (sgmY n p x) * (∏ e, sgmSym n a e p x) * ψ p x * Real.exp (sgmL p x) :=
    ⟨_, fun a => rfl⟩
  have hIψ : ∫ x, ψ p x * F x = ∑ a : Fin r → Fin 3, K0 * J a := by
    rw [integral_congr_ae (ae_of_all _ hpsi),
      integral_finsetSum Finset.univ fun a _ => (hint a).const_mul K0]
    exact Finset.sum_congr rfl fun a _ => by rw [hJ a, integral_const_mul]
  -- the constant in front of the multi-index integrals
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = (3 : ℝ) ^ r * (|K0| * (C₁ * ((p.N : ℝ) ^ κ) ^ r)) :=
    ⟨_, rfl⟩
  have hc'0 : 0 ≤ c' := by
    rw [hc']
    exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (mul_nonneg hC₁0 hcκ0))
  have hK : |K0| = |∏ e, (p.blocks e).multiplierApply p.Z| * ((signBPrime D.row p.N)⁻¹) ^ r := by
    rw [hK0, abs_mul, abs_of_nonneg hbb0]
  have hM0 : |∏ e, (p.blocks e).multiplierApply p.Z| ≤ 1 :=
    sgmc2d_mult_prod_le_one D.row p.blocks p.Z (fun e z w => hmult.2 e z w)
  have hT0 : 0 ≤ |∏ e, (p.blocks e).multiplierApply p.Z| := abs_nonneg _
  -- the two integrals over the thickened set and its complement
  obtain ⟨S, hS'⟩ : ∃ S : ℝ≥0∞, S =
      (∫⁻ x in sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p,
          ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * sgmcP D κ m p.blocks p.s (sgmZ p x) *
            Real.exp (sgmL p x))) +
        ∫⁻ x in (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ,
          ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x)) := ⟨_, rfl⟩
  have h1 : ∀ a, ENNReal.ofReal |J a| ≤ ENNReal.ofReal (C₁ * ((p.N : ℝ) ^ κ) ^ r) * S := by
    intro a
    rw [hJ a, hS']
    exact hC₁ p a
  have hterm : ∀ a, ENNReal.ofReal |K0 * J a| ≤ ENNReal.ofReal (|K0| * (C₁ * ((p.N : ℝ) ^ κ) ^ r)) * S := by
    intro a
    calc ENNReal.ofReal |K0 * J a| = ENNReal.ofReal |K0| * ENNReal.ofReal |J a| := by
          rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg K0)]
      _ ≤ ENNReal.ofReal |K0| * (ENNReal.ofReal (C₁ * ((p.N : ℝ) ^ κ) ^ r) * S) :=
          mul_le_mul_of_nonneg_left (h1 a) (by positivity)
      _ = ENNReal.ofReal (|K0| * (C₁ * ((p.N : ℝ) ^ κ) ^ r)) * S := by
          rw [ENNReal.ofReal_mul (abs_nonneg K0), mul_assoc]
  -- Part A: the cut-off part
  have hA : ‖∫ x, ψ p x * F x‖ₑ ≤ ENNReal.ofReal c' * S := by
    rw [hIψ, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |∑ a, K0 * J a| ≤ ENNReal.ofReal (∑ a, |K0 * J a|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ a, ENNReal.ofReal |K0 * J a| := ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _
      _ ≤ ∑ a, ENNReal.ofReal (|K0| * (C₁ * ((p.N : ℝ) ^ κ) ^ r)) * S :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = ENNReal.ofReal c' * S := by
          rw [hc']
          exact sgmc2d_sum_const r _ (mul_nonneg (abs_nonneg _) (mul_nonneg hC₁0 hcκ0)) S
  -- Part B: the remainder, which vanishes on the thickened set
  have hB : ‖∫ x, (1 - ψ p x) * F x‖ₑ ≤ ∫⁻ x in (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ,
      ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| * ENNReal.ofReal (Real.exp (sgmL p x)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ x, ‖(1 - ψ p x) * F x‖ₑ ≤ ∫⁻ x, (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ.indicator
          (fun x => ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| *
            ENNReal.ofReal (Real.exp (sgmL p x))) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p
          · have h1 : ψ p x = 1 := hψ1 p x hx
            simp [h1]
          · rw [Set.indicator_of_mem (show x ∈ (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ from hx),
              Real.eNorm_eq_ofReal_abs, hFx, ← ENNReal.ofReal_mul (abs_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            obtain ⟨h0, h1⟩ := hψ01 p x
            have h2 : |1 - ψ p x| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_left (by positivity) h2
      _ = ∫⁻ x in (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ,
          ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| *
            ENNReal.ofReal (Real.exp (sgmL p x)) :=
          lintegral_indicator hOcm _
  -- pointwise bound on the thickened set
  have hOpt : ∀ x ∈ sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p,
      ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
          sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x)) ≤
        (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x)) *
          ENNReal.ofReal (Real.exp (sgmL p x)) := by
    intro x hx
    have hxU := hOU x hx
    have hmem : sgmZ p x ∈ sgmcSet D κ δ₀ p.blocks p.s :=
      ⟨(P.near p x hxU).1, (P.near p x hxU).2⟩
    have hMain : sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) =
        ENNReal.ofReal (C * (signBPrime D.row p.N)⁻¹ ^ r * ((p.N : ℝ) ^ κ) ^ r *
          (|∏ e, (p.blocks e).multiplierApply p.Z| * |sgmG D p.N (sgmY n p x)| *
            sgmcP D κ m p.blocks p.s (sgmZ p x))) := by
      simp only [sgmcMain]
      rw [Set.indicator_of_mem hmem, (sgmc2_X (n := n) p x).2, ← sgmc2_G (n := n) p x]
    have hGnn : 0 ≤ |sgmG D p.N (sgmY n p x)| := abs_nonneg _
    have hPnn : 0 ≤ sgmcP D κ m p.blocks p.s (sgmZ p x) := sgmc2d_P_nonneg κ m p x
    have hE0 : 0 ≤ Real.exp (sgmL p x) := (Real.exp_pos _).le
    have hreal : c' * (|sgmG D p.N (sgmY n p x)| * sgmcP D κ m p.blocks p.s (sgmZ p x) *
          Real.exp (sgmL p x)) ≤
        C * (signBPrime D.row p.N)⁻¹ ^ r * ((p.N : ℝ) ^ κ) ^ r *
          (|∏ e, (p.blocks e).multiplierApply p.Z| * |sgmG D p.N (sgmY n p x)| *
            sgmcP D κ m p.blocks p.s (sgmZ p x)) * Real.exp (sgmL p x) := by
      calc c' * (|sgmG D p.N (sgmY n p x)| * sgmcP D κ m p.blocks p.s (sgmZ p x) *
            Real.exp (sgmL p x))
          = (3 : ℝ) ^ r * C₁ * (|∏ e, (p.blocks e).multiplierApply p.Z| *
              ((signBPrime D.row p.N)⁻¹) ^ r * ((p.N : ℝ) ^ κ) ^ r *
              (|sgmG D p.N (sgmY n p x)| * sgmcP D κ m p.blocks p.s (sgmZ p x) *
                Real.exp (sgmL p x))) := by
            rw [hc', hK]; ring
        _ ≤ C * (|∏ e, (p.blocks e).multiplierApply p.Z| *
              ((signBPrime D.row p.N)⁻¹) ^ r * ((p.N : ℝ) ^ κ) ^ r *
              (|sgmG D p.N (sgmY n p x)| * sgmcP D κ m p.blocks p.s (sgmZ p x) *
                Real.exp (sgmL p x))) :=
            mul_le_mul_of_nonneg_right hCA (mul_nonneg (mul_nonneg (mul_nonneg hT0 hbb0) hcκ0)
              (mul_nonneg (mul_nonneg hGnn hPnn) hE0))
        _ = C * (signBPrime D.row p.N)⁻¹ ^ r * ((p.N : ℝ) ^ κ) ^ r *
            (|∏ e, (p.blocks e).multiplierApply p.Z| * |sgmG D p.N (sgmY n p x)| *
              sgmcP D κ m p.blocks p.s (sgmZ p x)) * Real.exp (sgmL p x) := by ring
    calc ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
          sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x))
        = ENNReal.ofReal (c' * (|sgmG D p.N (sgmY n p x)| *
          sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x))) :=
          (ENNReal.ofReal_mul hc'0).symm
      _ ≤ ENNReal.ofReal (C * (signBPrime D.row p.N)⁻¹ ^ r * ((p.N : ℝ) ^ κ) ^ r *
          (|∏ e, (p.blocks e).multiplierApply p.Z| * |sgmG D p.N (sgmY n p x)| *
            sgmcP D κ m p.blocks p.s (sgmZ p x)) * Real.exp (sgmL p x)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (C * (signBPrime D.row p.N)⁻¹ ^ r * ((p.N : ℝ) ^ κ) ^ r *
          (|∏ e, (p.blocks e).multiplierApply p.Z| * |sgmG D p.N (sgmY n p x)| *
            sgmcP D κ m p.blocks p.s (sgmZ p x))) * ENNReal.ofReal (Real.exp (sgmL p x)) :=
          (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hC0 hbb0) hcκ0)
            (mul_nonneg (mul_nonneg hT0 hGnn) hPnn)))
      _ = sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) * ENNReal.ofReal (Real.exp (sgmL p x)) := by
          rw [hMain]
      _ ≤ (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x)) * ENNReal.ofReal (Real.exp (sgmL p x)) :=
          mul_le_mul_of_nonneg_right le_self_add (by positivity)
  -- pointwise bound on the complement
  have hOcpt : ∀ x ∈ (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ,
      ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x)) +
        ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| *
          ENNReal.ofReal (Real.exp (sgmL p x)) ≤
        (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x)) *
          ENNReal.ofReal (Real.exp (sgmL p x)) := by
    intro x hx
    have hxG : x ∉ sgmGset δ₀ p := fun h =>
      hx (self_subset_thickening (show (0 : ℝ) < δ / 4 by linarith) (sgmGset δ₀ p) h)
    have hGmem : sgmZ p x ∈ (sgmGood D p.N p.s δ₀)ᶜ := hxG
    have hRest : sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x) =
        ENNReal.ofReal (C * (p.N : ℝ) ^ C) +
          ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| := by
      simp only [sgmcRest]
      rw [Set.indicator_of_mem hGmem]
    have hE0 : 0 ≤ Real.exp (sgmL p x) := (Real.exp_pos _).le
    have hGQ : |sgmG D p.N (sgmY n p x)| ≤ (Cp * (p.N : ℝ) ^ q) ^ r := by
      unfold sgmG
      rw [Finset.abs_prod]
      exact sgmc2d_pot_prod_le (N := p.N) (Cp * (p.N : ℝ) ^ q)
        (mul_nonneg hCp0 (Real.rpow_nonneg hNpos.le q)) D (fun e => sgmPt (sgmY n p x) e)
        (fun e => hpot p.N hN1 _)
    have hGnn : 0 ≤ |sgmG D p.N (sgmY n p x)| := abs_nonneg _
    have hcG : c' * |sgmG D p.N (sgmY n p x)| ≤ C * (p.N : ℝ) ^ C := by
      have hA1 : |∏ e, (p.blocks e).multiplierApply p.Z| * (((signBPrime D.row p.N)⁻¹) ^ r *
          (C₁ * ((p.N : ℝ) ^ κ) ^ r)) ≤ ((signBPrime D.row p.N)⁻¹) ^ r * (C₁ * ((p.N : ℝ) ^ κ) ^ r) :=
        mul_le_of_le_one_left (mul_nonneg hbb0 (mul_nonneg hC₁0 hcκ0)) hM0
      have hA2 : |∏ e, (p.blocks e).multiplierApply p.Z| * (((signBPrime D.row p.N)⁻¹) ^ r *
          (C₁ * ((p.N : ℝ) ^ κ) ^ r)) * |sgmG D p.N (sgmY n p x)| ≤
          ((signBPrime D.row p.N)⁻¹) ^ r * (C₁ * ((p.N : ℝ) ^ κ) ^ r) * (Cp * (p.N : ℝ) ^ q) ^ r :=
        mul_le_mul hA1 hGQ hGnn (mul_nonneg hbb0 (mul_nonneg hC₁0 hcκ0))
      have hpb := sgmc2d_pow_bound D hN1 r κ q Cp hCp0
      calc c' * |sgmG D p.N (sgmY n p x)|
          = (3 : ℝ) ^ r * ((|∏ e, (p.blocks e).multiplierApply p.Z| * (((signBPrime D.row p.N)⁻¹) ^ r *
              (C₁ * ((p.N : ℝ) ^ κ) ^ r))) * |sgmG D p.N (sgmY n p x)|) := by
            rw [hc', hK]; ring
        _ ≤ (3 : ℝ) ^ r * (((signBPrime D.row p.N)⁻¹) ^ r * (C₁ * ((p.N : ℝ) ^ κ) ^ r) *
              (Cp * (p.N : ℝ) ^ q) ^ r) := mul_le_mul_of_nonneg_left hA2 (by positivity)
        _ = (3 : ℝ) ^ r * C₁ * (((signBPrime D.row p.N)⁻¹) ^ r * ((p.N : ℝ) ^ κ) ^ r *
              (Cp * (p.N : ℝ) ^ q) ^ r) := by ring
        _ ≤ (3 : ℝ) ^ r * C₁ * (Cp ^ r * (p.N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hpb (mul_nonneg (by positivity) hC₁0)
        _ = ((3 : ℝ) ^ r * C₁ * Cp ^ r) * (p.N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * (r : ℝ)) := by
            ring
        _ ≤ C * (p.N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hCA0 (Real.rpow_nonneg hNpos.le _)
        _ ≤ C * (p.N : ℝ) ^ C :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNr hCE) hC0
    have hf : ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
        Real.exp (sgmL p x)) ≤ ENNReal.ofReal (C * (p.N : ℝ) ^ C) * ENNReal.ofReal (Real.exp (sgmL p x)) := by
      rw [← ENNReal.ofReal_mul hc'0, ← ENNReal.ofReal_mul (mul_nonneg hC0 (Real.rpow_nonneg hNpos.le _))]
      apply ENNReal.ofReal_le_ofReal
      calc c' * (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x))
          = (c' * |sgmG D p.N (sgmY n p x)|) * Real.exp (sgmL p x) := by ring
        _ ≤ (C * (p.N : ℝ) ^ C) * Real.exp (sgmL p x) := mul_le_mul_of_nonneg_right hcG hE0
    rw [hRest]
    calc ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x)) +
          ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| * ENNReal.ofReal (Real.exp (sgmL p x))
        ≤ ENNReal.ofReal (C * (p.N : ℝ) ^ C) * ENNReal.ofReal (Real.exp (sgmL p x)) +
          ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)| * ENNReal.ofReal (Real.exp (sgmL p x)) :=
          add_le_add hf le_rfl
      _ = (ENNReal.ofReal (C * (p.N : ℝ) ^ C) + ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)|) *
            ENNReal.ofReal (Real.exp (sgmL p x)) := (add_mul _ _ _).symm
      _ ≤ (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            (ENNReal.ofReal (C * (p.N : ℝ) ^ C) + ENNReal.ofReal |sgmcX D n p.blocks p.s p.u (sgmZ p x)|)) *
            ENNReal.ofReal (Real.exp (sgmL p x)) :=
          mul_le_mul_of_nonneg_right le_add_self (by positivity)
  -- splitting the cut-off part over the two sets
  have hSplit : ENNReal.ofReal c' * S =
      (∫⁻ x in sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p,
          ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| *
            sgmcP D κ m p.blocks p.s (sgmZ p x) * Real.exp (sgmL p x))) +
        ∫⁻ x in (sgmO (D := D) (r := r) (N₀ := N₀) δ δ₀ p)ᶜ,
          ENNReal.ofReal c' * ENNReal.ofReal (|sgmG D p.N (sgmY n p x)| * Real.exp (sgmL p x)) := by
    rw [hS', mul_add, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases hF : Integrable F
  · have hI1 : Integrable (fun x => (1 - ψ p x) * F x) := by
      have hfun : (fun x => (1 - ψ p x) * F x) = fun x => F x - ψ p x * F x :=
        funext fun x => by ring
      rw [hfun]
      exact hF.sub hψI
    have hsplit : ∫ x, F x = (∫ x, ψ p x * F x) + ∫ x, (1 - ψ p x) * F x := by
      calc ∫ x, F x = ∫ x, (ψ p x * F x + (1 - ψ p x) * F x) := by
            congr 1
            funext x
            ring
        _ = (∫ x, ψ p x * F x) + ∫ x, (1 - ψ p x) * F x := integral_add hψI hI1
    rw [hsplit]
    have htri : ∀ u v : ℝ, ‖u + v‖ₑ ≤ ‖u‖ₑ + ‖v‖ₑ := fun u v => by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le u v)
    refine le_trans (htri _ _) ?_
    refine (add_le_add (hA.trans hSplit.le) hB).trans ?_
    rw [add_assoc]
    refine (add_le_add le_rfl (le_lintegral_add _ _)).trans ?_
    exact (add_le_add (setLIntegral_mono' hOm hOpt) (setLIntegral_mono' hOcm hOcpt)).trans
      (lintegral_add_compl _ hOm).le
  · rw [integral_undef hF, eNorm_zero]
    positivity

end RieszChaos.ProofsB
