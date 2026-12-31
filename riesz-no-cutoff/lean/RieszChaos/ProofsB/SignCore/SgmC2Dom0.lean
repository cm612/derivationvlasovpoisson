module

public import RieszChaos.ProofsB.SignCore.SgmC2Gx
public import RieszChaos.ProofsB.SignCore.SgmC2W
public import RieszChaos.ProofsB.SignCore.SgmB6

/-! Helpers for C2.6: smoothness, integrability, bounds of the multipliers, the price and
the powers of `N`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

theorem sgmc2d_pd_contDiff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ι × κ) {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (sgqPd c g) := by
  unfold sgqPd
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

theorem sgmc2d_foldr_contDiff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (es : List (ι × κ)) :
    ContDiff ℝ (⊤ : ℕ∞) (es.foldr sgqPd g) := by
  induction es with
  | nil => simpa using hg
  | cons e es ih =>
    rw [List.foldr_cons]
    exact sgmc2d_pd_contDiff e ih

/-- A function which is continuous on an open set `U` and vanishes outside the support of a
compactly supported continuous `ψ` with `tsupport ψ ⊆ U` is integrable. -/
theorem sgmc2d_integrable {r : ℕ} {U : Set (SgmX r)} (hU : IsOpen U) {ψ : SgmX r → ℝ}
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) {f : SgmX r → ℝ}
    (hf : ContinuousOn f U) (hfz : ∀ x, x ∉ tsupport ψ → f x = 0) :
    Integrable f := by
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hf.continuousAt (hU.mem_nhds hx)
    · have hx' : x ∉ tsupport ψ := fun h => hx (hψU h)
      have hev : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'] with y hy
        exact hfz y hy
      exact (continuousAt_const).congr hev.symm
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro hψc.isCompact (fun x hx => hfz x hx)
  exact hcont.integrable_of_hasCompactSupport hcs

theorem sgmc2d_switch_le_one (row : ScalesRow) (N : ℕ) (z w : Phase) :
    switchS row N z w ≤ 1 := by
  unfold switchS
  split_ifs <;> norm_num

theorem sgmc2d_mult_le_one {N : ℕ} (row : ScalesRow) (b : SignBlock N) (Z : Config N)
    (hb : ∀ z w, |b.multiplier z w| ≤ if b.isTriple then switchS row N z w else 1) :
    |b.multiplierApply Z| ≤ 1 := by
  cases b with
  | pair i j hij => simp [SignBlock.multiplierApply]
  | triple i j k hij hik hjk Θ =>
    have h := hb (Z i) (Z k)
    simp only [SignBlock.isTriple, if_true] at h
    have h2 := sgmc2d_switch_le_one row N (Z i) (Z k)
    have h3 : |SignBlock.multiplierApply (SignBlock.triple i j k hij hik hjk Θ) Z| =
        |Θ (Z i) (Z k)| := rfl
    rw [h3]
    have h4 : |SignBlock.multiplier (SignBlock.triple i j k hij hik hjk Θ) (Z i) (Z k)| =
        |Θ (Z i) (Z k)| := rfl
    linarith [abs_nonneg (Θ (Z i) (Z k))]

theorem sgmc2d_mult_prod_le_one {N r : ℕ} (row : ScalesRow) (blocks : Fin r → SignBlock N)
    (Z : Config N) (hb : ∀ e, ∀ z w, |(blocks e).multiplier z w| ≤
      if (blocks e).isTriple then switchS row N z w else 1) :
    |∏ e, (blocks e).multiplierApply Z| ≤ 1 := by
  rw [Finset.abs_prod]
  calc ∏ e, |(blocks e).multiplierApply Z| ≤ ∏ _e : Fin r, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun e _ => abs_nonneg _)
          (fun e _ => sgmc2d_mult_le_one row (blocks e) Z (hb e))
    _ = 1 := by simp

theorem sgmc2d_hull_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (w₀ : Finset ι → ℝ)
    (hw : ∀ E, 0 ≤ w₀ E) (E : Finset ι) : 0 ≤ sgqHull w₀ E := by
  unfold sgqHull
  split_ifs
  · exact zero_le_one
  · exact Finset.sum_nonneg fun 𝓕 _ => by
      split_ifs
      · exact Finset.prod_nonneg fun F _ => hw F
      · exact le_rfl

theorem sgmc2d_price_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (W : Finset ι → ℝ)
    (hW : ∀ E, 0 ≤ W E) (β : ℝ) (hβ : 0 ≤ β) : 0 ≤ sgqPrice W β := by
  unfold sgqPrice
  exact Finset.sum_nonneg fun Q _ => Finset.prod_nonneg fun E _ => by
    split_ifs
    · exact hβ
    · exact hW E

/-- The price at the varied configuration is nonnegative. -/
theorem sgmc2d_P_nonneg {D : CutTrial} {r N₀ : ℕ} (κ : ℝ) (m : ℕ) (p : SgmPar D r N₀)
    (x : SgmX r) : 0 ≤ sgmcP D κ m p.blocks p.s (sgmZ p x) := by
  unfold sgmcP
  apply sgmc2d_price_nonneg
  · exact sgmc2d_hull_nonneg _ fun E => sgmc2w_an_nonneg (fun e => sgmc2w_W0_nonneg κ p x e) m _
  · have hN : (0 : ℝ) < p.N := Nat.cast_pos.2 (by have := p.hN.2; omega)
    apply mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hN κ))
    have hb : 0 < signBPrime D.row p.N := by
      unfold signBPrime lengthScale
      exact Real.rpow_pos_of_pos hN _
    have hh : 0 < signH D.row p.N := by
      unfold signH lengthScale
      exact Real.rpow_pos_of_pos hN _
    exact (div_pos hb hh).le

theorem sgmc2d_pow_bound (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (κ q Cp : ℝ)
    (hCp : 0 ≤ Cp) :
    ((signBPrime D.row N)⁻¹) ^ r * ((N : ℝ) ^ κ) ^ r * (Cp * (N : ℝ) ^ q) ^ r ≤
      Cp ^ r * (N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * r) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbinv : (signBPrime D.row N)⁻¹ = (N : ℝ) ^ (D.row.bPrime : ℝ) := by
    unfold signBPrime lengthScale
    rw [Real.rpow_neg hN0.le, inv_inv]
  have hpow : ∀ (t : ℝ) (k : ℕ), ((N : ℝ) ^ t) ^ k = (N : ℝ) ^ (t * k) := fun t k => by
    rw [← Real.rpow_natCast ((N : ℝ) ^ t) k, ← Real.rpow_mul hN0.le]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [hbinv, hpow, hpow, mul_pow, hpow]
  have hsum : (N : ℝ) ^ ((D.row.bPrime : ℝ) * r) * (N : ℝ) ^ (κ * r) * (N : ℝ) ^ (q * r) =
      (N : ℝ) ^ ((D.row.bPrime : ℝ) * r + κ * r + q * r) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0]
  have hexp : (D.row.bPrime : ℝ) * r + κ * r + q * r ≤ (κ + |(D.row.bPrime : ℝ)| + |q|) * r := by
    nlinarith [le_abs_self (D.row.bPrime : ℝ), le_abs_self q]
  have hmono : (N : ℝ) ^ ((D.row.bPrime : ℝ) * r + κ * r + q * r) ≤
      (N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * r) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  calc (N : ℝ) ^ ((D.row.bPrime : ℝ) * r) * (N : ℝ) ^ (κ * r) * (Cp ^ r * (N : ℝ) ^ (q * r))
      = Cp ^ r * ((N : ℝ) ^ ((D.row.bPrime : ℝ) * r) * (N : ℝ) ^ (κ * r) * (N : ℝ) ^ (q * r)) := by
        ring
    _ = Cp ^ r * (N : ℝ) ^ ((D.row.bPrime : ℝ) * r + κ * r + q * r) := by rw [hsum]
    _ ≤ Cp ^ r * (N : ℝ) ^ ((κ + |(D.row.bPrime : ℝ)| + |q|) * r) :=
        mul_le_mul_of_nonneg_left hmono (pow_nonneg hCp r)

theorem sgmc2d_pot_prod_le {r N : ℕ} (K : ℝ) (hK : 0 ≤ K) (D : CutTrial)
    (y : Fin r → Phase) (hy : ∀ e, |sgmPot D N (y e)| ≤ K) :
    ∏ e, |sgmPot D N (y e)| ≤ K ^ r := by
  calc ∏ e, |sgmPot D N (y e)| ≤ ∏ _e : Fin r, K :=
        Finset.prod_le_prod₀ (fun e _ => abs_nonneg _) (fun e _ => hy e)
    _ = K ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end RieszChaos.ProofsB
