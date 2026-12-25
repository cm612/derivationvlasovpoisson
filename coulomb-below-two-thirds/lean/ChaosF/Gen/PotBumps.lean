module

public import ChaosF.Gen.PotTest
public import ChaosF.Section3.Proofs.WbAll
public import ChaosF.Section3.WorkBounds

/-! # Part F, general velocity field: the signed work bound for `s = grad_v h` (step B)

`gen_signed_test` is the signed bound of `III:cor:bumps` for every scalar test with the bounds of `gen_pot_test`
(copy of the audit experiment `Section3/Proofs/GenPot.lean` of the main tree; nothing of the score is used).
`gen_pot_signed` is the first claim of `Work.signed_score_bumps_unif` with `s = score f` replaced by a velocity field
`s` with `PotData T pad Cs h s`; it is the input of `lngB_long_score_pot`. -/

@[expose] public section

namespace ChaosF.Gen

open ChaosF ChaosF.Work ChaosF.Proofs MeasureTheory Set Finset Filter Topology InnerProductSpace
open Classical

/-- **The general signed work bound**: `II:eq:signed` for the gradient of any scalar test.  Copy of the first
claim of `wb_score_of`, with the score removed. -/
theorem gen_signed_test (Cz Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → P.Th * (P.ε / P.U) ≤ 1 → ∀ (g : ℝ → Phase → ℝ) (Cs : ℝ), 0 ≤ Cs → Test tf g ∅ →
        (∀ u ∈ Icc 0 tf, ∀ x v, ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cs) →
        (∀ u ∈ Icc 0 tf, ∀ v x x', ‖Ag g u x v - Ag g u x' v‖ ≤ Cs * ‖x - x'‖) →
        (∀ u ∈ Ioo 0 tf, ∀ x v, ‖DHg g u x v‖ ≤ Cs) →
        |ZB ζ P A entry γ tf (wb_grad g)| ≤ C * Cs * (N : ℝ) ^ δ' * gain P N := by
  have hσ : (0:ℝ) < sigmaStar := by unfold sigmaStar eta; norm_num
  have hδ'0 : 0 < δ' := lt_trans (half_pos hσ) hδ
  set d₀ := (sigmaStar / 2 + δ') / 2 with hd₀
  have h1 : sigmaStar / 2 < d₀ := by rw [hd₀]; linarith
  have h2 : d₀ ≤ δ' := by rw [hd₀]; linarith
  obtain ⟨CF, hCF, m, NF, hFix⟩ := Work.fixed_bounds_unif Cz Δ C₀ hΔ hC₀ D
  obtain ⟨CS, hCS, NS, hSig⟩ := ws_signed_all Cz Δ C₀ d₀ hΔ hC₀ h1 D
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (wb_log_le m hδ'0)
  refine ⟨1 + CS * CF + 4 * CF, by positivity, max (max NF NS) N₁, fun ζ hζ hζ' N hN hN2 P A entry γ tf hd hTh g Cs hCs hg hbox hmix hdh => ?_⟩
  have hNF : NF ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNS : NS ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hlog := hN₁ N ((le_max_right _ _).trans hN)
  have hFB := hFix ζ hζ hζ' N hNF hN2 P A entry γ tf hd
  set Λ := CF * logScale N ^ m with hΛ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ logScale N := Real.log_nonneg (by linarith)
  have hΛ0 : 0 ≤ Λ := mul_nonneg hCF.le (pow_nonneg hL0 _)
  have hΛle : Λ ≤ CF * (N : ℝ) ^ δ' := mul_le_mul_of_nonneg_left hlog hCF.le
  set Nd := (N : ℝ) ^ δ' with hNd
  have hNd0 : (N : ℝ) ^ d₀ ≤ Nd := Real.rpow_le_rpow_of_exponent_le hN1 h2
  have hUpos : 0 < P.U := hd.pos.1
  have hk0 : 0 ≤ P.k := zero_le_one.trans hd.pos.2.2.1
  have htf : 0 ≤ tf := hd.horizon.1
  have hs0 : 0 ≤ s P N := Real.sqrt_nonneg _
  have hgain0 : 0 ≤ gain P N := by
    unfold gain
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hUpos.le) hs0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hgain2 : P.k ^ 2 * s P N ^ 2 ≤ gain P N :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hUpos.le) hs0)
  have hΛgain : Λ * (P.k ^ 2 * s P N ^ 2) ≤ CF * (Nd * gain P N) := by
    calc Λ * (P.k ^ 2 * s P N ^ 2) ≤ (CF * Nd) * gain P N := mul_le_mul hΛle hgain2 (by positivity) (by positivity)
      _ = _ := by ring
  have hΛks : 0 ≤ Λ * (P.k ^ 2 * s P N ^ 2) := mul_nonneg hΛ0 (by positivity)
  have htf1 : tf ≤ 1 := hd.horizon.2.1.trans hTh
  have hsp := wb_split hζ hd hΛ0 hFB g ∅ hg hCs hmix
  have hsg := hSig ζ hζ hζ' N hNS hN2 P A entry γ tf hd g ∅ Cs hg (fun u hu x v _ => hbox u hu x v)
  rw [sum_empty, add_zero] at hsg
  have hdhp := wb_dh_pairs wb_price hd hΛ0 hFB g ∅ hCs (fun u hu _ => hdh u hu)
  have hb : Cs * (Λ * P.k ^ 2 * s P N ^ 2 * tf) ≤ Cs * (CF * (Nd * gain P N)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCs
    calc Λ * P.k ^ 2 * s P N ^ 2 * tf = (Λ * (P.k ^ 2 * s P N ^ 2)) * tf := by ring
      _ ≤ (Λ * (P.k ^ 2 * s P N ^ 2)) * 1 := mul_le_mul_of_nonneg_left htf1 hΛks
      _ ≤ _ := by rw [mul_one]; exact hΛgain
  have ha : (N : ℝ) ^ d₀ * Cs * gain P N ≤ Cs * (Nd * gain P N) := by
    calc (N : ℝ) ^ d₀ * Cs * gain P N = Cs * ((N : ℝ) ^ d₀ * gain P N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNd0 hgain0) hCs
  have h3 := mul_le_mul_of_nonneg_left (hdhp.trans hb) hCS.le
  have e : (1 + CS * CF + 4 * CF) * Cs * Nd * gain P N =
      Cs * (Nd * gain P N) + CS * (Cs * (CF * (Nd * gain P N))) + 4 * (Cs * (CF * (Nd * gain P N))) := by ring
  have e' : 4 * Cs * Λ * P.k ^ 2 * s P N ^ 2 * tf = 4 * (Cs * (Λ * P.k ^ 2 * s P N ^ 2 * tf)) := by ring
  rw [e'] at hsp
  rw [e]
  linarith

/-- The first claim of `Work.signed_score_bumps_unif`, for any velocity field `s = grad_v h` with `PotData`. -/
theorem gen_pot_signed (Cz Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (T pad Cs : ℝ) (hpad : 0 < pad) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → P.U ≤ 1 → P.Th * (P.ε / P.U) ≤ 1 →
        ∀ (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos), PotData T pad Cs h s →
          ∀ t₀ ∈ Icc 0 T, t₀ + tf < T + pad →
            |ZB ζ P A entry γ tf (fun u z => s (t₀ + u) z)| ≤ C * (N : ℝ) ^ δ' * gain P N := by
  obtain ⟨C, hC, N₀, hS⟩ := gen_signed_test Cz Δ C₀ δ' hΔ hC₀ hδ D
  obtain ⟨C', hC', hT⟩ := gen_pot_test T pad Cs
  refine ⟨C * C', mul_pos hC hC', N₀, fun ζ hζ hζ' N hN hN2 P A entry γ tf hd hU hTh h s hP t₀ ht₀ htf => ?_⟩
  have hU0 : 0 ≤ P.U := hd.pos.1.le
  obtain ⟨g, hgT, hgB, hgA, hgD, hgW⟩ := hT h s hpad hP t₀ ht₀ tf P.U hd.horizon.1 htf hU0 hU
  have hsig := hS ζ hζ hζ' N hN hN2 P A entry γ tf hd hTh g C' hC'.le hgT hgB hgA hgD
  have hfun : ∀ u ∈ Icc 0 tf, wb_grad g u = fun z => s (t₀ + u) z := fun u hu => funext (hgW u hu)
  have hEq : ZB ζ P A entry γ tf (wb_grad g) = ZB ζ P A entry γ tf (fun u z => s (t₀ + u) z) := by
    unfold ZB pairs
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd.horizon.1]
    intro u hu
    dsimp only
    rw [hfun u hu]
  rw [← hEq]
  exact hsig

end ChaosF.Gen
