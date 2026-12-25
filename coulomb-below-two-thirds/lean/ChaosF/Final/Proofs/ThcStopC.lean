module

public import ChaosF.Final.Proofs.ThcStopB
public import ChaosF.Final.Proofs.ThcGron2

/-! # Stop removal, part C: the deterministic argument on one good path (`thc_` prefix).

`thc_det`: for a good datum, if the mesh events, the time-zero events and the score-sum work bound all hold, then the
stop never fires on `[0,T]` and the likelihood is bounded by `C p` on `[0,T]`. The constant depends only on
`γ, T, C, c, Ca0, Ca, V, C₂, B₀` and not on `f, β, N, Z`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open ChaosF.Proofs ChaosF.BarrierProofs

theorem thc_det {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (hZ : Z ∈ goodInitial ζ β)
    (B Ca Ca0 V C₂ B₀ K₁ : ℝ) (hB : 0 < B) (hγ : 0 < γ) (hC₂ : 0 < C₂) (hB₀ : 0 ≤ B₀) (hV : 0 ≤ V)
    (hK₁ : K₁ = 1 + B₀ * (V + 2) * T + |γ| * (|Ca0| + 1))
    (hBD : 2 * thc_gronD K₁ C₂ γ T < B)
    (hchain : ∀ t ∈ Icc 0 T,
      |(General.likelihood (coreForce ζ (coreRadius β N)) f t Z +
          γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z)) -
        γ * thb_B ζ (coreRadius β N) f 0 Z| ≤
        |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z)| +
          ∫ u in (0:ℝ)..t, B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z)))
    (h0 : -likelihoodScale N ≤ thb_B ζ (coreRadius β N) f 0 Z ∧
      thb_B ζ (coreRadius β N) f 0 Z ≤ Ca0 * likelihoodScale N)
    (hmesh : ∀ s ∈ thc_mesh T N,
      s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z →
      General.flow (coreForce ζ (coreRadius β N)) s Z ∉
        {Y : Config N | thb_B ζ (coreRadius β N) f s Y < -likelihoodScale N ∨
          Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f s Y ∨ V < thc_meanspeed Y})
    (hwork : ∀ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z),
      |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z)| ≤
        likelihoodScale N + C₂ * ∫ u in (0:ℝ)..t,
          (likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0))
    (hsp : 2 * (N : ℝ) ^ 2 * thc_d N ≤ 1)
    (hbs : 8 * (N : ℝ) ^ 3 * (V + 1 + (1 + (8 / c ^ 2) * thc_K0 C c)) * thc_d N ≤ 1) :
    General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z = T ∧
      ∀ t ∈ Icc 0 T, |General.likelihood (coreForce ζ (coreRadius β N)) f t Z| ≤
        (2 * (|thc_gronD K₁ C₂ γ T| + |γ| * ((|Ca| + 1) / 2))) * likelihoodScale N := by
  have hT := hf.T_pos
  have hpad := hf.pad_pos
  have hc := hf.c_pos
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hN0 _
  have hK := tested_core_flowKernel ζ hζ hε
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by unfold eta; norm_num)
  have hp0 : 0 < likelihoodScale N := by linarith
  have hflow : ∀ s, General.flow (coreForce ζ (coreRadius β N)) s Z = particleFlow ζ β s Z :=
    fun s => thc_flow_eq_particle hN1 hK Z hZ s
  have hpf0 : particleFlow ζ β 0 Z = Z := bf_flow_zero (coreForce ζ (coreRadius β N)) Z
  have hmem : ∀ t ∈ Icc 0 T, t ∈ paddedWindow T pad := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBc : ∀ t ∈ Icc 0 T, ContinuousWithinAt
      (fun r => thb_B ζ (coreRadius β N) f r (particleFlow ζ β r Z)) (Icc 0 T) t := fun t ht =>
    ((thb_B_deriv hf.toBaseData hζ Z hZ (hmem t ht)).continuousAt).continuousWithinAt
  have hΛc : ContinuousOn (fun u => General.likelihood (coreForce ζ (coreRadius β N)) f u Z) (Icc 0 T) :=
    thc_tr_cont hf hζ hε hN1 Z
  have hK0 : 0 ≤ thc_K0 C c := by
    unfold thc_K0
    have := hf.C_pos
    positivity
  have hpos_ms : ∀ u, 0 ≤ thc_meanspeed (particleFlow ζ β u Z) := fun u => by
    unfold thc_meanspeed
    exact mul_nonneg (inv_nonneg.2 hN0.le) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  -- the stop time lies in [0, T]
  set σ := General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z with hσdef
  have hσI : σ ∈ Icc 0 T := (thc_tr_stop hf hζ hε (mul_pos hB hp0) hN1).2.1 Z
  -- the mesh cover: every time in [0, σ] is within one mesh step after a mesh point before σ
  have hcover : ∀ t ∈ Icc 0 σ, ∃ s ∈ thc_mesh T N, s ∈ Icc 0 t ∧ t - s ≤ thc_d N := fun t ht =>
    thc_mesh_cover hT.le hN1 ⟨ht.1, ht.2.trans hσI.2⟩
  -- the mesh bound: the bad set is avoided at the mesh point before t
  have hmeshgood : ∀ s ∈ thc_mesh T N, s ≤ σ →
      -likelihoodScale N ≤ thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z) ∧
      thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z) ≤ Ca * likelihoodScale N ∧
      thc_meanspeed (particleFlow ζ β s Z) ≤ V := by
    intro s hs hsσ
    have hbad := hmesh s hs hsσ
    rw [hflow s] at hbad
    simp only [Set.mem_setOf_eq, not_or, not_lt] at hbad
    exact hbad
  -- speed bound on [0, σ]
  have hspeed : ∀ t ∈ Icc 0 σ, thc_meanspeed (particleFlow ζ β t Z) ≤ V + 1 := by
    intro t ht
    obtain ⟨s, hs, hst, hgap⟩ := hcover t ht
    have hsσ : s ≤ σ := hst.2.trans ht.2
    obtain ⟨-, -, hms⟩ := hmeshgood s hs hsσ
    have hlip := thc_ms_lip hζ hβ hN1 Z hZ hst.2
    have hgap' : 2 * (N : ℝ) ^ 2 * (t - s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hgap (by positivity)).trans hsp
    have := (abs_le.1 hlip).2
    linarith
  -- B bounds on [0, σ]
  have hBt : ∀ t ∈ Icc 0 σ, -(2 * likelihoodScale N) ≤ thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z) ∧
      thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z) ≤ ((|Ca| + 1) / 2) * (2 * likelihoodScale N) := by
    intro t ht
    obtain ⟨s, hs, hst, hgap⟩ := hcover t ht
    have hsσ : s ≤ σ := hst.2.trans ht.2
    obtain ⟨hlo, hup, -⟩ := hmeshgood s hs hsσ
    have hW : ∀ u ∈ Icc s t, thc_meanspeed (particleFlow ζ β u Z) ≤ V + 1 := fun u hu =>
      hspeed u ⟨hst.1.trans hu.1, hu.2.trans ht.2⟩
    have hBL := thc_B_lip hf hζ hβ hN1 Z hZ hst.1 hst.2 (ht.2.trans hσI.2) (V + 1) hW
    have hsmall : 8 * (N : ℝ) ^ 3 * (V + 1 + (1 + (8 / c ^ 2) * thc_K0 C c)) * (t - s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hgap (mul_nonneg (by positivity) (by have := mul_nonneg (by positivity : (0:ℝ) ≤ 8 / c ^ 2) hK0; linarith))).trans hbs
    have hab2 : |thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z) -
        thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z)| ≤ 1 := by
      linarith
    have hab3 := abs_le.1 hab2
    have hCa1 : Ca ≤ |Ca| := le_abs_self Ca
    constructor
    · nlinarith [hab3.1, hlo, hp1]
    · nlinarith [hab3.2, hup, hp1, abs_nonneg Ca, hCa1]
  -- time zero
  have hpf0' : thb_B ζ (coreRadius β N) f 0 Z = thb_B ζ (coreRadius β N) f 0 (particleFlow ζ β 0 Z) := by
    rw [hpf0]
  have hBabs0 : |thb_B ζ (coreRadius β N) f 0 Z| ≤ (|Ca0| + 1) * likelihoodScale N := by
    rw [abs_le]
    have h1 := le_abs_self Ca0
    have h2 := neg_abs_le Ca0
    have h3 := mul_nonneg (abs_nonneg Ca0) hp0.le
    constructor
    · nlinarith [h0.1]
    · nlinarith [h0.2]
  -- the time integral of the speed
  have hYint : ∀ t ∈ Icc 0 σ, |∫ u in (0:ℝ)..t, B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z))| ≤
      B₀ * (V + 2) * T := by
    intro t ht
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun u => B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z))) (C := B₀ * (V + 2))
      (fun u hu => by
        rw [Set.uIoc_of_le ht.1] at hu
        have hu' : u ∈ Icc 0 σ := ⟨hu.1.le, hu.2.trans ht.2⟩
        have hsp' := hspeed u hu'
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB₀ (by linarith [hpos_ms u]))]
        exact mul_le_mul_of_nonneg_left (by linarith) hB₀)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hb
    have hBT : B₀ * (V + 2) * t ≤ B₀ * (V + 2) * T :=
      mul_le_mul_of_nonneg_left (ht.2.trans hσI.2) (mul_nonneg hB₀ (by linarith))
    linarith
  -- the bound on M along [0, σ]
  have hMbound : ∀ t ∈ Icc 0 σ,
      |General.likelihood (coreForce ζ (coreRadius β N)) f t Z +
          γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z)| ≤
        K₁ * likelihoodScale N + C₂ * ∫ u in (0:ℝ)..t,
          (likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) := by
    intro t ht
    have hc1 := hchain t ⟨ht.1, ht.2.trans hσI.2⟩
    have hw := hwork t ht
    have hy := hYint t ht
    have hy' := le_abs_self (∫ u in (0:ℝ)..t, B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z)))
    have htri := abs_add_le ((General.likelihood (coreForce ζ (coreRadius β N)) f t Z +
          γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z)) -
        γ * thb_B ζ (coreRadius β N) f 0 Z) (γ * thb_B ζ (coreRadius β N) f 0 Z)
    rw [sub_add_cancel] at htri
    have hγB0 : |γ * thb_B ζ (coreRadius β N) f 0 Z| ≤ |γ| * ((|Ca0| + 1) * likelihoodScale N) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hBabs0 (abs_nonneg γ)
    have hBT : B₀ * (V + 2) * T ≤ B₀ * (V + 2) * T * likelihoodScale N := by
      have hnn : 0 ≤ B₀ * (V + 2) * T := mul_nonneg (mul_nonneg hB₀ (by linarith)) hT.le
      nlinarith
    have hKp : K₁ * likelihoodScale N = likelihoodScale N + B₀ * (V + 2) * T * likelihoodScale N +
        |γ| * (|Ca0| + 1) * likelihoodScale N := by
      rw [hK₁]; ring
    have hγ' : |γ| * ((|Ca0| + 1) * likelihoodScale N) = |γ| * (|Ca0| + 1) * likelihoodScale N := by ring
    linarith
  -- integrals: monotone in the constant
  have hIint : ∀ t ∈ Icc 0 σ,
      ∫ u in (0:ℝ)..t, (likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) ≤
        ∫ u in (0:ℝ)..t, (2 * likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) := by
    intro t ht
    have hcont : ContinuousOn (fun u => likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0)
        (Icc 0 t) :=
      continuousOn_const.add ((continuous_id.max continuous_const).comp_continuousOn (hΛc.mono (Icc_subset_Icc le_rfl (ht.2.trans hσI.2))))
    have hcont2 : ContinuousOn (fun u => 2 * likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0)
        (Icc 0 t) :=
      continuousOn_const.add ((continuous_id.max continuous_const).comp_continuousOn (hΛc.mono (Icc_subset_Icc le_rfl (ht.2.trans hσI.2))))
    exact intervalIntegral.integral_mono_on ht.1 (hcont.intervalIntegrable_of_Icc ht.1)
      (hcont2.intervalIntegrable_of_Icc ht.1) (fun u _ => by linarith)
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have h1 : 0 ≤ B₀ * (V + 2) * T := mul_nonneg (mul_nonneg hB₀ (by linarith)) hT.le
    have h2 : 0 ≤ |γ| * (|Ca0| + 1) := mul_nonneg (abs_nonneg γ) (by positivity)
    linarith
  -- the Gronwall hypothesis with the constant `2 p`
  have hint : ∀ t ∈ Icc 0 σ,
      |General.likelihood (coreForce ζ (coreRadius β N)) f t Z +
          γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z)| ≤
        K₁ * (2 * likelihoodScale N) + C₂ * ∫ u in (0:ℝ)..t,
          (2 * likelihoodScale N + max (General.likelihood (coreForce ζ (coreRadius β N)) f u Z) 0) := by
    intro t ht
    have h1 := hMbound t ht
    have h2 := hIint t ht
    have h3 : K₁ * likelihoodScale N ≤ K₁ * (2 * likelihoodScale N) :=
      mul_le_mul_of_nonneg_left (by linarith) hK₁0
    have h4 := mul_le_mul_of_nonneg_left h2 hC₂.le
    linarith
  have hMc : ContinuousOn (fun u => General.likelihood (coreForce ζ (coreRadius β N)) f u Z +
      γ * thb_B ζ (coreRadius β N) f u (particleFlow ζ β u Z)) (Icc 0 σ) :=
    (hΛc.mono (Icc_subset_Icc le_rfl hσI.2)).add
      (continuousOn_const.mul (fun t ht => (hBc t ⟨ht.1, ht.2.trans hσI.2⟩).mono (Icc_subset_Icc le_rfl hσI.2)))
  have hG := thc_gronwall_uniform (T := T) (σ := σ) (p := 2 * likelihoodScale N) (γ := γ) (C₂ := C₂)
    (K₁ := K₁) hT.le hσI (by positivity) hγ.le hC₂.le hK₁0 ((|Ca| + 1) / 2)
    (fun u => General.likelihood (coreForce ζ (coreRadius β N)) f u Z)
    (fun u => thb_B ζ (coreRadius β N) f u (particleFlow ζ β u Z))
    (fun u => General.likelihood (coreForce ζ (coreRadius β N)) f u Z +
      γ * thb_B ζ (coreRadius β N) f u (particleFlow ζ β u Z))
    (by positivity) (hΛc.mono (Icc_subset_Icc le_rfl hσI.2)) hMc (fun t => rfl)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hBt t ht
      exact ⟨h1, by linarith⟩)
    hint
  -- the stop time is the horizon
  have hσT : σ = T := by
    by_contra hne
    have hlt : σ < T := lt_of_le_of_ne hσI.2 hne
    have hst : General.likelihood (coreForce ζ (coreRadius β N)) f σ Z = B * likelihoodScale N :=
      (thc_tr_stop hf hζ hε (mul_pos hB hp0) hN1).2.2.2 Z hlt
    have hΛσ := (hG σ ⟨hσI.1, le_rfl⟩).2.1
    rw [hst] at hΛσ
    nlinarith [mul_pos (sub_pos.2 hBD) hp0]
  refine ⟨hσT, fun t ht => ?_⟩
  have ht' : t ∈ Icc 0 σ := by rw [hσT]; exact ht
  have hL := (hG t ht').2.2
  have hCa' : 0 ≤ (|Ca| + 1) / 2 := by positivity
  have hsum : thc_gronD K₁ C₂ γ T + γ * ((|Ca| + 1) / 2) ≤ |thc_gronD K₁ C₂ γ T| + |γ| * ((|Ca| + 1) / 2) := by
    have h1 := le_abs_self (thc_gronD K₁ C₂ γ T)
    have h2 : γ * ((|Ca| + 1) / 2) ≤ |γ| * ((|Ca| + 1) / 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self γ) hCa'
    linarith
  have hfin := mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 2 * likelihoodScale N)
  linarith

end ChaosF
