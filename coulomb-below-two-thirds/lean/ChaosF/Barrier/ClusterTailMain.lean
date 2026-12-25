module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.Force
public import ChaosF.Barrier.Dynamics
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.ClusterTailPath
public import ChaosF.Barrier.ClusterTailConull
public import ChaosF.Barrier.ClusterTailGain
public import ChaosF.Barrier.ClusterTailForce
public import ChaosF.Barrier.ClusterTailExterior
public import ChaosF.Barrier.ClusterTailProb
public import ChaosF.Barrier.ClusterTailLimits
public import ChaosF.Barrier.ClusterTailBounds
public import ChaosF.Barrier.ClusterTailSum
public import ChaosF.Barrier.ClusterTailHelp
public import ChaosF.Barrier.ClusterTailCore
public import ChaosF.Barrier.ClusterTailEnd

/-! # Section 13, B5: `cluster_tail_of`, the cluster tail for general sequences, from the probability hypothesis
`hprob` (the conclusion of `cluster_event_probability`) and the flow hypothesis `hflow` (the conclusion of `flow_general`).

Assembly of the helper files `ClusterTail*.lean`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem cluster_tail_of (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0)) (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z)
    (hL : LabelBounds θ T f)
    (p ε μ R : ℕ → ℝ) (hs : ClusterScales θ p ε μ R) (A : ℝ) (hA : 0 < A)
    (hflow : ∀ N : ℕ, 1 ≤ N →
      MeasurableSet (General.goodInitial (N := N) (barrierForce σ ζ (ε N))) ∧
      volume (General.goodInitial (N := N) (barrierForce σ ζ (ε N)))ᶜ = 0 ∧
      (∀ Z : Config N, Z ∈ General.goodInitial (barrierForce σ ζ (ε N)) →
        ∃! γ, General.IsEntire (barrierForce σ ζ (ε N)) Z γ) ∧
      Measurable (fun q : ℝ × Config N => General.flow (barrierForce σ ζ (ε N)) q.1 q.2) ∧
      (∀ s t (Z : Config N), General.flow (barrierForce σ ζ (ε N)) s
        (General.flow (barrierForce σ ζ (ε N)) t Z) = General.flow (barrierForce σ ζ (ε N)) (s + t) Z) ∧
      ∀ t, MeasurePreserving (General.flow (N := N) (barrierForce σ ζ (ε N)) t) volume volume)
    (hprob : ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (N k : ℕ) (e : Pos) (ℓ δ R Rh w : ℝ),
      2 * k ≤ N → ‖e‖ = 1 → 0 < ℓ → ℓ ≤ 1 → 0 < δ → δ ≤ 1 →
      0 < R → R ≤ Rh → 0 ≤ w → C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      ∃ P M : Finset (Fin N), P.card = k ∧ M.card = k ∧ Disjoint P M ∧
        MeasurableSet {Z : Config N | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z} ∧
        ENNReal.ofReal ((c * (δ * ℓ) ^ 3) ^ (2 * k) *
            (1 / 2 * Real.exp (-(2 * N * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w))))))) ≤
          (Measure.pi fun _ : Fin N => launchLaw (f 0))
            {Z | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z}) :
    ∃ (c₀ B C : ℝ) (N₀ : ℕ), 0 < c₀ ∧ 1 ≤ B ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (ε N)) f (clusterTime c₀ B μ ε N) (A * p N)
        (Real.exp (-(C * (1 + μ N * (Real.log N + |Real.log (ε N)|) + (N : ℝ) ^ 2 * R N ^ 3))))   := by
  classical
  obtain ⟨δ, c₀, c, C₀, hδ0, hδ1, hc₀, hc, hC₀, hdyn⟩ := cluster_dynamics σ hσ hσ' ζ hζ
  obtain ⟨C₁, C₂, c₂, hC₁, hC₂, hc₂, hP⟩ := hprob
  obtain ⟨κ, hκ0, hκ1, hκd⟩ := hdyn C₁ hC₁
  obtain ⟨Cu, hCu0, hCu⟩ := hL.upper
  obtain ⟨cl, Cl, hcl, hClpos, hlow⟩ := hL.lower
  obtain ⟨κg, hκg, hgain⟩ := hs.gain
  have hθ1 : 1 ≤ θ := by rcases hθ with rfl | rfl <;> norm_num
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = c * c₀ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact mul_pos hc hc₀
  have hq : 0 < cl * (a / 2) ^ θ := mul_pos hcl (pow_pos (half_pos ha) _)
  obtain ⟨c3, hc3_def⟩ : ∃ c3 : ℝ, c3 = cl * (a / 2) ^ θ / 2 := ⟨_, rfl⟩
  have hc3 : 0 < c3 := by rw [hc3_def]; exact div_pos hq two_pos
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = max 1 ((2 * A + 1) / (2 * c3 * κg)) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB_def]; exact le_max_left _ _
  have hBbig : 2 * A + 1 ≤ 2 * B * c3 * κg := by
    have h := le_max_right 1 ((2 * A + 1) / (2 * c3 * κg))
    rw [← hB_def] at h
    have hpos : 0 < 2 * c3 * κg := mul_pos (mul_pos two_pos hc3) hκg
    rw [div_le_iff₀ hpos] at h
    linarith
  obtain ⟨Ct, hCt_def⟩ : ∃ Ct : ℝ, Ct = ct_const B c₂ δ C₂ := ⟨_, rfl⟩
  have hCt : 0 < Ct := by
    rw [hCt_def]; unfold ct_const
    have h1 : 0 ≤ 4 * B * (|Real.log c₂| + 3 * |Real.log δ|) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  obtain ⟨e, he_def⟩ : ∃ e : Pos, e = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by rw [he_def]; simp [EuclideanSpace.norm_eq]
  have hδ1' : δ ≤ 1 := by linarith
  have hδpos : 0 < δ := hδ0
  have hεpos : ∀ N : ℕ, 1 ≤ N → 0 < ε N := fun N hN => hs.eps_pos N hN
  have hk1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ halfSize B μ N := fun N hN =>
    (ct_halfSize_bounds B μ N hB1 (hs.mu_one N hN)).2.2
  have hepsS := ct_eps_over_Smu hs.drift hs.R_pos hs.R_le hεpos
  have hτ0 : Tendsto (fun N : ℕ => clusterTime c₀ B μ ε N) atTop (𝓝 0) :=
    ct_tau_tendsto c₀ B μ ε hc₀.le hB1 hεpos hs.mu_one hepsS
  have hSt : Tendsto (fun N : ℕ => Real.sqrt (2 * halfSize B μ N / N / ε N)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (ct_Smu_atTop hs.speed)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact ct_Smu_le_S B μ ε N hB1 (hs.mu_one N hN) hN (hεpos N hN) (hk1 N hN)
  have hτ' : ∀ᶠ N : ℕ in atTop, 0 ≤ clusterTime c₀ B μ ε N ∧
      clusterTime c₀ B μ ε N ≤ c₀ * (ε N / Real.sqrt (μ N / (N * ε N))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact ⟨ct_clusterTime_nonneg c₀ B μ ε N hc₀.le (hεpos N hN).le,
      ct_clusterTime_le c₀ B μ ε N hc₀.le hB1 hN (hεpos N hN) (hs.mu_one N hN)⟩
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hεE : ∀ᶠ N : ℕ in atTop, 0 < ε N := hN1.mono fun N hN => hεpos N hN
  have hRE : ∀ᶠ N : ℕ in atTop, 0 < R N := hN1.mono fun N hN => hs.R_pos N hN
  have hμE : ∀ᶠ N : ℕ in atTop, 1 ≤ μ N := hN1.mono fun N hN => hs.mu_one N hN
  have hkE : ∀ᶠ N : ℕ in atTop, 2 * (halfSize B μ N : ℝ) ≤ 4 * B * μ N :=
    hN1.mono fun N hN => by
      have := (ct_halfSize_bounds B μ N hB1 (hs.mu_one N hN)).2.1
      linarith
  have hF2 := ct_eps_Rh_ev ε hs.eps_small
  have hF3 : ∀ᶠ N : ℕ in atTop, 2 * halfSize B μ N ≤ N := by
    have := ct_twok_ev B (by linarith) μ (fun N => (halfSize B μ N : ℝ)) hkE hs.mu_small
    filter_upwards [this] with N hN
    exact_mod_cast (show 2 * (halfSize B μ N : ℝ) ≤ (N : ℝ) from hN)
  have hF4 := ct_logw_ev
  have hF5 := ct_tau_small_ev (fun N : ℕ => clusterTime c₀ B μ ε N) (min 1 T)
    (lt_min one_pos hT) hτ0
  have hF6 := ct_tau_kappa_ev c₀ κ hc₀ hκ0 (fun N : ℕ => clusterTime c₀ B μ ε N) ε
    (fun N : ℕ => Real.sqrt (2 * halfSize B μ N / N / ε N)) hεE hSt
    (hN1.mono fun N hN => ⟨(ct_clusterTime_nonneg c₀ B μ ε N hc₀.le (hεpos N hN).le),
      le_of_eq (ct_clusterTime_eq c₀ B μ ε N)⟩)
    (hN1.mono fun N hN => ct_S_pos B μ ε N hN (hεpos N hN) (hk1 N hN))
  have hRE' : ∀ᶠ N : ℕ in atTop, 0 < R N := hRE
  have hF7 := ct_tauw_ev c₀ κ hc₀ hκ0 (fun N : ℕ => clusterTime c₀ B μ ε N) R
    (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N))) (fun N : ℕ => Real.log N ^ 2) hτ' hRE'
    (Eventually.of_forall fun N => sq_nonneg _) hs.drift
  have hQE : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Eventually.of_forall fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hfar := ct_far_ev c₀ κ hc₀ hκ0 (fun N : ℕ => clusterTime c₀ B μ ε N) R
    (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N)))
    hτ' hRE' hQE hs.accel_far
  have hnear := ct_near_ev c₀ κ B hc₀ hκ0 (by linarith) (fun N : ℕ => clusterTime c₀ B μ ε N) R μ
    (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N))) (fun N : ℕ => halfSize B μ N) hτ' hRE'
    (hμE.mono fun N hN => by linarith) hkE hN1 hs.accel_near
  have hF8 : ∀ᶠ N : ℕ in atTop, clusterTime c₀ B μ ε N ^ 2 *
      ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (halfSize B μ N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)
      ≤ κ * R N := by
    filter_upwards [hfar, hnear] with N h1 h2
    rw [mul_add]
    linarith
  have hEpos : ∀ᶠ N : ℕ in atTop, 0 ≤ ε N / Real.sqrt (μ N / (N * ε N)) :=
    hεE.mono fun N hN => div_nonneg hN.le (Real.sqrt_nonneg _)
  have hF9 := ct_speed_ev c₀ B hc₀ hB1 C₀ hC₀ (fun N : ℕ => clusterTime c₀ B μ ε N) R μ
    (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N))) (fun N : ℕ => halfSize B μ N) hτ' hRE' hμE
    hkE hN1 hEpos hs.exterior_speed
  have hη : 0 < (1 : ℝ) / (2 * ((Cu * 3 ^ (θ - 1) * (1 + 2 * (C₀ * C₁)) * c₀) + 1)) := by
    apply div_pos one_pos
    have : 0 ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * (C₀ * C₁)) * c₀ := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hCu0.le (by positivity)) (by nlinarith [hC₀, hC₁]))
      exact hc₀.le
    linarith
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = (1 : ℝ) / (2 * ((Cu * 3 ^ (θ - 1) * (1 + 2 * (C₀ * C₁)) * c₀) + 1)) :=
    ⟨_, rfl⟩
  rw [← hη_def] at hη
  have hKc : Cu * 3 ^ (θ - 1) * (1 + 2 * (C₀ * C₁)) * c₀ * η ≤ 1 / 2 := by
    have h0 : 0 ≤ Cu * 3 ^ (θ - 1) * (1 + 2 * (C₀ * C₁)) * c₀ := by
      apply mul_nonneg (mul_nonneg (mul_nonneg hCu0.le (by positivity)) (by nlinarith [hC₀, hC₁]))
      exact hc₀.le
    rw [hη_def, mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  have hcostE := ct_cost_ev θ (η / 2 ^ θ) (div_pos hη (pow_pos two_pos _)) (fun N => p N)
    (fun N => ε N) (fun N => μ N) hs.p_pos hs.cost
  have hF11 := ct_prob_ev C₂ c₂ hC₂ hc₂ R hs.R_small
  have hF12 := ct_expN_ev c₂ hc₂
  have hF13 := hSt.eventually_ge_atTop
    (max (max 1 (4 / a)) (2 * Cl / (cl * (a / 2) ^ θ)))
  have hAll := hF2.and (hF3.and (hF4.and (hF5.and (hF6.and (hF7.and (hF8.and (hF9.and
    (hcostE.and (hF11.and (hF12.and (hF13.and (hεE.and (hRE.and (hN1.and hτ'))))))))))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hAll
  refine ⟨c₀, B, Ct, N₀, hc₀, hB1, hCt, fun N hNN => ?_⟩
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, hcost, h11, h12, h13, hεN, hRN, hN1N, hτN⟩ := hN₀ N hNN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1N
  have hNpos : (0 : ℝ) < N := by linarith
  have hk1N := hk1 N hN1N
  have hkB : B * μ N ≤ (halfSize B μ N : ℝ) := (ct_halfSize_bounds B μ N hB1 (hs.mu_one N hN1N)).1
  have hk2B : (halfSize B μ N : ℝ) ≤ 2 * B * μ N :=
    (ct_halfSize_bounds B μ N hB1 (hs.mu_one N hN1N)).2.1
  have hμN := hs.mu_one N hN1N
  have hRh1 : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := ct_Rh_le_one N hN1N
  have hNRh := ct_NRh N hN1N
  have hεle1 : ε N ≤ 1 := h2.trans hRh1
  have hRR : R N ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := hs.R_le N hN1N
  have hw1 : 1 ≤ Real.log N ^ 2 := by nlinarith
  have hτnn : 0 ≤ clusterTime c₀ B μ ε N := hτN.1
  have hτ1 : clusterTime c₀ B μ ε N ≤ 1 := (lt_of_lt_of_le h5 (min_le_left _ _)).le
  have hτT : clusterTime c₀ B μ ε N ≤ T := (lt_of_lt_of_le h5 (min_le_right _ _)).le
  have hεnn : 0 ≤ ε N := hεN.le
  have hspeed := ct_speed_id c c₀ B μ ε N hN1N hεN hk1N
  have hSpos := ct_S_pos B μ ε N hN1N hεN hk1N
  have hSm := Real.sqrt_nonneg (μ N / (N * ε N))
  have hQ0 : 0 ≤ ε N / Real.sqrt (μ N / (N * ε N)) := div_nonneg hεnn hSm
  have hG0 : 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 +
      2 * (halfSize B μ N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by positivity
  have hcost' : (N : ℝ) * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2 + 1) ^ (θ - 1)
      ≤ η * p N := by
    have hc := ct_cost_w θ (Real.log N ^ 2) hw1
    have hNQ : 0 ≤ (N : ℝ) * (ε N / Real.sqrt (μ N / (N * ε N))) :=
      mul_nonneg hNpos.le hQ0
    calc (N : ℝ) * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2 + 1) ^ (θ - 1)
        ≤ (N : ℝ) * (ε N / Real.sqrt (μ N / (N * ε N))) * (2 ^ θ * (Real.log N ^ 2) ^ (θ - 1)) :=
          mul_le_mul_of_nonneg_left hc hNQ
      _ = 2 ^ θ * ((N : ℝ) * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2) ^ (θ - 1)) := by
          ring
      _ ≤ 2 ^ θ * (η / 2 ^ θ * p N) := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = η * p N := by field_simp
  obtain ⟨P, M, hPk, hMk, hdisj, hmeas, hpin⟩ := hP N (halfSize B μ N) e (ε N) δ (R N)
    ((N : ℝ) ^ (-(1 / 3 : ℝ))) (Real.log N ^ 2) h3 he hεN hεle1 hδpos hδ1' hRN hRR (sq_nonneg _) h11
  have hK : General.FlowKernel (barrierForce σ ζ (ε N)) :=
    bf_barrierForce_of_formula (barrierForce σ ζ (ε N)) σ hσ hσ' ζ hζ (ε N) hεnn (fun _ => rfl)
  obtain ⟨hmeasG, hnullG, -, -, hsemi, -⟩ := hflow N hN1N
  refine ⟨{Z : Config N | ClusterStart P M 0 e (ε N) δ Z ∧
      ExteriorStart (P ∪ M)ᶜ N 0 (R N) ((N : ℝ) ^ (-(1 / 3 : ℝ))) (Real.log N ^ 2) C₁ Z} ∩
      General.goodInitial (barrierForce σ ζ (ε N)), hmeas.inter hmeasG, ?_, ?_⟩
  · rintro Z ⟨⟨hC, hX⟩, hZ⟩
    show A * p N < General.likelihood (barrierForce σ ζ (ε N)) f (clusterTime c₀ B μ ε N) Z
    obtain ⟨hd1, hd2, hd3⟩ := hκd N (halfSize B μ N) P M (P ∪ M)ᶜ 0 e (ε N) (ε N) (R N)
      ((N : ℝ) ^ (-(1 / 3 : ℝ))) (Real.log N ^ 2) (clusterTime c₀ B μ ε N) hk1N hPk hMk hdisj rfl
      he hεnn le_rfl hεN (Or.inr rfl) h2 hRN hRR hRh1 hw1 hτnn hτ1
      (ct_clusterTime_sq c₀ B μ ε N hN1N hεN hk1N).le h6 h7 h8 Z
      (fun t => General.flow (barrierForce σ ζ (ε N)) t Z) (bf_chosen_entire hZ) hC hX
    have hv : ∀ i ∈ P ∪ M, a * Real.sqrt (2 * halfSize B μ N / N / ε N) - 2 ≤
        ‖(General.flow (barrierForce σ ζ (ε N)) (clusterTime c₀ B μ ε N) Z i).2‖ := by
      intro i hi
      have h := hd1 i hi
      rw [hspeed] at h
      rw [ha_def]
      exact h
    have hS1 : 1 ≤ Real.sqrt (2 * halfSize B μ N / N / ε N) :=
      le_trans (le_trans (le_max_left 1 (4 / a)) (le_max_left _ _)) h13
    have hS4' : 4 / a ≤ Real.sqrt (2 * halfSize B μ N / N / ε N) :=
      le_trans (le_trans (le_max_right 1 (4 / a)) (le_max_left _ _)) h13
    have hSb : 2 * Cl / (cl * (a / 2) ^ θ) ≤ Real.sqrt (2 * halfSize B μ N / N / ε N) :=
      le_trans (le_max_right _ _) h13
    obtain ⟨hS4, hSbig⟩ := ct_S_big θ hθ1 cl Cl a _ hcl ha hS1 hS4' hSb
    have hWle : Real.log N ^ 2 + C₀ * clusterTime c₀ B μ ε N *
        ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (halfSize B μ N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)
        ≤ Real.log N ^ 2 + 1 := by
      have h : C₀ * clusterTime c₀ B μ ε N *
          ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (halfSize B μ N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2)
          ≤ 1 := by
        rw [mul_assoc]; exact h9
      linarith
    obtain ⟨hγ0, hdist, hd⟩ := bf_chosen_entire hZ
    have hS_N := ct_gain_hyp B μ ε N hB1 hμN hN1N hεN hk1N
    have hW0 : 0 ≤ Real.log N ^ 2 + C₀ * clusterTime c₀ B μ ε N *
        ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + 2 * (halfSize B μ N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hC₀.le hτnn) hG0)
    have hcore := ct_core θ hθ1 A hA T Cu hCu0.le f hCu cl Cl hcl (clusterTime c₀ B μ ε N) hτnn hτT
      (fun z₀ z h₁ h₂ => hlow _ ⟨hτnn, hτT⟩ z₀ z h₁ h₂)
      (barrierForce σ ζ (ε N)) hK Z (fun t => General.flow (barrierForce σ ζ (ε N)) t Z)
      hγ0 hdist hd
      (halfSize B μ N) P M hPk hMk hdisj e (ε N) δ (R N) ((N : ℝ) ^ (-(1 / 3 : ℝ))) (Real.log N ^ 2) C₁
      he hεnn hεle1 hδ1' hC hX
      a _ ha hS4 hSbig hv
      B (μ N) (p N) (Real.sqrt (μ N / (N * ε N))) κg c3 hB1 hc3_def hκg hBbig (hs.p_pos N).le hSm hμN
      (hgain N hN1N) hkB hS_N (hs.p_pos N) h3 (C₀ * C₁) (mul_nonneg hC₀.le (by linarith))
      hd2 _ hW0 hWle (sq_nonneg _) hd3
      c₀ _ η hc₀.le hQ0 hη.le hτN.2 hcost' hKc
    rw [ct_likelihood_eq (barrierForce σ ζ (ε N)) N f (clusterTime c₀ B μ ε N) hsemi
      (fun z => hpos 0 ⟨le_rfl, hT.le⟩ z) (fun z => hpos _ ⟨hτnn, hτT⟩ z) Z hZ]
    exact hcore
  · have hex := ct_exp_bound B (μ N) C₂ c₂ δ (ε N) ((N : ℝ) ^ (-(1 / 3 : ℝ))) (R N)
      (Real.exp (-c₂ * Real.log N ^ 2)) N (halfSize B μ N) hc₂ hδpos hεN (by linarith) hμN hk2B
      hC₂.le h4 hNRh h12 hRN.le
    rw [← hCt_def] at hex
    exact (ENNReal.ofReal_le_ofReal hex).trans (ct_tail_good hf hnullG hpin)

end ChaosF.BarrierProofs
