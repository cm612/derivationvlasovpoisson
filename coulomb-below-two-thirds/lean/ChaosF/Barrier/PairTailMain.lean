module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.Force
public import ChaosF.Barrier.Dynamics
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.ProbPair
public import ChaosF.Barrier.ClusterTailPath
public import ChaosF.Barrier.ClusterTailConull
public import ChaosF.Barrier.PairTailReduce
public import ChaosF.Barrier.PairTailCore
public import ChaosF.Barrier.PairTailTime
public import ChaosF.Barrier.PairTailSpeed
public import ChaosF.Barrier.PairTailBounds

/-! # Section 13, B5 (pair tail): `pair_tail_of`.

Assembly of the `PairTail*` helper files.  The pair event is `pair_event_probability`, the flow
hypothesis `hflow` is the conclusion of `flow_general`, and the dynamics is `cluster_dynamics` with
`k = 1`, `P = {i}`, `M = {j}`.  Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

set_option maxHeartbeats 1000000 in
theorem pair_tail_of (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0)) (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z)
    (hL : LabelBounds θ T f)
    (P ε : ℕ → ℝ) (hPinf : Tendsto P atTop atTop) (hε : ∀ N, 0 ≤ ε N)
    (hεlim : Tendsto (fun N : ℕ => ε N * N * P N) atTop (𝓝 0))
    (hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) ^ (θ - 1) / Real.sqrt (P N) ^ θ) atTop (𝓝 0))
    (A : ℝ) (hA : 0 < A)
    (hflow : ∀ N : ℕ, 1 ≤ N →
      MeasurableSet (General.goodInitial (N := N) (barrierForce σ ζ (ε N))) ∧
      volume (General.goodInitial (N := N) (barrierForce σ ζ (ε N)))ᶜ = 0 ∧
      (∀ Z : Config N, Z ∈ General.goodInitial (barrierForce σ ζ (ε N)) →
        ∃! γ, General.IsEntire (barrierForce σ ζ (ε N)) Z γ) ∧
      Measurable (fun q : ℝ × Config N => General.flow (barrierForce σ ζ (ε N)) q.1 q.2) ∧
      (∀ s t (Z : Config N), General.flow (barrierForce σ ζ (ε N)) s
        (General.flow (barrierForce σ ζ (ε N)) t Z) = General.flow (barrierForce σ ζ (ε N)) (s + t) Z) ∧
      ∀ t, MeasurePreserving (General.flow (N := N) (barrierForce σ ζ (ε N)) t) volume volume) :
    ∃ (c₀ c₂ c : ℝ) (N₀ : ℕ), 0 < c₀ ∧ 0 < c₂ ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (ε N)) f
        (c₀ * (c₂ / (N * P N)) ^ (3 / 2 : ℝ) * Real.sqrt N) (A * Real.sqrt (P N) ^ θ)
        (c * (N : ℝ)⁻¹ * P N ^ (-3 : ℤ)) := by
  classical
  have hθ1 : 1 ≤ θ := by rcases hθ with rfl | rfl <;> norm_num
  have hθ0 : θ ≠ 0 := by omega
  obtain ⟨δ, cd, cc, Cd, hδ0, hδ1, hcd, hcc, hCd, hdyn⟩ := cluster_dynamics σ hσ hσ' ζ hζ
  obtain ⟨C₁, cp, w₀, hC₁, hcp, N₀, hpair⟩ := pair_event_probability (f 0) hf
  obtain ⟨κ, hκ0, hκ1, hκd⟩ := hdyn (4 * C₁) (by linarith)
  obtain ⟨Cu, hCu0, hCu⟩ := hL.upper
  obtain ⟨cl, Cl, hcl, hClpos, hlow⟩ := hL.lower
  -- constants
  obtain ⟨cs, hcs_def⟩ : ∃ cs : ℝ, cs = cd / Real.sqrt 54 := ⟨_, rfl⟩
  have hcs : 0 < cs := by
    rw [hcs_def]; exact div_pos hcd (Real.sqrt_pos.2 (by norm_num))
  have hcs2 : cs ^ 2 = cd ^ 2 / 54 := by
    rw [hcs_def, div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 9 / 4 * cc * cs := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact mul_pos (mul_pos (by norm_num) hcc) hcs
  obtain ⟨M0, hM0_def⟩ : ∃ M0 : ℝ, M0 = (A + 2) / (2 * cl) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M0 := by rw [hM0_def]; exact div_nonneg (by linarith) (by linarith)
  have hM0' : 2 * cl * M0 = A + 2 := by
    rw [hM0_def]; field_simp
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min 1 (s / (1 + M0)) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]; exact lt_min one_pos (div_pos hs (by linarith))
  have ht1 : t ≤ s / (1 + M0) := by rw [ht_def]; exact min_le_right _ _
  have hst : 1 + M0 ≤ s / t := by
    rw [le_div_iff₀ ht]
    calc (1 + M0) * t ≤ (1 + M0) * (s / (1 + M0)) :=
          mul_le_mul_of_nonneg_left ht1 (by linarith)
      _ = s := by field_simp
  have hst1 : 1 ≤ s / t := le_trans (by linarith) hst
  have hstpos : 0 < s / t := by linarith
  obtain ⟨CC, hCC_def⟩ : ∃ CC : ℝ, CC = Cd * (4 * C₁) := ⟨_, rfl⟩
  have hCC : 0 ≤ CC := by rw [hCC_def]; exact mul_nonneg hCd.le (by linarith)
  obtain ⟨K1, hK1_def⟩ : ∃ K1 : ℝ, K1 = Cu * 3 ^ (θ - 1) * (1 + 2 * CC) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1_def]; exact mul_nonneg (mul_nonneg hCu0.le (by positivity)) (by linarith)
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = 1 / (2 * (K1 + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  have hKc : Cu * 3 ^ (θ - 1) * (1 + 2 * CC) * 1 * η ≤ 1 / 2 := by
    rw [mul_one, ← hK1_def, hη_def, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- limits
  have hu_t := pt_tendsto_u
  have hv_t := pt_tendsto_v
  have hu2 : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using hu_t.pow 2
  have hu3 : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) atTop (𝓝 0) := by
    simpa using hu_t.pow 3
  have hsqP : Tendsto (fun N : ℕ => Real.sqrt (P N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hPinf
  have hXinf : Tendsto (fun N : ℕ => Real.sqrt (P N) ^ θ) atTop atTop :=
    (tendsto_pow_atTop hθ0).comp hsqP
  have hcst : Tendsto (fun N : ℕ => cs * Real.sqrt (t ^ 2 / P N)) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop hPinf : Tendsto (fun N : ℕ => t ^ 2 / P N) atTop (𝓝 0))).const_mul cs
    simpa using h
  have hsV : Tendsto (fun N : ℕ => (s / t) * Real.sqrt (P N)) atTop atTop :=
    hsqP.const_mul_atTop hstpos
  have hlogev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 w₀)
  have hcostE := hcost.eventually_lt_const (div_pos hη (mul_pos hcs (pow_pos ht 3)))
  have hu3E : Tendsto (fun N : ℕ => cs * t ^ 3 * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) atTop (𝓝 0) := by
    simpa using hu3.const_mul (cs * t ^ 3)
  have e7 : Tendsto (fun N : ℕ => (4 / 3 * t ^ 2) * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using hu2.const_mul (4 / 3 * t ^ 2)
  have e8 : Tendsto (fun N : ℕ => t ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using hu_t.const_mul (t ^ 2)
  have e10 : Tendsto (fun N : ℕ => 9 * (cs * t ^ 3) ^ 2 * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using hu2.const_mul (9 * (cs * t ^ 3) ^ 2)
  have e11 : Tendsto (fun N : ℕ => 9 * Cd * (cs * t ^ 3) * (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using hu_t.const_mul (9 * Cd * (cs * t ^ 3))
  have e12 : Tendsto (fun N : ℕ => (cs * t ^ 3) * (Real.log N ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0) := by
    simpa using hv_t.const_mul (cs * t ^ 3)
  have hall : ∀ᶠ N : ℕ in atTop, N₀ ≤ N ∧ 2 ≤ N ∧ max 1 w₀ ≤ Real.log N ∧ 1 ≤ P N ∧
      ε N * N * P N < t ^ 2 / 3 ∧ (N : ℝ) ^ (-(1 / 3 : ℝ)) < 1 / 2 ∧
      4 / 3 * t ^ 2 * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 < 1 ∧
      t ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) < 1 ∧
      cs * Real.sqrt (t ^ 2 / P N) < κ / 3 ∧
      9 * (cs * t ^ 3) ^ 2 * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 < κ ∧
      9 * Cd * (cs * t ^ 3) * (N : ℝ) ^ (-(1 / 3 : ℝ)) < 1 ∧
      (cs * t ^ 3) * (Real.log N ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) < κ ∧
      cs * t ^ 3 * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 < min 1 T ∧
      (Real.log N ^ 2 + 1) ^ (θ - 1) / Real.sqrt (P N) ^ θ < η / (cs * t ^ 3) ∧
      4 * Cl / 3 < Real.sqrt (P N) ^ θ ∧ 2 ≤ s / t * Real.sqrt (P N) := by
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2, hlogev,
      hPinf.eventually_ge_atTop 1, hεlim.eventually_lt_const (by positivity : (0 : ℝ) < t ^ 2 / 3),
      hu_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      e7.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      e8.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      hcst.eventually_lt_const (by positivity : (0 : ℝ) < κ / 3),
      e10.eventually_lt_const hκ0, e11.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      e12.eventually_lt_const hκ0, hu3E.eventually_lt_const (lt_min one_pos hT),
      hcostE, hXinf.eventually_gt_atTop (4 * Cl / 3), hsV.eventually_ge_atTop 2] with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hall
  refine ⟨cs, t ^ 2, cp * (t ^ 2) ^ 3, N₁, hcs, by positivity, mul_pos hcp (by positivity),
    fun N hNN => ?_⟩
  obtain ⟨hN0, hN2, hlg, hP1, hεP, hu12, he7, he8, he9, he10, he11, he12, he13, he14, he15, he16⟩ :=
    hN₁ N hNN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hPpos : 0 < P N := by linarith
  have hsP1 : 1 ≤ Real.sqrt (P N) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hP1
  have hX0 : 0 ≤ Real.sqrt (P N) ^ θ := by positivity
  have hXpos : 0 < Real.sqrt (P N) ^ θ := pow_pos (by linarith) _
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (N : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu_def]; exact Real.rpow_pos_of_pos hNpos _
  have hNu : (N : ℝ) * u ^ 3 = 1 := by rw [hu_def]; exact (pt_u_facts N hNpos).2
  have hu2N : (N : ℝ) ^ (-(2 / 3 : ℝ)) = u ^ 2 := by rw [hu_def]; exact (pt_u_facts N hNpos).1
  have hinv : 1 / (N : ℝ) = u ^ 3 := pt_inv_eq N u hNpos hNu
  have hune : u ≠ 0 := hu0.ne'
  have hu_half : u < 1 / 2 := by rw [hu_def]; exact hu12
  have hu1 : u ≤ 1 := by linarith
  have he7' : 4 / 3 * t ^ 2 * u ^ 2 < 1 := by rw [hu_def]; exact he7
  have he8' : t ^ 2 * u < 1 := by rw [hu_def]; exact he8
  have he9' : cs * Real.sqrt (t ^ 2 / P N) < κ / 3 := he9
  have he10' : 9 * (cs * t ^ 3) ^ 2 * u ^ 2 < κ := by rw [hu_def]; exact he10
  have he11' : 9 * Cd * (cs * t ^ 3) * u < 1 := by rw [hu_def]; exact he11
  have he12' : (cs * t ^ 3) * (Real.log N ^ 2 * u) < κ := by rw [hu_def]; exact he12
  have he13' : cs * t ^ 3 * u ^ 3 < min 1 T := by rw [hu_def]; exact he13
  have he14' : (Real.log N ^ 2 + 1) ^ (θ - 1) / Real.sqrt (P N) ^ θ < η / (cs * t ^ 3) := he14
  have he15' : 4 * Cl / 3 < Real.sqrt (P N) ^ θ := he15
  have he16' : 2 ≤ s / t * Real.sqrt (P N) := he16
  have hlog1 : 1 ≤ Real.log N := le_trans (le_max_left _ _) hlg
  have hw₀ : w₀ ≤ Real.log N := le_trans (le_max_right _ _) hlg
  have hw0 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hlog1
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hwlog : w₀ * Real.log N ≤ Real.log N ^ 2 := by
    calc w₀ * Real.log N ≤ Real.log N * Real.log N := mul_le_mul_of_nonneg_right hw₀ hlog0
      _ = Real.log N ^ 2 := (sq _).symm
  -- the pair event
  have hr0 : 0 < t ^ 2 / ((N : ℝ) * P N) := div_pos (by positivity) (mul_pos hNpos hPpos)
  have hrle : t ^ 2 / ((N : ℝ) * P N) ≤ t ^ 2 * u ^ 3 := by
    rw [div_le_iff₀ (mul_pos hNpos hPpos)]
    have h1 : t ^ 2 * u ^ 3 * ((N : ℝ) * P N) = t ^ 2 * P N := by
      calc t ^ 2 * u ^ 3 * ((N : ℝ) * P N) = t ^ 2 * P N * ((N : ℝ) * u ^ 3) := by ring
        _ = t ^ 2 * P N := by rw [hNu, mul_one]
    rw [h1]
    exact le_mul_of_one_le_right (sq_nonneg t) hP1
  have hrR : t ^ 2 / ((N : ℝ) * P N) < u ^ 2 := by
    have : t ^ 2 * u ^ 3 < u ^ 2 := by
      calc t ^ 2 * u ^ 3 = u ^ 2 * (t ^ 2 * u) := by ring
        _ < u ^ 2 * 1 := mul_lt_mul_of_pos_left he8' (pow_pos hu0 2)
        _ = u ^ 2 := mul_one _
    linarith
  have hRRh : u ^ 2 ≤ u := by
    calc u ^ 2 = u * u := sq u
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu1 hu0.le
      _ = u := mul_one u
  have hr1 : t ^ 2 / ((N : ℝ) * P N) ≤ 1 := by linarith
  have hN2prob : (N : ℝ) ^ 2 * (u ^ 2) ^ 3 ≤ 1 := by
    have : (N : ℝ) ^ 2 * (u ^ 2) ^ 3 = ((N : ℝ) * u ^ 3) ^ 2 := by ring
    rw [this, hNu]; norm_num
  obtain ⟨hmeasS, hpS⟩ := hpair N (t ^ 2 / ((N : ℝ) * P N)) (u ^ 2) u (Real.log N ^ 2) hN0 hN2 hr0
    hrR hRRh hN2prob hNu.le hwlog
  obtain ⟨hmeasG, hnullG, -, -, hsemi, -⟩ := hflow N (by omega)
  -- time
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = cs * (t ^ 2 / ((N : ℝ) * P N)) * Real.sqrt (t ^ 2 / P N) :=
    ⟨_, rfl⟩
  have hTime : cs * (t ^ 2 / ((N : ℝ) * P N)) ^ (3 / 2 : ℝ) * Real.sqrt N = τ := by
    rw [hτ_def, mul_assoc, pt_time_eq (t ^ 2) N (P N) (by positivity) hNpos hPpos]
    ring
  have hτ0 : 0 ≤ τ := by
    rw [hτ_def]; exact mul_nonneg (mul_nonneg hcs.le hr0.le) (Real.sqrt_nonneg _)
  have hτle : τ ≤ cs * t ^ 3 * u ^ 3 := by
    have h := pt_tau_le cs t N (P N) hcs ht hNpos hP1
    rw [hinv] at h
    rw [hτ_def]; exact h
  have hτT : τ ≤ T := le_trans hτle (le_trans he13'.le (min_le_right _ _))
  have hτ1 : τ ≤ 1 := le_trans hτle (le_trans he13'.le (min_le_left _ _))
  have hGform : (N : ℝ) ^ (-(2 / 3 : ℝ)) / (u ^ 2) ^ 2 + 2 * 1 / N / (u / 2) ^ 2 = 1 / u ^ 2 + 8 * u := by
    rw [hu2N, show (2 : ℝ) * 1 / N = 2 * u ^ 3 from by rw [← hinv]; ring]
    field_simp
    ring
  obtain ⟨hG1, hG2⟩ := pt_tauG τ (cs * t ^ 3) κ Cd u hu0 hu_half.le hτ0 hτle he10'.le hCd.le he11'.le
  have hprob_id : cp * (t ^ 2) ^ 3 * (N : ℝ)⁻¹ * P N ^ (-3 : ℤ) = cp * (N : ℝ) ^ 2 * (t ^ 2 / ((N : ℝ) * P N)) ^ 3 :=
    (pt_prob_eq cp t N (P N) hNpos hPpos).symm
  refine ⟨{Z : Config N | ∃ i j, i < j ∧ PairStart i j (t ^ 2 / ((N : ℝ) * P N)) (u ^ 2) u (Real.log N ^ 2) C₁ Z} ∩
    General.goodInitial (barrierForce σ ζ (ε N)), hmeasS.inter hmeasG, ?_, ?_⟩
  · rintro Z ⟨⟨i, j, hij, hPS⟩, hZ⟩
    show A * Real.sqrt (P N) ^ θ < General.likelihood (barrierForce σ ζ (ε N)) f
      (cs * (t ^ 2 / ((N : ℝ) * P N)) ^ (3 / 2 : ℝ) * Real.sqrt N) Z
    rw [hTime, ct_likelihood_eq (barrierForce σ ζ (ε N)) N f τ hsemi
      (fun z => hpos 0 ⟨le_rfl, hT.le⟩ z) (fun z => hpos τ ⟨hτ0, hτT⟩ z) Z hZ]
    have hlt : i ≠ j := ne_of_lt hij
    have hPS' := hPS
    obtain ⟨hzi, hzi2, hzj2, hdlo, hdhi, -⟩ := hPS
    have hdpos : 0 < ‖(Z i).1 - (Z j).1‖ := lt_of_lt_of_le hr0 hdlo
    have hne : (Z i).1 ≠ (Z j).1 := by
      intro h; rw [h, sub_self, norm_zero] at hdpos; exact lt_irrefl _ hdpos
    have hzj1 : ‖(Z j).1‖ ≤ 8 := by
      have h := norm_sub_le (Z i).1 ((Z i).1 - (Z j).1)
      rw [sub_sub_cancel] at h
      linarith
    have hClu := pt_cluster (i := i) (j := j) hr0 hδ0.le hPS'
    have hExt := pt_exterior (i := i) (j := j) hr0 hrR hRRh (by linarith : (0 : ℝ) ≤ C₁) hPS'
    have hdℓ : 0 < ‖(Z i).1 - (Z j).1‖ / 3 := by linarith
    have hεle : ε N ≤ ‖(Z i).1 - (Z j).1‖ / 3 := pt_eps_le (ε N) t N (P N) _ hNpos hPpos hεP hdlo
    have hk : 2 / 3 * (t ^ 2 * u ^ 3) ≤ u / 2 := by
      have h := mul_le_mul_of_nonneg_left he7'.le (by linarith : (0 : ℝ) ≤ u / 2)
      rw [mul_one] at h
      have e : 2 / 3 * (t ^ 2 * u ^ 3) = u / 2 * (4 / 3 * t ^ 2 * u ^ 2) := by ring
      rw [e]; exact h
    have hℓRh : ‖(Z i).1 - (Z j).1‖ / 3 ≤ u / 2 := by linarith
    have hRpos : 0 < u ^ 2 := pow_pos hu0 2
    have hRRh' : u ^ 2 ≤ u / 2 := by
      calc u ^ 2 = u * u := sq u
        _ ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left hu_half.le hu0.le
        _ = u / 2 := by ring
    have hRh1 : u / 2 ≤ 1 := by linarith
    have hτsq : τ ^ 2 * (2 * ((1 : ℕ) : ℝ) / N) ≤ cd ^ 2 * (‖(Z i).1 - (Z j).1‖ / 3) ^ 3 := by
      rw [hτ_def, Nat.cast_one]
      exact pt_tau_sq cd cs t N (P N) _ hcs2 ht hNpos hPpos hdlo hr0.le
    have hτκ : τ ≤ κ * (‖(Z i).1 - (Z j).1‖ / 3) := by
      have h1 : τ = (t ^ 2 / ((N : ℝ) * P N)) * (cs * Real.sqrt (t ^ 2 / P N)) := by
        rw [hτ_def]; ring
      have h2 := mul_le_mul_of_nonneg_left he9'.le hr0.le
      have h3 := mul_le_mul_of_nonneg_left hdlo (by linarith : (0 : ℝ) ≤ κ / 3)
      rw [h1]; linarith
    have hτwκ : τ * Real.log N ^ 2 ≤ κ * u ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hτle (sq_nonneg (Real.log N))
      have h3 := mul_le_mul_of_nonneg_left he12'.le (sq_nonneg u)
      linarith
    have hτG : τ ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / (u ^ 2) ^ 2 + 2 * ((1 : ℕ) : ℝ) / N / (u / 2) ^ 2)
        ≤ κ * u ^ 2 := by
      rw [Nat.cast_one, hGform]; exact hG1
    have hXeq : ({i, j} : Finset (Fin N))ᶜ = ({i} ∪ {j} : Finset (Fin N))ᶜ := by
      rw [← Finset.insert_eq]
    obtain ⟨hv1, hv2, hv3⟩ := hκd N 1 {i} {j} ({i, j} : Finset (Fin N))ᶜ (ptMid i j Z) (ptDir i j Z)
      (ε N) (‖(Z i).1 - (Z j).1‖ / 3) (u ^ 2) (u / 2) (Real.log N ^ 2) τ (le_refl 1)
      (Finset.card_singleton i) (Finset.card_singleton j) (Finset.disjoint_singleton.2 hlt) hXeq
      (pt_norm_dir hne) (hε N) hεle hdℓ (Or.inl rfl) hℓRh hRpos hRRh' hRh1 hw0 hτ0 hτ1 hτsq hτκ
      hτwκ hτG Z (fun t => General.flow (barrierForce σ ζ (ε N)) t Z) (bf_chosen_entire hZ) hClu hExt
    have hvi := hv1 i (Finset.mem_union_left _ (Finset.mem_singleton_self i))
    have hvj := hv1 j (Finset.mem_union_right _ (Finset.mem_singleton_self j))
    simp only [Nat.cast_one] at hvi hvj
    have hsp := pt_speed cc cs t N (P N) _ hcc hcs ht hNpos hPpos hdlo hdhi
    rw [← hτ_def] at hsp
    have key : (9 / 2) * cc * cs / t * Real.sqrt (P N) = 2 * (s / t * Real.sqrt (P N)) := by
      rw [hs_def]; ring
    have hVi : s / t * Real.sqrt (P N) ≤ ‖(General.flow (barrierForce σ ζ (ε N)) τ Z i).2‖ := by
      linarith
    have hVj : s / t * Real.sqrt (P N) ≤ ‖(General.flow (barrierForce σ ζ (ε N)) τ Z j).2‖ := by
      linarith
    have hV0 : 0 ≤ s / t * Real.sqrt (P N) := mul_nonneg hstpos.le (Real.sqrt_nonneg _)
    have hzi1 : ‖(Z i).1‖ ≤ 8 := by linarith
    have hI : ∑ l ∈ ({i, j} : Finset (Fin N))ᶜ, ∫ v in (0 : ℝ)..τ,
        ‖CoulombCutoff.particleForce (barrierForce σ ζ (ε N)) (General.flow (barrierForce σ ζ (ε N)) v Z) l‖
        ≤ CC * ((N : ℝ) + 2) * τ := by
      have h := hv2
      simp only [Nat.cast_one] at h
      rw [hCC_def]
      linarith
    have hdyn3 : ∀ l ∈ ({i, j} : Finset (Fin N))ᶜ, ∀ v ∈ Icc 0 τ,
        ‖(General.flow (barrierForce σ ζ (ε N)) v Z l).2‖ ≤ Real.log N ^ 2 + 1 := by
      intro l hl v hv
      have h := hv3 l hl v hv
      simp only [Nat.cast_one] at h
      rw [hGform] at h
      linarith [hG2]
    obtain ⟨hγ0, hdist, hd⟩ := bf_chosen_entire hZ
    have hK : General.FlowKernel (barrierForce σ ζ (ε N)) :=
      bf_barrierForce_of_formula (barrierForce σ ζ (ε N)) σ hσ hσ' ζ hζ (ε N) (hε N) (fun _ => rfl)
    have hcost' : (N : ℝ) * (cs * t ^ 3 * u ^ 3) * (Real.log N ^ 2 + 1) ^ (θ - 1) ≤ η * Real.sqrt (P N) ^ θ := by
      have hr := (div_lt_iff₀ hXpos).1 he14'
      have hcst3 : 0 ≤ cs * t ^ 3 := mul_nonneg hcs.le (pow_nonneg ht.le 3)
      have hcst3' : cs * t ^ 3 ≠ 0 := (mul_pos hcs (pow_pos ht 3)).ne'
      calc (N : ℝ) * (cs * t ^ 3 * u ^ 3) * (Real.log N ^ 2 + 1) ^ (θ - 1)
          = cs * t ^ 3 * (Real.log N ^ 2 + 1) ^ (θ - 1) * ((N : ℝ) * u ^ 3) := by ring
        _ = cs * t ^ 3 * (Real.log N ^ 2 + 1) ^ (θ - 1) := by rw [hNu, mul_one]
        _ ≤ cs * t ^ 3 * (η / (cs * t ^ 3) * Real.sqrt (P N) ^ θ) :=
          mul_le_mul_of_nonneg_left hr.le hcst3
        _ = η * Real.sqrt (P N) ^ θ := by field_simp
    have hVθ : s / t * Real.sqrt (P N) ^ θ ≤ (s / t * Real.sqrt (P N)) ^ θ := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hst1 hθ0) hX0
    have hgoal : A * Real.sqrt (P N) ^ θ + Real.sqrt (P N) ^ θ / 2 + 2 * Cl
        < 2 * cl * (s / t * Real.sqrt (P N)) ^ θ := by
      have h1 : (1 + M0) * Real.sqrt (P N) ^ θ ≤ s / t * Real.sqrt (P N) ^ θ :=
        mul_le_mul_of_nonneg_right hst hX0
      have h2 : 2 * cl * ((1 + M0) * Real.sqrt (P N) ^ θ) ≤ 2 * cl * (s / t * Real.sqrt (P N)) ^ θ :=
        mul_le_mul_of_nonneg_left (h1.trans hVθ) (by linarith)
      have h3 : 2 * cl * M0 * Real.sqrt (P N) ^ θ = (A + 2) * Real.sqrt (P N) ^ θ := by rw [hM0']
      have hcX : 0 ≤ 2 * cl * Real.sqrt (P N) ^ θ := mul_nonneg (by linarith) hX0
      linarith
    have hcore := pt_core θ hθ1 A (Real.sqrt (P N) ^ θ) hXpos T Cu hCu0.le f hCu cl Cl hcl τ hτ0 hτT
      (fun z₀ z h₁ h₂ => hlow τ ⟨hτ0, hτT⟩ z₀ z h₁ h₂) (barrierForce σ ζ (ε N)) hK Z
      (fun t => General.flow (barrierForce σ ζ (ε N)) t Z) hγ0 hdist hd i j hlt hzi1 (by linarith)
      hzi2 hzj2 (s / t * Real.sqrt (P N)) hV0 hVi hVj hN2 CC hCC hI (Real.log N ^ 2 + 1)
      (by positivity) le_rfl (sq_nonneg _) hdyn3 1 (cs * t ^ 3 * u ^ 3) η zero_le_one
      (mul_nonneg (mul_nonneg hcs.le (pow_nonneg ht.le 3)) (pow_nonneg hu0.le 3)) hη.le
      (by rw [one_mul]; exact hτle) hcost' hKc hgoal
    exact hcore
  · rw [hprob_id]
    exact ct_tail_good hf hnullG hpS

end ChaosF.BarrierProofs
