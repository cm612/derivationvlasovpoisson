module

public import ChaosF.Barrier.BootConcl

/-! # Section 13, B2 (cluster dynamics): the bootstrap and its three conclusions.

Statement: `cluster_dynamics`, copied from `harness/blueprint/lean/BarrierProofs.lean` without change.
The constants are `δ` (with `(4δ)^(1-σ) ≤ 1/64`), `c₀ = δ/8`, `c = 1/128`, `C = 1027`, and `κ` chosen after `C₁`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- The designated acceleration is bounded by the internal and exterior bounds. -/
theorem bd_des_acc {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh w C₁ : ℝ}
    {K : Pos → Pos} {Y Z : Config N}
    (hK : ∀ x : Pos, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖K x‖ ≤ (ℓ ^ 2)⁻¹)
    (hCu : ClusterPos P M x₀ e ℓ δ R Rh Y) (hPk : P.card = k) (hMk : M.card = k) (hdisj : Disjoint P M)
    (hN1 : 1 ≤ N) (hℓ : 0 < ℓ) (hℓRh : ℓ ≤ Rh) (hR : 0 < R) (hRRh : R ≤ Rh) (hδ : δ ≤ 1 / 16) (he : ‖e‖ = 1)
    (hC₁ : 0 ≤ C₁) (es : ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z)
    (hx : ∀ j ∈ (P ∪ M)ᶜ, ‖(Y j).1 - (Z j).1‖ ≤ R) {i : Fin N} (hi : i ∈ P ∪ M) :
    ‖CoulombCutoff.particleForce K Y i‖ ≤ 2 * k / N / ℓ ^ 2 + 32 * C₁ := by
  rw [bd_des_split K P M Y hi]
  have h1 := bd_des_internal K hK hKc hCu hPk hMk hdisj hN1 hℓ hδ he hi
  have h2 := bd_des_ext N k P M x₀ e ℓ δ R Rh w C₁ K Y Z hN1 hK hCu hℓ hℓRh hR hRRh hδ he hC₁ es hx i hi
  have h3 := norm_add_le ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1))
    ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1))
  linarith

/-- The exponent constant `(4δ)^(1-σ) ≤ 1/64` with `δ ≤ 1/16`. -/
theorem bd_delta_choice {σ : ℝ} (hσ' : σ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ (4 * δ) ^ (1 - σ) ≤ 1 / 64 := by
  have ha : 0 < 1 - σ := by linarith
  set q : ℝ := (1 / 64 : ℝ) ^ (1 / (1 - σ)) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hδpos : 0 < min (1 / 16 : ℝ) (q / 4) := lt_min (by norm_num) (by linarith)
  refine ⟨min (1 / 16 : ℝ) (q / 4), hδpos, min_le_left _ _, ?_⟩
  have h4 : 4 * min (1 / 16 : ℝ) (q / 4) ≤ q := by
    have := min_le_right (1 / 16 : ℝ) (q / 4)
    linarith
  have h0 : 0 ≤ 4 * min (1 / 16 : ℝ) (q / 4) := by linarith
  calc (4 * min (1 / 16 : ℝ) (q / 4)) ^ (1 - σ) ≤ q ^ (1 - σ) := Real.rpow_le_rpow h0 h4 ha.le
    _ = 1 / 64 := by
      rw [hq, ← Real.rpow_mul (by norm_num), one_div_mul_cancel ha.ne', Real.rpow_one]


/-- Cluster dynamics (B2, plan statement, copied literally). -/
theorem cluster_dynamics (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ δ c₀ c C : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 0 < c₀ ∧ 0 < c ∧ 0 < C ∧ ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ (N k : ℕ) (P M X : Finset (Fin N)) (x₀ e : Pos) (ε ℓ R Rh w τ : ℝ),
        1 ≤ k → P.card = k → M.card = k → Disjoint P M → X = (P ∪ M)ᶜ → ‖e‖ = 1 →
        0 ≤ ε → ε ≤ ℓ → 0 < ℓ → (k = 1 ∨ ℓ = ε) → ℓ ≤ Rh → 0 < R → R ≤ Rh → Rh ≤ 1 → 1 ≤ w → 0 ≤ τ → τ ≤ 1 →
        τ ^ 2 * (2 * k / N) ≤ c₀ ^ 2 * ℓ ^ 3 → τ ≤ κ * ℓ → τ * w ≤ κ * R →
        τ ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) ≤ κ * R →
        ∀ (Z : Config N) (γ : ℝ → Config N), General.IsEntire (barrierForce σ ζ ε) Z γ →
          ClusterStart P M x₀ e ℓ δ Z → ExteriorStart X N x₀ R Rh w C₁ Z →
          (∀ i ∈ P ∪ M, c * (2 * k / N) * τ / ℓ ^ 2 - 2 ≤ ‖(γ τ i).2‖) ∧
          (∑ i ∈ X, ∫ u in (0 : ℝ)..τ, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ ≤ C * C₁ * (N + 2 * k) * τ) ∧
          ∀ i ∈ X, ∀ u ∈ Icc 0 τ,
            ‖(γ u i).2‖ ≤ w + C * τ * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) := by
  obtain ⟨δ, hδ0, hδ1, hδη⟩ := bd_delta_choice hσ'
  refine ⟨δ, δ / 8, 1 / 128, 1027, hδ0, hδ1, by positivity, by norm_num, by norm_num, ?_⟩
  intro C₁ hC₁
  set κ : ℝ := min (min 1 (δ / (256 * C₁))) (min (1 / 2056) (1 / (32 * C₁))) with hκdef
  have hC0 : 0 < C₁ := by linarith
  have hκpos : 0 < κ := lt_min (lt_min one_pos (div_pos hδ0 (by positivity)))
    (lt_min (by norm_num) (div_pos one_pos (by positivity)))
  have hκ1 : κ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hκ2 : κ ≤ δ / (256 * C₁) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hκ3 : κ ≤ 1 / 2056 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hκ4 : κ ≤ 1 / (32 * C₁) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hkC : κ * (256 * C₁) ≤ δ := (le_div_iff₀ (by positivity)).mp hκ2
  have hδ8 : δ / (256 * C₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hκδ : κ ≤ δ / 8 := le_trans hκ2 hδ8
  have hκ2' : 32 * C₁ * κ ^ 2 ≤ δ / 8 := by
    have h1 : 32 * C₁ * κ ≤ δ / 8 := by nlinarith
    have h2 : κ ^ 2 ≤ κ := by nlinarith
    nlinarith
  have hκA : κ * (1 + 1027) ≤ 1 / 2 := by linarith
  have hc0 : (δ / 8) ^ 2 ≤ δ / 8 := by nlinarith
  have hκ32 : 32 * C₁ * κ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * C₁)).mp hκ4
    linarith
  refine ⟨κ, hκpos, hκ1, ?_⟩
  intro N k P M X x₀ e ε ℓ R Rh w τ hk hP hM hdisj hX he hε0 hεℓ hℓ hkε hℓRh hR hRRh hRh1 hw hτ hτ1
    hτc hτκ hτw hτA Z γ hγE cs es
  subst hX
  have hN1 : 1 ≤ N := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have := i.isLt
    omega
  have hℓ1 : ℓ ≤ 1 := le_trans hℓRh hRh1
  have hγ0 : γ 0 = Z := hγE.1
  have hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField (barrierForce σ ζ ε) (γ t)) t := hγE.2.2
  have hK : ∀ x : Pos, ‖barrierForce σ ζ ε x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹ := bd_norm_le hσ' hζ hε0
  have hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖barrierForce σ ζ ε x‖ ≤ (ℓ ^ 2)⁻¹ := by
    intro hk1 x hx
    have hℓε : ℓ = ε := by
      rcases hkε with h | h
      · omega
      · exact h
    have hεpos : 0 < ε := hℓε ▸ hℓ
    have hb := bd_cut_bound hσ' hζ hεpos x (by rw [hℓε] at hx; exact hx)
    rw [bd_rpow_m2 hεpos] at hb
    have hr : ‖x‖ / ε ≤ 1 := by
      rw [div_le_one hεpos]
      rw [hℓε] at hx
      linarith
    have hpow : (‖x‖ / ε) ^ (1 - σ) ≤ 1 := Real.rpow_le_one (by positivity) hr (by linarith)
    calc ‖barrierForce σ ζ ε x‖ ≤ (ε ^ 2)⁻¹ * (‖x‖ / ε) ^ (1 - σ) := hb
      _ ≤ (ε ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (ℓ ^ 2)⁻¹ := by rw [hℓε, mul_one]
  have hKo : 1 < k → ∀ x : Pos, ‖x‖ ≤ 4 * δ * ℓ → ‖barrierForce σ ζ ε x‖ ≤ 1 / 64 * (ℓ ^ 2)⁻¹ := by
    intro hk1 x hx
    have hℓε : ℓ = ε := by
      rcases hkε with h | h
      · omega
      · exact h
    have hεpos : 0 < ε := hℓε ▸ hℓ
    have hx' : ‖x‖ ≤ 3 / 4 * ε := by
      rw [hℓε] at hx
      nlinarith
    have hb := bd_cut_bound hσ' hζ hεpos x hx'
    rw [bd_rpow_m2 hεpos] at hb
    have hr : ‖x‖ / ε ≤ 4 * δ := by
      rw [div_le_iff₀ hεpos]
      rw [hℓε] at hx
      linarith
    have hpow : (‖x‖ / ε) ^ (1 - σ) ≤ 1 / 64 :=
      (Real.rpow_le_rpow (by positivity) hr (by linarith)).trans hδη
    calc ‖barrierForce σ ζ ε x‖ ≤ (ε ^ 2)⁻¹ * (‖x‖ / ε) ^ (1 - σ) := hb
      _ ≤ (ε ^ 2)⁻¹ * (1 / 64) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 64 * (ℓ ^ 2)⁻¹ := by rw [hℓε]; ring
  have hKfar : ∀ x : Pos, ℓ ≤ ‖x‖ → barrierForce σ ζ ε x = CoulombCutoff.coulombKernel 1 x :=
    fun x hx => bd_far_all hζ hε0 (le_trans hεℓ hx)
  set A : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hw0 : 0 ≤ w := by linarith
  have hτ32 : 32 * C₁ * τ ≤ 1 := by
    have hτκ1 : τ ≤ κ := le_trans hτκ (mul_le_of_le_one_right hκpos.le hℓ1)
    linarith [mul_le_mul_of_nonneg_left hτκ1 (by positivity : (0 : ℝ) ≤ 32 * C₁)]
  have hH := bd_first_exit hK hKc hγ hγ0 hN1 hP hM hdisj hℓ hℓ1 hℓRh hR hRRh hδ0 hδ1 he (by linarith) cs es
    hw0 hκpos hκδ hκ2' hc0 hκA hτ hτκ hτw hτc hτA (fun i => by rw [hγ0]) hγ0
  have hH' : ∀ u ∈ Icc 0 τ, ClusterPos P M x₀ e ℓ δ R Rh (γ u) := fun u hu =>
    bd_clusterPos_at cs es hRRh (fun i hi => (hH u hu).1 i hi) (fun i hi => (hH u hu).2 i hi)
  have hext_bd : ∀ u ∈ Icc 0 τ, ∀ i ∈ (P ∪ M)ᶜ,
      ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ ≤ 1027 * A := fun u hu i hi =>
    bd_ext_acc N k P M x₀ e ℓ δ R Rh (barrierForce σ ζ ε) (γ u) hN1 hK (hH' u hu) hP hM hdisj hℓ hℓRh hR hRRh
      hδ1 he i hi
  have hdes_bd : ∀ u ∈ Icc 0 τ, ∀ i ∈ P ∪ M,
      ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ ≤ 2 * k / N / ℓ ^ 2 + 32 * C₁ := fun u hu i hi =>
    bd_des_acc hK hKc (hH' u hu) hP hM hdisj hN1 hℓ hℓRh hR hRRh hδ1 he (by linarith) es (fun j hj => (hH u hu).2 j hj) hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hv0 : ‖(γ 0 i).2‖ ≤ 1 := by
      rw [hγ0]
      rcases Finset.mem_union.mp hi with h | h
      · exact (cs.plus i h).2
      · exact (cs.minus i h).2
    have hbdi : ∀ u ∈ Icc 0 τ, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ ≤
        2 * k / N / ℓ ^ 2 + 32 * C₁ := fun u hu => hdes_bd u hu i hi
    have he1 : (1 / 128 : ℝ) * (2 * k / N) * τ / ℓ ^ 2 = 1 / 128 * (2 * k / N / ℓ ^ 2) * τ := by ring
    rw [he1]
    rcases Finset.mem_union.mp hi with hPi | hMi
    · have hlow : ∀ u ∈ Icc 0 τ, 1 / 128 * (2 * k / N / ℓ ^ 2) - 32 * C₁ ≤
          inner ℝ e (CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i) := fun u hu =>
        bd_inner_low hK hKc hKfar hKo (hH' u hu) hP hM hdisj hN1 hℓ hℓRh hR hRRh hδ0 hδ1 he (by linarith) es
          (fun j hj => (hH u hu).2 j hj) hPi
      have := bd_out_lower hγ i he hτ hτ32 hv0 hbdi hlow
      linarith
    · have he' : ‖-e‖ = 1 := by rw [norm_neg]; exact he
      have hlow : ∀ u ∈ Icc 0 τ, 1 / 128 * (2 * k / N / ℓ ^ 2) - 32 * C₁ ≤
          inner ℝ (-e) (CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i) := fun u hu =>
        bd_inner_low hK hKc hKfar hKo (bd_clusterPos_swap (hH' u hu)) hM hP hdisj.symm hN1 hℓ hℓRh hR hRRh
          hδ0 hδ1 he' (by linarith) (by rw [Finset.union_comm]; exact es)
          (fun j hj => (hH u hu).2 j (by rwa [Finset.union_comm] at hj)) hMi
      have := bd_out_lower hγ i he' hτ hτ32 hv0 hbdi hlow
      linarith
  · have hint : ∀ i ∈ (P ∪ M)ᶜ, IntervalIntegrable
        (fun u => ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖) volume 0 τ := by
      intro i hi
      apply bd_intervalIntegrable_of_bound hτ (M := 1027 * A)
      · exact (bd_meas_of_deriv (fun u => (γ u i).2)
          (fun u => CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i)
          (fun s => (bd_label_deriv hγ i s).2)).norm
      · intro s hs
        rw [abs_norm]
        exact hext_bd s hs i hi
    have hp : 0 ≤ C₁ * ((N : ℝ) + 2 * k) * τ := by positivity
    have hsumint : IntervalIntegrable (fun u => ∑ i ∈ (P ∪ M)ᶜ,
        ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖) volume 0 τ := by
      have h := IntervalIntegrable.sum _ (fun i hi => hint i hi)
      simpa [Finset.sum_fn] using h
    calc ∑ i ∈ (P ∪ M)ᶜ, ∫ u in (0 : ℝ)..τ, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖
        = ∫ u in (0 : ℝ)..τ, ∑ i ∈ (P ∪ M)ᶜ, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ :=
          (intervalIntegral.integral_finsetSum (fun i hi => hint i hi)).symm
      _ ≤ ∫ u in (0 : ℝ)..τ, (64 * C₁ * ((N : ℝ) + 2 * k)) :=
          intervalIntegral.integral_mono_on hτ hsumint
            intervalIntegrable_const (fun u hu => bd_ext_sum N k P M x₀ e ℓ δ R Rh w C₁ (barrierForce σ ζ ε)
              (γ u) Z hN1 hK (hH' u hu) hP hM hdisj hℓ hℓRh hR hRRh hδ1 he (by linarith) es (fun j hj => (hH u hu).2 j hj))
      _ = τ * (64 * C₁ * ((N : ℝ) + 2 * k)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ 1027 * C₁ * ((N : ℝ) + 2 * k) * τ := by
          have k1 : τ * (64 * C₁ * ((N : ℝ) + 2 * k)) = 64 * (C₁ * ((N : ℝ) + 2 * k) * τ) := by ring
          have k2 : 1027 * C₁ * ((N : ℝ) + 2 * k) * τ = 1027 * (C₁ * ((N : ℝ) + 2 * k) * τ) := by ring
          rw [k1, k2]
          linarith
  · intro i hi u hu
    have hv0 : ‖(γ 0 i).2‖ ≤ w := by
      rw [hγ0]
      exact es.speed i hi
    have hacc : ∀ s ∈ Ico 0 u, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ s) i‖ ≤ 1027 * A :=
      fun s hs => hext_bd s ⟨hs.1, le_trans (le_of_lt hs.2) hu.2⟩ i hi
    have hMa : 0 ≤ 1027 * A := by positivity
    obtain ⟨hv, _⟩ := bd_vel_disp hγ i (M0 := w) (Ma := 1027 * A) hu.1 hv0 hMa hacc
    have hm := mul_le_mul_of_nonneg_left hu.2 hMa
    have e2 : (1027 : ℝ) * τ * A = 1027 * A * τ := by ring
    rw [e2]
    linarith

end ChaosF.BarrierProofs
