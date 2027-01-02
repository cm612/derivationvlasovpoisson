module

public import VPFPChaos.Tracking.H2.Close.FinM2
public import VPFPChaos.Tracking.H2.Close.FinG2

/-!
# H2 closing, FinB2: live facts and uniform bounds on the integrand pieces
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- Live facts of the regularised configuration at a live time `r ∈ [0,T]`. -/
lemma trkH2f_live_facts {φ : Pos → ℝ} {m b M0 T : ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N) (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (p : Config n × Noise n) {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    (hlt : ENNReal.ofReal r < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    (∀ i, ‖(trkH2a_R N n hN0 hn ν hν p r.toNNReal i).2‖ ≤ N) ∧
    (∀ i, ‖trkH2_c φ (trkH2_a N) N E (fun _ => trkH2a_R N n hN0 hn ν hν p r.toNNReal) r i‖
      ≤ trkH2_B b N) ∧
    (∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤
      ‖(trkH2a_R N n hN0 hn ν hν p r.toNNReal i).1 - (trkH2a_R N n hN0 hn ν hν p r.toNNReal j).1‖) := by
  have hinit := trkH2c_init_of_lt (t := r.toNNReal) hN0 hn hν p hlt
  have hnb := trkH2c_notBad_of_lt (ρ := (N : ℝ) ^ (-4 : ℝ)) hN0 hn hν p.1 p.2 hinit hr hlt
  have e : trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) p.1 p.2 r
      = trkH2a_R N n hN0 hn ν hν p r.toNNReal := by
    have h := trkH2a_R_eq_X N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) p.1 p.2 r.toNNReal
    rw [Real.coe_toNNReal r hr] at h
    exact h
  unfold trkH2c_badAt at hnb
  rw [e] at hnb
  have hs : r ∈ Icc (0 : ℝ) T := ⟨hr, hrT⟩
  have hb : ¬ trkH2_bad φ m N b (trkH2c_Eclamp T E)
      (fun _ => trkH2a_R N n hN0 hn ν hν p r.toNNReal) r := hnb
  refine ⟨fun i => (trkH2c_vel_of_not_bad hnb i).le, fun i => ?_, fun i j hij => ?_⟩
  · have h1 := trkH2_norm_c_le_of_not_bad hb i
    rw [trkH2f_c_clamp hs (fun _ => trkH2a_R N n hN0 hn ν hν p r.toNNReal) i]
    exact h1
  · exact (trkH2c_sep_of_not_bad hnb i j hij).le

/-- The four integrand pieces are bounded uniformly on live points at times in `[0,t]`. -/
lemma trkH2f_pieces_bound {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (ht : 0 < t) (htT : t ≤ T) (hB : trkH2_Backward ν t E u Gfun)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {K : ℝ} (hK : IsC3b ψ K) {C₀ : ℝ} (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) t, ∀ p : Config n × Noise n,
      ENNReal.ofReal r < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p →
      |genK ν ψ (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p r.toNNReal))
          (trkH2_drift φ (trkH2_a N) N E k r (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p r.toNNReal)))| ≤ C ∧
      |trkH2_fluxAt φ (trkH2_a N) N E hk r ψ (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C ∧
      |trkH2_psiPre hk ψ (trkH2a_R N n hN0 hn ν hν p r.toNNReal)
          * trkH2_sourceAt φ N ν E k hk α Gfun r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C ∧
      |trkH2_psiPre hk ψ (trkH2a_R N n hN0 hn ν hν p r.toNNReal)|
          * |trkH2_sourceAt φ N ν E k hk α Gfun r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ C := by
  obtain ⟨Ψ, hΨ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0)
  obtain ⟨Mg, hMg⟩ := hB.grad_bounded
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 ⟨le_rfl, ht.le⟩ 0)
  have hBpos : 0 < trkH2_B b N := trkH2_B_pos (by omega)
  have hkK : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK.bound0 0)
  refine ⟨|(k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|)|
      + |(k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8))|
      + |Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2))|, by positivity, ?_⟩
  intro r hr p hlt
  have hrT : r ≤ T := hr.2.trans htT
  obtain ⟨hv, hc, hsep⟩ := trkH2f_live_facts hφ (by omega) hN0 hn hν p hr.1 hrT hlt
  have hEr : ∀ x, ‖E r x‖ ≤ C₀ := hEb r hr
  have hG : ∀ w, ‖Gfun r w‖ ≤ Mg := hMg r hr
  have hS := trkH2f_source_le (ν := ν) (α := α) hφ hN hk hBpos.le hMg0 hG _ hsep hc
  have hΨb : ∀ z : Fin n → Phase, |trkH2_psiPre hk ψ z| ≤ Ψ := fun z =>
    by rw [← Real.norm_eq_abs]; exact hΨ _
  have hS0 : 0 ≤ (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)) := (abs_nonneg _).trans hS
  have hC1 := abs_nonneg ((k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|))
  have hC2 := abs_nonneg ((k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8)))
  have hC3 := abs_nonneg (Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)))
  have hH1 := abs_genK_le hK ν (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p r.toNNReal))
    (trkH2_drift φ (trkH2_a N) N E k r (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p r.toNNReal)))
    (M := N) (C := C₀ + (k : ℝ) * (N : ℝ) ^ 8) (fun i => hv (Fin.castLE hk i))
    (fun i => trkH2f_drift_le hφ hN hEr hk _ hsep i)
  have hH2 := trkH2f_flux_le hφ hN hK hk _ hsep hc
  have hH3 : |trkH2_psiPre hk ψ (trkH2a_R N n hN0 hn ν hν p r.toNNReal)
          * trkH2_sourceAt φ N ν E k hk α Gfun r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤
        Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul (hΨb _) hS (abs_nonneg _) hΨ0
  have hH3' : |trkH2_psiPre hk ψ (trkH2a_R N n hN0 hn ν hν p r.toNNReal)|
          * |trkH2_sourceAt φ N ν E k hk α Gfun r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤
        Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)) :=
    mul_le_mul (hΨb _) hS (abs_nonneg _) hΨ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [le_abs_self ((k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|)),
      abs_nonneg ((k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8))),
      abs_nonneg (Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)))]
  · linarith [le_abs_self ((k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8))),
      abs_nonneg ((k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|)),
      abs_nonneg (Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)))]
  · linarith [hH3, abs_nonneg ((k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|)),
      abs_nonneg ((k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8))),
      le_abs_self (Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)))]
  · linarith [hH3', abs_nonneg ((k : ℝ) * K * ((N : ℝ) + (C₀ + (k : ℝ) * (N : ℝ) ^ 8) + 3 * |ν|)),
      abs_nonneg ((k : ℝ) * (K * (trkH2_B b N + (n : ℝ) * (N : ℝ) ^ 8))),
      le_abs_self (Ψ * (|α| * ((k : ℝ) * (trkH2_B b N * Mg)) + |α| * ((n : ℝ) * ((n : ℝ) * ((N : ℝ) ^ 8 * Mg)))
          + |ν| * α ^ 2 * ((n : ℝ) * Mg ^ 2)))]

end VPFPChaos.Tracking.H2.Close
