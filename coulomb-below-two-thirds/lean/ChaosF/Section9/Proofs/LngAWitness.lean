module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAWitnessMass
public import ChaosF.Section9.Proofs.LngAWitnessGrid
public import ChaosF.Section9.Proofs.LngCLaunchNear
public import ChaosF.Section9.Proofs.LngCLaunchAbsorb
public import ChaosF.Section9.Proofs.LngAColourTest

/-! # The three slow-source tests, simultaneous over arbitrary target paths -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9
open RepulsiveChaos (markLaw productLaw)

theorem lngA_witness (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ)
    (hk : 0 < κ) (hk' : κ ≤ 1/100000) :
    ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ →
      ∀ f, BaseData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ 9*((2*(a+2)+2)*likelihoodScale N) ∧
          ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
          (∀ j, j ∉ D.O → (grp D j).card ≤ P.m₀) →
          (∀ j, j ∉ D.O → ((Finset.univ.filter fun i =>
            (lngA_wgraph D P).Reachable j i).card : ℝ) ≤ P.m₀) →
          ∀ z : Phase, ‖z‖ ≤ (N:ℝ)^P.m → ∀ U ∈ Icc (sc xVd N) ((N:ℝ)^P.m),
            (((live D.O fun l => ¬ Sec D l).filter fun l =>
              Near D z (P.Lv N * sc (xT+xD) N) (P.Lv N * U) l ∧ lngA_wpred D P l).card : ℝ) ≤
              (N:ℝ)^P.κ * (1 + sc (2*(1+3*xT+2*xD)+4*xVd-xchi) N * (U*min 1 (U^3))) := by
  by_cases hpad : 0 < pad
  case neg => exact ⟨0,fun _ _ _ _ _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨Cv,hCv,hv⟩ := lngA_colour_mass T pad Cf cf
  obtain ⟨C,hC,N₁,h₁⟩ := lngA_witness_mass T pad Cf cf m₀
  obtain ⟨N₂,h₂⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₃,h₃⟩ := fo2_logScale_ge ((81*(m+1)+163 : ℕ) : ℝ)
  obtain ⟨N₄,h₄⟩ := lngC_launch_absorb κ C Cv hk hC hCv m₀
  refine ⟨N₁+N₂+N₃+N₄,?_⟩
  intro P hp₀ hp hkP f hf φ hφ N hn hN t₀ ht
  subst m₀ m κ
  obtain ⟨hH4,hH,hH1,hHpad,hHg⟩ := h₂ N (by omega) hN
  let ν := markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  let _ : IsProbabilityMeasure ν := hν
  let Γ := s9TubeGrid φ t₀ (sc xT N) N (P.m+1)
  let S (σ : ↥Γ) : Set Phase := {z | ∃ u, σ.1.Hit φ t₀ 17 u z}
  let B (σ : ↥Γ) := C * (P.Lv N^12 * sc lngA_wexp N) * (N * (ν (S σ)).toReal)
  have hK : 1 ≤ P.Lv N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  obtain ⟨G,hG,hgood⟩ := lngA_witness_grid a ha hN
    (s9TubeGrid_card φ t₀ (sc xT N) N (P.m+1) hN) (by omega) (h₃ N (by omega))
      P φ t₀ ν S B (fun σ => h₁ f hf φ hφ N (by omega) hN (by linarith) t₀ ht _ hK (S σ))
  refine ⟨G, by rw [hprod N]; exact hG, ?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcut⟩ := hgood Z hZ
  refine ⟨O,hO,?_⟩
  intro D hDφ hDt hDz hsub hcl hs hr z hz U hU
  obtain ⟨τ,hτ,hhit,hmean⟩ := lngC_launch_near hf hN P D (by rwa [hDφ]) (by rwa [hDt])
    hH1 hHpad hHg hk hk' z hz U hU
  rw [hDφ,hDt] at hτ hhit
  let σ : ↥Γ := ⟨τ,hτ⟩
  have hok : TubeGridOk φ t₀ (sc xT N) τ := (Finset.mem_filter.mp hτ).2
  have hq := (hv f hf φ hφ t₀ ht _ hH4 hH τ hok).trans
    (mul_le_mul_of_nonneg_left hmean hCv.le)
  refine le_trans ?_ ((hcut D hDφ hDt hDz hsub hcl hs hr σ).trans
    (h₄ N (by omega) hN P rfl rfl U _ ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hU.1) hq))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact ⟨hi.1.1,hi.1.2,hhit i hi.2.1,hi.2.2⟩

end ChaosF.Proofs
