module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAColourMass
public import ChaosF.Section9.Proofs.LngAColourGrid
public import ChaosF.Section9.Proofs.LngCColourTube
public import ChaosF.Section9.Proofs.LngAVisitOne
public import ChaosF.Section3.Proofs.ForestTwo

/-! # Uniform tube counts for classes with an internal encounter -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9
open RepulsiveChaos (markLaw productLaw)

lemma lngA_colour_test (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (x : ℝ)
    (R : (ℝ → ℝ → Phase → Phase) → ℕ → ℝ → Set (Phase × Phase))
    (hsymm : ∀ φ N t₀ z y, (z,y) ∈ R φ N t₀ → (y,z) ∈ R φ N t₀)
    (hmass : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc xT N < pad → ∀ t₀ ∈ Icc 0 T, ∀ S : Set Phase,
        let ν := markLaw f t₀
        let B := lngA_B m₀ N
        let M := R φ N t₀
        (N : ℝ) ^ 2 * (Measure.pi (fun _ : Fin 2 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ M}).toReal ≤ C * sc x N * (N * (ν S).toReal) ∧
        (N : ℝ) ^ 3 * (Measure.pi (fun _ : Fin 3 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M}).toReal ≤
          C * sc x N * (N * (ν S).toReal)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (10*a+20)*likelihoodScale N ∧
          ∀ (P : Pm) (D : Block N), P.m = m → 4 ≤ P.mc → C₀ ≤ P.C →
            D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
            (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
            ∀ Q : Fin N → Prop, (∀ i, Q i → ∃ j ∈ grp D i, ∃ k ∈ grp D i,
              j ≠ k ∧ (Z j,Z k) ∈ R φ N t₀) → TubeCounts P φ t₀ Z D.O Q (sc x N) := by
  by_cases hpad : 0 < pad
  case neg => exact ⟨1,one_pos,0,fun _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨Cv,hCv,hv⟩ := lngA_colour_mass T pad Cf cf
  obtain ⟨C,hC,N₁,h₁⟩ := hmass
  obtain ⟨N₂,h₂⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₃,h₃⟩ := fo2_logScale_ge ((81*m+163 : ℕ) : ℝ)
  let C' := 18 * (m₀ : ℝ) * (1+C*Cv) + 1
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨128*C',by positivity,N₁+N₂+N₃,?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht
  obtain ⟨hH4,hH,hH1,hHpad,hHg⟩ := h₂ N (by omega) hN
  let ν := markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  let _ : IsProbabilityMeasure ν := hν
  let Γ := s9TubeGrid φ t₀ (sc xT N) N m
  let S (σ : ↥Γ) : Set Phase := {z | ∃ u, σ.1.Hit φ t₀ 17 u z}
  let B (σ : ↥Γ) := C * sc x N * (N * (ν (S σ)).toReal)
  have hx : 0 ≤ sc x N := by unfold sc; positivity
  obtain ⟨G,hG,hcount⟩ := lngA_colour_grid a ha hN (s9TubeGrid_card φ t₀ (sc xT N) N m hN)
    (by omega) (h₃ N (by omega)) m₀ ν S (R φ N t₀) (hsymm φ N t₀) B (fun σ => by unfold B; positivity)
    (fun σ => h₁ f hf φ hφ N (by omega) hN (by linarith) t₀ ht (S σ))
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcut⟩ := hcount Z hZ
  refine ⟨O,hO,?_⟩
  intro P D hPm hmc hp hDφ hDt hDz hsub hclosed hsize Q hQ
  rw [← hDφ,← hDt,← hDz]
  refine lngC_colour_tube hf hN P D (by rwa [hDφ]) (by rwa [hDt])
    hH1 hHpad hHg Q (sc x N) C' hx hC'.le hp hmc ?_
  rw [hDφ,hDt,hDz,hPm]
  intro τ hτ
  let σ : ↥Γ := ⟨τ,hτ⟩
  have hok : TubeGridOk φ t₀ (sc xT N) τ := (Finset.mem_filter.mp hτ).2
  have hνS : (ν (S σ)).toReal ≤ Cv * τ.mean := hv f hf φ hφ t₀ ht _ hH4 hH τ hok
  have hmτ := vp_mean_nonneg τ ((div_pos hok.Bpos hok.Upos).le.trans hok.mesh) hok.Upos.le
  have hB : B σ ≤ C*Cv * (sc x N * (N * τ.mean)) := by
    calc B σ ≤ C * sc x N * (N * (Cv * τ.mean)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hνS (Nat.cast_nonneg _)) (by positivity)
         _ = _ := by ring
  have hfac : 1 + B σ ≤ (1+C*Cv) * (1+sc x N * (N * τ.mean)) := by
    linarith [mul_pos hC hCv,show 0 ≤ sc x N * (N * τ.mean) by positivity]
  refine (hcut D hDz hsub hclosed hsize Q hQ σ).trans ?_
  calc
    _ ≤ 18 * m₀ * logScale N^4 * ((1+C*Cv) * (1+sc x N * (N * τ.mean))) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (18 * m₀ * (1+C*Cv)) * logScale N^4 * (1+sc x N * (N * τ.mean)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold C'
      linarith

end ChaosF.Proofs
