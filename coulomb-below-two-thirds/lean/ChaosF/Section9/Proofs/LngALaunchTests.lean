module

public import ChaosF.Section9.Proofs.LngALaunchMain
public import ChaosF.Section9.Proofs.LngASources
public import ChaosF.Section9.Proofs.LngALaunchClose

/-! # Launch and source tests on long intervals (L10040–10056, L10725–10812) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set Classical
open RepulsiveChaos (productLaw)

theorem lngA_launch_up (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ m₀ : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ κ CR : ℝ, 0 < κ → κ ≤ 1 / 100000 → 1 ≤ CR → ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ,
      ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → mc ≤ P.mc → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
        ∀ β : ℝ, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
          ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.β = β → D.k = k → D.γ 0 = Z → Closed D O ∧ (O ⊆ D.O → Closed D D.O → LaunchTests P D ∧ SourceTests P D) := by
  let m₀ : ℕ := 40000
  obtain ⟨A,hA,hmain⟩ := lngA_launch_main T pad Cf cf (a+1) (by linarith) m₀ m
    (by norm_num [m₀,eta])
  obtain ⟨B,hB,hsource⟩ := lngA_sources T pad Cf cf (a+1) (by linarith) m₀ m
    (by norm_num [m₀])
  refine ⟨m₀, ((m₀ : ℝ)+1)*(A+B), by positivity, ?_⟩
  intro κ CR hk hk' hCR
  obtain ⟨mc,C,hC,N₁,h₁⟩ := hmain CR hCR
  obtain ⟨N₂,h₂⟩ := hsource κ hk hk'
  refine ⟨max 4 mc, max 17 C, lt_of_lt_of_le hC (le_max_right _ _), max N₁ N₂, ?_⟩
  intro P hPm₀ hPm hPk hmc hp f hf φ hφ β hβ N hn hN t₀ ht k hk₁ hk₂
  obtain ⟨G₁,hG₁,hl⟩ := h₁ P hPm₀ hPm ((le_max_right _ _).trans hmc)
    ((le_max_right _ _).trans hp) f hf φ hφ β hβ N (by omega) hN t₀ ht k hk₁ hk₂
  obtain ⟨G₂,hG₂,hs⟩ := h₂ P hPm₀ hPm hPk ((le_max_left _ _).trans hmc)
    ((le_max_left _ _).trans hp) f hf φ hφ N (by omega) hN t₀ ht
  refine ⟨G₁ ∩ G₂, lngA_inter hN hG₁ hG₂, ?_⟩
  intro Z hZ
  obtain ⟨O₁,hO₁,hsize,hlaunch⟩ := hl Z hZ.1
  obtain ⟨O₂,hO₂,hsources⟩ := hs Z hZ.2
  let D₀ : Block N := ⟨φ,t₀,β,k,m₀,fun _ => 0,∅,fun _ => Z,0⟩
  obtain ⟨O,hsub,hclosed,hcard⟩ := lngA_launch_close D₀ (O₁ ∪ O₂)
    (fun i hi => hsize D₀ rfl i (fun h => hi (Finset.mem_union_left _ h)))
  refine ⟨O,?_,?_⟩
  · calc
      (O.card : ℝ) ≤ ((m₀:ℝ)+1) * ((O₁.card:ℝ) + O₂.card) := by
        exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
      _ ≤ _ := by
        rw [mul_assoc ((m₀ : ℝ)+1), add_mul A]
        exact mul_le_mul_of_nonneg_left (add_le_add hO₁ hO₂) (by positivity)
  intro D he ht' hβ' hk'' hZ'
  refine ⟨(lngA_closed_iff_of_launch_eq D D₀ hZ' O).mpr hclosed,?_⟩
  intro hO hcl
  have hlaunch' := hlaunch D he ht' hβ' hk'' hZ'
    (fun _ h => hO (hsub (Finset.mem_union_left _ h))) hcl
  exact ⟨hlaunch', hsources D he ht' hZ'
    (fun _ h => hO (hsub (Finset.mem_union_right _ h))) hcl hlaunch'.size⟩

theorem lngA_launch_tests (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ m₀ : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ κ CR : ℝ, 0 < κ → κ ≤ 1 / 100000 → 1 ≤ CR → ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ,
      ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → P.mc = mc → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
        ∀ β : ℝ, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
          ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.β = β → D.k = k → D.γ 0 = Z → Closed D O ∧ (O ⊆ D.O → Closed D D.O → LaunchTests P D ∧ SourceTests P D) := by
  obtain ⟨m₀,Ca,hCa,h⟩ := lngA_launch_up T pad Cf cf a ha m
  refine ⟨m₀,Ca,hCa,?_⟩
  intro κ CR hk hk' hCR
  obtain ⟨mc,C,hC,N₀,hN⟩ := h κ CR hk hk' hCR
  exact ⟨mc,C,hC,N₀,fun P h₁ h₂ h₃ h₄ => hN P h₁ h₂ h₃ h₄.ge⟩

#print axioms lngA_launch_tests

end ChaosF.Proofs
