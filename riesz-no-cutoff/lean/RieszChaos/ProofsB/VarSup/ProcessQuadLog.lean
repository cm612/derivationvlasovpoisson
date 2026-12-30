module

public import RieszChaos.ProofsB.VarSup.ProcessQuadratic
public import RieszChaos.ProofsB.VarSup.ProcessModulus

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- A stopped uniform quadratic approximation transfers the approximating
paths' modulus in probability to the likelihood coordinate. -/
theorem varSup_quad_log {α T : ℝ} {f : ℝ → Phase → ℝ} {m : ℕ}
    (hf : BaseProfile α T f) {Q : ℕ → VarSupQuadratic (vlasovMeasure f 0) T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (ha : VarSupQuadApprox f Q X)
    (hb : ∀ k, ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (s t : processTimeInterval T),
      Integrable (fun z : Config n => (varSupQuadPath (Q k) z t - varSupQuadPath (Q k) z s)^2)
        (productMeasure (vlasovMeasure f 0) n) ∧
      (∫ z : Config n, (varSupQuadPath (Q k) z t - varSupQuadPath (Q k) z s)^2
        ∂productMeasure (vlasovMeasure f 0) n) ≤ L * dist s t ^ 2) :
    VarSupStoppedLog f X := by
  intro M hM ε hε δ hδ
  have he : 0 < ε / 3 := by positivity
  have hd : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨k, hk⟩ := (ha M hM (ε / 3) he (δ / 2) hd).exists
  obtain ⟨L, hL, hinc⟩ := hb k
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  letI : ∀ n, IsProbabilityMeasure (productMeasure (vlasovMeasure f 0) n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => vlasovMeasure f 0)))
  let Y (n : ℕ) (z : Config n) := varSupQuadPath (Q k) z
  obtain ⟨r, hr, hosc⟩ := varSup_process_modulus hf.hT
    (μ := productMeasure (vlasovMeasure f 0)) Y
    (fun _ z => varSup_quad_continuous (Q k) z) hL hinc he hd
  refine ⟨r, hr, ?_⟩
  filter_upwards [hk] with n hn
  let A : Set (Config n) := {z | ∃ t, VarSupPrefix Prod.snd M (X n z) t ∧
    ε / 3 < |Y n z t - (X n z t).2|}
  let B : Set (Config n) := {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε / 3 < |Y n z t - Y n z s|}
  have hsub : {z | ∃ s t, s ≤ t ∧ VarSupPrefix Prod.snd M (X n z) t ∧ dist s t < r ∧
       ε < |(X n z t).2 - (X n z s).2|} ⊆ A ∪ B := by
    rintro z ⟨s, t, hst, hpre, hdist, hlarge⟩
    by_cases hz : z ∈ A
    · exact Or.inl hz
    · have hpreS := varSup_prefix_mono hpre hst
      have ht : |Y n z t - (X n z t).2| ≤ ε / 3 :=
        le_of_not_gt fun ht => hz ⟨t, hpre, ht⟩
      have hs : |Y n z s - (X n z s).2| ≤ ε / 3 :=
        le_of_not_gt fun hs => hz ⟨s, hpreS, hs⟩
      refine Or.inr ⟨s, t, hst, hdist, ?_⟩
      have htri₁ := abs_sub_le (X n z t).2 (Y n z t) (Y n z s)
      have htri₂ := abs_sub_le (X n z t).2 (Y n z s) (X n z s).2
      rw [abs_sub_comm (X n z t).2 (Y n z t)] at htri₁
      linarith
  calc
    _ ≤ initialProductLaw (f 0) n (A ∪ B) := measure_mono hsub
    _ ≤ initialProductLaw (f 0) n A + initialProductLaw (f 0) n B := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn (hosc n)
    _ = δ := ENNReal.add_halves δ

end RieszChaos.ProofsB
