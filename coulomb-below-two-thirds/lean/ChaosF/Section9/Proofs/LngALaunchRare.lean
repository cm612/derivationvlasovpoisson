module

public import ChaosF.Section9.Proofs.LngALaunchPack
public import ChaosF.Section9.Proofs.LngALaunchMean
public import ChaosF.Section3.Proofs.SparseCells

/-! # Removing all rare witnesses of a fixed length (L10040–10056) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3

theorem lngA_launch_rare (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (d : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    ∀ (ν : Measure Phase) [IsProbabilityMeasure ν] (A : Set (Fin (d+1) → Phase)),
    (N : ℝ)^(1 : ℝ) * ((N : ℝ)^(d+1) *
      (Measure.pi (fun _ : Fin (d+1) => ν) A).toReal) ≤ C →
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi (fun _ : Fin N => ν)) G ∧
      ∀ Z ∈ G, ∃ U : Finset (Fin N), (U.card : ℝ) ≤ Ca * likelihoodScale N ∧
        ∀ e : Fin (d+1) ↪ Fin N, (fun j => Z (e j)) ∈ A → ∃ j, e j ∈ U := by
  obtain ⟨B,hB,N₀,h₀⟩ := lngA_tuple_count a 1 ha one_pos 0 (d+1)
  refine ⟨B * (1+C) * ((d : ℝ)+1),by positivity,N₀,?_⟩
  intro N hN₀ hN ν hν A hA
  have h0 : (∅ : Finset VisitTest).card + 1 ≤ (2*N)^(40*0+62) := by
    rw [Finset.card_empty]
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨G,hG,hcount⟩ := h₀ N hN₀ hN ν hν ∅ h0 (fun _ => A)
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨F,hF,hdis,U,hc,hU⟩ := lngA_launch_pack A Z
  have hb := hcount Z hZ ∅ (fun _ hi => hi) F hF hdis
  simp only [Finset.card_empty,Nat.cast_zero,zero_add] at hb
  have hlik := fo2_lik_one N (by omega)
  have hd := div_le_self (zero_le_one.trans hlik) (st_logScale_one hN)
  have hF' : (F.card : ℝ) ≤ B * ((1+C)*likelihoodScale N) :=
    hb.trans (mul_le_mul_of_nonneg_left ((add_le_add hd hA).trans (by nlinarith)) hB.le)
  refine ⟨U,?_,hU⟩
  have hc' : (U.card : ℝ) ≤ F.card * ((d : ℝ)+1) := by exact_mod_cast hc
  exact hc'.trans ((mul_le_mul_of_nonneg_right hF' (by positivity)).trans_eq (by ring))

end ChaosF.Proofs
