module

public import RieszChaos.ProofsB.Cut.TreeIncidentExpansion
public import RieszChaos.ProofsB.Cut.TreeIntegratedCount

@[expose] public section
namespace RieszChaos.ProofsB

open Finset MeasureTheory

/-- A label encoding of an incident assignment converts the forest
moment for that assignment into the moment of the whole incident sum. -/
theorem cut_tree_incident_count {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {N r : ℕ} (hN : 0 < N) (μ : Measure Ω)
    (p : ι → Ω → ℝ) (B : ι → Finset (Fin N))
    (code : (Fin r → (Fin N × ι × ι)) ↪ (κ → Fin N))
    {A e : ℝ} (hA : 0 ≤ A)
    (hi : ∀ a : Fin r → (Fin N × ι × ι),
      Integrable (fun z => ∏ t, cut_tree_incident_slot (fun j => p j z) B (a t)) μ)
    (h : ∀ a : Fin r → (Fin N × ι × ι),
      (∫ z, ∏ t, cut_tree_incident_slot (fun j => p j z) B (a t) ∂μ) ≤
        A * (N:ℝ)^(e-((univ.image (code a)).card:ℝ))) :
    (∫ z, cut_J (fun j => p j z) B univ ^ r ∂μ) ≤
      (Fintype.card (κ → κ → Bool):ℝ) * A * (N:ℝ)^e := by
  classical
  let G := fun a : Fin r → (Fin N × ι × ι) => ∫ z, ∏ t,
    cut_tree_incident_slot (fun j => p j z) B (a t) ∂μ
  let F := fun b : κ → Fin N =>
    if hb : ∃ a, code a = b then G hb.choose else 0
  have hF (a : Fin r → (Fin N × ι × ι)) : F (code a) = G a := by
    have ha : ∃ b, code b = code a := ⟨a,rfl⟩
    dsimp only [F]
    rw [dite_eq_left ha,code.injective ha.choose_spec]
  have hbound (b : κ → Fin N) :
      ((N:ℝ)^((univ.image b).card)) * F b ≤ A * (N:ℝ)^e := by
    by_cases hb : ∃ a, code a = b
    · obtain ⟨a,rfl⟩ := hb
      rw [hF]
      have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
      refine (mul_le_mul_of_nonneg_left (h a) (by positivity)).trans_eq ?_
      rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hp]
      congr 2
      ring
    · dsimp only [F]
      rw [dite_eq_right hb,mul_zero]
      positivity
  rw [cut_tree_incident_integral μ p B r hi]
  change ∑ a, G a ≤ _
  calc
    _ = ∑ b ∈ univ.map code, F b := by simp [hF]
    _ = ∑ b, F b := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hr : ¬ ∃ a, code a = b := by
        rintro ⟨a,rfl⟩
        exact hb (Finset.mem_map.mpr ⟨a,mem_univ _,rfl⟩)
      dsimp only [F]
      rw [dite_eq_right hr]
    _ ≤ _ := (cut_tree_sum_by_patterns hN F (by positivity) hbound).trans_eq (by ring)

end RieszChaos.ProofsB
